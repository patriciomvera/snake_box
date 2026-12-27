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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 270246767524872212) (lf 6308806678) (lf 136351656640566)) (node (lf 100066162573463) (lf 68723570860061) (lf 53332622835744) (lf 100066162573463)) (node (lf 53328528793625) (lf 1613893) (lf 2089143) (lf 53328528793625)) (node (lf 102815948431523) (lf 7315529805) (lf 3244315) (lf 102815948431523))) (node (node (lf 1679533) (lf 12282290327) (lf 423388948615282714) (lf 128657088397396)) (node (lf 7969822190145161576584) (lf 16980091061) (lf 573478) (lf 7969822190145161576584)) (node (lf 1351717) (lf 4899528771) (lf 16980476092) (lf 1351717)) (node (lf 12684992683) (lf 7449731147) (lf 3309887) (lf 12684992683))) (node (node (lf 84672462880915) (lf 12416639145) (lf 53332555767837) (lf 138554169589866)) (node (lf 837756402579759250) (lf 12819292335) (lf 129758144315562) (lf 837756402579759250)) (node (lf 2751782947) (lf 128107668906181) (lf 17249050873) (lf 2751782947)) (node (lf 11879702699) (lf 1513262256791076940) (lf 3187075) (lf 11879702699))) (node (node (lf 117110136316053) (lf 279256166205636650) (lf 6376087583) (lf 117110136316053)) (node (lf 4228128799) (lf 855787295642878112) (lf 138554371571884) (lf 4228128799)) (node (lf 101716705222823) (lf 120410416455883) (lf 3260685) (lf 101716705222823)) (node (lf 3691421747) (lf 51132995625029) (lf 139649252048936) (lf 3691421747)))) (node (node (node (lf 13020446866) (lf 101167217803412) (lf 123709622493337) (lf 116560715481146)) (node (lf 31337759301653) (lf 11658900734477227884572) (lf 123710025113761) (lf 31337759301653)) (node (lf 15100813471) (lf 5167980613) (lf 17249018073) (lf 15100813471)) (node (lf 129204361715875) (lf 14027432139) (lf 3277089) (lf 129204361715875))) (node (node (lf 1433759) (lf 31339772813337) (lf 14899962010) (lf 123159932829786)) (node (lf 50031738707987) (lf 139100905971869) (lf 15638003880) (lf 50031738707987)) (node (lf 29140078370853) (lf 647239) (lf 8523726910) (lf 29140078370853)) (node (lf 15906250925) (lf 14027448523) (lf 3162443) (lf 15906250925))) (node (node (lf 29139004497941) (lf 12416622745) (lf 68725718556701) (lf 2080894)) (node (lf 2214830101) (lf 140200551866543) (lf 7315742797) (lf 2214830101)) (node (lf 3691372583) (lf 128107132035209) (lf 3162371) (lf 3691372583)) (node (lf 11745452199) (lf 114912791199944) (lf 100065759117336) (lf 11745452199))) (node (node (lf 954862087519248530) (lf 103916399583387) (lf 123710025195727) (lf 954862087519248530)) (node (lf 4228112407) (lf 1153025970560958624) (lf 8523735119) (lf 4228112407)) (node (lf 128104984289445) (lf 129207314784459) (lf 3211535) (lf 128104984289445)) (node (lf 3959873587) (lf 50583239802900) (lf 116560312827956) (lf 3959873587)))) (node (node (node (lf 145140367032329) (lf 34638441930775) (lf 136904298930377) (lf 136351925076026)) (node (lf 119307280507029) (lf 16980091067) (lf 1153045214564843680) (lf 119307280507029)) (node (lf 1335331) (lf 112713432342723) (lf 1153058409375531192) (lf 1335331)) (node (lf 1053937981860438178) (lf 15906513101) (lf 3162411) (lf 1053937981860438178))) (node (node (lf 1543675923) (lf 31339638497305) (lf 53332555817045) (lf 138553095848026)) (node (lf 120407194837147) (lf 69823216705583) (lf 59380809154602) (lf 120407194837147)) (node (lf 95119098552483) (lf 1646665) (lf 17249067231) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 3178833) (lf 8707709976289488486564))) (node (node (lf 10182836931263069331474) (lf 12416524441) (lf 6510338139) (lf 10182836931263069331474)) (node (lf 6241361941) (lf 12819341473) (lf 8389501005) (lf 6241361941)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 3227907) (lf 100617059377319)) (node (lf 16040452263) (lf 5704933443) (lf 98967321215016) (lf 16040452263))) (node (node (lf 3691192343) (lf 855787295844155546) (lf 140202833862815) (lf 3691192343)) (node (lf 14966595743) (lf 5033730115) (lf 139654017663182) (lf 14966595743)) (node (lf 8560118005452542083208) (lf 129207314768067) (lf 3326223) (lf 8560118005452542083208)) (node (lf 1482805) (lf 14497259716) (lf 136351522422836) (lf 1482805)))) (node (node (node (lf 13423149193) (lf 279253966913945622) (lf 1117015867454455960) (lf 1638472)) (node (lf 119309428007061) (lf 139100906021037) (lf 557092) (lf 119309428007061)) (node (lf 11208532131) (lf 112163609419970) (lf 8389361724) (lf 11208532131)) (node (lf 7315234853) (lf 5436465223) (lf 3309881) (lf 7315234853))) (node (node (lf 5570224147) (lf 11511025036863824265240) (lf 68725718605909) (lf 136354475212896)) (node (lf 102815008776339) (lf 12819325111) (lf 131407411765419) (lf 102815008776339)) (node (lf 94569275629730) (lf 128106595147973) (lf 141304359002337) (lf 94569275629730)) (node (lf 7449468971) (lf 8781650092566125297862) (lf 3318163) (lf 7449468971))) (node (node (lf 117108525670547) (lf 1531963) (lf 6510338079) (lf 117108525670547)) (node (lf 10805813397) (lf 12819243169) (lf 139104127639725) (lf 10805813397)) (node (lf 1384489) (lf 12175256455500821782594) (lf 3227913) (lf 1384489)) (node (lf 11879702701) (lf 679955) (lf 123156577386536) (lf 11879702701))) (node (node (lf 10256632915856673923090) (lf 33539064504365) (lf 1144037465621381278) (lf 10256632915856673923090)) (node (lf 12819095703) (lf 13356277955) (lf 679987) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 6241755211) (lf 3227927) (lf 10994736874783114616866)) (node (lf 270246767524986916) (lf 6375923735) (lf 116560447045686) (lf 270246767524986916))))) (node (node (node (node (lf 1335443) (lf 103915996881045) (lf 51682550005782) (lf 138550679928886)) (node (lf 100066162565266) (lf 68723570810925) (lf 53332488618016) (lf 100066162565266)) (node (lf 53328528777241) (lf 4899512387) (lf 17047683254) (lf 53328528777241)) (node (lf 129204227498147) (lf 6241755205) (lf 3277083) (lf 129204227498147))) (node (node (lf 13691617436) (lf 855785096552431766) (lf 423388398255423514) (lf 1736788)) (node (lf 7969822190145161560200) (lf 16980091053) (lf 136904835670185) (lf 7969822190145161560200)) (node (lf 29139809902627) (lf 4899528771) (lf 2089087) (lf 29139809902627)) (node (lf 15906218155) (lf 6375989319) (lf 3350935) (lf 15906218155))) (node (node (lf 1220629) (lf 12416639129) (lf 68725987057741) (lf 139653681234026)) (node (lf 981871590655615122) (lf 12819292319) (lf 130857655943338) (lf 981871590655615122)) (node (lf 3154452519) (lf 119310502109321) (lf 17249050849) (lf 3154452519)) (node (lf 11879702695) (lf 114912858317001) (lf 3219847) (lf 11879702695))) (node (node (lf 117110136348821) (lf 279256166205636634) (lf 69825364451359) (lf 117110136348821)) (node (lf 6375612447) (lf 1153025970829459632) (lf 1957999) (lf 6375612447)) (node (lf 128104984289447) (lf 129206509478091) (lf 3293453) (lf 128104984289447)) (node (lf 3959857203) (lf 51132995624981) (lf 100067638165556) (lf 3959857203)))) (node (node (node (lf 1122313) (lf 103366241058964) (lf 136903762026697) (lf 119859250413626)) (node (lf 252219172996694036) (lf 12685107381) (lf 1153045214564909264) (lf 252219172996694036)) (node (lf 10805813401) (lf 5704851525) (lf 16712016089) (lf 10805813401)) (node (lf 129205167055019) (lf 13758980293) (lf 3293473) (lf 129205167055019))) (node (node (lf 1695903) (lf 66524279136309) (lf 122060489179290) (lf 128657491050586)) (node (lf 10404224882845128286226) (lf 9298010295745849426076) (lf 1925227) (lf 10404224882845128286226)) (node (lf 3020234789) (lf 113812943986883) (lf 8523595838) (lf 3020234789)) (node (lf 12684992677) (lf 14966989007) (lf 3195211) (lf 12684992677))) (node (node (lf 46731190542357) (lf 16711622837) (lf 105180088500219139439820828) (lf 138555109113976)) (node (lf 4093911069) (lf 140200551866527) (lf 7315742765) (lf 4093911069)) (node (lf 10846928735012546469922) (lf 128107668906121) (lf 3187075) (lf 10846928735012546469922)) (node (lf 12819226795) (lf 123159329751244) (lf 123155503644696) (lf 12819226795))) (node (node (lf 1237015) (lf 105015911211163) (lf 140202833862875) (lf 1237015)) (node (lf 6375858207) (lf 1153024871049330848) (lf 8523735087) (lf 6375858207)) (node (lf 128104984289417) (lf 120410416439491) (lf 3244303) (lf 128104984289417)) (node (lf 3691405331) (lf 46734747664404) (lf 119858847760436) (lf 3691405331)))) (node (node (node (lf 110512261243017) (lf 34638307680279) (lf 123709622395033) (lf 138550948364346)) (node (lf 119307817394327) (lf 103916399665325) (lf 1153045214162190496) (lf 119307817394327)) (node (lf 2885984291) (lf 117111478853827) (lf 2072701) (lf 2885984291)) (node (lf 3020251173) (lf 15906480325) (lf 3309867) (lf 3020251173))) (node (node (lf 3422724115) (lf 66524279119913) (lf 53332555817037) (lf 139652607492186)) (node (lf 102814874558611) (lf 69823216705567) (lf 60480320782378) (lf 102814874558611)) (node (lf 99517145063587) (lf 43985364631620) (lf 17114718399) (lf 99517145063587)) (node (lf 1433647) (lf 14966972615) (lf 3342673) (lf 1433647))) (node (node (lf 10182981046451145187346) (lf 16711622825) (lf 69825498701915) (lf 10182981046451145187346)) (node (lf 6241624093) (lf 17248542909) (lf 8389500973) (lf 6241624093)) (node (lf 95668787273890) (lf 8560262142083443769480) (lf 3293443) (lf 95668787273890)) (node (lf 16040583343) (lf 5704933395) (lf 100066832859176) (lf 16040583343))) (node (node (lf 2080563219) (lf 103366643761306) (lf 140202699612367) (lf 2080563219)) (node (lf 10671579287) (lf 5570601027) (lf 139654017663150) (lf 10671579287)) (node (lf 8560118009301034123400) (lf 981897982156300482) (lf 3227925) (lf 8560118009301034123400)) (node (lf 33538661834789) (lf 14497259668) (lf 138550545711156) (lf 33538661834789)))) (node (node (node (lf 147339658756124) (lf 252231819058266134) (lf 1794139) (lf 138551887888456)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 7248314404) (lf 6789122479188201341064)) (node (lf 11476967587) (lf 116561655931074) (lf 17181941996) (lf 11476967587)) (node (lf 7315365933) (lf 6376005711) (lf 3277117) (lf 7315365933))) (node (node (lf 3025491222364862709779) (lf 12416639157) (lf 68725718605853) (lf 138553498501216)) (node (lf 120407194820755) (lf 12819325103) (lf 130857723322570) (lf 120407194820755)) (node (lf 98967590576290) (lf 128107132035271) (lf 17249067261) (lf 98967590576290)) (node (lf 4228243495) (lf 1712209) (lf 3342701) (lf 4228243495))) (node (node (lf 117110136283283) (lf 34638710399003) (lf 69825498701903) (lf 117110136283283)) (node (lf 12684861589) (lf 12685025441) (lf 138554371817676) (lf 12684861589)) (node (lf 252224121671548936) (lf 12175328513094859710530) (lf 3178765) (lf 252224121671548936)) (node (lf 11879702697) (lf 6107586627) (lf 1376296) (lf 11879702697))) (node (node (lf 87421443301523) (lf 33539064504349) (lf 1843297) (lf 87421443301523)) (node (lf 14966579351) (lf 13624713411) (lf 671794) (lf 14966579351)) (node (lf 10994736881380318609451) (lf 7315497035) (lf 3277079) (lf 10994736881380318609451)) (node (lf 270246767524986900) (lf 6308905030) (lf 119858981978166) (lf 270246767524986900))))) (node (node (node (node (lf 1597587) (lf 103366442524836) (lf 123709622493385) (lf 139650191573046)) (node (lf 1253401) (lf 68723570810909) (lf 141302345490649) (lf 1253401)) (node (lf 1297054836638056472) (lf 5167947843) (lf 2039929) (lf 1297054836638056472)) (node (lf 129205167038635) (lf 7315497029) (lf 3178785) (lf 129205167038635))) (node (node (lf 385055) (lf 1515577) (lf 122610245001371) (lf 138552693194836)) (node (lf 1269787) (lf 16980091037) (lf 16644907208) (lf 1269787)) (node (lf 2751766563) (lf 598087) (lf 69826438225983) (lf 2751766563)) (node (lf 11879686309) (lf 7449731143) (lf 3227973) (lf 11879686309))) (node (node (lf 29138736029715) (lf 101717107875993) (lf 68725987057693) (lf 2031736)) (node (lf 1286173) (lf 17114325167) (lf 1941613) (lf 1286173)) (node (lf 3691323431) (lf 128106595131529) (lf 17249018081) (lf 3691323431)) (node (lf 12819243183) (lf 123709085573321) (lf 92369177608216) (lf 12819243183))) (node (node (lf 810733705035423890) (lf 270248416591036442) (lf 8523604047) (lf 810733705035423890)) (node (lf 2080595991) (lf 1153025970829459616) (lf 8523735147) (lf 2080595991)) (node (lf 101716168335497) (lf 120410282221763) (lf 3326221) (lf 101716168335497)) (node (lf 3557187619) (lf 46734814781461) (lf 102266661453876) (lf 3557187619)))) (node (node (node (lf 145138219417609) (lf 846777897163456660) (lf 119311307448473) (lf 123157785346106)) (node (lf 252219172996677640) (lf 12685107373) (lf 1013431976446263456) (lf 252219172996677640)) (node (lf 15100813465) (lf 5704884293) (lf 16712016057) (lf 15100813465)) (node (lf 129205167022243) (lf 15906480331) (lf 3326241) (lf 129205167022243))) (node (node (lf 1695919) (lf 66524279136297) (lf 14698496154) (lf 1785946)) (node (lf 10404368998033204142098) (lf 1564735) (lf 60480388161610) (lf 10404368998033204142098)) (node (lf 3557105701) (lf 13826064583) (lf 69826371108926) (lf 3557105701)) (node (lf 15906218149) (lf 13893198023) (lf 3244363) (lf 15906218149))) (node (node (lf 46732801155093) (lf 101716973658265) (lf 105181121531399715726917660) (lf 139654620758136)) (node (lf 6241394717) (lf 9371806279240076607646) (lf 68726792478797) (lf 6241394717)) (node (lf 96218610196643) (lf 7969930299079227113608) (lf 3195139) (lf 96218610196643)) (node (lf 16040452267) (lf 696403) (lf 1245208) (lf 16040452267))) (node (node (lf 1677910035) (lf 104466222637226) (lf 123710025195679) (lf 1677910035)) (node (lf 10805829787) (lf 1597507) (lf 140203773485263) (lf 10805829787)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 3260687) (lf 6789194545579406164104)) (node (lf 3959840803) (lf 50583239688212) (lf 123157382692916) (lf 3959840803)))) (node (node (node (lf 11275534473) (lf 30239992635415) (lf 136904298930329) (lf 123158724870216)) (node (lf 101715631349909) (lf 103916399665309) (lf 884804) (lf 101715631349909)) (node (lf 2886000675) (lf 117111747289283) (lf 8389492828) (lf 2886000675)) (node (lf 7315234859) (lf 1062963875027697860) (lf 3178809) (lf 7315234859))) (node (node (lf 5570207763) (lf 66524279119897) (lf 68725987057755) (lf 128657893703776)) (node (lf 120407060603027) (lf 69823216672815) (lf 131407546245323) (lf 120407060603027)) (node (lf 99517413499043) (lf 40136872591368) (lf 17114587327) (lf 99517413499043)) (node (lf 3288719399) (lf 16040714439) (lf 3277149) (lf 3288719399))) (node (node (lf 99516071190675) (lf 16711622809) (lf 6510338127) (lf 99516071190675)) (node (lf 10537361557) (lf 12819308721) (lf 13429788191944845393964) (lf 10537361557)) (node (lf 100067236446375) (lf 8560262142083443753096) (lf 3350935) (lf 100067236446375)) (node (lf 8781505959783715651750) (lf 745555) (lf 102265856147496) (lf 8781505959783715651750))) (node (node (lf 3691175955) (lf 104466155389082) (lf 140202699612319) (lf 3691175955)) (node (lf 12819095707) (lf 5033746499) (lf 131407344681134) (lf 12819095707)) (node (lf 8560118009301034107016) (lf 1053955576194228418) (lf 3277077) (lf 8560118009301034107016)) (node (lf 33538661834773) (lf 118761551593620) (lf 139650057355316) (lf 33538661834773)))) (node (node (node (lf 1417373) (lf 105015642742935) (lf 51133398278171) (lf 119860995244116)) (node (lf 7969822190145161576596) (lf 12685058221) (lf 901190) (lf 7969822190145161576596)) (node (lf 11476983971) (lf 116561924366530) (lf 17181941948) (lf 11476983971)) (node (lf 11879686315) (lf 7449747535) (lf 3309885) (lf 11879686315))) (node (node (lf 10134659219) (lf 101717107974313) (lf 53332555767885) (lf 139653010145376)) (node (lf 120409073901723) (lf 12819325087) (lf 130857723322538) (lf 120409073901723)) (node (lf 98967590600869) (lf 128107668906183) (lf 17249067233) (lf 98967590600869)) (node (lf 7449468967) (lf 53331750395977) (lf 3285391) (lf 7449468967))) (node (node (lf 99516339658901) (lf 33539064487963) (lf 69825498701855) (lf 99516339658901)) (node (lf 1302559) (lf 17248526513) (lf 138554371817644) (lf 1302559)) (node (lf 252227970163572744) (lf 12175328519692063703115) (lf 3195149) (lf 252227970163572744)) (node (lf 11879686313) (lf 6107586579) (lf 136350717116456) (lf 11879686313))) (node (node (lf 100615582834835) (lf 68723570860085) (lf 53332622934096) (lf 100615582834835)) (node (lf 14966841503) (lf 13624729795) (lf 2089209) (lf 14966841503)) (node (lf 102816082665643) (lf 5436448837) (lf 3162395) (lf 102816082665643)) (node (lf 252230719546621972) (lf 6308904982) (lf 123157516910646) (lf 252230719546621972))))) (node (node (node (node (lf 1597603) (lf 103366442524820) (lf 136904298930389) (lf 109963645616186)) (node (lf 18143619768341) (lf 11658617006051033448476) (lf 123710025179297) (lf 18143619768341)) (node (lf 10805829785) (lf 5704818755) (lf 17249018089) (lf 10805829785)) (node (lf 102816082649251) (lf 7315628109) (lf 3211553) (lf 102816082649251))) (node (node (lf 148439304618014) (lf 31339772813353) (lf 14899962058) (lf 139652204838996)) (node (lf 50031738724379) (lf 139100905971885) (lf 16644907176) (lf 50031738724379)) (node (lf 3557072931) (lf 581699) (lf 8523726942) (lf 3557072931)) (node (lf 12685025453) (lf 7449862223) (lf 3342661) (lf 12685025453))) (node (node (lf 46732801122323) (lf 12416622761) (lf 68725718556749) (lf 2064508)) (node (lf 6241361947) (lf 17114325151) (lf 8389501035) (lf 6241361947)) (node (lf 3691307043) (lf 128107668971721) (lf 1157564759124410592) (lf 3691307043)) (node (lf 16040468655) (lf 123709085556937) (lf 98966247473176) (lf 16040468655))) (node (node (lf 954848893111279762) (lf 105016045559963) (lf 8523603999) (lf 954848893111279762)) (node (lf 4228112411) (lf 1153025970829394080) (lf 69826438324303) (lf 4228112411)) (node (lf 128105521160359) (lf 129206375243971) (lf 3162383) (lf 128105521160359)) (node (lf 3557187603) (lf 50583239802948) (lf 109963242962996) (lf 3557187603)))) (node (node (node (lf 145140366901257) (lf 1499191) (lf 136903762026649) (lf 1523770)) (node (lf 88520954929301) (lf 12685107357) (lf 1153045214564909216) (lf 88520954929301)) (node (lf 1008894837821505688) (lf 11953868503918762827842) (lf 141303956185305) (lf 1008894837821505688)) (node (lf 837765199746654370) (lf 14027432133) (lf 3227943) (lf 837765199746654370))) (node (node (lf 13825851550) (lf 66524279136281) (lf 122060489179290) (lf 136354072559706)) (node (lf 102815008792731) (lf 69823216705591) (lf 60480388161578) (lf 102815008792731)) (node (lf 3557138469) (lf 13826056386) (lf 17249067247) (lf 3557138469)) (node (lf 15906349229) (lf 14966972619) (lf 3342667) (lf 15906349229))) (node (node (lf 46732801187861) (lf 136901614280873) (lf 1826911) (lf 139654889193596)) (node (lf 4093878293) (lf 12819341489) (lf 68726792478765) (lf 4093878293)) (node (lf 100616656707747) (lf 8560226109437932765320) (lf 3219847) (lf 100616656707747)) (node (lf 12819226791) (lf 6107603027) (lf 138548666662936) (lf 12819226791))) (node (node (lf 2080579607) (lf 104466222637210) (lf 140202833862863) (lf 2080579607)) (node (lf 12819112095) (lf 4765294659) (lf 140203773485231) (lf 12819112095)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 3293455) (lf 8560081976655523119240)) (node (lf 3959840787) (lf 119311307415701) (lf 1474612) (lf 3959840787)))) (node (node (node (lf 13423018121) (lf 279253966913945638) (lf 136903761928345) (lf 128656283091016)) (node (lf 119307817394325) (lf 139100906021045) (lf 884772) (lf 119307817394325)) (node (lf 225203073663139875) (lf 117111747322053) (lf 8389492796) (lf 225203073663139875)) (node (lf 4094009381) (lf 1695823) (lf 3211577) (lf 4094009381))) (node (node (lf 3422740499) (lf 66524279021593) (lf 53332555816989) (lf 1835104)) (node (lf 120409073885339) (lf 11732412989545260630046) (lf 130307900137643) (lf 120409073885339)) (node (lf 99517413531813) (lf 43985364631560) (lf 1153061708313116862) (lf 99517413531813)) (node (lf 4228243499) (lf 16040845519) (lf 3342685) (lf 4228243499))) (node (node (lf 117108257235091) (lf 136901614182553) (lf 8523620447) (lf 117108257235091)) (node (lf 12684861595) (lf 12819308705) (lf 139104127639757) (lf 12684861595)) (node (lf 100067236438178) (lf 1663051) (lf 3178761) (lf 100067236438178)) (node (lf 97318524526761) (lf 680003) (lf 119858042454056) (lf 97318524526761))) (node (node (lf 3691241495) (lf 1548349) (lf 1008928926708908190) (lf 3691241495)) (node (lf 14966579355) (lf 369335856072785987) (lf 139654017433774) (lf 14966579355)) (node (lf 1400875) (lf 1679437) (lf 3162391) (lf 1400875)) (node (lf 29140480991253) (lf 14295793812) (lf 102266795671606) (lf 29140480991253)))) (node (node (node (lf 1679517) (lf 12819292327) (lf 423388948615282762) (lf 123159530176596)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 901158) (lf 7969822186296669536392)) (node (lf 93469629776035) (lf 1630279) (lf 140754468831420) (lf 93469629776035)) (node (lf 11611234469) (lf 5302214727) (lf 3277119) (lf 11611234469))) (node (node (lf 10403094675) (lf 101717107974297) (lf 68725987057749) (lf 1917034)) (node (lf 120409073868947) (lf 17114325179) (lf 1071986469458493610) (lf 120409073868947)) (node (lf 1368103) (lf 128107132035269) (lf 141304224751841) (lf 1368103)) (node (lf 7449600047) (lf 1513254010252525640) (lf 3252619) (lf 7449600047))) (node (node (lf 117108525703317) (lf 34638576115739) (lf 8523604059) (lf 117108525703317)) (node (lf 2214846487) (lf 17248526497) (lf 130307833036972) (lf 2214846487)) (node (lf 97318121824421) (lf 113813212455107) (lf 3244301) (lf 97318121824421)) (node (lf 97318457409704) (lf 1744981) (lf 138549740404776) (lf 97318457409704))) (node (node (lf 100615985504407) (lf 68723570860077) (lf 53332622934048) (lf 100615985504407)) (node (lf 1318945) (lf 111063963566275) (lf 2039991) (lf 1318945)) (node (lf 129204361732267) (lf 6241787981) (lf 3195163) (lf 129204361732267)) (node (lf 270245118056103956) (lf 5503500310) (lf 1490998) (lf 270245118056103956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282328c06107e9 0xbec25d4653848a 0x195e2b480268cab 0x9c2a685c30ad1) (w 0x51c0a486598002 0x196e1b582fe8293 0x109a32ec28b04dd 0x8a32fc36f08e6)) (q (w 0x16c2330c4d909ae 0x125a331c5670b82 0x17042ad46658242 0x4333c01b0a92) (w 0x15262a480008cd3 0x153e00d854f0ab9 0x73c08f466b8ad2 0x6bc1c680228cdb))) (q (q (w 0x199a337c4bd0986 0x10a2333c001025e 0x1d40a44671817e 0xe3428d467380ee) (w 0x19de1c6842c8ceb 0x130a256c4c70959 0xc2c24c4679831a 0x78c13e81f88cf7)) (q (w 0xfec1d3849c8cfb 0x16fc2c7467f8652 0x1a0621a85188b1f 0x14aa151c2a30045) (w 0xafc32e468388a6 0x1a1618a83f08cbb 0x149a343c3cd07d5 0x9ba344c3fb074a)))) (q (q (q (w 0xd7c17f468b8522 0x1a3622b852a86bf 0x14a22bfc5c30afd 0x15f21d3c52b074e) (w 0xc5c1f8457d8b82 0x1a461ce85268d1f 0xba349c45b0902 0xa841024695839e)) (q (w 0x1a6627485268d2f 0x9d234dc2a10a39 0xab4346469d817e 0x9c2aa85708d3f) (w 0x15c614582048aab 0x1a42350c1db05c1 0xc9424e439b8736 0x15b42de859e8d23))) (q (q (w 0x1a322cfc027056e 0x114423f46a3855e 0x1a9e15082068d4b 0x1aa6128810d0141) (w 0xc72151c2a50545 0x16a2355c2fb0716 0x131c28a45a98b82 0x1abe19283fa8d5b)) (q (w 0x14522a4c54b0a91 0x1341f4454b887e 0x6a359c3cd0d63 0x131424b455b8ab6) (w 0x1ade09f849e8d6b 0xd6235cc04903f5 0xdee25984af06f6 0xffa35dc0710435))))) (q (q (q (q (w 0x19ac01346bd80e2 0x15362e1854c8cd7 0x13ea35dc1e10d75 0x131c28b46bf83d2) (w 0x132418684948d83 0x1b1626285208d87 0x1252363c3d70a91 0x138c24f46c98612)) (q (w 0x1b36272849e8d97 0x1b3e1e6843f07d1 0x1272368c4570a4d 0xf341f446d389ca) (w 0x1b5e1e684fa8dab 0x40424046d983d2 0x1b6e26384968203 0x127236ec4e50a4d))) (q (q (w 0x114423e46df89c6 0x1b8e1e683e68dc3 0xff2372c07107f9 0x4b40fe46e7879a) (w 0x1bae0f084fa8dd3 0x1252376c145093d 0x4b424b46ef898a 0xfd618083f48de3)) (q (w 0xfd2379c05b0415 0xc7c36f43f58086 0x1bd60f081f88dbf 0x28a37bc27d0a31) (w 0x13dc25d46f980c2 0x1bf618084948df7 0xff237fc1210931 0x14aa380c3d508a2)))) (q (q (q (w 0x11443574703855e 0x138c348470587aa 0x1c2619283fe8e0f 0x1aba2b5c56b004d) (w 0xf5427d470b87aa 0xb82387c1e10e1b 0x32c23f471184a2 0x1c560f181f88e27)) (q (w 0x1e42b685bd0af5 0xbec1ba457b804e 0x159e2e085668e2f 0x10b238cc1e309f5) (w 0x7842fb471b81ae 0x119c29545f783c6 0x111438985188e3b 0x1c7e19284008e27))) (q (q (w 0x6bc06b86750045 0x1474390c429084e 0x7c00e84de8e47 0x7a415782628e4b) (w 0x136c01084dc8e4f 0x9b406b866e89b7 0xf5430e44dd84ea 0xc041dd834c8e53)) (q (w 0x1cb60c6826c8e57 0x9a397c4530a4d 0x1232331c3bf0cc6 0x10d428a4731878e) (w 0x1cd608e826c8e67 0x4ea39bc0130135 0x35403447398236 0x105c2884069807e)))))) (q (q (q (q (q (w 0x62c136473b8946 0x16962df85a48e7b 0x14522a6c54d0001 0xc04199473f8886) (w 0x1d0e21a861c8e83 0x1d1622f83d507f5 0x158e00d85b90ac5 0x14643a3c0d103f5)) (q (w 0x11742954749850a 0xa0c221801a8e97 0x1d3628b8515050a 0x11143a7c2850a31) (w 0x159e2b380268ea3 0x14723a9c18504d9 0x133400d47558522 0x170c2ae874d099e))) (q (q (w 0x1d4427380270ad2 0x157600980a2899f 0x12ea2b4c36f0771 0xdbc213474d86de) (w 0x1d6600980a08eaf 0x15c238bc38b0e2d 0x67c39c475b8496 0x1cee12b873a8e73)) (q (w 0x22a8c5510001 0x158400d40018aa6 0x157e2af801a8aa7 0x9a00dc5650035) (w 0x15bc01345618ada 0x15962e08576804f 0x16aa2b6c5c10b21 0x16fc2ac456f8b86)))) (q (q (q (w 0x15ce2df85728ab3 0x15422bbc5bf0af1 0x16f42a945518b7e 0x15862de85608aa7) (w 0x22bcc5b90b15 0x16e401340018b72 0x162e2d1858c804f 0x1a2a00dc5a30035)) (q (w 0x4ac24b458d8572 0x12ec0d184c28b23 0x16ae1b882fe8b47 0x13822dcc12d0cf9) (w 0xc542dec4bb0b46 0x16e42f145bf85f6 0x13dc01484788b83 0x131c31f45c3876e))) (q (q (w 0x1d7626384948d17 0x17fa3afc0f70181 0x131c32147618e06 0xecc1974643892a) (w 0x20607d80808ec7 0x1d961d983af05fd 0xebc26185a3031d 0x74408f45a3805a)) (q (w 0x3c40874767839a 0x8bc11685c48ed3 0x174c11b85c88b8b 0xa7c10345c58b8a) (w 0x63426e476b80c6 0xeac1d983528edb 0x18e421a862e8757 0x12fe0bf84be8edf))))) (q (q (q (q (w 0x1dc631e84510c65 0x1dce22b845f0c51 0x8ac2e947718ee2 0x8cc2f147758ba2) (w 0x1c323bac775045a 0x15fc32b477783c6 0x1de62c281048aff 0x18723bdc70d0c39)) (q (w 0x1b5a3bec61f08a2 0x11442f5477f83c6 0xf9a3c0c77f0bda 0x1e1621e8783861a) (w 0x16222fdc4ff0bf5 0x17f23c3c1050aa6 0xa94330478989fe 0x1e3628d851d0f17))) (q (q (w 0x1dee0f1877f0ef5 0x16423c7c4ff0bc5 0x16b42af835b0996 0xe7c27d81ed0aa2) (w 0xc1c05380a907f6 0xf9c210841f061a 0x17b42f58431079e 0x2a63bd85e90ba2)) (q (w 0x2ac0f285510b01 0x3961fe80e509f6 0x3921cfc57f0155 0x1084183804f008e) (w 0x17b2072c3e70daa 0x1e043be457f8e32 0x114407240a98152 0x17943058431079e)))) (q (q (q (w 0x2a6054860d0c12 0x96c08282310e29 0xc4118805281cb 0x156c13c81ff0e2a) (w 0xc60f184370866 0x108423f80a701c9 0x159c2ba85890062 0xac429383a50ac2)) (q (w 0xabc3c7403181d2 0x15fc3bb85f50d1a 0x1c0c2fd40a787aa 0x29e3b880a70c66) (w 0xfec1fe80310a55 0xacc158866a8063 0x1324265827b01cb 0x96e295852709ce))) (q (q (w 0x1e34315849703f2 0x175c317812d0466 0x1dc40f187770c66 0x108c17a855089cf) (w 0x3a4158825f0ad6 0xfec1fe852b074a 0x1cbc27d81ed03de 0x17d42f685eb07aa)) (q (w 0xc212fc77109ce 0x177c32783d5025a 0x97c318863b0be6 0x2a41ef8771014e) (w 0x954288403184b2 0x2a60a286cc814f 0x97e13c812903f1 0x9e621983bd08f9))))))) (q (q (q (q (q (q (w 0x5060a181410cb1 0x4b424c83f503f9 0x125c12d87148287 0x14aa12dc12d0466) (w 0x6c2dd43bd8566 0x1bc424c838509aa 0xe142a743f5825a 0x1542219c4990cae)) (q (w 0xf4c2a443dd87ba 0xf3c35844d587a2 0xf9424c44e78862 0x97a2bfc1fd07cb) (w 0x1606119825f83c6 0x1646220843d0a9d 0xc6401182fb0e35 0xfcc1fb840b0726))) (q (q (w 0xfc3af45bb835e 0x8c33a842d0bd3 0x6bc39185bb01b6 0x1c5a2ddc51d0a36) (w 0x9642dd462b875e 0x1474390851a8c67 0x18ce31986228d63 0x193c35184ff0c05)) (q (w 0xfda018c0310c66 0x19d41c9842d0bd2 0x1c52152c2a50546 0x4b424d45e9825a) (w 0x147413b85e88c67 0x8cc322471b8bb6 0x10ca38dc5db0e36 0x10ce09686f109d6)))) (q (q (q (w 0x17a412d827b07e9 0x177c32582330b02 0xc438d864f08ae 0x9ec02781fa8063) (w 0x60c25e425b83c6 0x126e185849a87eb 0x11f238dc4ff0ec1 0x11c1f447218736)) (q (w 0x15fc38c404787a6 0xfb22bfc1e3025a 0x195c2ad8591061a 0x13fc30245918ace) (w 0xc63bf80308e47 0x153208ec11d031d 0x146a3bbc3d107a6 0x18ec2ec812d0d6a))) (q (q (w 0x115c37340318062 0x147415286b08efb 0xc42f742a58a36 0x1c8622d87208063) (w 0x13ea3bfc43f0ded 0x9f437b81fb07c6 0x1dfc31c823303c6 0x1e043bf85d88f03)) (q (w 0x1e3e23286988f03 0x1e22344c4650d11 0xc415787810efe 0x1e4611985e88f03) (w 0x111c22484d30ab5 0xe9c2b386f70a2e 0x6e413043a784fa 0x6e629481e304fa))))) (q (q (q (q (w 0xe9a3c4c2270f11 0xc43c0871d0372 0xe9e070847e8373 0xc40dc877f0c79) (w 0xe6c08284808373 0x153a2c3c5870cae 0x116c2c3471d89a6 0x1dfe12f854f0cae)) (q (w 0x1dfa091c1230cd1 0x12023bfc2b10566 0x1c841cd84430f0e 0x110c38e478188b6) (w 0x1c4c2c386f70a2e 0x115c15882b304fa 0xc42dc82310b0f 0x153c3c086568463))) (q (q (w 0x1c5422181990e3b 0x9f437b87510a2e 0x99409381788f03 0x160c2b684cf015a) (w 0x115c2a9855b0a4e 0x7ec2218199008a 0x1bdc3a885170e2a 0xacc0f1827d0f02)) (q (w 0xe403c44cf8562 0x161a03cc40107f6 0x133e20d84cf046a 0x174c26784ff0bb9) (w 0x1a3401882af0462 0x112c2a985b48463 0x133e27f86388897 0xabc2fe85b90466)))) (q (q (q (w 0x112c06382628adb 0x1bdc28b838704be 0x17f212fc1e304fa 0x89c11984cf899e) (w 0x8c42ec856d04be 0x6e60dc841b0062 0xc4118c5b90bc1 0x16e4018425f8372)) (q (w 0x181427f864c8adb 0x178412f82270466 0x10d437b41b98372 0x159c064877884bf) (w 0x175a2c3c72108fe 0x15b42dac5d904be 0x1bda2b6c1b90062 0x10fc3a145d78ede))) (q (q (w 0xc40dc85d68c73 0x17ea2ebc56d0466 0x6e401885d704be 0x89c267856d044e) (w 0xc42da856d0466 0x134c28b41b98372 0x153c267c27f04bf 0x19aa2dac6570adb)) (q (w 0x11f4390827f0702 0xac415985190a2a 0x1a642fa45d78a56 0xac42eb84430b6a) (w 0x115c29587130566 0x6e401885f50bda 0xe6c1d283368063 0xacc15886568373)))))) (q (q (q (q (q (w 0x145c0ca82608737 0x9ec35c419584fe 0x9ec3a345b583c6 0x198429045fb83c6) (w 0x17ec2c381fa8d73 0xac415981e304f6 0xfc03245878a56 0x21c374474381aa)) (q (w 0x10cc1d286930802 0x1604159852703c6 0x10ce29582330b6a 0x4142c2856500f1) (w 0x159629383a50d26 0x1606240837f08fd 0x15942b08589020a 0xacc38185870efe))) (q (q (w 0x159629582330562 0x158608285610b11 0x10ce22b84330ac9 0x176a2b2c0f70859) (w 0x108a219c6450866 0x1b121bcc42106f2 0x8cc2f4863304ee 0x18da2c2c3f70602)) (q (w 0x15341cd44338866 0x15962b284268b0f 0x17fa2c4c3cd07f5 0x1c6c21945e989fe) (w 0xf5c1fd463388ae 0x17643c485b88d27 0xc421985410c76 0x3a401d44338c66)))) (q (q (q (w 0x7f402185848077 0x193c11981e3025a 0x161621985e10c9a 0x1a4a2ecc04307ed) (w 0x15fc31343218642 0x178432682330b0a 0xc432785410866 0x9f43c840318866)) (q (w 0x8c411387228aff 0x1784018857f0c9a 0x1d0c1fb40318866 0xe2c18c42318852) (w 0x17ba2c2c2fb0867 0xa0428c40318062 0x191a374c4450c67 0x18b238dc0310a86))) (q (q (w 0xf341ea8623054a 0x191c0f1825909f6 0x1d1e13b82e48e47 0x3a38dc71b0e45) (w 0x14a2007c5670aae 0xea41e4472389ca 0x1c6c2bf86448edf 0x16e411385e88aff)) (q (w 0x5e22bfc71b0afe 0x176a0c9c1130326 0xf3c210457f8afe 0x7f41f284fa8e37) (w 0x1de608680a287cb 0x11602281e703f5 0x1dfe1d180eb0cad 0x1dfa3c0c2490ae1))))) (q (q (q (q (w 0x79427d477f8a9e 0x97e141825e8f0f 0x1232333c1270ccd 0xbe4197478981da) (w 0xa6c1c9802285f3 0x1e4628e851b0532 0xaa401147938b76 0xca432c42a7854e)) (q (w 0xc9435e42a9864e 0x1e5e03082068f2b 0x10b23ccc12f092d 0xf34372479b875e) (w 0xc3418386688f3b 0x1244287848c8f3f 0x3f407b82708f43 0x544160822284e3))) (q (q (w 0x1e9613e85168f47 0x1dba3d3c5430a39 0x43424784910826 0x34c06786d48edf) (w 0xdf41bf86e28f53 0xace159874a86ff 0x9b23a5c28b04d9 0x166c14347ab8522)) (q (w 0x1dc1fe42878aa6 0xe9e22c83a68f5b 0xbc61d082f106b1 0x14521acc4150ef1) (w 0x166a1d0c4d1088e 0x5ea2cdc2890aa6 0x51c08b8217036e 0x51e1c18514822f)))) (q (q (q (w 0x5ee14885410a39 0x1de61ea84510dc9 0x9d2091c1290245 0x12f2094c18b0592) (w 0x51410d47af8392 0xb24136421b83c2 0xf3c21c83e88f63 0x1ed621c85188f67)) (q (w 0x7ae0f583d309f5 0x38607080e30a55 0x38e21383b70975 0x1b8a3dbc3cd07fd) (w 0xed429b47b9887e 0x1ef622f852a8f77 0xff23dfc5570019 0xeec1a747c188be))) (q (q (w 0x1f061ea87c08777 0x1eba3e1c43907cd 0x8020a9c15303a2 0x14aa024c2850092) (w 0x10ec28c420188c6 0xf5422883fa88c7 0x1f1612082228f5f 0x1f1e09381e503f9)) (q (w 0x49609581250cd1 0xbda095c5430f19 0xc1c33342f786ba 0x8ac37a435d861a) (w 0x36606c82e68ccf 0x63a334c45f0a4d 0x35c06046f5833e 0xdce1c583728f93)))))))) (q (q (q (q (q (q (q (w 0xc623e5c40d00c9 0x78436b47cd8726 0xbbe17786928f9f 0x10a2349c0db00c9) (w 0x18c061479b8f36 0x134436447d180b6 0x39c063839e8d93 0x198a1cfc423083e)) (q (w 0x1c8423e80e7037e 0xc34185871b0a56 0x107e229872f07ce 0xf72331c1ed09f5) (w 0x19b426e43db87b6 0x8a1eec4b5035a 0xa54011466d835e 0x1c6e10282958526))) (q (q (w 0x82410280db0cd9 0x1cbe0c684c08cdb 0xd52219c6550865 0xfca1aac35305f2) (w 0xefc24047d380c2 0x28401e80828fab 0x2fc21647d78146 0x1f6e02b84188fb3)) (q (w 0x109a3eec4d10a29 0x199410247df86e2 0x1f8e27585288fc3 0x14623f2c0430135) (w 0x3a41fe47e78892 0x17640fd47e98a56 0x1fae22f86ae8bb3 0x102437c47ed87aa)))) (q (q (q (w 0x1fbe090867a8df3 0x1fc61c383810905 0x1e5a362c6c50929 0xa8429047f38492) (w 0x1fde02183f28feb 0x13ac29481bb093d 0x116e22d86988ff3 0x15723fdc53b0d35)) (q (w 0x1ff6126840d00c2 0x14823ffc40d07e5 0x46c09c4801852e 0x9dc02182069007) (w 0x46e08d86f4900b 0x1e8a08ec1c90239 0xedc2d141c98482 0x15fe0f8857e8b47))) (q (q (w 0x13c6278802d09e5 0x1e62279c0d50045 0x148c2bf44cb8996 0x1bd60e8802e8aff) (w 0xc723ccc01302e9 0xcbc1a88353071e 0x201e35584268f47 0x20261d483890795)) (q (w 0x18e430f84390c51 0x18a617e832e8c3f 0x17522e0c5c10ba5 0x7a42f145d3825a) (w 0xf7400445d58bca 0xda405b80bf0046 0x3a4201463986e2 0x1ab2201c4670a56))))) (q (q (q (q (w 0xd5c256480b887e 0x12b612b855c86af 0x178a406c0f50851 0x3f4406480f845e) (w 0x10c41e7841e9023 0x8c0588428883f 0x1c1b681909027 0x20562a0878c86db)) (q (w 0x130425d81cd031d 0x1741248206902f 0x11cc23a802e9033 0x20760d6820a9037) (w 0x7e240fc1ab0275 0x208609784970336 0x1ffa411c19b050d 0x604136482580ae))) (q (q (w 0xa6c14c8022904f 0xa3c14680228537 0x6260c4802e851f 0x812414c0150699) (w 0x10c4370482b8266 0x20b614c87528dc3 0x109c05b83690045 0xa74011482f8852)) (q (w 0x6940ef4831853e 0x20d61e484929067 0x5b241bc2b904dd 0x15f4055483983b6) (w 0x15f609b820c8157 0xc441a7838905fd 0x1e6c38b842c9077 0x76c16082e8907b)))) (q (q (q (w 0x21061c78492907f 0xaae00f80210555 0x9ca10bc149042d 0x47a421c0b701b6) (w 0x58e09881b102c6 0xc5c13580b70046 0x129c25288070f36 0x99c3cd484588e6)) (q (w 0x190a422c4fd108a 0x93403348478a56 0x1482424c2050416 0xab4423484b8522) (w 0x1cbc2138647089e 0x99c29088450602 0x1bc42f748478f36 0x58c25346f18bb6))) (q (q (w 0x211c1b080b70046 0x58e3cd826b04ce 0x211e39784f10771 0x18f631e87b90c4d) (w 0xb408f821f02a9 0x191c295863c843f 0x9ac10f813d1002 0x11a422782ad085a)) (q (w 0xe3c19c84a3108e 0xc74355831b0042 0x58c42280070602 0x87e1928618827b) (w 0x18f632486cd0c7d 0xae43ad87d700c9 0xac0d882d505b2 0x192422b863685ab)))))) (q (q (q (q (q (w 0x193c22b863a85b3 0x18fc272852c9003 0x1dbc16c852d8c92 0xb5409a80650a0e) (w 0x8c1a0834507e6 0x109c1b0836f0632 0x21140038003055a 0x1e6c13380b704d6)) (q (w 0x1b4a09ec163027a 0x58e324863f043e 0x113c1d7872f0a59 0x4f642282ad027a) (w 0x14ac16ac6430c9d 0x3042164345889e 0x1c18e801f0a5b 0x4f401586ab0006))) (q (q (w 0x1dbe11d82048c87 0x188a422c2a30a41 0x14040aa4847879a 0x1a2c24a484d823e) (w 0xd041f9484f8c8e 0x7c060879a90a3 0x4f400380030632 0x35406048538056)) (q (w 0x215e018860e90ab 0xc3cd885507e5 0x190c42983410056 0xc296413d827a) (w 0x3f407a842a8a5b 0x1aac00f852d0c87 0x12f2296c007063a 0x14aa429c1d30396)))) (q (q (q (w 0x1bfc08f485985b2 0x14ac324485b830e 0x217e345864690bb 0x3f4017869510b5) (w 0x4f418086ab084e 0xb2c017452d8a5a 0x61c08f485b8592 0x14d42134861839e)) (q (w 0x7c060883c90c7 0xa400380030632 0xfcc42a883c90cb 0x14b400188650682) (w 0x204401788530052 0xc0437f452d827a 0x4f4408802f10c2 0x1a2c28b413d8a5a))) (q (q (w 0x218601f88548a5b 0x14d422782ad10b9 0xc6242ec6ab084e 0x109c1c582fb10a2) (w 0x3d641e80f510c2 0x934103486590ba 0x219629a8864849b 0x109a433c2770a59)) (q (w 0xd1407a48698b0a 0x219442e82ad0602 0x174e2e985e481eb 0x3d429082d30a35) (w 0xb4e17d800881eb 0xab418088630689 0xb4c21382670a42 0x3d409e883d017e))))) (q (q (q (q (w 0x99e418820a81eb 0x190430180a90bbd 0xbc1d787d88153 0x19c41698426868b) (w 0x19060e984ba85a7 0x190401785a3084d 0x3d22d1c6ab0c86 0x2184428464190a6)) (q (w 0x217621384290b0a 0x22219c4330975 0x214421948638626 0xbc3cd83b710c2) (w 0x3d42d1881110ba 0x22219c641027a 0xba2d1c1d30caa 0x109c2d184bb076e))) (q (q (w 0x4f435586430fb2 0x222d1c43301ea 0x4f43ef86438ce2 0xba32ac43301ea) (w 0x9ac260485188e6 0x4f44318585085a 0x1954320834501ea 0x3d62d188110866)) (q (w 0x81a09ec85f0a29 0x8fc104426b9062 0x168e08f80088867 0x82c102823f00cd) (w 0x195637b85ee8c83 0x183a37bc3cd0c49 0x13b42b446558caa 0xb24428456988e6)))) (q (q (q (w 0x72c0e281b09023 0xee623483b890a3 0x18fa431c24b040d 0xac38b44e589ca) (w 0x2196403842710ba 0x180a435c12d0be5 0x2182436c613055e 0x17dc2ea40f781ee)) (q (w 0x17de430820a8bab 0xfc437c3f50011 0x205a438c42909e6 0x21ce216875f0006) (w 0x1aac00f8021084e 0x3dc2164875863a 0x1640044877884e 0x1adc08f48798046))) (q (q (w 0x8a43dc1350d6f 0x21be05880bb10de 0x12f243ec0fb0081 0x9f4132487f8312) (w 0x220e1d887169103 0x149a37ec85f0df9 0x221e324888589ca 0x8122f6c7a50bd9)) (q (w 0x4c435b4889826e 0xfc27184b90012 0xc5c1f9887109e6 0x129c2528341100e) (w 0x1ade37e8429084e 0x201e277817f0979 0x2174438802909ed 0x21c6213836f07e6))))))) (q (q (q (q (q (q (w 0x47a445c251013d 0x84439488d8262 0xc7618e86ab003e 0x13bc439c87f0011) (w 0xba447c059005e 0xfcc4478023100e 0x1adc23a831d062e 0xd0419c833f0ad2)) (q (w 0x192218ec6fd094a 0x183a19cc4e30a4e 0x223e2ff85698e06 0xc742e1874d08f1) (w 0x140a448c6fd0d6e 0xfd425e811d0f8a 0xa40c784bc8f8b 0x6840ce82e6831f))) (q (q (w 0x1f140c78547097a 0xa407d80f109ee 0x1adc18e88910056 0x3c637e80f5094e) (w 0x1aac24680ed10b9 0x109c2148341067e 0x17220c7c46b10d2 0x1aaa0d0c22b046a)) (q (w 0x130218ec42710ba 0x21e20e6c4bb039a 0xda443f84bd02fe 0xbc1f98339039a) (w 0xd0401781cd0d56 0xc742278469094a 0x63e37e80f1031e 0x10a41a0833f0f11)))) (q (q (q (w 0x3c40c7846d10d2 0x63e298851a81e3 0x3c4432844f110e 0xf601e8008863b) (w 0x129443a83171089 0x14da078c31d01e2 0xc7638b888308e6 0x8a06cc0db01b1)) (q (w 0xce601780b5100e 0x99413181b702f1 0x17fc10f86bc82f3 0x1bd42d141b78b9a) (w 0x11a42134265897a 0x170c21345a386de 0x1ade11e82048b93 0x6c235ec4570c19))) (q (q (w 0xdbc07146f583b2 0x1e2602f83f281c7 0x10aa313c3cd0c4d 0x17ba215c0fb01e6) (w 0x8123e2c60f0afe 0x1f4a432c831048e 0x10fc31b48758812 0x13f407848838c8e)) (q (w 0x73407186fa910f 0x224601588608df7 0x224e43b883d0e2e 0x178e2e886ed0bc5) (w 0x1bec42f85170151 0x21dc10340a984ee 0x13fc12586490152 0xc6c25188870d56))))) (q (q (q (q (w 0x1f1432440a981e2 0xc6c25188870df7 0x812054c0a901e2 0x20c42a282e3034a) (w 0x3d403180230496 0xc5c078840707e6 0x221c25186fb0152 0x161443b41a581e2)) (q (w 0x2a420383f3034a 0x170c1fa41a581e2 0x69444388710012 0xfcc031802300b6) (w 0x224c05483170682 0x215c1a080a907e6 0x3c42518887034a 0xc6e43b83f2834b))) (q (q (w 0x2a40d285850a16 0x141c28d40a981e2 0x2a607880a9034b 0x3c625d81cd09ed) (w 0x812438c7f90cd5 0x1fca443c20b0132 0x221416a47f38516 0x22560c6827485ab)) (q (w 0x209e011828d104d 0x177a441c8830c45 0x60408f486b90d6 0xa6614c8520912f) (w 0x10a41c580b70045 0x1f640044899884e 0x2a442586fc9137 0x19c40d58264913b)))) (q (q (q (w 0x6141368185017a 0x109c214882f06de 0x99644e80a901ea 0x9a621682690981) (w 0x36c004887d0689 0x9d40c2818b0046 0xd161348425112a 0x225243ec42504dd)) (q (w 0x99244fc72f084a 0x226c07a80a910fa 0x2a444e8265113e 0xe2c1a2487d81ea) (w 0x3d4132887d04d2 0xb52054c89d0152 0xba07ac44f0602 0x38e2b280e3039a))) (q (q (w 0x9b2132c19d04d9 0x49c24c42698382 0xd160be86f485ab 0x1bd631188830dc5) (w 0x1bf21a2c28d0689 0x21f605482fb01c6 0x2dc43e82990045 0x226e05482fb085a)) (q (w 0x2a444d83110949 0x15240f786d69137 0x15943e48520913b 0x1444d887d085a) (w 0x17da43ec0a905f6 0x70417145f78f92 0x13f407a489b84da 0x2a417d80e310fa)))))) (q (q (q (q (q (w 0xa2c125889a81eb 0x11a4236802e913f 0x180c36c86249143 0x3d421348a38c26) (w 0x2a417d887d034a 0x3d60a6888c8153 0x6962858507091d 0x10be01780bd085d)) (q (w 0x9bc13981cb0321 0xdae1b5802e8323 0xfc41fb80610831 0x214e429873c90fb) (w 0xd1e2488347091d 0x1cd61468735112d 0x1f2e1fb87cb07e1 0x109c05b83650045))) (q (q (w 0x74427b48a58852 0x63408f836f097a 0x139429448a78e5e 0x20de14788369153) (w 0xf02455c3770045 0xcd619a833706fa 0x98613e81e304c1 0xcd62aa85b30669)) (q (w 0x194219bc06307ed 0x11b4214437d881a 0x22b602d83f68ca3 0x109a457c7a50bdd) (w 0xae4136435786ae 0xfdc20687429163 0x1ddc37548b387e2 0x13c2d087c7056e)))) (q (q (q (w 0x1dfc013865704b6 0x1b0c39180eb0376 0x1b4c1d186cd0996 0x11243d4851884b7) (w 0x119c32b854f0eef 0xada1d1c3a30eff 0x9c15485a103da 0x3a401b83fb0426)) (q (w 0x7b637386d7079a 0x2a20cfc19f1005 0xfc2109c3010dde 0x38424042b7880a) (w 0x153c2d98657077e 0x110c3ee40e18036 0x110e14287e687f7 0x1272240c3690729))) (q (q (w 0xe843fc85250746 0x13440a384948747 0x14960c28022828f 0x14922d0c3870929) (w 0x1496137826d016e 0x112431947a9852a 0x1cf6147873c8c67 0x21523e3c2a70a41)) (q (w 0x1f7c45683f710de 0xa3c29247dd8852 0x195c1df81008fcf 0x40600d854f0b66) (w 0x1cbc3968369051d 0x200e09988488e5f 0x2242ac1371091 0xa4c44448b5914a))))) (q (q (q (q (w 0x22e60fb83ea916f 0x38245dc2b90fcd 0x22f634c852709d6 0x145a45fc0e90e3d) (w 0x134e2698497032e 0x1852460c6dd0c2d 0x4dc0b648c388ae 0xaec17348c5848e)) (q (w 0x43441448c7851e 0x72c1374829890e 0x23260c282728397 0x189e30286270d7d) (w 0x2222465c40d0fa5 0x84c15b48cd853a 0x23461e3848a919f 0x1dfe27484d30efd))) (q (q (w 0x1dfc29484d30745 0xe8e31181470ff2 0x14ac34c81ed0c45 0x129446783a30ff2) (w 0xe8e2db844c83db 0x20e20f6c1ed0c8d 0x2224011444d829a 0x7de0fb84988b6f)) (q (w 0x51c38984d31179 0x7b4323863705b2 0x7b632484a50662 0x19823bfc1370045) (w 0x936290824d00ba 0x1f8629084c50fc1 0x20e61b08365065d 0x129c15082470fc1)))) (q (q (q (w 0x69c0b6488983da 0x10341f8416d8356 0x1f5c41f802e917b 0x104c1a3846908da) (w 0x9440098543021a 0x117418680e0868f 0x125c0978591092a 0x28c021805f0c46)) (q (w 0x131433080c50216 0x94400983310a42 0x13a41a386370bde 0x1cc32b40e189d6) (w 0x314097835d0a9e 0x13143308497092a 0x211c3c2877d0a42 0x13ac070840d0c46))) (q (q (w 0xd1c31b85ef09d2 0x1cc16c852680e7 0xf0c0784073868e 0xda4054839501c3) (w 0x1ce03982a30f16 0x18fc1a382d90db9 0x12940f6888900e6 0xb644424073894e)) (q (w 0x157c21e83ec868f 0x4bc13d855106ba 0x7ec1e883d3024e 0x1340f184fb07ca) (w 0x18dc311860f046a 0x1202026c5ef0b9a 0x7b2070c36901c2 0x2a425280e1108a))))))))) (q (q (q (q (q (q (q (q (w 0x8d412d852681c3 0x139431185cd0c7e 0xd1c2a1851a84b7 0x11a070c1ed01c2) (w 0xc341ae801b0746 0x125415b812f0c46 0x144c20d8213092e 0x198406285ef08f6)) (q (w 0x7b444480e1098a 0x1674144427b894a 0xd7412c8563008a 0x144c311804d061a) (w 0x4bc11a8661018a 0x13626285cd092e 0x1c6442c83d90b0d 0x11e425b82710c1e))) (q (q (w 0x1e6c21682ef0f1e 0x1d0c06d82d90852 0x84c24a804d07ee 0x19842f78497024e) (w 0x222403980e1098a 0x224a026c27b03da 0x10141f982b70eaa 0x1342f7825b0a86)) (q (w 0x12940f6888900e6 0x136322804d068e 0xe4c1c6887707ed 0x147428d8297054e) (w 0x38602f87fe80e7 0x14da026c04d0c91 0x82a0f6c2c708ea 0xdc4071425b8cca)))) (q (q (q (w 0x10a443083f684e3 0x22144c85d04f7 0x180a14bc2c90eda 0x11ac358430d8a02) (w 0x128410a84fa86bb 0xe8e0a484a0842b 0x16a425782f10961 0x65c136855b02ee)) (q (w 0x1b6c1c1827701a6 0x1ab43ae86c1098e 0xd5c271853685e3 0x1244076802e86af) (w 0x77417043d18852 0x6b4432874287a7 0xfc443784f3081a 0x10a43ef828907ee))) (q (q (w 0x84c297842706d2 0x10f625284a7009a 0x91c17081690409 0xfc4076840d0e86) (w 0x14b413b842907ee 0x129c0268289058e 0x10f426d80a9094a 0x1afc2ff443d8c8e)) (q (w 0x1206307845d908e 0x12c627982471199 0x134263c5010901 0x9aa21ec43d0b0f) (w 0x175427d426b848e 0x3bc07c80a08b23 0x16761b785bc81df 0xa222d4c02b0511))))) (q (q (q (q (w 0x13421e8537101a 0x22340b382e88ebb 0x12e4004802303ba 0x2ec05880ed06d2) (w 0x129c3ef8429084e 0x1d741448533087a 0xa41444167809a 0x16a43ae816709ea)) (q (w 0xec421341678b0e 0x12e6276874c887b 0x13b6015802909e9 0x1e321c1c3830b41) (w 0x14e435845338a76 0x161e29d86b08a73 0x17ba0b3c167009a 0x7b22d0c8470e32))) (q (q (w 0x13f40b341ed89da 0x16a61b0842689db 0x223a6c8c31181 0x1fbc102475d8232) (w 0x1e3616c87608f0b 0x59a3f7c4ff0a46 0x183c22e880d89fe 0x217642381b6908b)) (q (w 0xfc2432c40707e1 0x102e0b384a90816 0x13840d6850d0cd9 0x59c20580a9062e) (w 0xfc2205c8450952 0x128c43481670a16 0x1a443a6450b82ce 0x1d36432864909ca)))) (q (q (q (w 0x102e205850b1089 0x16e2285c1cf02ad 0x18142fa85b9844e 0x178630787c50bc2) (w 0x168620585a10c1d 0x219414485850ac9 0x17d43c686488beb 0x203430785a102ce)) (q (w 0x3b414444ed89da 0xadc19f87a10852 0xa2427e88568513 0x102c2d084ed0946) (w 0x150434d428982ce 0x102e36b8622867f 0x35405486611125 0x143c1f9842907e2))) (q (q (w 0x59c14488450b76 0xfc06a806682cf 0x183c3f7864880cf 0x13f42f040d589fa) (w 0x1044288824b04a6 0xa2606a854502ce 0x2172276c41510b9 0xa24276851104aa)) (q (w 0x13fc06a854502ce 0x151420a80a68513 0xa261448646814f 0x46e0e6811b0981) (w 0x12b2276c055040d 0xf6436344ad882e 0x168635882888a1f 0xa262d085410511)))))) (q (q (q (q (q (w 0xeea2d0c38d09bd 0x9443cc43bb863e 0xbee17d83728bc3 0x1a9a1b6c02d06d9) (w 0x90441f43738476 0x3f607e88108beb 0x2312302c1e31101 0x13bc14b46c783ba)) (q (w 0x1e3615d889e852f 0x18e21eec18d07b9 0xaec44d44b7896e 0x1e6624488288c73) (w 0x222a19cc4b90671 0x1d410b44b9881a 0x206210bc21900ee 0x2ec19c4219853e))) (q (q (w 0xce629188588177 0xfa225cc0130971 0xf2a027c04f0882 0x541aa45238722) (w 0x94c25185108f43 0x5c40e181568fdf 0x35432241c382ea 0x203620a87d681ab)) (q (w 0x11ac22787610c4d 0x1db2144c28909fe 0x14ac29382ad09c6 0xe9e1d3868c8c4f) (w 0x62c14b83710985 0xdc4217429789de 0xa423a8643085f 0x4a2261c0bd112a)))) (q (q (q (w 0x130a094c297017e 0x40c23f42978596 0xb2e33b84e08207 0x2212261c6711169) (w 0x1f3c2f7464388ae 0x188c27f85ff0cef 0x188c2a586468ec3 0x191a2a5c85f0c6e)) (q (w 0x10c3678761067e 0x141406a828b040e 0x1d8431186370496 0xd441c783ca81ab) (w 0x72c139433f86a6 0x5ca1a9c0b70397 0x207c136438f82a2 0x17840b987390232))) (q (q (w 0xac21746cf8026 0x2254004442f8052 0x10be21780bd0ce2 0x22328c0bd0ca1) (w 0x6ac45347618fbe 0x1d8401783dd10a6 0x19c421385a3105e 0x6ae06a8429017a)) (q (w 0x95408684150139 0x58e0d58162813b 0x6ae12a810d1019 0x1f5c254816b05d1) (w 0x29c12a810d082a 0x1b942e6416b8a8a 0x17fc15d83cd02d6 0x13fc227802f0c46))))) (q (q (q (q (w 0x3540b1846908da 0x5ae0ec88c682c7 0x58c144c2890c1d 0x5f445a416381aa) (w 0x13720bec671030e 0x11b421743dd8316 0xcac1b583b889bb 0x12bc31f43b9878a)) (q (w 0x151446887e6895f 0x1d8606a81630822 0x2743b6c79d0b99 0x1a74041827500d2) (w 0x113c234802f0316 0x13fc2ff84dd0ec2 0xba04ec0d50c46 0x1cd41a280090772))) (q (q (w 0x2f405b87390046 0x2344147842904da 0x27426d84f10ce2 0x15140b1841102f6) (w 0xd4c011434581aa 0xf1c244828f02d6 0x1fbc05387a082d7 0x1e621a9c5450822)) (q (w 0xa3c1ca84931072 0xd4c054850d0c72 0x11a4236802f02d6 0x5ec04e84db068a) (w 0x15140b184110fde 0xf14245409d81aa 0xaec0b5c02f08d2 0x58c208809d057a)))) (q (q (q (w 0x9ca04ec0d50a8a 0x81c0cf810d00ce 0x92c3c6883305d6 0x1fbc04e875b0516) (w 0x3542a281630822 0x27627e80d50512 0x58e36d849b0c2d 0x192144c6750fb1)) (q (w 0x1a4c1fb40d981b2 0xa3e039851d0f26 0x7521a2c79307e1 0xcfa0eac17f03ae) (w 0x41c38841d785f2 0xd4e3ed83f085f3 0x76614681d905c1 0x17c21cac5ed0c19))) (q (q (w 0x177430886010b72 0x1e4442743b98c96 0x1d1c2ec44898602 0x17fc2f781e10456) (w 0x106404b80990c8a 0x122443e83f707e2 0x3f423585310a02 0x14ec15240fd89fa)) (q (w 0x191a244c0fd054b 0x126e42f860f115e 0x13f4235887d0912 0xa94427448981fa) (w 0x3f424484dd8602 0x61c42d826c81fb 0x244338187805e 0x26404b81d9114a))))))) (q (q (q (q (q (q (w 0xa41fb83f10e86 0x191c2148671058a 0x1c5c27e887d0b0e 0x9ec07e8427005a) (w 0x109c01687170052 0xd84413409981fa 0x2f41b58009005e 0x76615f8671016e)) (q (w 0x76427e887d0935 0x109c21480990b0e 0x3f4213858501fa 0x9b414580d88133) (w 0xfdc0be81c70812 0xc741d884f507e2 0x10a415f80bf0a6e 0x112a0e3c53d084e))) (q (q (w 0x1e942fd8199099a 0x17bc115827d0cce 0x18fc323860f0caa 0xb5c24841d98bfe) (w 0x1c5c41883a9040e 0x76413d838b063a 0x106c0f681c710c2 0x14e4214847b07be)) (q (w 0x3f4280853d084e 0x26627e86450132 0xe403b839d0745 0xc843578333093a) (w 0xfda01cc3250e3e 0xba03bc00906a6 0x3f623a84730252 0x22bc262887f00ed)))) (q (q (q (w 0x191c30784ef08ea 0x11ac27e80fd054a 0x264239832d0b56 0xe428085fe80ef) (w 0x186422780770602 0xe623a8473005e 0x106412486ff0411 0x21fc004805b07e6)) (q (w 0x21f418085bf0f9a 0x13f4235847508e6 0x26409482a509de 0x11d4239802f0072) (w 0x1de434827a8073 0x26401c80290252 0x76626c8298838f 0x8415f828d0a49))) (q (q (w 0xa6601c8099105e 0x2c4330852f10dd 0x109c03b83690163 0x26435884290fbe) (w 0x197c04c42d78072 0x10a41b4886e863b 0x1e9426284bb0fbe 0xcce28784fa865b)) (q (w 0x191c307832d0bdd 0xe40e38099005e 0x71e14c831d05ae 0x71e0e387070c31) (w 0xe40e3886910f9 0xa6403b41c789fa 0xafc3d440778072 0xa429e83d08533))))) (q (q (q (q (w 0x109c1b483c900ee 0x2640e3865f0072 0xb1427785368073 0x1418987ca80ef) (w 0xe34459842c8133 0x61c00441c7862e 0x71c1ba829b0fb2 0x11d423980390132)) (q (w 0x1ce29880728133 0x63c26d87250132 0x18fc17886468133 0xbc04c82c90836) (w 0x1f2a04cc47508e6 0xd3a0c3c01f062e 0x36200ac4a7002a 0x54298853503b6))) (q (q (w 0x103443b837505fa 0x26427e83f107ee 0x11cc01c81870796 0x1c94290884e81b3) (w 0xc0441e875f0f92 0x36604c847501b2 0x157c13f82830bc9 0x19542968395088a)) (q (w 0xbcc18785a50c8e 0x175442f884f09f6 0xddc152850107be 0xcc41fb887706ea) (w 0x137401c800508e6 0x1d8a06cc09901b2 0x1cc06c418f85fa 0x76c29882e880e7)))) (q (q (q (w 0xb140c78015048e 0xcdc43b810f1012 0x232c04c847507ee 0x43e27e803901b2) (w 0x224c41e87c904b5 0x217c06c8475021e 0x2072039c09900e6 0x213c04cc7c7054e)) (q (w 0xc5c41e80b50046 0x1cc456805b0602 0x11cc017803901b2 0x26426f407388ea) (w 0x9f430740998f8e 0x1b1206cc6470bde 0x1f2c18081870536 0xe43388429016e))) (q (q (w 0xe43e58301109e 0x1cc21480b70ce2 0x61e0398586821f 0x534099817d023d) (w 0x20e400a84c3005e 0xdf427e84f306c2 0x109c40483f70072 0x1ec20a6c429017a)) (q (w 0x584446417d82fa 0xeb438d81b1002a 0x241ba8181026a 0x84149817d06d6) (w 0x22b440480bd029a 0xe41be84270852 0x136c27e8073021e 0xafc136414d830e)))))) (q (q (q (q (q (w 0xa5416988990302 0x1cc0a68039062e 0x22f4118410f821e 0x5861b28008829b) (w 0xe20c0c2510eb1 0x1bf4039814d829a 0x4cc0b041b1830e 0x58612384b1040a)) (q (w 0x9dc0b086290029 0x202401586470a5a 0x10a4456827b07ee 0x6c41be8073084e) (w 0x13f40c3810f0072 0x1bf4449809880e7 0x1cc08781b1062e 0xadc01c40738072))) (q (q (w 0x14f4245409980e6 0x109c04c8717078a 0xe4039846b080a 0x1ca04cc53300e7) (w 0xb2c43f40fd81fa 0x1d0c3e58009003a 0x43e1f8840d07ee 0x5860d0880f0b8d)) (q (w 0x8c17381af100d 0x43c02c81db0ed2 0x11d423984fd002a 0xe41f8840d0132) (w 0x63c404836906e2 0x13bc07e83f710ee 0x206c29a853100e6 0x13841b8887280b3)))) (q (q (q (w 0x7e00f801d0b7a 0xbc004817f01e9 0x1cc01c84fd002a 0x63c011847508e6) (w 0x21dc1b883691012 0x232c19b88ad07ee 0x3f4039803900b2 0x30202cc14d002b)) (q (w 0x1ca07ac0290252 0x1b2c3ee40fd8532 0xd3c09f81650cda 0x59c197884d023e) (w 0x3f400481350306 0xcdc456802301ea 0x10a41b4880900b2 0xe432f87df084e))) (q (q (w 0x1aea00ac01500e6 0x173c2f98603046a 0x1bbc43f40598caa 0x11cc40d84ef0012) (w 0xc0401c831308ea 0x30207ec073002a 0x1b12060c02303b2 0xc0403980c101ae)) (q (w 0x10a400a8039062e 0x1ac421480b101fa 0x3f418b831300e6 0x12f2058c039002a) (w 0xbc0c484ef0dde 0xc4c18080730012 0xfd2060c039002a 0x9f443540d78dde))))) (q (q (q (q (w 0x178c24c81fb0ba6 0x1ffa087c7750baa 0x35c271810f0086 0x75c01180130772) (w 0xc5c180840d01c2 0x7740b7410f82ce 0x5142ed414d8262 0x5fe2e2860f0b82)) (q (w 0x5340c3c34307e5 0x127c09f864702fe 0x59c18080d709c6 0x43a06bc3171026) (w 0x2c414b80fd09fa 0xc4c06080090a02 0x43e0398039002a 0x1914087806501ad))) (q (q (w 0x242808813003a 0x1cc05880c1052e 0x5407e83170626 0x3f43ab84fd0072) (w 0x1fdc0fd406580e6 0xe441280648163 0x5bc43c81868183 0x35e18b831303aa)) (q (w 0x112c1d281010b99 0x127c25083870bf6 0x76c06b813f00b2 0xf7c2f7812d0bb6) (w 0x48430781b30662 0xc0424a84990332 0xb1420d821302c2 0x191422784ef0006)))) (q (q (q (w 0x4a404c84fd0182 0x11cc0328475005e 0x140400a803900e6 0x26605d842880b3) (w 0x1cc03283170dde 0x54180803900b2 0x6bc0d686f280b3 0x2d401184bf00cb)) (q (w 0x20940408041084a 0x16c01784ef0a02 0x1cc239847501fa 0x16401c8015062e) (w 0x6b42fb84288083 0x13bc004887f09c2 0x161c3ab80290252 0x1cc01c8313062e))) (q (q (w 0xfbc0b281d68103 0x814105811f109a 0x740c181350cde 0xa5c004881302ce) (w 0xc4c18b8757005e 0x10404080730072 0xba00ec01500b2 0x10404080730eae)) (q (w 0x21ea040c01500b2 0x20400488130306 0xc4c039801d09c6 0x540208059062e) (w 0x194270401d8072 0x1cc02085330132 0x5418b8059003a 0x7c07a40158072)))))))) (q (q (q (q (q (q (q (w 0x76017802909de 0x123c29786ef10dd 0xadc180801d01da 0x10a43ef865f080a) (w 0x109c1b480390a72 0x76039801508d6 0x101400e803f07e5 0x5423580390852)) (q (w 0xb9c04a82e2802b 0x7e280845c803b 0x106c31082f10c49 0x37c04385608073) (w 0x16600a86228083 0x131c032c53b0ea9 0x10423f4073802a 0x1c4c36a867f0dce))) (q (q (w 0x220c3238041879a 0x113c02c80730c6e 0x10202cc0150366 0x16440d4041887e) (w 0x7e00a801e80b3 0x1ce02c829102f9 0x1cc00fc01f0c1d 0x20622c87ac80e7)) (q (w 0xb2409480150071 0x202c323403980e6 0x1cc09486370c7e 0x162201cc01f0072) (w 0x161a039c32908aa 0x8ac2f7408780b2 0x21c2a540958bfe 0xe40174087802a)))) (q (q (q (w 0x197c02c8087085e 0x5424082bf010e 0x16629e80398a02 0x164323835d0071) (w 0x21c1628356810f 0x18fc01c846b00b2 0x14dc21e802e810f 0xe423582bf03da)) (q (w 0x4f2043c08700b2 0x21c00f40998a26 0xa5c36c860e803f 0x5431185ff005e) (w 0xe423580770a02 0x11ac3ab801f00b2 0x188a00ac01f0072 0xeea00fc5ff0cee))) (q (q (w 0x1b8c3d7847d0602 0x157c1ed844a8073 0xe0c0f9828509f6 0x49c26586ad0d82) (w 0x41c39b40598db6 0xc0437a407780f6 0x15741e18413069e 0x76c16d802f0ffa)) (q (w 0x1dc10386a70026 0x187c09e407784a2 0x74433788a3010f 0x104c2818157002a) (w 0x1ff404d855d0442 0xa7c3538013095a 0x81c14e828b023a 0x1404140b584a2))))) (q (q (q (q (w 0x55c016833f065e 0x24e00980930442 0x1aac1c98817109d 0x19bc2a540bb8602) (w 0xf0c05d834f076a 0x14da05dc11d005e 0x744281801508ee 0x12e405d802d02a2)) (q (w 0xb4416f873b0126 0x1a9c009810d020e 0xa7c14e828b04d6 0x9441048133040e) (w 0x82409980b48127 0x20ea049c09304a2 0x140c00485370dbe 0x2d603f807b01f6))) (q (q (w 0x1403b87630f75 0x2d401785010106 0x4cc16782dd0e76 0x26c0ed826b0412) (w 0x81c049817305b6 0x20ea03bc01304a2 0x140c03e80090656 0x26c05a802f00ee)) (q (w 0xb3c16e82db0e76 0x4cc049817303b6 0x4c103820904d6 0x53c0b8407784a2) (w 0x24e041807d8266 0x26e418857d0045 0x76c0b9869505c1 0x55a014c02d0052)))) (q (q (q (w 0xa40b982e1043a 0x187c2188630816b 0xf3416c83fc8177 0x1034209806b0c46) (w 0x35e12886a68183 0x18c2076c61f0a31 0x3b6076863b0e02 0x54206841300d6)) (q (w 0x30615082770182 0x18c421884510071 0x81a07ac6250c76 0x24604882510182) (w 0x30631687010c6d 0x8a07ec3c3069d 0x2d2080c83107a6 0xc44418802303ba))) (q (q (w 0x76c1c740b5807a 0xd44195802f0106 0x23c049803d016a 0x944009805500ba) (w 0x3d2041c0770122 0x9bc08d8521010e 0x8c1e383910856 0xd4409b820305fa)) (q (w 0x3e401e80b50386 0x4c015835501e6 0x157402e87fd00fe 0x2441288083020e) (w 0x21c00387a2810f 0x20c01581070ffa 0x3b2041c0910026 0xa84424408784ee)))))) (q (q (q (q (q (w 0x21c40140938266 0x24c03586ab0856 0xf3405d83e8810f 0x2ee380861c816b) (w 0x10ac076c637016a 0x1cc4043834d1012 0x40407d806b0126 0x1fd4076408781f2)) (q (w 0xf1c1c883890856 0x21c01e8311069a 0x3e4080804300d6 0xb840b48848807b) (w 0x2d431140878542 0x123421580870c6e 0x188a043c0f901f6 0xbf404340ed8f6e))) (q (q (w 0x17401e833b065e 0x1ec083855d0086 0x24412880130056 0x54026402b8106) (w 0x188c3b886e6807b 0x1ee43958482809b 0x1c0418f86310c3e 0x18dc05d86370f6e)) (q (w 0x43404786a700f7 0x4c01587d701fe 0xf4048806b04a2 0xae46580830946) (w 0xdcc07f810d00f5 0x1ac12880130aba 0x20c251803d0122 0x132043c02b1196)))) (q (q (q (w 0x128c01e806b0a02 0x13601588cb0106 0x1ac1a6831f01d9 0x20e00980911196) (w 0xf1c01782c10201 0x1a1c3114091878a 0x13404880830602 0x21c021805d011e)) (q (w 0x944015807f1196 0x136085855c8057 0x1482041c25100ba 0xc441a683c30a46) (w 0x21c42a8022810f 0x24c00482a10d52 0x27c02a80610106 0x21e00982510056))) (q (q (w 0x7429d85410a05 0xbc0e481db0542 0x24c00481070656 0x27c02a80610106) (w 0xac0c0801304a2 0x23e15d8480803b 0xcac01781c9003a 0x24c0048181020e)) (q (w 0x27c02a80610106 0x21c015801304a2 0x11dc00a8478803b 0x4cc226802e810f) (w 0x4c35480868123 0x2ee0158181020e 0x2d423f861f0c49 0x128c01e863701e7))))) (q (q (q (q (w 0x1aa422780bb0756 0x94404f80610086 0xac0c080ff0026 0xfe43d740bb803a) (w 0x18dc07980b50c3a 0x10c354807b80f6 0x4c128809f00c2 0x74015818101fe)) (q (w 0xcac41d802281e7 0x178408c8009026e 0xf402a808302e6 0x94404f806101aa) (w 0x3d601580130d52 0x3d40ee85a90045 0x20e05d808301e6 0x109c07f804300f5))) (q (q (w 0x41c048800905fa 0x18400e80bb0106 0x94404f80550d52 0x24601581810026) (w 0x1ec06a803d067d 0x3fc00e80830122 0x1aa40c0804300c2 0xac1288013013e)) (q (w 0xf3444183e8803b 0xb0c17c407b8c46 0x1034209807a8107 0x42c39b407b803a) (w 0x246015825100ba 0x20e0af808302ad 0xc44017832b01f9 0x11fc228862c813f)))) (q (q (q (w 0x10c435240bb8c3e 0x18dc05d86250c62 0x1cdc07f8077007a 0xac128807b0086) (w 0x7420b840d0826 0xa4041809e80ef 0x7402a80970eba 0x4c0b980770542)) (q (w 0x4dc011813304a2 0x94435380910bc2 0xb1c172402980ee 0xb0c111407b8a76) (w 0x221c0af807b0a06 0x25c0498009013e 0x76c01180d700aa 0x944009802903ba))) (q (q (w 0x7420684170056 0xa603b82a10122 0xb84161835f005d 0x64203dc64102d2) (w 0xbac29d82cd049a 0xb84150825102d2 0x944061888702d2 0x24c04b80210542)) (q (w 0xaf4240408380aa 0x20c102816905c2 0xf4150825100f6 0x1540498009012e) (w 0x72404782e0807b 0x94404b803d03b6 0xf612886a70542 0x24c08086b70a15))))))) (q (q (q (q (q (q (w 0x15404b81370d8e 0xcf401e809b0046 0x1dc15080290682 0x105c01582510026) (w 0xa6048801d081a 0x5cc0b881dd0275 0x18b420f86368057 0x1de21b8102807b)) (q (w 0x186a03dc3cd0e51 0x1ecc1f580838616 0x24620383f2811f 0x13ea049c0fb0141) (w 0x7d427d40338066 0x154c2ba803300a2 0xf9c0cd80cf070a 0xce1e787b50a2a))) (q (q (w 0x1fba028c247116d 0x69204bc5450822 0xfa204dc0a7021a 0x92c288404b8096) (w 0x27e05385450e86 0x1f0a05dc8411069 0x166a06ac3cf0616 0x7f40fc80cf0336)) (q (w 0x3ce03183f281af 0xfc41f9839309e5 0x3e6125820481eb 0x18642e6873b0bb5) (w 0x3f62a2851081f7 0xf3c3f541018496 0x149c0df852a8207 0x46e0ce81de821f)))) (q (q (q (w 0x47608684130301 0x16da08fc39307ed 0x4a6123876b1062 0x1afa09bc0710f81) (w 0x8bc2e6413b87aa 0x1f04317413d8bfe 0xaf4136414d8c9a 0x55e0d68138829f)) (q (w 0x58627582b10a51 0x1ed20b2c07b0dd5 0x7842f74167900a 0x1534182854e82d3) (w 0x5c6238802e82df 0xb9417581c503bd 0x5c6237817082e7 0x124a0bec3b105f5))) (q (q (w 0x77a0bfc10d0826 0x606170826504d2 0xb9a0c1c6bf0bf1 0x73c0aa4187858e) (w 0xa6c144828e82ab 0x2741a2851d081e 0x62429f83468313 0xfca0c4c0150c92)) (q (w 0x6242dd88930a12 0x62428485ba831f 0x62604e818f07e2 0x3f604e840701f9) (w 0x18dc0c7c6430c91 0x5d20cec0150323 0x3f40ce41318262 0x543a640fd84a6))))) (q (q (q (q (w 0x136c07e84a30152 0x12a407ec09d0312 0x676273862282eb 0x18dc21a80330169) (w 0x2d6311862d0c8e 0x15a20d0c2bf05c9 0x53c06141a58f02 0x67c276828b04e6)) (q (w 0xa2c10c841b034a 0x17bc00e87030c1e 0x192422f84ff0bfe 0x7612a841709fa) (w 0x15c43c6883305d5 0x1c3c00e41a58516 0x50a00ec4ff0bfe 0x157a0a1c1e1044e))) (q (q (w 0x17842a881dd1156 0x1b3a0d8c121024e 0x70c28580d902be 0x14c08881ff0056) (w 0x17bc04285730aa2 0xfec2af402b8026 0xf6412f81b10056 0x18dc323875107ae)) (q (w 0x3ec04b84a30a82 0x78427d81430bb6 0x105c1988085041e 0x95446585ef07be) (w 0x74316809d01c2 0x1f3425d401d8bd2 0x1ccc316402b8b7e 0x366323817510be)))) (q (q (q (w 0xfc405485bf0f99 0x1bac27183d50c5a 0x186420780d90d22 0x168c05d40d9803a) (w 0x18b205dc17510ca 0x43405d80e18e1a 0x78428380d90c6e 0x7420785ef0bd2)) (q (w 0x1c3205dc40f0fa6 0x1a6c2ff862d02d2 0x103c2a084ff068a 0xae2c2802a81b3) (w 0xfc207dc6eb0bdd 0x1a440c784e30056 0x186420780a70c6e 0x2ec06c84fd003a))) (q (q (w 0x18421940bb81b2 0x36600a862c80c3 0x4340d580930135 0x40c324409384aa) (w 0x18b4311801d0c32 0x7627e80bb013a 0x43c33980e90af5 0xf6434c84a10672)) (q (w 0x11ec35783210802 0x18b400a864905b2 0x87c23d80850e0a 0x34c23f409b8c32) (w 0x43c02040bb8196 0x176c01485ee8083 0x74322822d0456 0x57e0e288328197)))))) (q (q (q (q (w 0x188c32482d90081 0x11ec04d840d0c8e 0x2d600a80b482d3 0x103423d808502d2) (w 0x2dc2c641698136 0x15ea0bac0150df6 0x37c0ae815b036a 0x2c1cc82ef0246)) (q (w 0x1b8c023847f06fe 0x10c437080390f5e 0x8cc31680c108a2 0x11ec04285ef02ea) (w 0x1034311801d0c8a 0x176c10781690136 0x1741b94039818a 0x1ac3f286d48247))) (q (q (w 0x18b4060834b0862 0x42c09181750072 0x26c206862308f6 0x1bea01cc24302d2) (w 0x88c39781190d2e 0xf431f86610d3e 0x140432482d90dba 0x54a01ec62308f6)) (q (w 0x1a7c31f82230cc2 0x11ec32482d90dba 0x192201ec03d0a02 0x11ec3be80c1002a) (w 0x5a401c803c8183 0x103431180c100d6 0x1ae201cc2430136 0x163403487370216)))) (q (q (q (w 0x18fc38c860f0522 0x140432482d90dba 0x90c01c80290bde 0x1ac0b4884708f6) (w 0x26c20686230182 0x16c42c087d48073 0x85c15a85670ac2 0xb6432481e1009e)) (q (w 0x13ac007403d88f6 0x176c09086ed02b6 0xf42f780290f02 0x21403983270292) (w 0x211c04080cb0662 0x188c2c480c100ea 0x1c0c307809b081a 0xb6401c85ff0c92))) (q (q (w 0x162c2d9400f88f6 0xe641df80c9020a 0x1ebc36a847f06fe 0x18b422884310dc2) (w 0x17fc040800f002a 0x188c19880850072 0x3e04d840d108e 0x11ec22880d905b1)) (w 0x14541f084948073 0x7b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655534088210),(7,14563876961),(10,2089179),(13,224855228514332),(14,2039961),(15,14228570292),(19,222656339492894),(20,110513066680473),(21,9298230999067840282821),(24,1144037462735388731),(25,4612100399626589503509),(28,794719),(29,24785303817050211028729875),(30,68726725189715),(32,572025878663118933),(34,270246767524782099),(35,50583239565331),(36,4611938249145994944537),(37,414377900465430553),(38,65289410679062857379946644),(39,436895898602479645),(40,102816485318825),(44,563008783736537141),(48,959367338091905177),(50,17114833083),(51,116558635663509),(52,116560313409685),(59,436900847008587801),(60,10256813081834014621720),(61,14631469139),(62,70124486763725866201800840),(65,1135017065582338117),(67,123160269275294),(71,9298059783108572102676),(72,136904298897556),(73,9187491977382985932936),(74,100067638714425),(75,136904298799273),(76,15704498268),(77,13423026273),(78,16711901396),(79,9187523507530461569173),(83,136904768757913),(84,129758010237125),(85,14351828114618972332050),(88,7969952739552263577650),(90,1148556458478698520),(93,53332622680093),(106,68725584339017),(107,307042075775525145592115642404),(108,2089050),(112,1785906),(113,129758144454858),(114,38386272807148185243189276),(118,14227652630),(119,7969853728537095381128),(120,1144044063496454346),(121,118761551470749),(122,1067471873238204571),(123,122608030015637),(124,136901815607460),(125,12080267319),(126,136904902926505),(128,1121523865665339573),(129,69825095966793),(135,8523595823),(139,6044420522708016954428408249745443),(141,97318457401512),(142,1013420428419604630),(143,130306423758996),(146,2804202359321729925138),(148,117111680049321),(149,16980467937),(152,70124486732196270763696264),(155,69825095720985),(157,6107390007),(158,100065759666233),(160,2877989335616702365714),(161,972894621191807017),(163,1024077),(166,1144050659424665622),(167,103366643761311),(169,1062978715951358114),(170,105015575642279),(171,130303403532450),(175,105015240097957),(176,8523309103),(177,8633977015148269445156),(178,119860994957365),(179,6789217039383253393429),(181,77379554476576515619668126),(182,6973698017312745242760),(183,14499451614501533876242),(184,140202833862830),(185,9445579743635849937056),(188,737844302162181460226912567322),(189,16980582587),(190,131406270914757),(191,1153045213625262233),(192,7010609527556261871776),(193,954863182198489147),(195,9445881487010175385759),(196,139104932937947),(200,17047568608),(201,1342130966160039973),(202,562984042241605677),(206,954816453423833113),(207,11476992165),(208,9445881487010913779872),(210,77380439776159272074018976),(213,9187491958689677648008),(219,109963377836114),(220,572018180873592840),(229,103366643802266),(230,129758144315567),(245,5704704019),(251,37386952531989),(256,69825095778335),(266,45084674809879),(269,252231819259617302),(271,1638471),(303,8389042221),(304,562984042241630250),(307,112162334081172),(312,129758144454851),(316,436900847008981065),(323,2804179850670448672796),(337,16980213949),(340,319780864592691218),(341,1135019818724311220),(345,69825498406943),(357,1135037412923506842),(361,999919527021469858),(362,4563836963),(379,6693457639697236299200673411006531),(390,140204644991030),(397,986407079945781434),(409,26105757730),(410,29017097691627857675272200),(418,9445872513348911431893),(428,9187491959788853690504),(438,932356736383549611),(441,139100503318676),(444,423388398255448090),(445,99740438883837766401540138),(449,761933),(461,1765480878152605755),(463,1906771832616264286537480967405586),(464,8389304397),(467,69825498677279),(478,69825297080351),(489,7010609525906256240800),(493,218259165700130),(494,1071985916682657967),(498,382836758209249316),(506,1071986469458256035),(509,8389402701),(513,69824491864095),(517,1736754),(545,68725181423645),(549,29017651170518961221894172),(557,8523620431),(561,68725584134173),(599,128650243309610),(603,71637525768281353465749659),(613,7181082669),(615,8389091373),(617,1024045),(618,213860716535842),(626,15704514671),(658,8670956115124821655739),(662,15704498236),(665,17114833131),(676,213859441066002),(678,216058464321554),(680,218257487577106),(681,220457182003228),(682,224855362748446),(684,3252489),(685,213310356422684),(686,65289410679062857581273236),(687,217708402933788),(688,2877899259225504448536),(689,222656205258780),(690,14698496159),(691,213860246470686),(693,217708537167902),(694,1769983378134097948),(695,3219787),(696,102816686710948),(699,3252503),(700,3318049),(701,23576045938027306682605586),(703,92367500042293),(704,53332622811168),(706,13624737989),(710,139100771770522),(711,3252519),(712,102266796671058),(718,9298230999068242993356),(719,2877975834164675854366),(720,130307833028780),(721,129207717552335),(730,265743167897444377),(734,1135037963753324746),(735,9298230999067840258243),(737,139654017581279),(740,1144045712025805002),(746,102266796671027),(747,38388006895683750760767516),(748,7859195713916340969522),(756,2039862),(762,1153022121666224288),(770,562982392571445274),(787,1058448727709048926),(789,128657827389637),(793,68725181472797),(798,17047568422),(801,15704514657),(808,123709756498079),(809,65288746528717261354745992),(811,215509513912350),(812,2877989338365145890834),(813,986402131136774339),(814,140200283381914),(816,139104127639708),(817,5503410211),(818,1351788),(820,8523726939),(821,2878034374362090684444),(822,1067465274222354596),(828,1071985917487964323),(829,5704851492),(830,562982392772861988),(832,68725987041340),(833,69825498669118),(834,118761551667395),(836,8523497551),(837,15704498285),(838,8523620414),(839,118761551667401),(844,8523595855),(845,17181941941),(848,7010609525906390458528),(849,69825498406967),(852,8302007703607811686536),(857,50583239565337),(858,1941540),(860,139103993036956),(862,1008908579635978298),(863,5503410231),(864,8389484604),(865,7181344845),(868,8389238857),(870,8523702310),(872,8523726945),(873,8523702342),(875,696370),(878,8523702366),(882,51682549882905),(884,68725986779165),(888,12080971884),(891,138552693194835),(892,68009936495060139323367560),(893,139650460450984),(897,69825297080375),(898,6510305353),(900,5503524886),(901,6308978761),(902,745522),(905,68725987065885),(906,270248416993779748),(907,128656686538949),(908,5503410229),(910,2576175533992838726853761161199640),(911,6308831254),(912,69825498677327),(913,8523702334),(915,571990141984759834),(918,1058450378654703779),(921,68726725288027),(926,1058458075370315951),(927,68726725288013),(928,108307264643142),(929,98966449619093),(930,8523571270),(932,562980743304069149),(933,104466155479210),(935,68725651185693),(936,68725986730013),(937,1058450378654703789),(938,17181941947),(941,136901748498596),(946,122609439637699),(947,131403384914083),(949,117110337872029),(950,83569192640567),(951,103366375415972),(952,139653010899039),(953,123159933083743),(955,8389304349),(956,53332421304345),(957,119860994990133),(959,918833841128644764),(961,50583239802957),(962,846777897162809417),(963,5503361059),(964,118761551274137),(965,139104127639741),(966,1153058406355345583),(967,1040463),(970,45084876136473),(971,959370087072440473),(973,14698537114),(975,3136257265096450080786),(978,68726724976693),(979,16980385980),(981,139100973129898),(985,68725584338964),(986,68725584339004),(990,8523571262),(991,213307940339721),(994,102266662355071),(1000,8043739782374401204373),(1008,139100838887605),(1009,8523333679),(1011,1058466322647072955),(1012,69825297268767),(1014,8523571273),(1015,1153058408301666473),(1016,59929893904416),(1017,117110539198617),(1018,16980476085),(1020,1040431),(1021,17114833077),(1024,1144052858850607199),(1034,16980582635),(1035,8707921659766498492578),(1040,30789882757165),(1041,4021732515179359797276),(1045,846777897163497635),(1046,1139539911093215405),(1047,1058467972921122988),(1048,13691756725),(1051,112162736890010),(1054,128657558904986),(1057,986391134141128853),(1059,1736787),(1061,16980476091),(1064,8707723493685574607012),(1065,1062978717293699247),(1071,16913350765),(1073,136901815607444),(1074,136904298897604),(1078,9297996782744386895935),(1080,4685824317277555900444),(1082,123709353795737),(1086,9150593983987880329397),(1090,15704514654),(1095,102266796236894),(1096,113811936993429),(1097,1053962722549907605),(1099,842268249215500451),(1102,1751946988720971810),(1104,123710025195694),(1108,15704514622),(1112,103366643867818),(1116,3136315825087020687397),(1117,1058466322647048375),(1119,51681945968671),(1124,1058449279075852442),(1125,117111478722713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x13140bb84e5095d 0x108c1bc835a80e7 0xbb41cb85510b5a 0x18b4004802f08a6) (w 0x1cb40c580af0166 0x12ac26b86611176 0x79427c852100e6 0xae43d5829103ce)) (q (w 0x150c31b858d014a 0x17fc3aa853b0c92 0x1ce0f1860f03c2 0x1cc2f782a10fc1) (w 0x1d61e6868880e7 0x206175815f05c9 0x1732060c4390d65 0x4c32940c9803a))) (q (q (w 0xe00180c28197 0x22002c0050185 0x2fc004403f807e 0x15602a8008817f) (w 0x2202bc0570011 0x2cc00440b98172 0x2602d80088167 0x5ba02dc8150311)) (q (w 0x30e24b8495024e 0x1eca085c4f907c9 0x51c43840338066 0x4861c187828233) (w 0x42e093810b0f0d 0x43c2b380e70075 0x4240c3403b8a56 0xb04161802e81cf)))) (q (q (q (w 0x48e23387e88213 0x9ba019c4390065 0x1d3a0a4c2bd017a 0x974055415b8876) (w 0x108406f80370ab6 0xff405d847f09f6 0x10d428c819b07aa 0x22fc295403788a2)) (q (w 0x2a605488648157 0x127205dc23f0f2d 0xff206fc4a1037a 0x1be1ea846100de) (w 0xbc1e9815102d9 0x1c2c30c41518212 0x9dc27c81fa82bb 0xae40c0823307fa))) (q (q (w 0x1bec2f7806b0086 0x102443a80a10146 0x6404d8637021a 0x7432282430bb6) (w 0x760ae862d002a 0xcd2050c71f0c31 0x14ac0dc80e9043e 0x1aa40058527021e)) (q (w 0x11ec20480a100d6 0x18b400a86490c32 0x18da005c01d02ba 0x2e005801d8136) (w 0x10a421683af005d 0x18b204dc1490396 0x272050c6190e16 0x1d9c27b40a3868a))))) (q (q (q (q (w 0xd641a4801881d3 0x69c01180db0926 0x43417482e50556 0x1f420a4c0a704aa) (w 0x53c086806702d6 0x6940cf886304e6 0x92c3ad878d0516 0x304316414f8822)) (q (w 0x17fa060c0c90c46 0x1ec06487710dca 0x19220aec4ff013a 0x18b20afc5ff0e06) (w 0x183c0af816988be 0x151427f809d029e 0x109a0aec64902ba 0x1f9a0afc565010e))) (q (q (w 0x5ae15d81cd06d2 0x1e7a0b6c0630d71 0x11e02383e7009e 0x2b2027c09d0ef5) (w 0x19f40228193004a 0x1c9c157822904c2 0x13fc2c985830bfe 0x1a0422285630aa6)) (q (w 0x97c36086370192 0x9f43d28519070e 0x2194054817c804b 0x14b426284c1097a) (w 0xabc13081770f4a 0x9f411285110bfe 0x151402784ff080e 0x9f40f180b1004a)))) (q (q (q (w 0x1924012804f080e 0x44c302402589fa 0x78c27d841d07b6 0x540f180e0808b) (w 0x9f40228518809f 0x15d412f8552808b 0x9f428c87a5070e 0x10a43cd80868163)) (q (w 0x2b4317847b01ba 0x160c052841d0896 0x116c22540a58aa6 0x2b420d814c815b) (w 0x97c052826301ca 0x14c11a80890c9a 0x1c641f180350162 0xe1c38a804f004a))) (q (q (w 0x7fc28c80d10f4a 0x157a012c1e304fa 0x14641c3843b008a 0x943d2819904fa) (w 0x156c0938332806b 0x940cc81e30ea2 0x1e9413e8519070e 0xf641eb8000808b)) (q (w 0x1b040bc84fb0b26 0x31c30281130332 0x940cc81e30896 0x1e9413e8519070e) (w 0x78c01a80450dae 0x15c09880228003 0x128c12b87890026 0xd605b809a804b)))))) (q (q (q (q (q (w 0x15c2022c68f0045 0x2324165404f848e 0x15e229888480a7 0x140a044c0b30045) (w 0xd9c01140a58a0a 0x6340c280b9015e 0x184c3da860a815b 0x14fc05140af8c12)) (q (w 0x5ca051c09d080e 0x682058c2eb0352 0x5c424740b98516 0x20405882e510a2) (w 0x1afc057408182e6 0x14f405c808104ee 0xa4124810d0826 0x5600a88cb00f6))) (q (q (w 0x2d2040c1c10235 0x2944658085002a 0x5605287fb0bfe 0xbc2ce836f0b91) (w 0x13f43f382bb057a 0xfdc32d803e814b 0x170c1d983930cf2 0x10b441780e302be)) (q (w 0x13f4052802106d2 0x13f40c8403f813a 0x13fc01f888e814b 0x16c052863708ae) (w 0xba01fc4fd0c92 0x16e2d1865102d6 0x149425b81d30b79 0xe4c01181af00a6)))) (q (q (q (w 0xbc0c5884300b6 0x17bc2bf860f0ca2 0x24405184fd0c92 0xfc2d1809d10ca) (w 0x6bc0d680f880a7 0xfd202dc3930046 0xda4011813501d2 0x16c13880e30012)) (q (w 0x24427e805301e6 0x168c04e840710ca 0x2a40804053807e 0x19b202dc09d080e) (w 0x93c02d83930efe 0x274203886501e6 0x26c227888e80b7 0x16fc01287430852))) (q (q (w 0x101c32484ff0056 0x13f4029805b0122 0xe4c27081a9035e 0xfc051809d10ca) (w 0x74c292831a804b 0x6bc01284f7096a 0x28c27e839309c2 0x168c04e840710ca)) (q (w 0x25c2c24025807e 0x2194029802501c6 0x27a012c09d007e 0x20f420380910152) (w 0x27401f8865004a 0xb4c15d88a08057 0x219407e8155112e 0x6bc0d681a304da))))) (q (q (q (q (w 0x20f4449802b01ea 0x2444328407004a 0x9604e84ff007e 0x101c2a287ef0142) (w 0x13f4012864902d2 0x53c2f7402b8bb6 0x17a4381860f0286 0x5642548545080e)) (q (w 0x13f4324802502d2 0xac20385450a22 0x1c410d85e88057 0x8942f482550b9a) (w 0x176c015824b0bde 0x171a015c02b04a6 0x57201fc5e70f2a 0x10540494053812e))) (q (q (w 0x1c6015862280b7 0x1afc307828b0f09 0x9403d85e90c32 0x13f401580530496) (w 0x13fc02d405380e2 0x94015816480b7 0x40c2f340918bd2 0x14c27e86490122)) (q (w 0x174406085de8127 0xac0128093012e 0x3042f5409380a6 0x9401580930c62) (w 0x24e015862300a6 0x13f432481690ed9 0x1c603885e9004a 0x524174808104e9)))) (q (q (q (w 0x6ac1ac80ef00d2 0x14c2a2802b09fe 0x954208809302b2 0x5fa034c071021a) (w 0x1c405380690692 0x24401f40698a8a 0x564034801900b6 0x1ec2f480530126)) (q (w 0x164201fc0250056 0x1ec27f817b0d36 0xfc2a280250056 0x17a437280c88057) (w 0xac1ea80250ee2 0x94316402b89fa 0x34c22540258056 0xfe099804e8057))) (q (q (w 0xb412081090d41 0x14e15087a6805b 0x52a02dc00907e5 0x1572034c56b0b1e) (w 0x1fc0654071848a 0x1fe2bb856a80f7 0x13602f82510099 0x7202fc36901c5)) (q (w 0x14cc324401d8256 0x1e2c02f82a28123 0x159c184855a80bf 0x8d40b084951042) (w 0x18dc2e682b308b6 0x183c2f781e30c32 0x148406284c50c8a 0x2054095805f0d72))))))) (q (q (q (q (q (q (w 0x39202fc091003a 0x1dc13c81e31042 0x18b4341845b046a 0x18dc2e687730c1e) (w 0x24402f86450c32 0x17bc40a812b003a 0xd601a86b8803b 0x15241ed81e70075)) (q (w 0xfdc2ad855f0086 0xc041818127025e 0x9e434c8495092e 0x18b430c86370ee6) (w 0x212c35c84c5018a 0x7414885ef006a 0x1fd400ec12b0122 0xee0318266806b))) (q (q (w 0xc64003812902ad 0x135c031803b07ee 0x1e00e80350cc2 0x60200ec10f0b3d) (w 0x43411f828b0572 0x175c1c08822806b 0x1c4c23e85150a32 0x128406f80688077)) (q (w 0xde01b873280bf 0x1de1d387210b3d 0x24634483a10cd5 0x1ea049c0cf050d) (w 0x1e3c08c407b820e 0x16a04dc2b3012f 0xdb4044405b8d0a 0x614056802f06c6)))) (q (q (q (w 0x1efc19a40898316 0xc9410a409d8ace 0x7dc1f5409f8e12 0x81c12381388143) (w 0x1f8a051c28b0416 0x6ec2cf40a5856a 0x148413b85d8814f 0x2b6331889c8153)) (q (w 0x2212057c7f10e7d 0x9425240b18c4e 0x2e60128502816b 0x151a060c0250831) (w 0x9432240c5804a 0x96012887c818f 0x1e427484eb00fd 0x18b203cc325093a))) (q (q (w 0x634044407f884e 0x1f611e807c8113 0x132064c53d01cd 0x1014022404d881a) (w 0x32e1208150808b 0x18b2067c2430301 0xdc431640dd86d2 0x3861b7862c81bf)) (q (w 0x18b2071c4690c59 0x2f431640e788da 0x2de05b862c817b 0x18b205fc0bf0c59) (w 0x10b431640e98852 0x1620d800481df 0x23a001c41b0005 0xae4067408f879e))))) (q (q (q (q (w 0x10622b8040819f 0x362055c4670155 0xf5404f40f38e1a 0x3ce2ea80f2813f) (w 0x18ac38b889101d1 0x1fc07b80ee81eb 0x12e220804a81ef 0x12cc1bd82f50da5)) (q (w 0x15207cc6570ade 0xea001c0050006 0x39c074403b88a6 0x8cc2ed4055817a) (w 0x40606e807e81fb 0x40e07080e300fd 0x3c204ac095018d 0x374260411381ba))) (q (q (w 0x4be41580088237 0x3ba070c0e100fd 0x37407b40ef81ba 0x3dc07a83f08263) (w 0x1ef432440f587e6 0x3d409883f2826b 0x1fc24283f281eb 0x2f4074413181ee)) (q (w 0x39c01740e9805e 0x13ec45c867a81cf 0x50e18386588273 0x3820a4c7190c1d) (w 0x3ac053414b889e 0x536265855a814f 0x2860f3879f0141 0x13ea0a6c6c30299)))) (q (q (q (w 0x42c050c4d50142 0x47a0a6c14d0996 0x6bc2d082a301ee 0x1d54095851b0a3a) (w 0x1d540a4411f8a86 0x47c2f783d50a86 0x1ad428f411f80a6 0x183c2ed8291025a)) (q (w 0x13ec03981e30482 0x7a095c5ef0a86 0x4aa00fc11f00a6 0x47c00f8053108e) (w 0x14e07d85fe803f 0x18da070c0e101d1 0x3a62ff85cd0ef2 0xfdc00383130165))) (q (q (w 0xae4148872d0d72 0x3dc1fb40b38b1a 0x12ec1db810081ef 0x2dc01786610046) (w 0x1eac0c58089017a 0x22615c858d105a 0x2de07a82a30d71 0x30a07ac2a102d9)) (q (w 0x14842da839b098a 0xf641ea80890c1e 0x1e2c18b80a88187 0x1c34680c30546) (w 0x1e3c11a88210172 0x13ec423801f0c6e 0x90403985cd0bde 0x45403440a98172)))))) (q (q (q (q (q (w 0x116c0dd80eb01f2 0x18f402b88a9110a 0x2a402bc63f09ca 0x18dc05c820f02b2) (w 0x2cc0ce4069803e 0x12c0a640a98112 0xfdc311404b846a 0xc0406b84f90096)) (q (w 0x18fc37884990992 0x4b42c687430152 0x1a42ed87c50062 0x2e428985ef046a) (w 0x12e00f85cd0c6e 0xdcc27d80f5108d 0x2e4025823b00e6 0x12e00f86370c86))) (q (q (w 0x1c0268089016d 0x3c27d884707aa 0x90c039801f0c6e 0x56402b80b90096) (w 0x2e400f8637041e 0x160406b8496800f 0xa44067803901fe 0x1f1401880fd025a)) (q (w 0x144c2f780070bb6 0x90c039801f0c6e 0x102a003c0b90096 0x1cc00382a10176) (w 0x192405c804b0486 0x1c03280f2800f 0x1c3fd80070a02 0x48c0484007818e)))) (q (q (q (w 0xe84050855a801f 0x42c00fc25f0886 0x186c04181388063 0x1e1a01cc0070dee) (w 0x7e01c801f079a 0xe627d81e10619 0x15ec09682330091 0xaa408c83ff00be)) (q (w 0x1e1c09181e103ce 0x1fe43c7825f09f6 0x152418782d48093 0xf6400d855b0b4e) (w 0xbd4201401b87ae 0x156c08c839f0a92 0x422f815b0f7a 0x1e1c3fc825f028e))) (q (q (w 0x155c11a800c8097 0x159c19a81410e92 0x128427c80ab0232 0xc9402483d707b2) (w 0x363fc878f04be 0x1b3439181bb0551 0x1c323404d8da6 0xb2018c03100af)) (q (w 0xbc065802301b6 0xc041a683c5078e 0xf3407683eb063e 0x4c038806b0086) (w 0x104c086807b023a 0x25407e82350b9a 0x4e2f780310bde 0x188c009801f0bdd))))) (q (q (q (q (w 0x18dc02086488027 0x97c0238636803f 0x3641e784390f0e 0x4c2f78057003e) (w 0x112a009c0c70c46 0x34c24b8383032e 0x1a0c0878076803f 0x16bc17b854c8047)) (q (w 0xaa42aa86570e8a 0xc627c81ef0246 0xf5427d81e70095 0x3400d80488087) (w 0x4640728200801b 0x11e267878f028e 0x11e023828108c5 0x32021c78f0085))) (q (q (w 0x122006c14704be 0x11ec006874909f2 0x15c2f7864907be 0x1404029400d8026) (w 0x3600680d907aa 0x6a025c0ef106d 0x1d4404b80490156 0x192431b814704be)) (q (w 0x4c1ef85ef0c8e 0x18d200dc007001a 0x126345873300b2 0x13e41ed8127022d) (w 0x164c28080530bfe 0x41fd855f0ac6 0x17bc06c815b09a6 0xf7c02486370956)))) (q (q (q (w 0x6c2f780d90026 0xf5401c400d801a 0x3400d85ef01b2 0x37439e400d800e) (w 0x184a00dc07f01c2 0x1c30d4039800e 0x14e003864e8093 0x31202fc0070c05)) (q (w 0x1c2df4065800e 0x1c6003886c80d3 0x2002039c00710bd 0x1c0474077800e) (w 0x1b7405386cc800f 0x10d401140838e46 0x10401c402388a6 0x1ba404d40898c12))) (q (q (w 0x1e60558078811f 0x122048c6bd0c0e 0x21a024c07700f2 0x1a417f807f0766) (w 0x12c05e80bf01be 0x1b4444280b109c6 0x4011860f08ae 0x83c009863700ae)) (q (w 0x8e28085ef0c92 0x8e01180950019 0xef2025c0fd0019 0xf74017406988ce) (w 0x2214293810309c6 0x20c00d863e80f3 0x2c22784650fda 0x1864307820f0572)))))))) (q (q (q (q (q (q (w 0x6c22780788017 0x1924021800b00f6 0x18fc30785010572 0xf7c20480590002) (w 0x254011847b0026 0x17bc00682350b9a 0x154081802e8003 0x17bc000804a8017)) (q (w 0x1a2400e400180ae 0xf5422f806f026e 0x31a006c5cd026a 0xa343a940018002) (w 0x6e0f880008027 0x2b200ec4350075 0xac183855b007a 0x145428b84950502))) (q (q (w 0x24c3d9402389a6 0xaa2015c01b0f6a 0x4fc0a984a10222 0x4240a5852a805f) (w 0x564017403b855a 0x1ac03680110446 0x232c2e5808b011a 0x1d02008c0010662)) (q (w 0x4430a8025064a 0xf0406880cd0076 0xa042ac85b30a32 0x1a408c856b0aaa) (w 0x1e3c3fc81470476 0x4a2008c001008e 0x88c01780f101ba 0x334045806b00da)))) (q (q (q (w 0x464140851901a2 0x40c01d85cd00d2 0x1fe411d801110ea 0x8c34584c50f1e) (w 0x11c0a384d3011e 0x18cc00740118002 0x1fe40088623108e 0x2e432484d30c1e)) (q (w 0x50c018400f80ae 0x48c0908161009a 0x13ec331878f03de 0x7600d801c8023) (w 0x6c011c4d3050d 0xc643a8000805f 0x17f201dc13b00bd 0xf630c8705013e))) (q (q (w 0x364307813b0bfd 0x18da007c00f0a02 0x1822021c649003a 0x2023c60701aa) (w 0x24c1f6404b8252 0x14aa026c01b0a32 0x161440b405580ee 0x145c01284c50d16)) (q (w 0x18413b829d0266 0x9600080290176 0x1ba408280af0ad9 0x15e401280890566) (w 0x21411c85970b32 0x6c0ac820f001e 0x131408d8072804b 0x9dc418819f0a2e))))) (q (q (q (q (w 0x16600080bb00c2 0x1c7a02fc4cf012d 0x244303852b0422 0x652030c00f0d7a) (w 0x8e438e81e9055e 0x159c2b08595015e 0x18437481610566 0x116c0078085002a)) (q (w 0x39a030c0010036 0x232c000406b81c6 0x14c038805480db 0x18dc012804880ab) (w 0x83c01480850c92 0x18402a40258002 0x56401286490c6e 0x7600e8056804b))) (q (q (w 0x4a418b80dd01ed 0x221402b80410c46 0x192431b801d08ae 0x16c094401d8002) (w 0x30402b80410c46 0x192431b80b500fa 0x4012801d002e 0x760078025027a)) (q (w 0x1d40348161004d 0x8e431185990c92 0x83c0ac808510ea 0x17d2012c0010036) (w 0x1fc098806b090e 0x1fb4000812901ba 0x14b4334801e804f 0x9c27280730132)))) (q (q (q (w 0x16c1ef847b0c32 0x183c012801700fa 0x1dac0108045016a 0x4a400e800f044a) (w 0x5e02b86490002 0x1ddc324806900bd 0x7c0088052803f 0x5c008c623079a)) (q (w 0xc409e40178c1e 0x5e00b801d001e 0x5c008c0110c1d 0x16435185fe802f) (w 0x10c32486370c1e 0x1be200ec057002e 0x6400e8001021a 0x5c007822500da))) (q (q (w 0x173411b85da8033 0x5e00b800f0032 0x18dc311804100ad 0x5c00840198c92) (w 0x17fc11685da8023 0x762808010802f 0xf200fc03b0071 0x4406c80290062)) (q (w 0x3c09e8001003a 0x59c0034021803a 0x89402383d50306 0x7400880d9001e) (w 0x7c00080290042 0x4f400e801101b2 0x5a003c00f003a 0x1c008800f0a02)))))) (q (q (q (q (q (w 0xe0c0698022800f 0x96434580990a2e 0x132007c01b000e 0x1c12c84d10616) (w 0x4628c85150336 0x400387f30031 0xa2c016800a802f 0x29404e401d8002)) (q (w 0x48c192801d0bfe 0x18641e686490d12 0x11ec3118159010a 0x1c3f98017021a) (w 0x58a00bc0010052 0x11242238287032e 0x5c34580990a5a 0x1c3f9862304b2))) (q (q (w 0xcc000801b0052 0x1c3f98623010a 0xcc06c40178002 0x1fcc3118085002e) (w 0x5e02b8001000e 0xae417180811161 0x6e00082490516 0x186431b843f0021)) (q (w 0x19400d80150c46 0x400b80070fe6 0x7ac19181248037 0xc2c0a284990942) (w 0x112436485db0bfe 0x1fcc31186190022 0x1c00d8035002a 0xa008c001002e)))) (q (q (q (w 0x834170805d020e 0xafc3a5819f0102 0x92414580d90cba 0x4402b40038002) (w 0xe00380170006 0x2008c2470001 0x18c00040158516 0x6e3b58000802f)) (q (w 0x200ec0510001 0x197400040098012 0x863b78000803f 0x2011c04f0001) (w 0xfc00040258e96 0xa60518000804f 0x1d92000c12f0001 0x44c42980e1062a))) (q (q (w 0x12c00e80290002 0x1c00a8011004e 0x1922000c68b098a 0x1c12c8001001a) (w 0x1140db40018006 0x4400e801b0a02 0x3641ea8003000e 0x36426880370c6e)) (q (w 0x199401140018002 0xaa000c001000e 0x14641f3819b070a 0xf3c21c800704b2) (w 0xaec0c58024801b 0x111c01785168023 0x1c12c85150892 0x3428a401b8d16))))) (q (q (q (w 0x2c00c400d8872 0x440008623001a 0x4311801b000e 0x188c00680d88017) (w 0x82000c0010016 0x2e00a88b1033e 0x3600080070172 0x2400280c901d1)) (q (w 0x4c01481df002e 0xafc008800b0e5a 0x3406c8015003e 0x60008003000e) (w 0x19c009872d0051 0xc00a801f057e 0x3c0068001000e 0xc700ae))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h50 h51 h52 h56 h58 h59 h61 h64 h110 h114 h120 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u51 Z2594 51)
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u96 := (R (R (R Z4098 u32 32) u56 56) u120 120)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1295 u58 58) u154 154),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z4074⟩,⟨(R (R Z525 u67 67) u107 107),Z1491,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z525 u67 67) u107 107)⟩,⟨Z746,Z1693,(R u123 (R u121 Z3038 121) 123),Z746⟩,⟨Z1035,(R u6 Z1921 6),Z3445,Z1035⟩⟩,⟨⟨(R u70 Z279 70),(R u123 Z1368 123),(R (R Z2299 u61 61) u173 173),Z4118⟩,⟨Z578,(R u96 Z1520 96),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z578⟩,⟨Z845,(R u43 Z1748 43),(R (R (R Z3209 u110 110) u122 122) u125 125),Z845⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),Z3611,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1406 96),Z2342,Z4160⟩,⟨(R Z627 u69 69),(R u96 Z1565 96),(R (R Z2751 u113 113) u125 125),(R Z627 u69 69)⟩,⟨(R u51 Z902 51),Z1839,(R u96 Z3303 96),(R u51 Z902 51)⟩,⟨(R u71 Z1139 71),(R (R Z2035 u8 8) u56 56),Z3866,(R u71 Z1139 71)⟩⟩,⟨⟨Z463,(R (R Z1450 u61 61) u157 157),(R u43 Z2395 43),Z463⟩,⟨(R u7 Z694 7),(R u96 Z1634 96),(R (R Z2805 u114 114) u120 120),(R u7 Z694 7)⟩,⟨Z982,Z1880,Z3376,Z982⟩,⟨(R u57 Z1220 57),Z2122,Z4047,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1319 u89 89) u122 122),Z2262,Z4079⟩,⟨Z530,(R Z1505 u32 32),Z2470,Z530⟩,⟨(R u96 Z775 96),(R u50 Z1705 50),(R u123 Z3084 123),(R u96 Z775 96)⟩,⟨Z1043,(R u70 Z1935 70),Z3472,Z1043⟩⟩,⟨⟨(R u71 Z311 71),Z1378,(R (R (R Z2325 u105 105) u110 110) u125 125),Z4132⟩,⟨Z599,Z1526,(R (R (R Z2696 u114 114) u115 115) u120 120),Z599⟩,⟨Z856,(R u51 (R u43 Z1763 43) 51),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z856⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),Z3661,(R u70 Z1099 70)⟩⟩,⟨⟨Z433,(R u96 Z1413 96),Z2348,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u6 Z644 6),Z1575,(R u50 Z2759 50),(R u6 Z644 6)⟩,⟨(R u51 Z916 51),Z1844,Z3317,(R u51 Z916 51)⟩,⟨(R u71 Z1148 71),(R (R Z2060 u72 72) u120 120),Z4017,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z472 u66 66),Z1462,Z2410,(R Z472 u66 66)⟩,⟨(R u7 Z703 7),(R u96 Z1638 96),(R u51 Z2823 51),(R u7 Z703 7)⟩,⟨Z990,Z1886,Z3384,Z990⟩,⟨(R u57 Z1229 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4052,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1328,Z2266,Z4087⟩,⟨Z557,(R u96 Z1511 96),(R Z2485 u110 110),Z557⟩,⟨Z792,Z1720,(R Z3104 u122 122),Z792⟩,⟨(R Z1053 u69 69),(R u70 Z1947 70),Z3517,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z370 1),Z1389,Z2330,Z4138⟩,⟨Z610,Z1549,(R (R (R Z2725 u49 49) u61 61) u181 181),Z610⟩,⟨Z872,Z1799,(R u123 Z3243 123),Z872⟩,⟨Z1105,(R u71 Z2000 71),Z3689,Z1105⟩⟩,⟨⟨(R Z442 u2 2),(R u96 Z1418 96),(R u43 Z2383 43),(R Z442 u2 2)⟩,⟨(R u6 Z651 6),(R u96 Z1616 96),(R u50 Z2770 50),(R u6 Z651 6)⟩,⟨Z929,Z1849,Z3321,Z929⟩,⟨(R u71 Z1155 71),(R u57 Z2072 57),Z4032,(R u71 Z1155 71)⟩⟩,⟨⟨(R u43 Z484 43),(R Z1478 u125 125),Z2418,(R u43 Z484 43)⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R (R Z2853 u115 115) u120 120),(R u71 Z721 71)⟩,⟨Z1001,Z1895,Z3390,Z1001⟩,⟨Z1269,(R (R (R Z2164 u105 105) u110 110) u122 122),Z4060,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1345 u59 59) u155 155),(R Z2274 u107 107),(R (R Z4109 u56 56) u120 120)⟩,⟨Z569,Z1516,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z569⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u114 114),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z821 65)⟩,⟨(R u6 Z1076 6),(R u7 Z1965 7),Z3586,(R u6 Z1076 6)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1396 u32 32),Z2335,Z4144⟩,⟨Z618,(R u96 Z1561 96),Z2742,Z618⟩,⟨(R (R Z894 u66 66) u114 114),Z1828,Z3293,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1126 7),Z2005,Z3756,(R u7 Z1126 7)⟩⟩,⟨⟨Z454,Z1428,(R u43 Z2389 43),Z454⟩,⟨(R u70 Z670 70),(R u96 Z1621 96),Z2788,(R u70 Z670 70)⟩,⟨Z951,(R Z1874 u5 5),Z3353,Z951⟩,⟨(R u96 Z1191 96),(R u57 (R u43 Z2080 43) 57),Z4040,(R u96 Z1191 96)⟩⟩,⟨⟨(R Z495 u3 3),Z1486,(R Z2433 u107 107),(R Z495 u3 3)⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),(R u57 Z2928 57),(R u71 Z729 71)⟩,⟨(R Z1027 u5 5),(R u6 Z1914 6),Z3425,(R Z1027 u5 5)⟩,⟨(R (R Z1291 u58 58) u154 154),(R u43 Z2188 43),Z4066,(R (R Z1291 u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1312,(R (R (R u43 Z2196 43) u59 59) u171 171),Z4075⟩,⟨(R (R Z526 u67 67) u107 107),Z1499,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z526 u67 67) u107 107)⟩,⟨Z752,(R u50 Z1696 50),(R u123 (R (R Z3050 u107 107) u115 115) 123),Z752⟩,⟨Z1037,(R u6 Z1923 6),Z3446,Z1037⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1369 u89 89),(R (R Z2302 u61 61) u173 173),(R (R Z4119 u56 56) u120 120)⟩,⟨Z579,(R u96 Z1522 96),Z2693,Z579⟩,⟨Z847,(R u51 Z1749 51),Z3211,Z847⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),Z3613,(R u70 Z1093 70)⟩⟩,⟨⟨Z421,(R u96 Z1407 96),Z2343,Z4161⟩,⟨(R Z628 u69 69),(R u96 Z1566 96),(R (R Z2752 u113 113) u125 125),(R Z628 u69 69)⟩,⟨(R u51 Z905 51),Z1840,(R u96 Z3306 96),(R u51 Z905 51)⟩,⟨(R u71 Z1142 71),Z2038,Z3868,(R u71 Z1142 71)⟩⟩,⟨⟨Z466,(R (R Z1451 u61 61) u157 157),Z2398,Z466⟩,⟨(R u7 Z695 7),(R u96 Z1635 96),Z2806,(R u7 Z695 7)⟩,⟨Z984,Z1881,Z3378,Z984⟩,⟨(R u57 Z1223 57),Z2124,Z4048,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1320 u89 89) u122 122),Z2263,Z4081⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1508 96),(R Z2482 u110 110),(R (R Z550 u44 44) u140 140)⟩,⟨(R u96 Z777 96),(R u50 Z1707 50),(R u123 Z3086 123),(R u96 Z777 96)⟩,⟨Z1045,(R u70 Z1938 70),Z3473,Z1045⟩⟩,⟨⟨(R u71 Z312 71),Z1379,(R (R Z2326 u110 110) u125 125),Z4135⟩,⟨(R Z601 u5 5),Z1532,Z2700,(R Z601 u5 5)⟩,⟨(R u50 Z858 50),Z1773,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u50 Z858 50)⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),Z3663,(R u70 Z1100 70)⟩⟩,⟨⟨Z434,(R u96 Z1414 96),Z2351,Z4165⟩,⟨(R u6 Z647 6),Z1576,(R u50 Z2760 50),(R u6 Z647 6)⟩,⟨(R Z919 u3 3),Z1845,Z3318,(R Z919 u3 3)⟩,⟨(R u71 Z1150 71),(R (R Z2061 u72 72) u120 120),Z4024,(R u71 Z1150 71)⟩⟩,⟨⟨Z474,Z1468,Z2411,Z474⟩,⟨(R u7 Z706 7),(R u96 Z1639 96),(R u51 Z2824 51),(R u7 Z706 7)⟩,⟨Z996,Z1889,Z3385,Z996⟩,⟨(R u57 Z1232 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4054,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨Z187,Z1334,Z2267,Z4088⟩,⟨Z560,Z1512,(R Z2487 u110 110),Z560⟩,⟨(R u1 Z798 1),Z1721,Z3158,(R u1 Z798 1)⟩,⟨(R u6 Z1063 6),(R u70 Z1950 70),Z3524,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z376 1),Z1390,Z2331,Z4139⟩,⟨Z612,Z1550,(R (R (R Z2726 u49 49) u61 61) u181 181),Z612⟩,⟨Z873,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u123 Z3255 123),Z873⟩,⟨Z1110,(R u71 Z2002 71),Z3696,Z1110⟩⟩,⟨⟨(R Z443 u2 2),(R u96 Z1419 96),Z2385,(R Z443 u2 2)⟩,⟨(R u6 Z653 6),(R u96 Z1617 96),(R u50 Z2771 50),(R u6 Z653 6)⟩,⟨(R (R Z947 u67 67) u115 115),Z1850,Z3325,(R (R Z947 u67 67) u115 115)⟩,⟨(R u71 Z1156 71),(R u57 Z2074 57),Z4033,(R u71 Z1156 71)⟩⟩,⟨⟨(R u43 Z487 43),(R (R Z1479 u89 89) u125 125),Z2422,(R u43 Z487 43)⟩,⟨(R u71 Z723 71),(R u1 Z1649 1),(R (R Z2854 u115 115) u120 120),(R u71 Z723 71)⟩,⟨Z1002,(R Z1900 u69 69),Z3415,Z1002⟩,⟨Z1274,(R (R (R Z2166 u105 105) u110 110) u122 122),Z4061,Z1274⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1346 u59 59) u155 155),Z2276,Z4111⟩,⟨Z574,Z1517,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z574⟩,⟨(R u65 Z824 65),(R (R Z1743 u66 66) u114 114),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u65 Z824 65)⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),Z3602,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z391 u137 137),(R u96 Z1402 96),Z2339,Z4145⟩,⟨Z619,(R u96 Z1562 96),(R (R Z2747 u113 113) u125 125),Z619⟩,⟨(R (R Z896 u66 66) u114 114),Z1831,(R u96 Z3294 96),(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),Z2011,Z3817,(R u7 Z1127 7)⟩⟩,⟨⟨Z457,Z1431,Z2390,Z457⟩,⟨(R u70 Z676 70),(R u96 Z1627 96),(R (R Z2800 u114 114) u120 120),(R u70 Z676 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1875 u5 5),Z3372,(R (R Z975 u52 52) u148 148)⟩,⟨(R u96 Z1194 96),(R u57 Z2081 57),(R (R Z4044 u56 56) u120 120),(R u96 Z1194 96)⟩⟩,⟨⟨Z501,Z1487,Z2435,Z501⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z730 71)⟩,⟨(R Z1028 u5 5),(R u6 Z1915 6),Z3427,(R Z1028 u5 5)⟩,⟨(R (R Z1292 u58 58) u154 154),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4068,(R (R Z1292 u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1317 u89 89) u122 122),Z2260,Z4076⟩,⟨Z527,Z1500,Z2467,Z527⟩,⟨(R (R Z760 u8 8) u32 32),(R u50 Z1699 50),Z3052,(R (R Z760 u8 8) u32 32)⟩,⟨Z1039,(R u6 Z1924 6),Z3469,Z1039⟩⟩,⟨⟨(R u7 Z295 7),Z1375,Z2317,Z4121⟩,⟨Z580,(R u96 Z1523 96),(R (R (R Z2694 u114 114) u115 115) u120 120),Z580⟩,⟨(R u50 Z849 50),(R u51 (R u43 Z1754 43) 51),Z3231,(R u50 Z849 50)⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),Z3635,(R u70 Z1095 70)⟩⟩,⟨⟨Z424,Z1409,Z2345,(R (R Z4162 u56 56) u120 120)⟩,⟨Z633,(R u96 Z1569 96),Z2753,Z633⟩,⟨(R u51 Z907 51),Z1841,(R u96 Z3309 96),(R u51 Z907 51)⟩,⟨(R u71 Z1144 71),Z2042,Z4015,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1453 u61 61) u157 157),(R u43 Z2399 43),(R Z468 u66 66)⟩,⟨(R u7 Z697 7),(R u96 Z1636 96),(R u51 Z2817 51),(R u7 Z697 7)⟩,⟨Z985,Z1883,Z3380,Z985⟩,⟨(R u57 Z1225 57),Z2126,Z4049,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1321 u122 122),Z2264,Z4082⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1509 96),(R Z2483 u110 110),(R (R Z553 u44 44) u140 140)⟩,⟨(R u96 Z784 96),(R u50 Z1710 50),(R u123 Z3087 123),(R u96 Z784 96)⟩,⟨Z1048,(R u70 Z1941 70),Z3475,Z1048⟩⟩,⟨⟨(R u71 Z313 71),Z1384,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z4136 u56 56) u120 120)⟩,⟨(R Z602 u5 5),Z1534,(R (R (R Z2721 u49 49) u61 61) u181 181),(R Z602 u5 5)⟩,⟨(R u50 Z860 50),(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u50 Z860 50)⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),Z3665,(R u70 Z1102 70)⟩⟩,⟨⟨Z437,Z1415,Z2353,Z4166⟩,⟨(R u6 Z648 6),Z1586,Z2761,(R u6 Z648 6)⟩,⟨Z925,Z1847,Z3319,Z925⟩,⟨(R u71 Z1152 71),(R u57 (R u43 Z2067 43) 57),(R (R Z4028 u56 56) u120 120),(R u71 Z1152 71)⟩⟩,⟨⟨(R u43 Z478 43),(R (R Z1476 u89 89) u125 125),Z2412,(R u43 Z478 43)⟩,⟨(R u71 Z714 71),Z1640,Z2846,(R u71 Z714 71)⟩,⟨Z998,Z1890,Z3386,Z998⟩,⟨(R u57 Z1234 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4055,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1336,Z2268,Z4105⟩,⟨Z565,Z1513,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z565⟩,⟨(R u1 Z804 1),Z1724,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z804 1)⟩,⟨(R u6 Z1067 6),(R Z1952 u110 110),Z3581,(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z377 1),Z1391,Z2332,Z4142⟩,⟨Z613,Z1552,Z2729,Z613⟩,⟨Z876,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u123 Z3256 123),Z876⟩,⟨(R u7 Z1116 7),(R u71 Z2003 71),Z3746,(R u7 Z1116 7)⟩⟩,⟨⟨Z450,(R u96 Z1420 96),(R u43 Z2387 43),Z450⟩,⟨(R u70 Z664 70),(R u96 Z1618 96),(R Z2777 u56 56),(R u70 Z664 70)⟩,⟨(R (R Z949 u67 67) u115 115),Z1851,Z3328,(R (R Z949 u67 67) u115 115)⟩,⟨Z1158,(R u57 (R u43 Z2076 43) 57),Z4034,Z1158⟩⟩,⟨⟨(R u43 Z490 43),(R (R Z1480 u89 89) u125 125),Z2424,(R u43 Z490 43)⟩,⟨(R u71 Z726 71),(R u1 Z1653 1),(R (R Z2855 u115 115) u120 120),(R u71 Z726 71)⟩,⟨Z1003,(R Z1901 u69 69),Z3417,Z1003⟩,⟨Z1275,(R (R Z2167 u105 105) u122 122),Z4062,Z1275⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1365,Z2283,Z4114⟩,⟨Z576,(R u96 Z1518 96),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z576⟩,⟨(R u65 Z830 65),(R (R Z1744 u66 66) u114 114),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z830 65)⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),Z3603,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1403,Z2340,Z4146⟩,⟨Z622,(R u96 Z1563 96),(R (R Z2748 u113 113) u125 125),Z622⟩,⟨(R (R Z897 u66 66) u114 114),Z1833,(R u96 Z3300 96),(R (R Z897 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),Z2022,Z3823,(R u7 Z1129 7)⟩⟩,⟨⟨Z459,Z1434,Z2392,Z459⟩,⟨Z686,(R u96 Z1628 96),(R (R Z2801 u114 114) u120 120),Z686⟩,⟨(R (R Z977 u52 52) u148 148),(R Z1876 u5 5),Z3373,(R (R Z977 u52 52) u148 148)⟩,⟨(R u96 Z1200 96),(R u57 Z2083 57),Z4045,(R u96 Z1200 96)⟩⟩,⟨⟨Z503,Z1488,(R (R (R Z2456 u44 44) u64 64) u176 176),Z503⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),(R u123 (R u121 Z3026 121) 123),(R u71 Z732 71)⟩,⟨Z1032,(R u6 Z1918 6),Z3441,Z1032⟩,⟨(R (R Z1293 u58 58) u154 154),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z4069,(R (R Z1293 u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1318 u89 89) u122 122),Z2261,Z4078⟩,⟨Z528,(R Z1502 u32 32),Z2468,Z528⟩,⟨(R u96 Z771 96),(R u50 Z1701 50),(R u123 Z3083 123),(R u96 Z771 96)⟩,⟨Z1041,(R u6 Z1925 6),Z3470,Z1041⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1377,(R (R (R Z2323 u105 105) u110 110) u125 125),Z4122⟩,⟨Z590,Z1525,(R (R (R Z2695 u114 114) u115 115) u120 120),Z590⟩,⟨(R u50 Z854 50),(R u51 (R u43 Z1760 43) 51),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u50 Z854 50)⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),Z3641,(R u70 Z1097 70)⟩⟩,⟨⟨Z431,(R u96 Z1412 96),Z2346,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u6 Z642 6),(R u96 Z1570 96),(R u50 Z2758 50),(R u6 Z642 6)⟩,⟨(R u51 Z913 51),Z1842,(R Z3311 u120 120),(R u51 Z913 51)⟩,⟨(R u71 Z1146 71),Z2048,Z4016,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z469 u66 66),Z1457,(R u43 Z2401 43),(R Z469 u66 66)⟩,⟨(R u7 Z700 7),(R u96 Z1637 96),Z2820,(R u7 Z700 7)⟩,⟨Z986,Z1884,Z3382,Z986⟩,⟨(R u57 Z1226 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z4051,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1322,Z2265,(R (R Z4086 u56 56) u120 120)⟩,⟨Z554,(R u96 Z1510 96),(R Z2484 u110 110),Z554⟩,⟨(R Z787 u72 72),(R Z1715 u2 2),Z3095,(R Z787 u72 72)⟩,⟨(R Z1051 u69 69),(R u70 Z1944 70),Z3501,(R Z1051 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1385,(R (R Z2328 u105 105) u125 125),Z4137⟩,⟨Z609,Z1547,(R (R (R Z2722 u49 49) u61 61) u181 181),Z609⟩,⟨(R u50 Z863 50),(R (R (R Z1798 u67 67) u107 107) u115 115),(R u123 Z3242 123),(R u50 Z863 50)⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),Z3670,(R u70 Z1103 70)⟩⟩,⟨⟨Z440,Z1416,Z2382,Z4167⟩,⟨(R u6 Z650 6),(R u96 Z1615 96),Z2762,(R u6 Z650 6)⟩,⟨Z926,Z1848,Z3320,Z926⟩,⟨(R u71 Z1153 71),(R u57 Z2070 57),Z4030,(R u71 Z1153 71)⟩⟩,⟨⟨(R u43 Z481 43),(R (R Z1477 u89 89) u125 125),Z2416,(R u43 Z481 43)⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),Z2847,(R u71 Z720 71)⟩,⟨Z1000,Z1892,Z3388,Z1000⟩,⟨(R u57 Z1235 57),Z2158,(R (R Z4059 u56 56) u120 120),(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1344 u59 59) u155 155),Z2269,Z4108⟩,⟨Z566,Z1514,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z566⟩,⟨(R (R Z814 u49 49) u145 145),Z1730,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z814 u49 49) u145 145)⟩,⟨(R u6 Z1074 6),Z1958,Z3582,(R u6 Z1074 6)⟩⟩,⟨⟨(R u1 Z382 1),Z1395,Z2333,(R (R Z4143 u56 56) u120 120)⟩,⟨Z616,(R Z1555 u32 32),Z2736,Z616⟩,⟨Z882,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z3261 u125 125),Z882⟩,⟨(R u7 Z1124 7),(R u71 Z2004 71),Z3749,(R u7 Z1124 7)⟩⟩,⟨⟨Z451,Z1421,(R u43 Z2388 43),Z451⟩,⟨(R u70 Z667 70),(R u96 Z1619 96),Z2787,(R u70 Z667 70)⟩,⟨(R (R Z950 u67 67) u115 115),Z1852,Z3351,(R (R Z950 u67 67) u115 115)⟩,⟨Z1190,(R u57 (R u43 Z2078 43) 57),Z4039,Z1190⟩⟩,⟨⟨(R u43 Z493 43),Z1481,(R Z2430 u107 107),(R u43 Z493 43)⟩,⟨(R u71 Z727 71),(R (R Z1661 u49 49) u161 161),(R (R Z2857 u115 115) u120 120),(R u71 Z727 71)⟩,⟨Z1004,Z1905,Z3422,Z1004⟩,⟨Z1277,(R (R (R Z2168 u105 105) u110 110) u122 122),Z4063,Z1277⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z1366 123),(R (R Z2297 u61 61) u173 173),Z4115⟩,⟨Z577,(R u96 Z1519 96),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z577⟩,⟨(R (R Z840 u89 89) u113 113),Z1746,(R (R Z3208 u110 110) u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),Z3610,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1404,Z2341,(R (R Z4158 u56 56) u120 120)⟩,⟨Z625,(R u96 Z1564 96),(R Z2750 u125 125),Z625⟩,⟨Z898,Z1837,Z3302,Z898⟩,⟨(R u7 Z1130 7),(R (R Z2034 u8 8) u56 56),Z3854,(R u7 Z1130 7)⟩⟩,⟨⟨Z460,Z1440,(R u43 Z2394 43),Z460⟩,⟨(R u7 Z691 7),(R u96 Z1629 96),(R (R Z2802 u114 114) u120 120),(R u7 Z691 7)⟩,⟨Z978,Z1879,Z3375,Z978⟩,⟨(R (R Z1212 u72 72) u120 120),Z2117,Z4046,(R (R Z1212 u72 72) u120 120)⟩⟩,⟨⟨Z506,Z1490,(R (R (R Z2458 u44 44) u64 64) u176 176),Z506⟩,⟨Z739,(R (R Z1687 u105 105) u113 113),(R u123 (R u121 Z3029 121) 123),Z739⟩,⟨Z1034,(R u6 Z1920 6),Z3443,Z1034⟩,⟨(R (R Z1294 u58 58) u154 154),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R Z4073 u56 56) u120 120),(R (R Z1294 u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
