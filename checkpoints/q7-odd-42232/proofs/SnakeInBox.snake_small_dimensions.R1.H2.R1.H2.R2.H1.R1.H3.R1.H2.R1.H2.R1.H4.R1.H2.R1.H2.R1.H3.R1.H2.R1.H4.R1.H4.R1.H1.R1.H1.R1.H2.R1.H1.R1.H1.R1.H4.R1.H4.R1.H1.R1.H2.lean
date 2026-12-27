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
private def s2464624 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1089553) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 105015911309471) (lf 8523604047)) (node (node (lf 927837191354318982) (lf 12482723857) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 1646665) (lf 129758144315562)) (node (node (lf 819742003734659206) (lf 138550679928886) (lf 819742003734659206) (lf 819742003734659206)) (lf 270246767524872212) (lf 5436465223) (lf 141303956185305)) (node (lf 2080595991) (lf 34638576115739) (lf 6308904982) (lf 3211535))) (node (node (node (lf 303109) (lf 14228168788) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 106115557171377) (lf 53332690051105)) (node (node (lf 5570224147) (lf 16912449553) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 119311039013001) (lf 8389501005)) (node (node (lf 119309428007049) (lf 16644571256) (lf 119309428007049) (lf 119309428007049)) (lf 279253966913945638) (lf 16040714439) (lf 69826438225983)) (node (lf 8191210140627843104918) (lf 68723570860085) (lf 1117015867454455960) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 10201653272) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 5570617411) (lf 1013431976446263456)) (node (node (lf 83417800140907063963435012) (lf 139648178307096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 113813212455107) (lf 8523735119)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 941365585509941392) (lf 141304359002337)) (node (lf 8265006124671624773776) (lf 139100906021021) (lf 53332555816989) (lf 3178813))) (node (node (node (lf 1286277) (lf 15033491552) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 112713432342723) (lf 16644907208)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 5436448837) (lf 7382859824)) (node (lf 4093911069) (lf 136902151184565) (lf 50583239802948) (lf 3219847)) (node (lf 2751766563) (lf 69823216705583) (lf 105181121531399715324264476) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 11275378728) (lf 1335429) (lf 1335429)) (lf 3154436131) (lf 7084410014100092207262) (lf 123710025195679)) (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 15906250925) (lf 40136872591368) (lf 8389501035)) (node (node (lf 252219172996694036) (lf 116560715481146) (lf 252219172996694036) (lf 252219172996694036)) (lf 103366442524836) (lf 6375989323) (lf 8389492796)) (node (lf 6375596055) (lf 270248416591036442) (lf 136904298930389) (lf 3326223))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 26940786647049) (lf 141300197728417) (lf 53332622934048)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 4058562945784431853606) (lf 7969930299079227113608) (lf 138554371817676)) (node (node (lf 7969822186296669536392) (lf 119860189937736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253416822489110) (lf 53331750412365) (lf 69826371108926)) (node (lf 53328528777241) (lf 68723570810909) (lf 423388948615282714) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 12080701492) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 13624729795) (lf 1153045214162190496)) (node (node (lf 117108257235091) (lf 12886278184) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 129206375243971) (lf 7449960495)) (node (node (lf 120409073901723) (lf 139652607492186) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 6107603027) (lf 141304224751841)) (node (lf 2617548835) (lf 139101174472877) (lf 68725718605901) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 16644104312) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703019) (lf 918844288368394372) (lf 1925227)) (node (node (lf 3691192343) (lf 128654940913716) (lf 3691192343) (lf 3691192343)) (lf 1482805) (lf 7315497029) (lf 671794)) (node (lf 6241624093) (lf 106115288604825) (lf 119311307415701) (lf 3350935)) (node (lf 3020234789) (lf 11732412989545260630046) (lf 69825498701915) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 12214902838) (lf 1597575) (lf 1597575)) (lf 96218610196643) (lf 106115691421873) (lf 140202699612319)) (node (node (lf 1450129) (lf 14630469649) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 128107132035271) (lf 7315742765)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 7449862223) (lf 68726725247036)) (node (lf 12819112095) (lf 105015911211163) (lf 136903762026649) (lf 3277079))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 9445602264933595545760) (lf 141302345490649)) (node (node (lf 46730922074131) (lf 12886147096) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 32437539397651) (lf 138551887888456) (lf 32437539397651) (lf 32437539397651)) (lf 12282290327) (lf 5436448841) (lf 141304358887647)) (node (lf 106113677910169) (lf 106115557187765) (lf 14899962058) (lf 3195179))) (node (node (node (lf 368645) (lf 1572871) (lf 368645) (lf 368645)) (lf 102816082665643) (lf 46734412128323) (lf 557092)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 981886983952629915) (lf 139653010145376) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 680003) (lf 1157564759124410592)) (node (lf 3422871587) (lf 7084401006900703232156) (lf 53332555767837) (lf 3227973))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 4899528771) (lf 495455339819909162)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 13758980293) (lf 17047683254)) (node (lf 10805813397) (lf 9150449853405433594024) (lf 118761551593620) (lf 3326217)) (node (lf 95119098552483) (lf 106115691405471) (lf 6510338079) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 1572997) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 106115691389089) (lf 1144037465621381278)) (node (node (lf 1812111379) (lf 15704342545) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 128107668906181) (lf 893005)) (node (node (lf 101715631349909) (lf 14228652116) (lf 101715631349909) (lf 101715631349909)) (lf 34638307680295) (lf 13893198023) (lf 17181941948)) (node (lf 14966579355) (lf 104466155389082) (lf 136903761928345) (lf 3277083))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 4765294659) (lf 141302345441489)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 12175256455500821782594) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 128657088397396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 114912858317001) (lf 17114587327)) (node (lf 123708011454621) (lf 103916399665325) (lf 122060489179290) (lf 3244337))) (node (node (node (lf 9887797121271134814212) (lf 14228185172) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 5167980613) (lf 901158)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 1679437) (lf 131407344681134)) (node (node (lf 1946378261) (lf 138555109113976) (lf 1946378261) (lf 1946378261)) (lf 136902151184567) (lf 1744981) (lf 1157563659344150720)) (node (lf 11476983971) (lf 1564735) (lf 68725718556701) (lf 3195211))) (node (node (node (lf 1695879) (lf 12080021521) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 647239) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 119858981978166) (lf 100615985488019) (lf 100615985488019)) (lf 270246767524986916) (lf 15906480325) (lf 17249018041)) (node (lf 1302559) (lf 1531963) (lf 6376022039) (lf 3260685)) (node (lf 774711505958748292) (lf 140200686117047) (lf 8523604059) (lf 1105925))))) (node (node (node (node (node (lf 548899) (lf 1187973) (lf 548899) (lf 548899)) (lf 2751782947) (lf 140200551866551) (lf 8523603999)) (node (node (lf 1187857) (lf 12483436602) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 44535120453701) (lf 130857655943338)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 6376005711) (lf 1153058409375531192)) (node (lf 4228112411) (lf 279256166205636650) (lf 5503500310) (lf 3244303))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 22542605918217) (lf 141300197728441) (lf 53332689952801)) (node (node (lf 3025491222364862709779) (lf 16912621692) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 128107132035209) (lf 8389500973)) (node (node (lf 6789122479188201341064) (lf 16913006716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945622) (lf 16040845519) (lf 8523726942)) (node (lf 1318945) (lf 68723570860077) (lf 1794139) (lf 3195173))) (node (node (node (lf 79790579942186610048679940) (lf 11274616839) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 369335856072785987) (lf 1153045214564909216)) (node (node (lf 83418980732527781374738436) (lf 98967321215016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 120410416455883) (lf 8523735087)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 1008921229322190992) (lf 141304359002305)) (node (lf 8265006124671624741008) (lf 106115557138605) (lf 51133398294605) (lf 3277117))) (node (node (node (lf 1417373) (lf 15704342535) (lf 1417373) (lf 1417373)) (lf 837765199746654370) (lf 117111478853827) (lf 16644907176)) (node (node (lf 1677910035) (lf 116560312827956) (lf 1677910035) (lf 1677910035)) (lf 3691405331) (lf 6241787981) (lf 7382630448)) (node (lf 6241394717) (lf 101716973658265) (lf 50583239802900) (lf 3227907)) (node (lf 3020202019) (lf 69823216705567) (lf 1826911) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 12080021509) (lf 1597573) (lf 1597573)) (lf 3691307043) (lf 9371810785588751483038) (lf 140202833862863)) (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 12684992677) (lf 43985364631560) (lf 7315742797)) (node (node (lf 252215324504653832) (lf 119859250413626) (lf 252215324504653832) (lf 252215324504653832)) (lf 103366442524820) (lf 7449731147) (lf 8389361724)) (node (lf 6375858207) (lf 279255615845777434) (lf 123709622493337) (lf 3277077))) (node (node (node (lf 1613957) (lf 15704342533) (lf 1613957) (lf 1613957)) (lf 252224121671548936) (lf 141300197630113) (lf 53332622835744)) (node (node (lf 84672462880915) (lf 98966247473176) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 8560226109437932765320) (lf 138554371817644)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 5436465225) (lf 17249067247)) (node (lf 10625473221738958618640) (lf 11658617006051033448476) (lf 414381199000682522) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 12214919222) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831877675) (lf 111063963566275) (lf 7315431461)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 129207314784459) (lf 69826438324303)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (lf 11511025036863824265240) (lf 5704933443) (lf 141304224751809)) (node (lf 2885984291) (lf 139101174472861) (lf 68725718605853) (lf 3350935))) (node (node (node (lf 647199) (lf 16912449543) (lf 647199) (lf 647199)) (lf 3020251173) (lf 954873085387358340) (lf 61030211084331)) (node (node (lf 2080563219) (lf 136351522422836) (lf 2080563219) (lf 2080563219)) (lf 31339638579237) (lf 7315628109) (lf 2089209)) (node (lf 10805813403) (lf 136902151184553) (lf 14497259716) (lf 3178761)) (node (lf 3557105701) (lf 11732696719070832476190) (lf 53332690034719) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 106115691421857) (lf 1144037465621479630)) (node (node (lf 1712273) (lf 14630920282) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 128107668906183) (lf 68726792478797)) (node (node (lf 119307280507029) (lf 138550948364346) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 14027448523) (lf 141304224653501)) (node (lf 14966595743) (lf 104466222637226) (lf 136904298930377) (lf 3162395))) (node (node (node (lf 319495) (lf 16912449541) (lf 319495) (lf 319495)) (lf 101716705222823) (lf 9445602264933595480224) (lf 123710025179297)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 1663051) (lf 909419)) (node (node (lf 50031738724379) (lf 139651399532616) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 6510223437) (lf 141304358756543)) (node (lf 123708011454623) (lf 106115557187757) (lf 14899962010) (lf 3309867))) (node (node (node (lf 368669) (lf 1572999) (lf 368669) (lf 368669)) (lf 129204361732267) (lf 5167947843) (lf 7248314404)) (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912544912) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 981886983818403986) (lf 136355146301546) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297269) (lf 679955) (lf 1157564759124410560)) (node (lf 3422904355) (lf 9298023808194401632412) (lf 68725987057741) (lf 3293509))) (node (node (node (lf 1695889) (lf 10201735192) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 5302198343) (lf 59380809154602)) (node (node (lf 87421443301523) (lf 12886392886) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 15906480331) (lf 2039929)) (node (lf 12684894365) (lf 9150449853405433594008) (lf 14295793812) (lf 3178765)) (node (lf 99517145063587) (lf 140200686117051) (lf 69825498701903) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 13422362629) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 141300197744825) (lf 1144036915530023070)) (node (node (lf 3422724115) (lf 15704662122) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 119310502109321) (lf 892973)) (node (node (lf 119307817394325) (lf 14631305306) (lf 119307817394325) (lf 119307817394325)) (lf 34638307680279) (lf 14966972619) (lf 140754468831420)) (node (lf 12819095703) (lf 1548349) (lf 1117015867454554312) (lf 3178785))) (node (node (node (lf 1368199) (lf 1187847) (lf 1368199) (lf 1368199)) (lf 128104984289445) (lf 5033730115) (lf 141302345441441)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 12175328513094859710530) (lf 1040495)) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 123709085573325) (lf 140203773386943)) (node (lf 123708011454617) (lf 103916399665309) (lf 53332555817045) (lf 3309873))) (node (node (node (lf 1286289) (lf 14630469639) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 5704851525) (lf 573478)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 5167996997) (lf 139654017433774)) (node (node (lf 4093878299) (lf 139654620758136) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 51132995625029) (lf 3162371)) (node (lf 93469629776035) (lf 34638576148527) (lf 105180088500219139439820828) (lf 3244363))) (node (node (node (lf 1433759) (lf 12080783412) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 113812943986883) (lf 130857723322570)) (node (node (lf 711652314142883974) (lf 123157516910646) (lf 711652314142883974) (lf 711652314142883974)) (lf 270246767524986900) (lf 1062963875027697860) (lf 16712016089)) (node (lf 2214846487) (lf 34638710399003) (lf 5570617367) (lf 3293453)) (node (lf 810742502000967812) (lf 140200686117039) (lf 6376087583) (lf 1089543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201636888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154452519) (lf 140200551866543) (lf 123710025195727)) (node (node (lf 139273) (lf 1572881) (lf 139273) (lf 139273)) (lf 11879686309) (lf 44535120437257) (lf 1941613)) (node (node (lf 18143619768341) (lf 12886425658) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 7449747535) (lf 2072701)) (node (lf 6375596059) (lf 279256166205636634) (lf 6308806678) (lf 3260687))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 106115557105825) (lf 53332555735073)) (node (node (lf 10134659219) (lf 17046683665) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 128107668906121) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 17047224446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252231819058266134) (lf 8781650092566125297862) (lf 8523726910)) (node (lf 53328528793629) (lf 68723570860061) (lf 52233044189211) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 11275395112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 13356277955) (lf 1153045214564843680)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 129206509478091) (lf 8523735147)) (node (node (lf 102815008776339) (lf 136354072559706) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1008921229322158224) (lf 141304358969537)) (node (lf 8265006124671490523280) (lf 106115557138589) (lf 68725718605909) (lf 3309885))) (node (node (node (lf 1679517) (lf 15704580202) (lf 1679517) (lf 1679517)) (lf 1053937981860438178) (lf 117111747289283) (lf 15638003880)) (node (node (lf 30238650343447) (lf 119858847760436) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 7315529805) (lf 7248412720)) (node (lf 4093878293) (lf 136901614280873) (lf 46734747664404) (lf 3318163)) (node (lf 3557072931) (lf 69823216672815) (lf 6510338139) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 12080685108) (lf 1204359) (lf 1204359)) (lf 3691372583) (lf 9371810785588483047582) (lf 140202833862815)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 43985364615176) (lf 8389501035)) (node (node (lf 252219172996694024) (lf 123157785346106) (lf 252219172996694024) (lf 252219172996694024)) (lf 101167217803412) (lf 6375989319) (lf 68726725247036)) (node (lf 10805829787) (lf 105016045559963) (lf 136903762026697) (lf 3162391))) (node (node (node (lf 1105927) (lf 15704563818) (lf 1105927) (lf 1105927)) (lf 252227970163572744) (lf 7121298999747529801888) (lf 53332488618016)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 8560262138234951729288) (lf 130307833036972)) (node (node (lf 7969822190145161560200) (lf 128656283091016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819292327) (lf 6510223439) (lf 17249067231)) (node (lf 10625756950164884652048) (lf 11658900734477227884572) (lf 423388398255423514) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 12482723847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994520702001000833058) (lf 1613893) (lf 884804)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 120410416439491) (lf 8523735119)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 5704933395) (lf 141304224555201)) (node (lf 3422855203) (lf 139100905971885) (lf 53332555767885) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009387) (lf 954875284410613892) (lf 60480388161610)) (node (node (lf 3691175955) (lf 138550545711156) (lf 3691175955) (lf 3691175955)) (lf 31339638579221) (lf 3984911095072614334532) (lf 2039991)) (node (lf 10537361557) (lf 136902151184537) (lf 118761551593620) (lf 3211529)) (node (lf 3557138469) (lf 106115691405495) (lf 6510338127) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 141300197744829) (lf 1008928926708908190)) (node (node (lf 1204243) (lf 15033171985) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 119310502125705) (lf 68726792478765)) (node (node (lf 119307817394327) (lf 139650460008506) (lf 119307817394327) (lf 119307817394327)) (lf 31339772796951) (lf 14966989007) (lf 17181941996)) (node (lf 10671579287) (lf 104466222637210) (lf 123709622395033) (lf 3195163))) (node (node (node (lf 581639) (lf 16912523388) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 9445602264933327044768) (lf 123710025113761)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 58829979639883) (lf 8523735147)) (node (node (lf 50031738707987) (lf 119860995244116) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 6510223433) (lf 17114718431)) (node (lf 106113677893785) (lf 106115557187741) (lf 122060489179290) (lf 3178801))) (node (node (node (lf 630813) (lf 13422878792) (lf 630813) (lf 630813)) (lf 102815948431523) (lf 5704818755) (lf 7449665575)) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 864788446912512144) (lf 1053955576194228418) (lf 139654017663182)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 6107586627) (lf 1157564759124213952)) (node (lf 11208532131) (lf 9298010295745849426076) (lf 68725987057693) (lf 3342661))) (node (node (node (lf 1302663) (lf 11274616849) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 598087) (lf 131407546245323)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286629) (lf 14027432133) (lf 17249018089)) (node (lf 12684861589) (lf 9150418326558640242840) (lf 118761551593620) (lf 3195149)) (node (lf 99517413499043) (lf 106115691372719) (lf 69825498701855) (lf 3187075)))) (node (node (node (node (lf 73733) (lf 13422862408) (lf 73733) (lf 73733)) (lf 819750800901554310) (lf 106115691323553) (lf 1843297)) (node (node (lf 1812127763) (lf 16643981329) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 128106595131529) (lf 8389501005)) (node (node (lf 119307280490633) (lf 15033958496) (lf 119307280490633) (lf 119307280490633)) (lf 30239992635415) (lf 16040714443) (lf 16980476092)) (node (lf 14966579351) (lf 33539064504365) (lf 1117015867454554264) (lf 3211553))) (node (node (node (lf 1630343) (lf 1105937) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 5570601027) (lf 141302345375905)) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 12175328519692063703115) (lf 909391)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 123709085573321) (lf 1153061708313116862)) (node (lf 7084274890716363292816) (lf 139100906021045) (lf 53332555817037) (lf 3326257))) (node (node (node (lf 1417361) (lf 14630838362) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 5704884293) (lf 7382548518)) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 6241755211) (lf 7449976913)) (node (node (lf 6241361947) (lf 139654889193596) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 51132995624981) (lf 3187075)) (node (lf 1351717) (lf 34638576148511) (lf 105181121531399715726983196) (lf 3293515))) (node (node (node (lf 1695903) (lf 12214255633) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 113263121064070) (lf 130857723322538)) (node (node (lf 819738705199775878) (lf 128655075131446) (lf 819738705199775878) (lf 819738705199775878)) (lf 252230719546621972) (lf 1695823) (lf 16712016057)) (node (lf 4228128799) (lf 33539064487963) (lf 6375923735) (lf 3326221)) (node (lf 810742502202318980) (lf 140200686117023) (lf 69825364451407) (lf 1106053))))) (node (node (node (node (node (lf 1204357) (lf 11274616837) (lf 1204357) (lf 1204357)) (lf 3691323431) (lf 140200551866527) (lf 140202833862875)) (node (node (lf 270353) (lf 1573009) (lf 270353) (lf 270353)) (lf 12685025453) (lf 43985364631620) (lf 893035)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 5302214727) (lf 8389492828)) (node (lf 4228112407) (lf 279256166205571098) (lf 123709622493385) (lf 3293455))) (node (node (node (lf 1220741) (lf 15033171973) (lf 1220741) (lf 1220741)) (lf 31339370061861) (lf 141300197728433) (lf 53332622934096)) (node (node (lf 10403094675) (lf 17046839422) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 116561655005256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913847318) (lf 1712209) (lf 8523595838)) (node (lf 53328528793625) (lf 68723570810925) (lf 423388948615282762) (lf 3309861))) (node (node (node (lf 79791760605864921497911300) (lf 12080021511) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 13624713411) (lf 9445746397715736690848)) (node (node (lf 99516071190675) (lf 102265856147496) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 120410282221763) (lf 7449960527)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 696403) (lf 141304358772929)) (node (lf 1335331) (lf 139101174472885) (lf 51133398294557) (lf 3277119))) (node (node (node (lf 1679533) (lf 16643981319) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 117111747322053) (lf 136355079848104)) (node (node (lf 2080579607) (lf 123157382692916) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 6241755205) (lf 679987)) (node (lf 6241361941) (lf 136901614280857) (lf 50583239688212) (lf 3326211)) (node (lf 29140078370853) (lf 69823216672799) (lf 53332690034767) (lf 3195229)))) (node (node (node (node (lf 1335431) (lf 12214255621) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 128106595147973) (lf 7315742797)) (node (node (lf 252219172996677640) (lf 128655343566906) (lf 252219172996677640) (lf 252219172996677640)) (lf 103366241058964) (lf 7449731143) (lf 68726725247036)) (node (lf 10805829783) (lf 103916399583387) (lf 119311307448473) (lf 3227927))) (node (node (node (lf 73735) (lf 16643981317) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 9445602264933595545776) (lf 123710025179345)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 8560262142083443769480) (lf 138554371571884)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 53331750395977) (lf 17249067199)) (node (lf 123705863954589) (lf 11658900734476825231388) (lf 122610245001371) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736874783114616866) (lf 4899512387) (lf 884772)) (node (node (lf 117110136283283) (lf 119858042454056) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 129206509461699) (lf 8523735087)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 745555) (lf 141303956119745)) (node (lf 2886000675) (lf 139100905971869) (lf 68725987057749) (lf 3195205))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 1630279) (lf 60480388161578)) (node (node (lf 3691241495) (lf 139650057355316) (lf 3691241495) (lf 3691241495)) (lf 33538661834789) (lf 14027432139) (lf 2089143)) (node (lf 12684861595) (lf 136901614182553) (lf 14497259668) (lf 3227913)) (node (lf 88253503491431971867082756) (lf 106115691405487) (lf 8523620447) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 1572869) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 106115691389105) (lf 1144037465621479582)) (node (node (lf 1543675923) (lf 15033573472) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 128107132035269) (lf 1024109)) (node (node (lf 88520954912905) (lf 13423345736) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930791) (lf 16040730831) (lf 140754468831420)) (node (lf 12819095707) (lf 103366643761306) (lf 136904298930329) (lf 3244315))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 9445602263833815416992) (lf 141302345490593)) (node (node (lf 46732801122323) (lf 119856968712216) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 58829979607107) (lf 7449960527)) (node (node (lf 10404224882845128286226) (lf 123159530176596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 101553310987325458780586000) (lf 17114718399)) (node (lf 123705863938201) (lf 139101174472891) (lf 14698496154) (lf 3211569))) (node (node (node (lf 630829) (lf 14227767303) (lf 630829) (lf 630829)) (lf 129204227498147) (lf 46734412161093) (lf 901190)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 1053962173398212802) (lf 139654017663150)) (node (node (lf 2214830107) (lf 139653681234026) (lf 2214830107) (lf 2214830107)) (lf 106115288719513) (lf 6107586579) (lf 1157564758855778496)) (node (lf 11476967587) (lf 9298023808193998979228) (lf 68725718556749) (lf 3162443))) (node (node (node (lf 1433735) (lf 11275477032) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 581699) (lf 130307900137643)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 15906513101) (lf 17249018073)) (node (lf 846764701413228692) (lf 9150449853405433495704) (lf 6376022087) (lf 3244301)) (node (lf 99517413531813) (lf 106115691372703) (lf 6376087631) (lf 3219847)))) (node (node (node (node (lf 172037) (lf 14227767301) (lf 172037) (lf 172037)) (lf 1384489) (lf 141300197744801) (lf 53332690051153)) (node (node (lf 3422740499) (lf 16644186232) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 128107668971721) (lf 8389500973)) (node (node (lf 119309428007061) (lf 15705047146) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 14966972615) (lf 2089087)) (node (lf 14966841503) (lf 33539064504349) (lf 1117012018828214424) (lf 3277089))) (node (node (node (lf 1122313) (lf 1187975) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 5033746499) (lf 1153045214564909264)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 12175328519692063694914) (lf 909359)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 123709085556937) (lf 141304359002361)) (node (lf 8264866511433774596240) (lf 139100906021037) (lf 68725987057755) (lf 3309881))) (node (node (node (lf 1679505) (lf 15033171975) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 97926090784102505085681668) (lf 136904835670185)) (node (node (lf 1237015) (lf 12886376500) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 7315497035) (lf 7382859856)) (node (lf 2214830101) (lf 106115288703129) (lf 46734814781461) (lf 3195139)) (node (lf 29139809902627) (lf 69823216705591) (lf 105181121531399715726917660) (lf 3342667))) (node (node (node (lf 1695919) (lf 12215001142) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 113263053914246) (lf 1071986469458493610)) (node (node (lf 819742003801809030) (lf 136351656640566) (lf 819742003801809030) (lf 819742003801809030)) (lf 270245118056103956) (lf 5436465227) (lf 16711884985)) (node (lf 6375612447) (lf 34638576115755) (lf 6308905030) (lf 3162383)) (node (lf 1368103) (lf 105015911309487) (lf 69825364451359) (lf 1187845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e479833b11bd 0x4aa4b0c0d50ae1 0x111c33d496386b6 0x259e3c0806c92cb) (w 0x1fdc3c049698ec2 0x25ae002806d0ebe 0x112a4b6c20b041a 0xf7c392496f899a)) (q (w 0x25ce1d8839492e3 0x25d6268860f0b61 0x25de35386a500d1 0x1f5c4bcc7f50fc1) (w 0x25f64bc87ae92f7 0x193a4bcc9790efd 0x1fd43b9497f83ba 0x144c0c0590eb6))) (q (q (w 0x261626986809307 0x19624c3c75b0009 0x1d843ba49898d66 0x1e044c6c0591317) (w 0x26460a18976931f 0x1a24c9c2b903b5 0x19f4341828f09e6 0x265e1e08976932b)) (q (w 0x260600281ed1301 0x2666308860f0101 0xc8a4cdc2070641 0x52c2d9499d81d2) (w 0xe540cf85b2933f 0x3bc076896c9343 0x269627987149347 0x624d3c4f30b6d)))) (q (q (q (w 0x19b24d4c4d304c2 0x77418749ab8d1a 0x26b62b28651015a 0x1a0a4d7c6870cdd) (w 0xa5412649b184c2 0x1a7434f8058852b 0x26d622d86509367 0x26de16c83a105f1)) (q (w 0x15924dcc3c7086d 0xd344dc49bb8a92 0x26fe23c857e937b 0x12224e0c54f0bee) (w 0x144432b49c388ea 0xbf24e2c4790afe 0x1c524e3c021003e 0x1fcc3d549c98e86))) (q (q (w 0x8c01086508f57 0x27362df870a9397 0x1a24e7c6bb0e49 0x17a439349d18792) (w 0x27561f9897293a7 0x26ea4ebc5e30e4d 0x15aa4ddc023003e 0x13442dc49d988ca)) (q (w 0x27762a3856493b7 0xe524efc023003e 0x1b0439149e1877a 0x15fc287872293c7) (w 0x279e1db839493cb 0x1c9a4f4c4c10895 0x1a5c32749eb8bde 0x1e563fb879493db))))) (q (q (q (q (w 0x27be03681390f02 0x27c639385110e49 0x15aa3c9c7f50f25 0x178c39149f388ce) (w 0x27de282872293eb 0x2024fcc46f0cad 0x1aec32c49fb8572 0x27fe4ef881e93fb)) (q (w 0x1c62500c6bb0cad 0x52c1cc4a03878e 0x281e2f1862a940b 0xbf2504c5350919) (w 0x1a5c3834a0b85ae 0x283e3738564941b 0x28462a785e50b51 0x27aa509c5350c55))) (q (q (w 0x1da43c44a1587b2 0xec4184476980da 0x8c00e8a088f13 0x285e166842c9413) (w 0x282a4fbc50313ed 0x1c22505c021003e 0x11d432b4a198d2e 0x1e143f887c69437)) (q (w 0x287603683e90f8f 0x87250fc1a30255 0x744e14a218566 0xf7c4f549c38046) (w 0x28962f286289447 0x282a513c6b10e45 0xf1c1854a0b8676 0xda40dd812a9453)))) (q (q (q (w 0xd0c020810e9457 0x27461e589d0945b 0x28be22384f108d9 0x19323ebc7f50fad) (w 0x1a243834a3188b6 0x28d605e82fa9467 0x28de43f83f90869 0x261a51cc4750afd)) (q (w 0xf641c949878eba 0x25a64b487749477 0x158a51ec5cf0e0d 0x29062a38a3f817a) (w 0x162521c3f30865 0x1a1c5184a458ee6 0x2926342864e948f 0x25b2525c1ff0cb1))) (q (q (w 0x1ffc04180e101ca 0xef438c4a4d9076 0x294605e89dc949f 0x221a529c0b905f5) (w 0x244047833b146e 0x20c3db82c694ab 0x5a42b14a57852e 0xb7405a854d05f6)) (q (w 0x1f3c002805908be 0x295c3b0875f0eea 0x1384241823d066a 0x1b7c37081ff0872) (w 0x23404186590cae 0x87c41d87ff0122 0x1f3e29a86de816b 0x11c22f80b10215)))))) (q (q (q (q (q (w 0x1d6c3b687d3000a 0x1d743b08765149a 0x1e8c3d3887310fe 0x7bc1b1834f0f42) (w 0x8f405a833510f6 0x1384241850104e2 0x1b840ff81c90872 0x193432c86570dbe)) (q (w 0x1ffc048808d0106 0x1acc10f81dd1076 0xc9205ac89b0d0e 0x3a42c1476181d2) (w 0x1e9e4c7806c8ecb 0x19323afc7f70ebd 0xb5c3b047d38d0e 0xcf4074810c931f))) (q (q (w 0x2934376887e949b 0x1dcc02c81a910e6 0x154c002875b0eba 0x225c41d87ff0106) (w 0x29362c888730b12 0x295e384839b0611 0x1ba252cc361110d 0xef44418a5b85be)) (q (w 0x295c18488a314bb 0x2934376887f14b2 0x21ec0f081e903ba 0x113c22c864b03d6) (w 0x223c2c888730082 0x293605a887708b6 0x20c05880bb1305 0x1ba252cc83b0ffe)))) (q (q (q (w 0xc341a9887f05c6 0x1d6c002809501b6 0x174402c87730eba 0x11542a38a590ac6) (w 0x223c44b887308ba 0x222c2c685930b32 0x20c02d8803149a 0x7a40ee883b0ffe)) (q (w 0x21dc0f5887b03c2 0x1a343844353816a 0xc3252fc8a3149b 0x29862a38565015a) (w 0x2962531c7d31135 0xd4c5314a658a96 0x15843478a6486a7 0x1932531c64d0ace))) (q (q (w 0x299e3478a6588ba 0x260a534c3c7110d 0x15942e8854b0a9a 0x29b6103865a94d7) (w 0x15ca537c6850e39 0x297443f4a71889a 0x297608f8351061e 0x1444182e70dd1)) (q (w 0x29841848455077a 0x1dcc3ae875b14ba 0x173c2e888a300b2 0x151c41d87ff0106) (w 0xe6c38688a294c3 0x2b4186830f14ba 0x29842b085630c96 0x151c0ee861d0b3a))))) (q (q (q (q (w 0xe6c526470d911e 0x1404a80db061e 0x1643b9875d0eb6 0x21cc52c85630bb2) (w 0x28c422a888b0b2a 0x16c401868d0c9a 0x151c41d87ff0106 0x298644b888f14ce)) (q (w 0x29ce5308a691145 0xd4c4478a670e1a 0x7a40f081eb10f6 0x226c0ee80b510ee) (w 0x158c22a8a5894eb 0x224a52cca6714c6 0x1dcc02c85c70b6e 0x1426a875b0eba))) (q (q (w 0x115400a8095014e 0x29d418789ad01b6 0x228c52e887314b2 0x17c02d880314c2) (w 0x20ec3ff808300e6 0x299c386854703ba 0x7ac43d8353111e 0x2d443b81e903c2)) (q (w 0x29cc184475b9136 0x223c533870d0eb6 0x7840f481dd1136 0x2d443b81eb10f6) (w 0x29a443d435386a6 0x1d6e52f889a8e1b 0x1d6a3aec0d50619 0x21dc0f5887b14d2)))) (q (q (q (w 0x774184839b016a 0x2d443b81eb10f6 0x1d0c51988a28eb7 0x10cc2f78621114e) (w 0xc9c37383d90b02 0x221c1a6887f064a 0x88c4458587112e 0x23c08581090082)) (q (w 0x16c24d6c3350122 0x1bbc4534a598bc6 0x297e2a8898694bb 0x122622784710911) (w 0x221a530c4590c99 0x26b4074887f069a 0x7ac43d889b015a 0x2d443b875b06a6))) (q (q (w 0x7ac43d81dd061e 0xc3a4d6c0b510ee 0x26b44398a6381aa 0xd4c0f5887b03ba) (w 0x19324d6c0b510ee 0x228c3468a6994e2 0x26b41818887078e 0x7ac43d83530eb6)) (q (w 0x2d644d80b510ee 0x10da1a9c6b10cb1 0x1b1432c475b869a 0x10cc1db8882935b) (w 0x1b92539c3d907be 0x173c2b14a758a6a 0x17bc3914a778a8e 0x195a53dc6b514f3))))))) (q (q (q (q (q (q (w 0x151c2b146c58d8a 0x29fe26a85b894fb 0x1ba2540c6b50e45 0x2a1616f8a838a8e) (w 0x16425c87d70ee5 0x2a26346864e950f 0x21fa545c39b0e39 0x1ac432b4a8d86b2)) (q (w 0x2a46343864e951f 0x1912549c5470ac1 0x116c2b04a958c0e 0x2a660748580952f) (w 0x194254dc5470b01 0xe6c3854a9d83d6 0x2a860568a7c953f 0x23c19a8341146d))) (q (q (w 0x1bbc43f4a378122 0x2a964398a991547 0x1ba2553c5471471 0x82c32c4aa985ae) (w 0x2ab60af86289557 0x26f6048808f1379 0x23c19a89b9110d 0x14d43134aaf8122)) (q (w 0x2ace10386589563 0x1c8a55ac0bd05f9 0x1a143264ab78d76 0x2aee0f5864e9573) (w 0xdda55ec44d0ae1 0xc3a1b8c37101aa 0x2b455e4abf819e 0x2a3e2378a8e9583)))) (q (q (q (w 0xbe2561c6850e2d 0x1acc32b4ac585ae 0x2b261d0870a958f 0x19ea565c0d50259) (w 0x2a7c1854acd8db6 0x2b3e34b86e0953f 0xc8a568c6970c99 0x11343264ad381be)) (q (w 0x2b5e254888a95ab 0x160256cc1dd0ca1 0x1c9a56dc54f0bca 0x153c2c04add87be) (w 0x153c2f28a3895bf 0x2b8e1be86e895c3 0x21ea572c0df0245 0xd1c443887f137a))) (q (q (w 0x1ac450d49bd8682 0x2ba623a858295cf 0x21ea3c1c78300d9 0x2abe19a8a55155e) (w 0x2bae19189a30641 0x24404783611371 0x11d429a84869373 0x2bbe358872495db)) (q (w 0xb5c578c54f0dd1 0x2440478a7295e7 0x29cc546843494e7 0x29ce048808f07b2) (w 0x2ada546c6eb114d 0x2a41ca4af58bd2 0x2be622d848695ef 0x159a57dc3690859))))) (q (q (q (q (w 0x1a5c5184afd88b6 0xb5c19d832295ff 0x2c0e0b086289603 0x2802582c57d0915) (w 0x11d456b4b0788ea 0x2b5e049808d08de 0x2be2584c1ff0cb5 0x2aba57cc53508ea)) (q (w 0xb6417c4aaf8e86 0x1e143f887909617 0x15ca3c8c06d01e2 0x1352586c0270056) (w 0x1fd43bf4b0f888e 0x2c4e16c86e89623 0x20258ac16f0b6d 0xb5c4784b1790d2))) (q (q (w 0xac2b84b1985b2 0xec4fd4b1b804e 0x2c76241862693f7 0x2c7e35986890dbd) (w 0x19c1e84b218a6a 0x14042bf4b2380ca 0x2c9e3018726964b 0x2c0c3854b2987ce)) (q (w 0x3a42c24b038baa 0x2cb623a85849657 0xa3c0b789a500d1 0x1c64597c5b30b62) (w 0x19403186ac9663 0x2cd64b888f29667 0x2cde16f83df0709 0xb1c0368b110f69)))) (q (q (q (w 0x193c29682711673 0x2cee34b86df0dc2 0x1aa635480670d55 0x2652355c3b10859) (w 0x2cf61cc839302de 0x3e41cc89a90b71 0x153c49a40f98292 0xec41da80dc9353)) (q (w 0x2d061cd8708967f 0x1b840ee82c10479 0x113429384a89687 0x2d1e32686df168b) (w 0x774177878911c5 0x1a5c374864f0e12 0x1d34500893d0aee 0xd5439185ef126e))) (q (q (w 0x2d26377893f0d76 0x3ec5a5c0a90b65 0x2cfc0964b4d90b2 0x24dc0dd85950862) (w 0x3d402487230bde 0xd54377893f1042 0x9244d74b3f9692 0x65407c83991272)) (q (w 0x178c2fc8935169a 0x1aec42c88210e46 0x2d2650d892681f3 0x24fc35d80f9167e) (w 0x167c31f40f98dde 0x27f449f4b3f8376 0x3e419981ff0dde 0x5ac0df40f986aa)))))) (q (q (q (q (q (w 0x7fc11e4b4d831a 0x7745a8c2c1169f 0x2d4e32786e10cb2 0xe6c2174b558d76) (w 0x1a5c37087090582 0x1b8c3dc82c696af 0x12a43e885270fe6 0x1944226843908be)) (q (w 0x834237823d03ba 0x1a6c4fe8a0103fe 0x120410f8b530d32 0x2d3421647b98d76) (w 0x9841c94b59872a 0x2d762f4872296b7 0x24f41db874d16b1 0x8fc0ee864f0d2e))) (q (q (w 0x25e40364b5f911e 0x2d862f48a8092f3 0x2d8e1608ac30dc1 0x2d5c49e83b7085e) (w 0x1f1c1f54b578d76 0x1af435f83eb80da 0x2d9629f86408f8f 0x14dc0c583e512f1)) (q (w 0x1874391872513ee 0x24fc44688570ea2 0x2d9e0ff832492f3 0x1ee25b4ca79126d) (w 0x223440f80490b2a 0x19023dcc0f911ee 0x63c5a984a3094a 0x1ee434b80ff033a)))) (q (q (q (w 0x1aec5b4874d127a 0x2cea0c7c0f910b2 0x12407f81790f8e 0xc8c0ff820d047a) (w 0x238c16b833b064a 0x1a5c32781dd0f12 0x1d0c3a3893d126e 0x223442b818f127e)) (q (w 0x23dc1bc821f10b2 0x197c49d80df01f2 0x1ee634b893c831f 0x2bdc08081950729) (w 0x21640c78af7884e 0x1d3c5b4418f81f2 0x1245a94b6b8d76 0x1ec10e8b5e96db))) (q (q (w 0x2db407e80ff0026 0x2da43a6893d0d2e 0x63c07c88590d76 0xb5c19d832496bf) (w 0x8fc3c481ff11c6 0x24f434b864f03ba 0x23dc3a287431276 0x63e0c780df01f2)) (q (w 0x24fa5b6cb410859 0x216457b818f16be 0xd04086418f81f2 0xfc02488b501d2) (w 0x2d7e07488b495ef 0x4aa5b7c5bf0e0d 0xe4a5b8c0490b32 0x62c2c24b7383b2))))) (q (q (q (q (w 0x24fa5bac7c70caa 0x28825b5c6eb16d6 0x8f449c8b3d04c2 0x193c5a981dd0d66) (w 0x1d0c395893d0d2e 0x3e442c888f1042 0x3e45b580490de2 0x2dde34b8b409443)) (q (w 0x1d0c3a3893d16b2 0x2dac3788a21111e 0x68c2164a2181f2 0x193c3a187b896b3) (w 0x3743c481dd0de2 0x2dac41080a702da 0x2884213839501f2 0x2de602481228f73))) (q (q (w 0x24f434b8b750dc1 0x223442b871f0e86 0x2df60eb81fa96f7 0xc8c1928b7b0de1) (w 0xcec5bc88b501d2 0x1ee418588e305ae 0x2dac49d818f06f2 0x10ac16080f911ee)) (q (w 0x3720c7ca21084e 0x1962215c0a702da 0x27f419080ef0f8e 0x77411e81ff064a) (w 0x2d3a3dcc33b05f2 0xedc38d4a2183ba 0x197c2cc8702969f 0x238c16b87b896d7)))) (q (q (q (w 0x215c217839b0762 0x3e447b8379111a 0x63c5b5893b0092 0x2d3e5a7893c8f73) (w 0xc825bdc6850d2e 0x15fc07786550f8e 0x266449a854f0b02 0x223c358873d0bc6)) (q (w 0x1c7c42c888d10ae 0xb5c19d86e11333 0x8ec378878911c6 0x24ec07c88f706f2) (w 0x1ee45bd82cd0582 0x90a5bfc18f16d6 0x193c13081dd043a 0x1ac43598939167a))) (q (q (w 0x2164447882116a6 0xb345bd8b7f16a7 0x63c07c80490f72 0x2dfe35d8a788f73) (w 0x1c0c49f8593126e 0x2e060c786eb0cbe 0xb5c17c8a210649 0xec40d188e315ee)) (q (w 0x23dc21784350736 0x1b9c54c4a2181f2 0x1ac439e85e31332 0xb041bc86e10de2) (w 0xd045108b7b059a 0x22d40748b811276 0x63c07c88f70f72 0x1ee605682fa831f)))))))) (q (q (q (q (q (q (q (w 0x2d1a510c25f0725 0x167432b869708de 0x1d0c3a38b75127a 0x2d1e44688570e3e) (w 0x2e0614c82970641 0x1b7c50684e312f1 0x1f424bcc93d0d2e 0x117c3bb87d18fe6)) (q (w 0x262c3db4b8380b2 0x2e16163898b80b2 0x24fc5b4874d12f1 0x215c38f8b7492f3) (w 0x2bda5bac6f1111a 0x24dc59d8b4702fa 0x215c3a18747127a 0x3a449d821f111a))) (q (q (w 0x2dd44bc82a3116a 0xde407483250646 0xb5c1b488b50902 0x3e447b835d11c6) (w 0x25e60c7833506d6 0x3a419286550b09 0x2bde358873d0bc6 0x1db43afc75f0009)) (q (w 0x4340848047015e 0x2cec0be83ea9677 0x2aac32b847908ee 0x3a419283230546) (w 0x207c42b871f15ee 0x2cee16b8379111a 0x42c08680b90359 0x1fd43cf876b008e)))) (q (q (q (w 0x1b43c2877f0fe2 0xf9c55b85ef0c02 0x215c40f888d07ca 0x2cec49f80e90646) (w 0x25e410f8481066a 0x238c07c88f705ae 0x63c1b488b506ba 0x1bac500893e831f)) (q (w 0x25e60c7892708ea 0x1b8438483a7058d 0x2d1e2df89349677 0x2dd64bc818f0cc1) (w 0x17e45c3c54f0afd 0x1b8413982c69713 0x1fd43da86970e12 0xf94300806d0efe))) (q (q (w 0x1dea5c5c7250e46 0x262a3bdc0590fde 0x2cec1d483a70a62 0x29d24c5c7090dbe) (w 0x87412282c10d2e 0xfc59e825f04c2 0x11d4590848b1272 0x24f449b853515ce)) (q (w 0x223c41087430e8e 0x3e40c7892710b2 0xc5c4fe4b2196ea 0xb0456743178e4a) (w 0x2dd60b382fa9677 0x2e3659086bb127d 0x1b8c31582c116b1 0x1d4429a85ef076e))))) (q (q (q (q (w 0x2e2a5acc93f126e 0x2d643a6893d1652 0x215c590893f171a 0x63c493821f111a) (w 0x2c8607c88f712f2 0x16140d3847307d5 0x17b41f54b598c56 0xc941518b590be2)) (q (w 0x24dc29a80e90646 0x223442b893f0e8e 0x238c16b833506f2 0x22d407c88f706ba) (w 0x63c4938b2106d2 0x2e41d482fa87d7 0xb1c29586e296b3 0x1fdc3bf87b700da))) (q (q (w 0x26cc3b987750fea 0xf9c4c5869f16b2 0xe523b9c72507ca 0x153c49a871d1322) (w 0x17bc35a8a991272 0x208449b875116d2 0x26ca4c8c71f111e 0x1c8c4c5860112d2)) (q (w 0x1d3449e8b590d76 0xc8c1f283e71322 0x238c16b83eb01d2 0xda41ae8423116a) (w 0x207c42b8b21066a 0x63c493821f111a 0xfae07c88f712f2 0xf9c4b4c5f50e4d)))) (q (q (q (w 0xa9c15283209317 0xe9c2e980589323 0x2c8638487070752 0x2e2e2ea83a90e15) (w 0x18ac35885e30e79 0x2d4a5c6c5350dc6 0x6ec0268b7b0cc2 0xb340d18b8d126e)) (q (w 0xec421784310582 0x249c42c888f1042 0x25e41f580f9031e 0x1cf40d18a0696a7) (w 0x1b7c16086b1086a 0x249c1f5853514ea 0x68c5c64a07831e 0x2e3621784310582))) (q (q (w 0xedc49e8697140d 0x63c49383eb171a 0x3a45b3823c940f 0xbe445a804d03ba) (w 0x10bc21a839b0376 0xb5c42c888f1042 0x26661bc899896cf 0xb5c4cc8b7b0dc1)) (q (w 0x24dc5b382c1059a 0x2d4c471833b140e 0x23dc4bc893b031e 0x26ca4bcc3eb01f2) (w 0x1fdc3ba8b4f16b2 0x9d45c082c70f6e 0x14d436f86e30d0a 0xb5c45a888d103e)))))) (q (q (q (q (q (w 0xb5c57b8a1a9333 0xda41ae88b511c6 0x63c4938979066a 0x24fc1f580f911ee) (w 0x26ce141826492f3 0x2d5a503cb1100d9 0x25e257bc97907d6 0xb5c3b94b118d76)) (q (w 0x2d3e12c83928ee7 0xbe25a9c9770e2d 0xb1c5abc27304e2 0x1b43bf87f50f6a) (w 0x1b8436f8b810a56 0x1c940c5868705ae 0x14ae44688571502 0x2d4c0dc8b630865))) (q (q (w 0x266449b852b1272 0x2c443b9893d076e 0x207c42b888f1042 0x25e41f5821f111a) (w 0x238c07c88f7066a 0x2bdc1b488b506ba 0x1c6207cc18f124e 0x6641ca418f876e)) (q (w 0x1a54349805887d7 0x1e043fb87751642 0x14ae5c586cb00da 0x4b234ac6770b6d) (w 0xce44ce47738092 0x1dfe26885248eeb 0x19ea3c0c4e30dbd 0x2cfc322497989a2)))) (q (q (q (w 0x2bde2f787289333 0x24e4588c4d10b61 0x178c2fc86b5126a 0x2041ec87270e4a) (w 0x216444783ef07e2 0x3e607c83f3127e 0x4aa590c6b50e49 0xac5174b3f8092)) (q (w 0x2c3e2788b0e945f 0x2d32215c0270855 0xa40fc4b4d811e 0x7ee01481fa83f3) (w 0x11b2234c02b08d1 0xec10c446d8056 0x87601d821c8433 0x7f20e0c08f0381))) (q (q (w 0x24416941fd8052 0x40601c810085a7 0x3f210dc03b0435 0xe407f40fd8072) (w 0x3ee01c80fa81ff 0xa520dfc08f037d 0xdc026426984d2 0x71604781c4809b)) (q (w 0x70a025c0370095 0x23c0de41c3811e 0xa5604882d4837b 0x372168c09105a1) (w 0x9c06d40dd804e 0x36601380d881b7 0x150a16ac0930a81 0xdc02745418126))))) (q (q (q (q (w 0x11ae015846a809f 0x11fa23ec03d08f9 0x24c2a2447f807a 0x15163a589b88a87) (w 0x2df24dcc3610f11 0x7c0604b5984fe 0x11e00e80468183 0x112021c01d0085)) (q (w 0x22c29b401d803a 0x117e011845e808b 0x3c2107c033041d 0x840f740f18062) (w 0xb1e04482c683df 0x6b2061c01f0185 0x21c0d541ad810e 0x14de19a8a548357))) (q (q (w 0x2daa52ac36f16e1 0x1acc50d4b6386de 0x25b6019896c96cf 0x1f1a4d1c0311345) (w 0x1d8c00247c78d76 0x163b380048ec7 0x1623b3c77900b1 0x1df402c47778eee)) (q (w 0x1de63c2806c80b3 0x1e32036c78700d9 0x1fd43d7477d8fea 0x1e1e3fb87a28f0b) (w 0x1f623c6c7f70f61 0x1fdc3f347a38fee 0x1dbe3f9876e8f5f 0x1e923c7c7f30f1d)))) (q (q (q (w 0x1fcc3b147a58fe6 0x1d9e3f887668ec7 0x1f723bcc7f10ef1 0x1fbc03647b18fde) (w 0x1dc63e5877080db 0x123dec7cb0f79 0x1f2c02c40058f96 0xe601c801880b3)) (q (w 0x6203cc0790031 0xb400c47cb8ff2 0xde01b8018805b 0x6201dc03b0031) (w 0x1d400c403d807a 0x1de03b801880eb 0x623ecc83d0031 0x217400c47dd907e))) (q (q (w 0x1fbe42780188fcf 0x623f8c8450031 0x212400c47f39082 0x1fde42a80188feb) (w 0x623fcc8650031 0x21a400c483d90e2 0x21064308018907f 0x62422c86d0031)) (q (w 0x214c00c48499096 0x6642c80189097 0x202006c00d0101 0x44040400f801e) (w 0x2063fe80808023 0x10a023c02f008d 0xbc00e4043805e 0xbe0428046803b))))))) (q (q (q (q (q (q (w 0x72021c0850085 0x94026401d810a 0x12e012804a808f 0x2d62026c025009d) (w 0x6c3e5404f8052 0xb63fd802c8f97 0x1f6201bc025006d 0x200c3ee47d99002)) (q (w 0x20640180808fbb 0x1f9a3fec3ed13cd 0x20543f747e7904a 0x1fc640487f08fdf) (w 0x1fd23f9c8050fe5 0x20743fb47f5901a 0x1fe641687f88fef 0x20fa401c8391079))) (q (q (w 0x20a4420482d9062 0x20d641a8844907b 0x212a41fc8111091 0x208400c48419032) (w 0x21160f4864e8033 0x212633d82830d05 0x26da425c4d30895 0x2124357484f83d6)) (q (w 0x15ec19248538cf6 0x81c374865b10ab 0x2176032814c90b3 0x2186223846510a5) (w 0x219645b80e911f1 0x132434c84f11b5 0x1acc4a5404d811a 0x1e403a861890db)))) (q (q (q (w 0x185c03e861290e3 0xa4013830c8c27 0x26de03d86188c2f 0x240a4f3c5230db6) (w 0x1932536c8d914da 0x6640a64b598d1a 0x2dc6359866c96d7 0x2dee56e8a8111f9)) (q (w 0x19345bec68d12ad 0x2e3e56e88f2971b 0x24125c8c3df11e5 0x147c23f4b93971e) (w 0x2e5e28a8542972b 0x112a07fc19d01fd 0x98a5ccc51f0a36 0x1fc28d86831092))) (q (q (w 0x244456e895a9737 0xaec0ed4b9d91fe 0x64c0df4b9f856e 0xd0419f88a89743) (w 0x23141a488ac9747 0xf141854ba39746 0x1acc3374ba581ae 0x14cc29687a6974f)) (q (w 0x2eae1308b3c9753 0x2eb628a851f095d 0x2ebe4a685bf1289 0x252233fc2530cfd) (w 0x25025d8c9510bca 0x2ec65d885ef0bf2 0x2ece461833b1189 0x2ecc19f834511b5))))) (q (q (q (q (w 0x23241a288de9767 0x2ede16c8af0976b 0x24d25dcc79512cd 0x179449a4bbb95e2) (w 0x2a0a5dfc937177b 0x17944724bc185b2 0x2f165e088e71787 0x158242cc2df10b1)) (q (w 0x2f262e68bc788ba 0x1e7a5e5c6ed11f1 0x1c525e6c1ab0ece 0x1bb447d4bcf8d0a) (w 0x1c641e5897697a3 0x2f045dd4bd38e2a 0x1bb446d4bbb85b2 0x12ec348884497ab))) (q (q (w 0xb943b187db0eee 0x4d42bf85070dd2 0x169c22e84550266 0x16ec2a485610b52) (w 0x202c423887911ca 0x2eec47188c311ce 0x2740ab8136826b 0x1d8c3cb415782f6)) (q (w 0x604374813705b6 0x2ee409b47978b02 0x2fc05b87969773 0x158453e85a908aa) (w 0x2f5e58988e68f2f 0x44006800f0fcd 0x2f145df4bd99126 0x17943cb4135826a)))) (q (q (q (w 0x237448585bb0a92 0x24344848813109a 0x21c3154135826a 0xd0c58547978116) (w 0x24921bdc37b0356 0x20e4453895717a6 0x25c1a180c2978b 0x29141ce82ff1616)) (q (w 0x25e16c85c10b7a 0x16a4314813306f5 0x281c3c5879f012e 0xf84391850f0ef2) (w 0x25e0c38797006a 0x23bc4f583df17a9 0x30e2a78bd7176e 0x30c4a48add1795))) (q (q (w 0x2f4c4a940c39762 0x1c9a17fc831113e 0x25e2bf8581012e 0xdee1f183e10f4d) (w 0x1a3c3488bdb873e 0xbe439387230d96 0x246c5e989430c9e 0x224c4a281eb068a)) (q (w 0x216c4488825119e 0xb645db89491046 0x10fc3b1468f9762 0xf841c087830b5a) (w 0x1604393850f030e 0x1ba417282e70afe 0x21e4472854f16ba 0x23bc473880b108e)))))) (q (q (q (q (q (w 0x25a347cbb10d1e 0x235c4ae854f03d6 0x251c4a788ed1066 0x15645d880c30d1e) (w 0x1b8a04bc379026a 0xdb438140c38586 0x1a3e2dd8562826b 0x2912365ca811271)) (q (w 0x14d449648258fae 0x2d7610389ac9127 0x79e1ce81e705f1 0x1f32297c52f0c4d) (w 0x80c4b54bdd940e 0x15543744203840a 0x194456082fc97bf 0xf8c3934ac183d6))) (q (q (w 0x2f8e2ab876297c3 0x2a5a5f2cbdf0dd2 0x15344c34be78b76 0x152451f4be98a96) (w 0x1aec4b84beb8b76 0x157e2af865097db 0xb640f34bef85fa 0x26325f8c34503cf)) (q (w 0x1b8a5f9c5d10b9a 0x1ad44b84bf58582 0x27d635889f497ef 0x11a403484471629) (w 0x15bc2b9858d09f2 0x2daa58ac28f161a 0x26942db8bf9814e 0x2cc458a817500d2)))) (q (q (q (w 0x1c6438a828f161a 0xf4453989ea962b 0x1c54147837900b6 0x146c5874b318e32) (w 0xde45988b1497f7 0x2a045e989389663 0x2ff6410888f1232 0x2cbe38c8b2f0e29)) (q (w 0x27ba5ffc5ef17f9 0x2cc45ff49ef8542 0x229c58a893e9663 0x2402598c3791662) (w 0x25745118bff8dda 0x234a598c0971662 0x178c4648bd31502 0x30065868877165e))) (q (q (w 0x13e42db8bf90ae5 0x2fe61e589d1134a 0x194a601c1eb1615 0xe6c6014c0583d6) (w 0x30266008c078e32 0xbfc59785e31501 0x30241a2889f1242 0x2cba600cb0d1802)) (q (w 0x20844478bfd0bc6 0x1a6429986de97fb 0x2ff66008bfc9813 0x256c600c345180d) (w 0x12325fecbfd11b2 0x3401d4c0b8082 0x2dfc4ae4c0d8022 0x25c5988bfd181f))))) (q (q (q (q (w 0xe7c05f82fa9663 0x95c33e4bfd85b2 0x304e37688109823 0x194a60ac6b5123d) (w 0x1bb45bd4c1788b6 0x306e37688f29833 0x158260ec9f70c4d 0x158a228c54b08a2)) (q (w 0x2c4a60fc54d016e 0x2fbe16c81eb17de 0x29145f9845d0acd 0x1e9a610ca0712ce) (w 0x2241164c238542 0x1bb44814c25810a 0x2cc65e08b30984f 0x2ffe39383df17fd))) (q (q (w 0x1d7a614c1d904c5 0x252a615c54b0a9a 0x292438a4c2d8d6a 0x253c4688c2f83d6) (w 0x17bc54d4b319662 0x12e43d189669863 0x19b454084550a12 0x23a435a87d314ce)) (q (w 0x168c38a8bd30d0a 0x21ec4068879108e 0x2914228875e9867 0x158a058c0bb0162) (w 0x259c5f980b11856 0x30cc46f40b1940e 0x27ac47683e307c2 0x1ad4474445191ce)))) (q (q (q (w 0x1c645fc8b2e9867 0x238c46f8bf98e2a 0x203443d88ed08a2 0xde404b8b3111de) (w 0x11462f98c1c812f 0x1ba2598c5cf1591 0xe8456482fb0aba 0x2cc44a6834505b2)) (q (w 0x157459888d08abb 0x307630089e28abb 0x279261ac50f0afd 0x2cc45e849e58c02) (w 0x157604b83df0aba 0x291261bc3451805 0x1c242eb85d90d46 0xe844f88a071592))) (q (q (w 0x217e42f8827112a 0xb641d082a10705 0xcdc5e842a18e4a 0x2c9c150885e97a3) (w 0xa8604b855d1662 0x25422aec17d0c51 0xa8604b82a11662 0x259c4fb81ab0c55)) (q (w 0x1a8c4c6485f8f3a 0x30e60f3898c964f 0x30ee2e98bcd0c55 0x30f62f9845113ee) (w 0x2b2438485d3164d 0xf8c1d08b0310be 0x2274433882f07c2 0x20be1a283430bde))))))))) (q (q (q (q (q (q (q (q (w 0x9e44c68c3d12cd 0x2e2c3848b0b0ba6 0x201c43a83a11592 0x79412748679086) (w 0x1e1429581390712 0x1d9c52287230f32 0x174c13c80af0bde 0x2e2c3848b0b05f6)) (q (w 0xb641d088671592 0x201c43a83e107c6 0x284078452b9086 0x217a433c5850afe) (w 0x210c4038875164e 0x1c242e98b8b0bde 0xf841f183a11592 0x14be2e9852e90bf))) (q (q (w 0x308a593c00f1059 0x2c2c1c1872504f2 0x2b2438485d305b2 0x3c3f84c238742) (w 0x176c3b387ea987b 0x3106376894c987f 0xf7c47d884f068a 0x30fc0ae83849887)) (q (w 0x2b2438484eb03ce 0x225441382d90742 0x310662088fa988b 0x310c6228337068a) (w 0x168c04b8b7f11a2 0x213c46c42a18542 0x311615080971887 0x2760c0809d0271)))) (q (q (q (w 0x256a09cc84f012d 0xcdc1a289030dda 0x60615088d9188a 0x1c9a150c5bf1591) (w 0x233a2d2c3850b4a 0x311e4688c458542 0x4e60c080970272 0x2d1a5d7cbaf1591)) (q (w 0x6045d74b478b9e 0x2ebe09c8345012e 0x25c5d782a11795 0x310409c83370302) (w 0x311c09c8345066e 0x1fd209cc181012e 0x21ec0068011001e 0xa8635187088303))) (q (q (w 0x259c4c68baf8746 0xe8c27287a69797 0x1c2c383862708a2 0x310639383e107c6) (w 0x174c5e589e311dd 0x2c0c1f183e11882 0x202c47385ef0e4e 0x25c4778879108e)) (q (w 0x1a8c42240978272 0xf8c1f089668273 0x30e36180c29797 0xe8c384826f0705) (w 0x22c043862c84df 0x1e74299898c988f 0xe7c529479d8356 0x73c1154a5385b2))))) (q (q (q (q (w 0x77c17e4c49849e 0x1b7c275898c83bf 0x2dd2625c7211796 0x2f0449b4b75873e) (w 0x312c271898c989b 0x6144f74c4b9796 0xbec1c28383016e 0x2dfc626418585b2)) (q (w 0x2dd616c8b7493df 0xe6c26a89770e39 0x13c417d807d00de 0x5b4053814d088e) (w 0x15bc2d985b1015a 0x362626cb0d0ad6 0x3012627c16d014e 0x7ac1154c5189d6))) (q (q (w 0x6ac3bc879e8457 0x31560cc85b698a7 0x4ce2e081330b51 0x13762d484dd0b59) (w 0x300c602839b14dd 0x315e2b9844d068a 0x40c4a685b3189e 0x1b7a62cc5e31762)) (q (w 0x195a345c5310d16 0x24ac23a89cf0e42 0x253c1a28c4d0b1e 0x22e41bc82d90bc6) (w 0x31762bc86e898b7 0x31645d88c5b11a1 0x253c468894d156e 0x18aa4f7c9ef16fe)))) (q (q (q (w 0x316629a8ab102c6 0x18a4313817b0f39 0x174405f8a7c8f3b 0x317e42789ee98b7) (w 0x27c42fa8b8b1845 0x21d42d1852b0e4e 0x317c6228843100e 0x217c393452b93de)) (q (w 0x27bc1a285ef068e 0x30dc468452b8a56 0x14ae4f783a10a56 0x1c9a403c84f11a9) (w 0x201c4a685ef105e 0x14ae29589ef11aa 0x1352403cc550b61 0x1bb45c8482f8a32))) (q (q (w 0x217e1cd82fa9087 0x30e24f7c687123d 0x287a611c34314a6 0x1ba250fc62b01be) (w 0x151c2bf4c399856 0x1e5c629862a988b 0x317e1d08a1898ab 0x15fa5d4c08b1751)) (q (w 0x210c3934c618aa2 0x318e3a5891c9087 0x253c4688bd1109d 0x2dfc04b852b18c6) (w 0xbf40568c568a57 0x25741a282d903d6 0x2f4629588d912b6 0x3182631c0ad0ae5)))))) (q (q (q (q (q (w 0x13a436f4c6588e2 0x2fbc49f4c678a66 0x23644ad834517a2 0x1d2c4924bd18a56) (w 0x31a623a848697df 0x25c4ae8bef17a1 0xe8461b40978a56 0x310c19b8c2697a3)) (q (w 0x236404b8bd112b6 0x313c2b940978a56 0x26325e8c5b30a57 0x13c42344845908a) (w 0x15ac635c4471887 0x239c5bf88ee98db 0xb143724097812e 0x1f443bb4c6f8d3e))) (q (q (w 0x31ce1d2870a98e3 0x1a743834c758baa 0x31d45228c778ba6 0x1b0c3924c79975e) (w 0x7ac34c864e98f7 0xdea63fcc2318fb 0x14345004c7d98fa 0x22844358a5318fa)) (q (w 0x32065f883451066 0x1b8c1cd82c10859 0x19042938c031907 0x1c841ec83450bc6) (w 0x22fc1ab85950376 0x320664083df1202 0x21ac3018c7f12cd 0xe2a63fc8331142)))) (q (q (q (w 0x16cc09781eb1892 0x251c3b7878d003a 0x180c2fc878312ce 0x21ac2f1848105b2) (w 0x31fc5f883451142 0x27c439286b50d86 0x1d344ac801d9902 0x24642c38c4c8717)) (q (w 0xde42fc8bc11236 0x24841a285e305b2 0x31fe1a289209893 0x2adc1c58c490ea5) (w 0x13a4605438b812e 0x1c841bd85310dbe 0x14c4582810c9893 0x259c3cf8c23035a))) (q (q (w 0x312439286c30ef2 0x1040f386030c02 0x21ac30e810d94a6 0x2c161a288331142) (w 0x2b42938c8305f5 0xd5c2c5812d0c82 0x1c845e08901127a 0x178c16c83d907be)) (q (w 0xb52611c8bf0376 0x16c432084d10996 0x31442b04c498b16 0x151c5fe898d08ae) (w 0x25544b38c49127a 0x308c39286b50d86 0x180c30085f9128e 0x24c441988a110d6))))) (q (q (q (q (w 0x6ec2f1834503ce 0x24c455b8b05117e 0x1343a68b0592b2 0x214408689169847) (w 0xb6430e89c7110a 0x162c626410d98fe 0x17e45e0891b1232 0x22c416c85e306f2)) (q (w 0x3126541891890a3 0x313622b85c30ac1 0x31fc55b810d10a1 0xe2c6118753021b) (w 0x215c63e438b812e 0x7ac61282fd017a 0x294c16c89c703ce 0x11343e948518686))) (q (q (w 0x31461cd84309847 0x31f622e86991809 0x320602280590fc9 0x320e01a80310b05) (w 0x7604b8c010039 0x2ad645e83431569 0x30060f586430376 0x7ac60085951569)) (q (w 0x17e44a28bf91276 0x256444f88310bc6 0x25c1bc8ab7003a 0x301a00ec38b05b2) (w 0xe2c00e892318fe 0x23c0498648803b 0xac2ba8820956b 0x24c3224c01804e)))) (q (q (q (w 0x2f044934c07811e 0x17e41bc892917f2 0x2fe45e9894298ff 0x6ec1ab8430990b) (w 0x300c428839b116a 0x1c941ec897111ee 0x301c5e94851868a 0x7ac6124c878bc6)) (q (w 0xe6c5618c04984b 0x321c49c8c0308b6 0x301c1bc8c7f190a 0x2b0e1a285e30bf2) (w 0x9c62b8a831041 0x2f6c6014c0585b2 0x21425edc34510b6 0x1a2c5ed8bf9148e))) (q (q (w 0x31fc56186b50e4a 0x17e46038c25180a 0x271c2f183790c02 0x21461a28bf105b2) (w 0x1b8a561c3e118f5 0x1b7a5edc08b0112 0x254c35a8bf18d0e 0x2fe44cc852717a6)) (q (w 0x20c42f185f9128a 0x31f44c64999913e 0x26620f3c1e717fa 0x25c1bc8ab710a2) (w 0x1341c58097160a 0x434491438b803a 0x7604b801d0716 0x233c5fc8a831199))))))) (q (q (q (q (q (q (w 0x235c16c83790bf2 0x1d3455b880910ee 0x232400e88d7012e 0x304c5e9401d803a) (w 0x1d3c3938add14e6 0xe2e0f58a90821b 0x25c5ff810d1831 0x145416a410d803a)) (q (w 0x210a28ac6430c92 0x30ba086c01d021a 0x6b451648438e9e 0x1e7c05e834317fa) (w 0x180c3008ac30ef2 0x164c45f893d1262 0x21ac30e85970b12 0x31ec4b341ad9142))) (q (q (w 0x2b42b7893d03ce 0x228443582d905fa 0xf7c19b81eb1066 0x180c0d686ed1202) (w 0xf420d6c8430c02 0x1c640b981e7851e 0x246a1a1c6430e2a 0xde41a147798bf2)) (q (w 0xb521a1c7490bc6 0x16d4322879f8a26 0xa3c1e8816f02e6 0x1de438a87191646) (w 0xde43a483430b26 0x4340d689230bc6 0x233a086c01d012e 0x151c2a788cd162a)))) (q (q (q (w 0xde43a488770dd2 0x7408688d705b2 0x172c1bd401d812e 0x19ac392410d8b92) (w 0x317c00e41ad8706 0xd0e29884ec803b 0x1b92276c6bb17b5 0x19ae04580890d2e)) (q (w 0x3623bcc1bb0861 0x15242d44843814a 0xbf42af86e890a3 0x1c8a4ccc1eb0abf) (w 0x11342b545fd8bfa 0x29ce0dd812c945b 0x2c1600780110071 0x2ffe05782dd05f5))) (q (q (w 0x300e2a884710b05 0x301619182a30649 0x1434609c18b12cd 0x30961af87889833) (w 0x193262bc2a313f9 0x1aec34b86df0906 0x13842f780448907 0x281c3f0864d0a1a)) (q (w 0x62c34b8bdb0dbe 0x120c01a872518ae 0x195c35d87230a1a 0xb6c37444838d76) (w 0xa861d382a098af 0x20f24c0c1e51301 0x31f644b800f001a 0x6f263fc4db08bd))))) (q (q (q (q (w 0x21143f14c858326 0xad44d947e3808a 0x1902422c395072e 0x15c449f4c87831a) (w 0xe62644c0ad017a 0x2362645c3950502 0xbf4492836b03d6 0x1bb448182d7066a)) (q (w 0xe6414083d6991b 0x32246464c8f872a 0xe5a37fc6ff1182 0x2aec46c4c898506) (w 0x324607488c0991b 0x1bfe37f836d1249 0x2caa649ca9d11b1 0x111423f4c958bda))) (q (q (w 0x324c1b58924888b 0xe5237fc6ff089a 0x13e40344c9387b2 0x325e38a83bf0782) (w 0x1c5264ccb150e32 0xf3c0344c9b89f2 0x11e44b54c9d879a 0x11d43b24c9f88ee)) (q (w 0x328e06a830a9943 0x7b43274ca586ce 0x32a628d85b6994f 0x1c2a655c5471531) (w 0x11544c14cad8b9e 0x79405f8caf88ba 0x1902658cc1f03da 0x10d2659c6450e02)))) (q (q (q (w 0x6a43164cb58376 0xbf43258566996f 0x32ee2ad86e89973 0x151c65ec5730031) (w 0x33065868018997f 0x330e10a83f50665 0x1c62662c3a10e11 0x16543cf4cc78e9a)) (q (w 0x1e7e0dd86430c8a 0x1c8a664c2cd057d 0x29f2665c6c10be6 0x2a4a666c16902ca) (w 0x28d2667c4e109c6 0xf8c4b44cd1868e 0x334e15882d092d3 0xc3266ac3b10725))) (q (q (w 0x185c4064cd786c2 0xc3a66cc3350676 0x336e0138029078e 0xfcc66ec3b70725) (w 0x9c0148cd699bf 0x33860a485b299af 0x1f0c1d54ce38c22 0x173c50643ab8ece)) (q (w 0x339e16f832499cb 0x1fcc40a820701d2 0xd741af83b10fe2 0xa466c830d061e) (w 0x9c0058009000e 0x1c5988cc099d3 0x1602598c00b0012 0x17c42ae4ceb81de)))))) (q (q (q (q (q (w 0x33a455487f48abb 0x32fc00480070016 0x1bac416802b004e 0x1c004800b1022) (w 0x33a621d84b8997f 0xa74503450b8a16 0x27c419085d3148a 0x31d413783831316)) (q (w 0xc3c19a839b0e16 0x9c00d8029061a 0xf7c16f88010ff6 0x32fc41c88151022) (w 0x33b459887f499db 0x2c00480071052 0x165c5394b31902a 0xcec402883119db))) (q (q (w 0x9c01283350672 0x9c0128a7299df 0x13ac0c28c3e94e7 0x2b744f885a516ea) (w 0x1c24564826f0e4a 0xb7c40087fb0036 0x620c2c3a107be 0x33bc0c245a59636)) (q (w 0x93a0c2c61d1072 0x1c241c18201035a 0xc3c1ae839b0fe2 0x240038029061a) (w 0xf7c13780270016 0x175c38341ad85be 0x1ecc0d642018d42 0xc844c8818900da)))) (q (q (q (w 0x1c9456e89f10646 0xf7c16f88010ff6 0x614406883919b2 0x20c20d6c811197e) (w 0x61440681ad19ae 0x205465f88111662 0x642c48c00830b 0x151c0058009000e)) (q (w 0x6b640a82df0dd2 0x9be1ef82df1339 0x6b44148a231029 0x6b64088cbf1072) (w 0x6244c88c3912cd 0x27c419183210392 0x6c17e8add0e4a 0xf7c16f88010ff6))) (q (q (w 0x1fd441c80bd0682 0x2c0048007105a 0x24005883519b6 0x240038cc1000e) (w 0x162c6004b1b8016 0x1c00580090032 0x2cc44f588289663 0x2662598c83907be)) (q (w 0x1fd419d8b3105be 0x2c6c402882d19b6 0x1c004800b106a 0xda456981229333) (w 0x20a40dd89991012 0x2c6c19d88051446 0x6b44168cdb0fea 0xb7c1ef8185106a))))) (q (q (q (q (w 0x2c0048007102a 0x32fc41c8027004a 0xfc408041859022 0x1d340dd84310246) (w 0xedc0138025000e 0x65408041ad830a 0x37c19183d9072a 0x204419d82d7000e)) (q (w 0x8724ccc185076e 0xc841ec83930566 0x94014823d03fe 0x240c283b71022) (w 0x2c6e004821c95a7 0x17bc23b89a31535 0x27f432b858f1042 0x2c6c12186610d76))) (q (q (w 0x2b4c166808109fa 0x266409181290362 0x9c012801b0052 0xcec16b86f31002) (w 0x20e40d688291022 0x1f0a040c369197e 0x139c0d6c3ad0ece 0x6c51f856502d2)) (q (w 0x20d23e1c0bd1002 0x1c004800b198e 0x2e044c882a89333 0x281c0e481cb07ca) (w 0x20043fd801b17d2 0x43c29a802e8553 0x6a41d64ad38c5a 0xaa43b587c115a6)))) (q (q (q (w 0xaa64c5827708a2 0xaa42e885cd0359 0x28d417e82770f86 0xb5c400801b017a) (w 0x4bc1ca41ad8676 0x17a439385a907b2 0x20a40d68cbc8553 0xde401580271332)) (q (w 0x240058835076e 0x20d404087f3000e 0x20e40058009000e 0x87c4088185197e) (w 0x20607283228057 0x32fc41c84830055 0x6b627387068057 0xf9c19181890e4d))) (q (q (w 0x173634b8aba8313 0xeb43e286990ef5 0x594400801b04f6 0xb5c17e82f91576) (w 0xde42e681eb0676 0x1f064fb8044875b 0x1c01583ad0fe1 0x614408800b0012)) (q (w 0x20341d8830e8057 0x61401380290056 0xeb624188388057 0x17bc65547c3997e) (w 0xedc3a587189023 0x20c43e188351317 0x2400381850056 0x179454c402b8016)))))))) (q (q (q (q (q (q (q (w 0x1d7c60c41858a9e 0x26663a087188f87 0xe5a569c0ef0645 0x10141cc4b1b84ca) (w 0xaf42064b3184be 0x300612f83989703 0x158a61cc4050725 0x1c2a65ec5490b8a)) (q (w 0x11542b04cbf8b8a 0x33661de830e99af 0x1ba2015c02b1031 0x33c61718cef8a9a) (w 0x33ce0e881c905f1 0x11d40dd8ae50b05 0x942cf859b0a8e 0x166e410881d004e))) (q (q (w 0xe6c1db8b0b1029 0x33d616e86e895cb 0x33de0be817f0e4d 0x16c467cc5230cf5) (w 0x29cc2ca859a99f7 0x2036186880c8b37 0x2032539c5470b05 0x21042cd87f3068e)) (q (w 0x2c00480070052 0x1bcc2ac8335004e 0x20361cd8cac8b37 0x1c66d8cad1069) (w 0x336e1cd800b0012 0x20d41db8bc11029 0x1c66d87f5101a 0x1dda406c00b0012)))) (q (q (q (w 0x11542e887630d36 0x193c328856309d6 0xb7416d82eb05da 0x1fec00d8a830dce) (w 0x9c18387f51002 0x24003800b0052 0x27f441c4027866a 0xac19981ff0dde)) (q (w 0x20a4406802685db 0x2a4a013c8190b36 0x148439e43078b9e 0x9c37688308b37) (w 0x1bb401540278056 0x11d45848242901b 0xa42c7881d0cc2 0x9c2d2481d804a))) (q (q (w 0x2074003800b0012 0xd1c40283451012 0x20b419a86170fea 0x1c0138019101a) (w 0x1c9a013c00b0012 0x1bbc01545a58bf2 0x20362fc8580900b 0x203240ec5270955)) (q (w 0x16cc3f3480d8a9e 0x24003880d1063 0x17142b04b098016 0x2084618882899b7) (w 0xeb2410cb0d0e9a 0x1c5a1d6c02b0dde 0x7ac55d868515ca 0xb045e786e09053))))) (q (q (q (q (w 0x27f435d81ff047a 0xeb441a88291012 0x206401380250052 0x185c3fa86ef1072) (w 0x2c00380090056 0xa65d88722804b 0xbb441a80df1041 0x1bbc41c88190906)) (q (w 0x2c00380090056 0x15e45844025804a 0xb6439386e90bc6 0xfb41fb8815029a) (w 0x20e43fa802507b2 0x1c40c86ef0c2e 0xac030800b0012 0x1c00e87f4804b))) (q (q (w 0x18638f800b0012 0xbb61d480b90601 0x9ec18080bd1981 0xeb60058009000e) (w 0x196439282051439 0x20043fd80610d76 0x1c3f8802b0626 0x180c030c00b0012)) (q (w 0xac1a683550c02 0x2e46384579804a 0x2a6c084847708be 0x39c67b8b2d0b0a) (w 0x200400d8061075a 0x30742bc865109d2 0x1fc40f580271576 0x1fd41ab87f306aa)))) (q (q (q (w 0x1c012802b069a 0x20e2003c00b0012 0x1c2a003c007100a 0x17942bf40098b96) (w 0x1c40c400b8a9e 0x6e2fc8a80800f 0xcca012c0e90211 0xb6c17e402786aa)) (q (w 0x1bbc41f402b83ca 0x7844c1406185ae 0x8a408543ad83d2 0x185e3a68bd28af3) (w 0x39c2c0817f0211 0x160c28685808fe3 0x200625e84428ff7 0x1f0a402c9c508ee))) (q (q (w 0x11544c048098546 0x1d0438a481588ba 0x26cc51d87249033 0x185a410c00700ee) (w 0x25fc3c44617800e 0x1c6420d89e09053 0xd740fc830f02da 0x1fba414c3cf1052)) (q (w 0x185c41e88291446 0x285419948298fba 0x20a441f834d1073 0x185c41e803b0072) (w 0x1d0c40180070fba 0x25dc1e787191082 0x1c34286a70fba 0x9a41738be49053)))))) (q (q (q (q (q (w 0x1f7c3d9875f0972 0x1da403689670f06 0x72c270843b053e 0x193433689af0dc2) (w 0x62c36f89f70c9e 0x1f643e58a810e4a 0x1fe435a8685005a 0x26062818c128f67)) (q (w 0x2b7251dc33b1589 0x5c42194ac58bd2 0x2c262fc872295cb 0xe4c38e88291365) (w 0x106c41f8a230fde 0x200c1e38077069a 0x280c3a6883d0e86 0x1ad43fc49b3800e))) (q (q (w 0x208638e88291042 0x20823d9c8290f65 0x280c3a18803078e 0x1d0c3d988029043) (w 0x26cc18447b39406 0x9fc1314b0d878e 0x19f43588970979f 0x2fdc3fc4be59006)) (q (w 0x1ecc5868bcf17ca 0x1dc41f88210fde 0x1c50187431006 0x200c41e89b31072) (w 0xe450187430e9a 0x5323d9c0070076 0xa1c169482182de 0x26ce2c781249073)))) (q (q (q (w 0x1352586c58f01b1 0x13e42344be589e6 0x174c2e78b829827 0x1ba43838b8b087a) (w 0x31c66588a7c9707 0x2a56049808f1529 0x2a0a658c76d005d 0x1c4cb4cc185ae)) (q (w 0x25de0038976932f 0x1a24cac0071329 0x1c4e84069800e 0x2cf60038b3c93a3) (w 0xea01ec0070079 0x1c03c403b800e 0xe6003803880f3 0x21c203ac00700e9))) (q (q (w 0x1c03b4871800e 0x2eae0038baa80ef 0x2fe25e9c00717a5 0x1c6064bf9800e) (w 0x2cbe0038b2e981b 0x2c125a9c00716a5 0x1c64e4b05800e 0x325e0038c96993b)) (q (w 0x3182003c0071931 0x1d0454a4c618872 0x326635988e8952b 0x1fca67bc17501b1) (w 0x21cc0078011001a 0x32a665485b28fe7 0x33f606780d7029d 0x33fe67882e10ec5))))) (q (q (q (q (w 0x340601180210ca5 0x3c0068011107d 0x1a845304d0390fe 0x25dc1e7871894c3) (w 0x60c0ae8bb89a0b 0x1ba20c1c5ad0b4e 0x5ac0a74bb985ca 0x15562aa8be29a0f)) (q (w 0x2f8e1b283670095 0x1c2c34e83a51489 0xa6463d4d098e0e 0x97c369867c98f7) (w 0xa344c98b3c9a17 0xa3c03449938cea 0xee41dd80689a1b 0x3432688c3091a1f))) (q (q (w 0x3436186830902ea 0x310a689c2610d01 0x1b9c42a4c4392ca 0x3456343866c90ab) (w 0x25da68bc3bd0725 0x23c35543cb8796 0x1eb410746ab8122 0x120c4514d1980da)) (q (w 0x11142584d1b8e9a 0x346c4434d1d895e 0x347e06a856e9a37 0x2ad2690c5b117b1) (w 0x2dfc44b4d1b9a36 0x2940804d1b9a36 0x1ba2691c12d0256 0xb6c0ef4d258636)))) (q (q (q (w 0x10d41f983d483bf 0x2440478a429a4f 0x34a60a585b69487 0x1c1a695c5cf1465) (w 0x17946904d2d8b8a 0x181c5ec4d218bc6 0x1cc2e785c5112e 0x1682697c07100de)) (q (w 0x17c3574d318192 0x1724383405f80ba 0x34d60a583969a67 0xd1c51a80bd141d) (w 0x28d613087dc941f 0x221a69bc4b30b61 0x29440c045458a8a 0x1c403780730a8a))) (q (q (w 0x21cc2c9888b08b6 0x2ad42c4888f0b2e 0x29462f18aa48a8b 0x153c049808f0c8a) (w 0x1c40398a9517b2 0x28e44454d3980de 0x178c55a8d390b2a 0x153c049808f0c8a)) (q (w 0x1c40398a9517b2 0xbc0874a9580de 0x7ac3af81630eda 0xc040158455102a) (w 0x38c05e8a410aca 0x1ffc445859510e6 0x28c42a3883b0106 0x1c641cd87150d0a))))))) (q (q (q (q (q (q (w 0x19142f18ab50b02 0x1db62a38093011e 0x1ddc2ee844d0685 0x1ffc05680b90ae6) (w 0xd0e3f4888f0106 0x1c8c3f886c312cd 0x12fc1a182fb0dce 0x1d7c3b187db13c6)) (q (w 0x2d40f281ed0cd2 0x1c1441d80830ffe 0x193c5ff8c650d0a 0x162c2c388731116) (w 0x2ad430e876d111e 0x229c38a86850bc6 0x186c38c839b0b46 0x191454a807300de))) (q (q (w 0x1c643868093011e 0xd0e3428a30816b 0x16542c5888b111e 0x227c05a89bd10e6) (w 0x2d655a87150a8a 0x221a25fc4d30b61 0xc2205ac0b50e9a 0x144436f454592fe)) (q (w 0x134c51a45dd8a06 0x2a04358889b0cfa 0x1a5c696470d8e46 0x2d450688a28edb) (w 0x26f62888c348fd3 0x259c3e08c7b0dc5 0x1ffc02c898d0fca 0x1b8251ac83b0106)))) (q (q (q (w 0x2a5634f870904e6 0x18743918603146a 0x160251ac0b51146 0x1b9261ac0e70c06) (w 0x1a7c3e0870904e6 0x259c503898d0fc2 0x120451a86c3186a 0x229c68d89e50b3e)) (q (w 0x20ec04187ff0e8e 0x151c43985590c3a 0x228c3f485d70bb2 0x167e44386f3016a) (w 0xf9636183e50e49 0x221a3e0c0450dc9 0x167e2cf889f0e9e 0x19143f4c5e3156d))) (q (q (w 0x28d62cf8093011e 0x2a92577c3d915dd 0x28d651a88a70a8e 0x167c51a85e3180d) (w 0x222c2a38a968b3f 0x37c0924a358b2a 0x2b5c53e8583015a 0x167a54bc08f011a)) (q (w 0x2a4c2268a97146a 0x2a5e2cf8547146b 0x19042ca8aff1115 0x23c54b80931a5e) (w 0x2a5e05a88a30b3e 0x2a9654b8603114d 0x4b409580a501b9 0x175c22b856095af))))) (q (q (q (q (w 0x301e2ec870a88af 0x1c1c05a86a11145 0x34be05a88a30bae 0x34e654b8d1b114d) (w 0x1e9a51aca350b3d 0x60459483e50542 0x1cc1ab835f10fe 0x20c038806f0ffe)) (q (w 0x9dc60b4d3b9076 0x259c4c6869f0e12 0x20c3ff8b2907ca 0x1aaa69ec9e51076) (w 0x21ec44186ab87da 0x259a69fc2a1175e 0xdec56187270c06 0x1ffc041898d1076))) (q (q (w 0x1c9c0c385809a83 0x2a5c4538aa51a87 0x48c04a80dc954b 0x23402d80df01e2) (w 0x1aac5748103011e 0x29143be8d411106 0x34ec69e887f1a7e 0x20c3ff8a350bb2)) (q (w 0x222c4f28d2f0ab2 0x2d445188870b2a 0x2a5c453859f1a72 0x2942078c547154a) (w 0x23c322861b0b16 0x1cc5ec854f0126 0x223c55a806f00e2 0x1fa4453459f81e2)))) (q (q (q (w 0x23c322859f0c0e 0x2d402f459f8126 0x1aae0a5870c80bf 0x1aac13180130299) (w 0x1bc02e805b0cfa 0x226c39186b100e2 0x16cc2d8805f1502 0x17e2cf8747114e)) (q (w 0xfa45d7810d1a11 0x2a64503806d0f92 0x17c5ec854f186a 0x1c8c39389e30d86) (w 0x1c403787ff00e6 0x2d4451883b0106 0x346c2c588730c62 0x167c4438747114e))) (q (q (w 0x286202fc0f1111e 0x281c6848c4b02d2 0x20c3ff83e1175e 0x2d445188a71076) (w 0x20ec0418a1c8d57 0x1c3463d8ace8e1b 0x1d1c45380b51146 0x602386c59f110e)) (q (w 0xe4c1cd83b117fe 0x1f740e382610ebe 0x1bc3ff807309a6 0x1df60a5883b00e2) (w 0x1a2c38481690bb5 0x1df444d8a330d12 0xf9460189670f5e 0x16cc38680e90682)))))) (q (q (q (q (w 0x1c8435588830b62 0x187441d808307b2 0x21cc31880b51146 0x1d3c44f8d1b0b16) (w 0x17e45ec86030c02 0x221c3a388a700be 0x1bc03880730b3e 0x229c4e780f1111e)) (q (w 0x17e2cf88870e8e 0x2d62e585c91319 0x28e2345cc6305f5 0x1c362a786ab8bf2) (w 0x167c68d872d114d 0x167e04780930c82 0x2b2a3bec2d705f5 0x35443d47dd8b16))) (q (q (w 0x167a51ac0ad05f6 0x223c02f888b0b0e 0x7540fd405f81e2 0x2912078c247048a) (w 0x774184459f8d36 0x1a34526864f0736 0x2a5e0ee89b494a3 0x1dd2552c01501b1)) (q (w 0x29bc326477585ae 0x2ad61af8ca294df 0x2aca565c3c70e39 0x2b42b74acf8d62) (w 0x14b436086de9897 0x1c94151865898c7 0x17bc44b4d1b8d9e 0x193a697cab700be)))) (q (q (q (w 0x34bc5464d398392 0x34ee16b8324951b 0x11fc2bf84491a41 0x225c038806f00e6) (w 0x223c2a3846f00be 0x34f62ce84a89a43 0x1a1c44d867b145e 0x40c049808d0d0a)) (q (w 0x34f269fc05f0de6 0x35063268d3d889a 0x40c049808d1a7e 0x34fe02f8d210de6) (w 0x2bf434c869b14d5 0x34fc4458a3108b6 0x20c3ff80bd0056 0x223c02f88971076))) (q (w 0xef461482408107 0x302c33e871d10ee 0x116c44d868503ba 0x291c51889b50a6a) (w 0x1c402e888b0cc2 0x225c3798091011a 0x7ff80be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,77380587629354282248609936),(4,68725584134173),(5,6510305350),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,954869784503271508),(13,8523702363),(14,9371756729744878952501),(18,252231817850200084),(19,7121298996997744017558),(20,1144037465285189742),(21,30789882634260),(22,106663500726279),(23,145140367032329),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,12396644407632502292552),(35,109961364504713),(37,92369178460297),(38,13423149193),(39,12080996517),(44,15089778950057228369924),(47,1843345),(48,9408713264989821378611),(52,112161730035856),(54,14942214005766452543494),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,2287648496959042609177),(65,71938908339646158925635609),(75,1144037462735388731),(78,1270064574820999191),(88,132043682994921191422822028166384825974788),(90,118781573882040539880226820),(96,10182836931263069331474),(97,69824357457961),(108,810733705035423890),(109,954848893111279762),(110,954862087519248530),(120,70124486750212318741995656),(124,954869236425367636),(125,86871620378770),(126,100065759912082),(127,122607761555607),(128,100066162565266),(134,172884213469760300553041749172905796747268),(153,3579091738697908314141),(154,9445854489604351598745),(156,8388976681),(171,1270046982970499095),(192,927840490963058740),(193,127961291594075644193300841144209903845382),(194,53332421304345),(196,571987942693027871),(199,140754468479163),(213,1297054836638056472),(214,68726725124165),(222,864779649745649816),(223,1008894837821505688),(224,1008911880453079196),(225,1008911880453079192),(226,1008911880453062808),(239,252230718942634004),(243,8744621485983115149468),(247,10773132750418941878306),(252,94569275629730),(253,98967590576290),(254,98967590600869),(256,8389304397),(257,1582191369562944595469756170027012),(263,10846928735012546469922),(268,95668787273890),(269,100067236446375),(270,100067236438178),(277,252230718942658568),(308,1342104578082299938),(311,571989592027619353),(330,105564995961000),(336,8389042221),(340,56826413176181623748255826),(355,1369121227842879528),(360,97318457409704),(361,105564995961004),(362,114912791199944),(374,4611938249145994944537),(383,9445872512797410001002),(387,68725986992196),(395,69826370805815),(417,15905497161),(425,1957926),(440,74961259993875254596665493),(445,21103076649220553042591711637287256068),(453,7181082665),(469,188185324230183448801647394820),(470,1541626550355567458638367574507524),(485,9335119983614289748112),(498,8523276335),(501,1004407183126257823),(533,116560313409685),(546,13826056389),(552,69825498677327),(555,562996688169050185),(559,11953868503918762827842),(564,112163609419970),(565,116561655931074),(566,116561924366530),(574,13826064583),(575,13826056386),(577,1040509),(580,4899495944),(607,129207516225731),(622,423388398255448090),(630,1040401),(645,12175351037690066329669),(650,9445746394416396435616),(661,959374484850303128),(663,563003286044123209),(667,9445881463366983557173),(672,123159329751244),(673,123159329751240),(674,103366442524780),(682,14647124667723489001476),(686,53332488478751),(687,382836758209249316),(700,16926769440191959347150868),(717,9445881505703953752254),(719,14315164335341316472836),(722,8523571262),(742,8389042217),(750,7248535631),(766,69826371084367),(777,139653010940122),(779,1139539913442074768),(821,1024017),(831,8781713157803979694253),(837,7859195713916340969522),(839,436899197338927124),(842,1067482319001313434),(852,16913375466),(853,69825095942217),(866,8523702342),(869,1053958869560836180),(895,1144051206965936181),(902,8523571273),(941,77378373745326066475860128),(942,959367887847719065),(943,14499438098204019703812),(944,252231819058266137),(945,14647012050793696116740),(946,45084674809881),(947,14794631044877875544068),(948,15089787958356128956422),(950,8389353557),(951,3252489),(952,3350793),(953,65289410679062857581273236),(954,34088551882777),(955,14610163604140780027908),(956,77379554359468630784540825),(957,14942204997467551956996),(958,270246767659229204),(959,71939757236704607144108230),(960,60480388046925),(961,14610172612439680614406),(962,3186987),(963,3219749),(964,869297544769216676),(966,3219755),(967,3252503),(968,1582161660512826952449269436645382),(969,3186971),(970,3219739),(971,6510329873),(974,1967626492088514973343507118424068),(975,77379554490080717566386329),(977,3219787),(978,3252517),(979,1582216129875072045039775274549252),(981,3252519),(983,3219805),(984,3318091),(985,9334926305739763105938),(988,671069333585567794),(990,3350833),(992,101553753776737222220382256),(993,15786022664454862723915522857144205316),(995,4095460943027895402502),(997,106663500726277),(999,60480388079689),(1000,3252549),(1001,876612),(1003,3187019),(1004,106663500726289),(1006,68009936495060139323367560),(1009,17946525254988178066505564971363074052),(1011,981891382267494490),(1012,1826943),(1015,873800593164091450),(1016,369325957850538004),(1017,927837191354384408),(1018,873797294629208116),(1019,900826588974825544),(1020,1053948976305422442),(1021,5503574038),(1022,1139516821147672730),(1023,626469598344182350273940463641),(1024,6693457639697236299200673411006531),(1025,1144020968852832382),(1026,99740291233319584879116355),(1027,14698496159),(1028,15786022664454862465661105825210482692),(1030,8523571222),(1032,572010484694704153),(1034,1724175668055445663579429754945540),(1036,140204713017569),(1038,8560194582591139020881),(1040,851282594758877330),(1042,12212086874558538317828),(1044,76473302905768810835624082),(1046,1116999371088609400),(1047,1053954476615459010),(1048,8191228156125528604762),(1050,1135013769598091388),(1052,105565801291950),(1054,1008912980031717472),(1055,873798394140835894),(1056,106665514123410),(1057,810733705035440277),(1058,8744810636617775857818),(1060,130857655943341),(1061,1058466322244468931),(1063,562982392772861993),(1064,423388948615307290),(1065,1135037963753324746),(1066,373837805493084198),(1068,32439351566377),(1070,923340188796805266),(1071,851211119455780884),(1072,9298230999067840258243),(1074,981884784526180375),(1075,10256813081834014621720),(1076,55012766183314555660582953),(1078,128657893744736),(1080,9371954918369550155922),(1097,1053952271081807953),(1199,864791196093849657),(1200,972894630655205529),(1201,65288746528717261354745992),(1202,1071986469458452675),(1203,14462598659850004201478),(1204,69825498406943),(1205,1582191371073917402547305542893572),(1206,193138595433860469253046665220),(1207,986402131136774339),(1208,69826370822199),(1209,869299194237984922),(1210,140203504918735),(1211,1139541013624488080),(1212,1071986469458632911),(1213,2761035),(1214,2761003),(1215,1351788),(1216,118478235568433871456436230),(1217,1541626551262151142884897198227460),(1218,1062978719374139562),(1219,14351864145614343290884),(1220,876582),(1221,139104932602043),(1222,14499483139698522718212),(1223,252231819259592729),(1224,499930348655099951),(1225,4807512969243795235155753087295632),(1226,8781708628913437245584),(1227,9335119983614021296272),(1228,140204712927420),(1229,279253966913945641),(1230,279253966913945625),(1231,122060489056403),(1232,986391685037809818),(1233,23576488700422420093337604),(1234,140754468577483),(1235,130306826412186),(1236,119860995194963),(1237,68726859587658),(1238,8523702310),(1239,7382851626),(1240,1071985917487964323),(1241,64382716206256697879199880),(1242,5704851492),(1243,1144037465621381295),(1244,1121502422638174372),(1245,6107602949),(1246,7449755727),(1247,6308905039),(1248,745551),(1249,598021),(1250,671823),(1251,30789882757125),(1252,140204713017537),(1253,5),(1254,68725987041340),(1255,1040446),(1256,1139522868864327824),(1257,69825498669118),(1258,1148524020402397338),(1259,14966317118),(1260,118761551667395),(1261,1058467972921286810),(1262,5704810516),(1263,696325),(1264,1139515171880214682),(1265,8523595855),(1266,8523497551),(1267,139654017581279),(1268,932357836096700611),(1269,8523620414),(1270,1024036),(1271,15705047149),(1272,8523472958),(1273,118761551667401),(1274,16040845439),(1275,8523489359),(1276,1630318),(1277,927846537807249552),(1278,1040422),(1279,1736709),(1280,1040454),(1281,140754468479157),(1282,986392784549527699),(1283,14351918195407746891782),(1284,6510157829),(1285,66524144902149),(1286,1024092),(1287,4464494909193460293657),(1288,53332488708122),(1289,53332622778400),(1290,12818833505),(1291,58337681405931764070031520),(1292,1024060),(1293,901193),(1294,193137688850243785514731831302),(1295,534845713204302781135526166551),(1296,1058450378654703791),(1297,69825498406967),(1298,53332488708128),(1299,16040058974),(1300,1139516820946329748),(1301,68010047216050380687458440),(1302,14497259589),(1303,14228742341),(1304,7248453705),(1305,8389484636),(1306,64380945269281621774106674),(1307,77380661164088309848678425),(1308,6308905033),(1309,544968543952085028),(1310,68726725288021),(1311,414377900465627161),(1312,50583239565337),(1313,9445881489759759982737),(1314,14315015698961427202052),(1315,7181344841),(1316,1941540),(1317,1368174),(1318,8389484604),(1319,140754468430005),(1320,101167217483883),(1321,265743167897444377),(1322,9187383865151929393302),(1323,828761848245362796),(1324,14698496095),(1325,5503410231),(1326,12282110078),(1327,14351940706808008589316),(1328,8389238857),(1329,959370086870974617),(1330,7248453709),(1331,7181344845),(1332,14295400556),(1334,1144014372185555014),(1335,16980082756),(1336,14295400517),(1337,5704826902),(1338,59380138057776),(1339,68725986992148),(1340,8523726945),(1341,8523702369),(1342,6174711828),(1343,70730351788226115544826010),(1344,8523702366),(1345,696370),(1346,5704736823),(1347,1825610005947136739028914172723204),(1348,8389484580),(1349,16980475965),(1350,2039953),(1351,1958087),(1352,876580),(1353,6174711876),(1354,8389509165),(1355,11073658953),(1356,51682549882905),(1357,6308929558),(1358,4563836969),(1359,828761847171620956),(1360,9999974485),(1361,17113948214),(1362,878300893853974677),(1363,6308929609),(1364,5503377461),(1365,7382425635),(1366,436900847075696661),(1367,9408978994410199916601),(1368,53332622934089),(1369,7382425641),(1370,959372836119945369),(1371,1040478),(1372,1941572),(1373,7248191529),(1374,118761551200325),(1375,959370086870974611),(1376,7969952737353038970921),(1377,8523309103),(1378,572010485097390135),(1379,876614),(1380,68725651234869),(1381,139104060186805),(1382,9372008968162954002606),(1383,16039469097),(1384,1024068),(1385,279253966913945631),(1386,1613932),(1387,534854176828936409132123234440),(1388,1351748),(1389,6510305302),(1390,69825297080375),(1391,6308978710),(1392,6510305353),(1393,45084070862875),(1394,77378373754336014173970581),(1395,1957961),(1396,5503524886),(1397,1582191375910432450352648332296196),(1398,6510157892),(1399,16040583295),(1400,745522),(1401,6107357237),(1402,8523620443),(1403,69826371133502),(1404,6510256201),(1405,58337681405927365620793497),(1407,8389304393),(1408,544969643463712790),(1409,68725987065885),(1410,7600842271575050961040),(1411,1040457),(1412,8523726939),(1413,270248416993779748),(1414,65592084932391524614971538),(1415,128656686538949),(1416,129207516225743),(1417,5503410229),(1418,77380587629354282248519824),(1419,9150512897751291920504),(1420,102266795630643),(1421,70729097265496320885670042),(1422,3579091739247060246597),(1423,8389484624),(1424,8523702334),(1425,923343489412317364),(1426,51682550095951),(1427,614080526323379183558149144696),(1428,8523276319),(1429,51681744576537),(1430,6308831254),(1431,1153060607727722640),(1432,1148547110146531482),(1433,15906717853),(1434,864791192536989755),(1435,571990141984759834),(1436,193133457167108237248782532614),(1437,11879293038),(1438,8781708629464334024848),(1439,65289410679062857581273238),(1440,12684599404),(1441,55616823449442168181981221),(1442,7969898772228406386757),(1443,981901275388715101),(1444,116561655218260),(1445,122060488761491),(1446,123156108107928),(1447,1058450378654703789),(1448,6789163017631221293095),(1449,9445872505650249171088),(1450,828755249296564332),(1451,252230719546728493),(1452,8389484612),(1453,1058450378654703779),(1454,69826169462825),(1455,954846689523851287),(1456,69826169806939),(1457,1153058407294771353),(1458,8302034751047589240992),(1459,876617),(1460,1008922873287262292),(1461,1004404981955256466),(1462,58337681387912966507044972),(1463,68726725288027),(1464,7248633930),(1465,855787295844130979),(1466,418867204697006109),(1467,1548413),(1468,60755311598650549368701076),(1469,1053942376886419515),(1470,1144042956669296749),(1471,1040481),(1472,9372022455321329320094),(1473,20771378174558635726534008718506459140),(1474,188181697009966716149051817988),(1475,6308978758),(1476,8523571270),(1477,68725986730013),(1478,1144042956669296708),(1479,864791192536858683),(1480,864791192536604731),(1481,864793395251372126),(1482,14966907074),(1483,123160269299912),(1484,122609439637699),(1485,8781708647607618191522),(1486,9372062984418836283486),(1487,131403384914083),(1488,1008928922883293336),(1489,819747501359702073),(1490,959372835851509917),(1491,7248633898),(1492,240184850066509599230654464004),(1493,8781708629464333967504),(1494,8560293671679284551816),(1495,8389091373),(1496,139653010899039),(1497,819754099503210553),(1498,864790095776915513),(1499,6107390005),(1500,5503410211),(1501,119860994990133),(1502,981901273509650516),(1503,1008926177526276180),(1504,5704736821),(1505,981883681323606068),(1506,1153061159563149418),(1507,50583239802957),(1508,53332018872397),(1509,118479416146543790858043398),(1510,188180185373013794954013704196),(1511,837765199679496354),(1512,8191340774156578226328),(1513,1153060608599924880),(1514,136901277696052),(1515,1008905279020613691),(1516,981897980142665818),(1517,901137),(1518,11990734953972924284934),(1519,6107455538),(1520,69825297080351),(1521,1121498024188706953),(1522,1067481768373346498),(1523,436899197338927177),(1524,14351949740946371952644),(1525,436899197338689561),(1526,8523309111),(1527,1157564759191527550),(1528,7382851664),(1529,118780540864369113610452996),(1530,11879170128),(1531,69826169495607),(1532,77380587494242993550344336),(1533,128657827389637),(1534,382838407678042141),(1535,270246767524782099),(1536,1058450378587496602),(1537,4899495958),(1538,252231819058339862),(1539,68725181480989),(1540,7382769741),(1542,7600842276523591581840),(1543,139654889177185),(1544,1071986469458256035),(1545,130305551278274),(1546,128655746392175),(1547,59379332751396),(1548,118478235523397875182731270),(1549,16711680054),(1550,1040463),(1551,50583239565331),(1552,132043682994921191422674445203847115751428),(1553,1613931),(1554,869297544567750809),(1555,139654687866934),(1556,837765199746654375),(1557,14499523693536048365572),(1558,1053965466630742112),(1559,140754467332137),(1560,69825498619926),(1561,1053941277374930996),(1562,69824491544601),(1563,544968544220520489),(1564,1148521271623278762),(1565,170157302256694907607350203853116392210436),(1566,510089935508051612032952303656),(1567,1947341606001797778061369811271684),(1568,21104029974474776713742284939205853188),(1569,8781713157804047007941),(1570,6308929606),(1571,6510313489),(1572,14228652082),(1573,14497259541),(1574,409874300838453321),(1575,98966449619093),(1576,9445602264933326913597),(1577,193132549993065123368197554182),(1578,1967626488462991974164724006977542),(1579,5503361059),(1580,53332622778397),(1581,53332018634781),(1582,6375751703),(1583,8389091381),(1584,6308798531),(1585,69826236915791),(1586,6308831299),(1587,60479649718341),(1588,5369307204),(1589,13624737989),(1590,118761551651016),(1591,68724845813801),(1592,227806659448066174745609027588),(1593,68725651234845),(1594,68725986779165),(1595,8389402701),(1596,14315236404482306867204),(1597,8523227183),(1598,8265069193209423577184),(1599,11953868503369007013954),(1600,1947311891813782304171306845863940),(1601,671751),(1602,1004408280825692312),(1603,8302034751047790223515),(1604,1067456478330593434),(1605,104466155413658),(1606,1144006672785440821),(1607,76169411041232688092774554),(1608,1143997876691984407),(1609,103366643630143),(1610,436892599262306329),(1611,9445872484759595606160),(1612,128654940954676),(1613,140754468577477),(1614,1139522868595826832),(1615,175801389479963282168933826564),(1616,45084876136473),(1617,959370087072440473),(1618,1121513417821560985),(1619,7248191533),(1620,14698537114),(1621,51682751209497),(1622,68725986992188),(1623,1724175665335251888982071854546948),(1624,215509111209993),(1625,9187528011130492027040),(1626,77379554359468630516039833),(1627,436899746758762521),(1628,32946623168244965777489940),(1629,51132995510322),(1630,68725584338964),(1631,68725584339004),(1632,5704704053),(1633,7121271975400382472342),(1634,68726724976693),(1635,139103321989308),(1636,71938207566063035659657382),(1637,8523620431),(1638,5704753181),(1639,5704917069),(1640,4464494904794943995929),(1641,131403519197352),(1642,869299194237984938),(1643,50583239802947),(1644,1139513522209980564),(1645,562999986905301060),(1646,1139516821349032106),(1647,1148557006153932970),(1648,122060489056415),(1649,140202430914719),(1650,8389402709),(1651,265743168031735830),(1652,12175256455500821782597),(1653,51682549882911),(1654,75263934175139728844816520),(1655,5704663059),(1656,5704704019),(1657,270246767524896803),(1658,5503361043),(1659,851279295821291666),(1660,1062978719642673354),(1661,1062978719374237898),(1662,8043739782374401204373),(1663,119989023840512291612180484),(1664,884741),(1665,927841590474686518),(1666,9445872506752915120272),(1667,981873240057274514),(1668,117270416603001061598429188),(1669,1148547663123669167),(1670,8744675526429528850576),(1671,918838240383246480),(1672,7527113856371033145488),(1673,1062978718233223331),(1674,7382851658),(1675,1139515171880214698),(1676,1582161660513195954890786157494278),(1677,1040431),(1678,8560262142083779338376),(1679,118761551470745),(1680,14228709521),(1681,65288783480752204265234568),(1682,45084205047831),(1683,348491517981051752883863699836050584371356),(1684,120410080764051),(1685,68726658179157),(1686,68726725238869),(1687,1187967),(1688,74961665934850261261656211),(1689,68726725238861),(1690,986391685037899923),(1691,14899961931),(1692,7248076835),(1693,252231819259592726),(1694,5030592242923957305944469513764933),(1696,5030592242923957305944469513764972),(1697,69825297268767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464624,get4 s2464624 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464624 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5441dc743110d 0x34bc453889b8d0a 0x20c43d87ff1a82 0x40c049808d1a42) (w 0x20e447805f0de6 0x28c43268d3d1115 0x1bcc0818093011a 0x17c32b846f111e)) (q (w 0x1ac469788a71136 0x1ef416340838106 0x217a3dec7d50127 0x1ffe43f871905ae) (w 0x2b444386ef0e86 0x60469788a70ae6 0x1134039807100de 0x229c44d80830c9a))) (q (q (w 0x1d0c50140839a5e 0x20c535c8871137 0x221a041cd2f114e 0x34bc4538083155e) (w 0x20c546889e8107 0x220c1cd8a428107 0x1b7c32a88549487 0x18843128a990b0a)) (q (w 0x1bbc43f80e90212 0x2b4312c05f112e 0x28342e7888f0ae6 0x2a3444f8887146e) (w 0x17c44b8d2f114e 0x228c34b864d089a 0xd0455146558106 0x223c2b980ad0c4a)))) (q (q (q (w 0x113402f88970b9e 0x20c45186970c9a 0x34bc4538745113e 0x20c4518a0d0caa) (w 0x189437587588c4b 0x17c69788a70caa 0x29ac43d40838106 0x3252312c8771576)) (q (w 0x1d16503865588f2 0x1d721a1c3430e29 0x20c439836312fe 0xd0c44787150d0a) (w 0xb5c51a85728ebb 0x1134123835b10fe 0x1984327864d03ba 0x223c3ae81810a6e))) (q (q (w 0x1c403780730686 0x20c4398091011a 0xe6c38a86850902 0x34bc453889f0e32) (w 0x229c38a86850c4a 0x3543b943439a5e 0x229a312c3630b1e 0x29723aecd2f14d6)) (q (w 0x2d2c080487b9a5e 0x2b6c2f18bd910f6 0x37c2c7888f1536 0x23c0468b79025a) (w 0x17c44b808310e6 0x236039807100de 0x1c403787ff0301 0x23443d80ad00e6))))) (q (q (q (q (w 0x1bc3ae81810a6e 0x34bc453807300e2 0x1ffe2c7856e811b 0x21cc0468369110d) (w 0x30bc43b408d8106 0x1bc3ae8181011a 0xd0c445807300e2 0x290c384408d913e)) (q (w 0x1a5c69788a7109e 0x16c69384368687 0x16e048808f00ba 0x16c1b4834310ed) (w 0x14dc451808310e6 0x1cc038806f0302 0x16e4438d2f114e 0xe6c2e78ca3111d))) (q (q (w 0x17c44b87090e0e 0x223a02ec08310e6 0x1c1c1cd85cf14c6 0x21cc32781dd0e12) (w 0x1a5c02f88970106 0x227c04688a300b6 0x159c056831080b7 0xd7c02e408d83ba)) (q (w 0x228c34b808310e6 0x17602d805f0eb2 0x228c34b8cc51105 0x1c4037805d0302) (w 0xfcc5b6434380e6 0x229c048808f0686 0x1d6445186971a5e 0x21da047c05b00be)))) (q (q (q (w 0x60404783691576 0x228c34b875900ba 0x17c038806f00e6 0x17602d808310e6) (w 0x12a202fcad50ad5 0x20ec02e406f93f2 0x16e69788a700b6 0x1c7202eca490e39)) (q (w 0x75c0fc4071877a 0x229c375805a80e7 0x8a4246405b9a5e 0xd8c1864083982e) (w 0x2f419c82fa811f 0xd0e00980d88123 0x14de1cd80ad0615 0x1d7649e8c3112b9))) (q (q (w 0x27ea41dc00f1819 0x44420487380b6 0x21de02d800f001a 0x30a243dc1d7179d) (w 0x1bac37f487f8566 0x220e21d8c7e8dff 0x3062443c3551985 0x22c4c0488b806a)) (q (w 0x225e2918b9a911f 0x80a043c08718a5 0xba400e42038066 0x228e01a8c9e913f) (w 0xeb240ac0211029 0x1c7c00e43ad8042 0x1e763cb879c803b 0x1b5a3f1c08b0fc5)))))) (q (q (q (q (q (w 0x1a236ac6d500fe 0x329a36bc05b02da 0x1c7c44f46918d22 0x7610f801c913f) (w 0x20ea453cb470e0d 0x260615d883b80b6 0x27b24fcc049048d 0x13d423649fb83ba)) (q (w 0x28d623f84ad095e 0x3c008800d1069 0x5d41eb4a3780b6 0x292651785b09487) (w 0x297628984ef0a81 0x2d1c49b85c51281 0x16c0068b0494d7 0x2a8e054814c951b))) (q (q (w 0x2312557c44908fd 0x7ac463486990d2 0x2c162e688c695fb 0x2d2e46e82df11b5) (w 0x52c034899300ed 0x16c26984cb0286 0x74e0e9824e96db 0x2e6e0ea8cc903f9)) (q (w 0x19ba4d5c4b31355 0x25c46e4bcf8492 0xf7c16f83289817 0x306629386de981b) (w 0x1672614c36f0ee5 0x6ec3234c2f8092 0x81c10581ee8c8f 0x31fe0cb85b298a7)))) (q (q (q (w 0xe5a64fc34111b5 0x67c63f4cc38286 0x348634488e89993 0x2a8a0b8c1710379) (w 0x4f42d94aa3832a 0x349e02d84cb00d2 0x133e00b84cf04c9 0x34be02d874b17a5)) (q (w 0x341602d8d050e29 0x3c00680110fdd 0xadc1314d3d80b6 0x20a269fc6810cf6) (w 0x350602d800d0022 0x351630789fd12b9 0x15bc2b9858708d1 0xfae0cf83ea9a8f))) (q (q (w 0x30f602d80111879 0x16c03484c70b61 0x16c4bb867c9a93 0x343e02d8d0e9a97) (w 0x2c5a6a6c20711f5 0x2c5e02d860f0c22 0x2c9e02d8011164d 0x7ea6a7c28d061d)) (q (w 0x9ec17c4d518516 0x25b217cc1ed0c9e 0xeaa2a5c54b0a9a 0x16c4cb4d5384f6) (w 0x25de02d8976932f 0x1a24cac05b1329 0x16c023406980b6 0x12e02d804a808f))))) (q (q (q (q (w 0x2cf24e8c05b13a1 0x16c0084b3d80b6 0x3602d800c8023 0x2eaa007c05b001d) (w 0x16c5e94bab80b6 0x2fe602d8bf897a7 0x2cba58ac05b1629 0x16c5a94b2f80b6)) (q (w 0x327602d8c9c96a7 0x1a64bc05b192d 0x16c30b400780b6 0x344602d8d108c2f) (w 0x2f8a686c05b1a19 0x16c4c94be380b6 0x16e02d83ca9327 0xe4a1e5c0c90ffd))) (q (q (w 0x33f41874d5584aa 0xc241b8830e9aaf 0x356e1df80689ab3 0xecc0344d5d8782) (w 0x65c0a74d5f876a 0x9740074d61872e 0x358e02584a884bb 0x281c4b380b51a11)) (q (w 0x2ebc39389f10bfe 0x281c68440b59586 0x4361f18baf021a 0x4342fec6c10bf9) (w 0xc2205acac3016a 0x321431f410d83e6 0xd044794c858c92 0xefc5a74d659162)))) (q (q (q (w 0x50c26580689acf 0x1a3a6b4c5b30b62 0xf0c034468f8a92 0x17142d54d6b878a) (w 0x35be14183929adb 0x15ba693c6091a4d 0xa141684d718b16 0xd24020810a9ae7)) (q (w 0x90c14282d29aeb 0x1dac0174d77848a 0x5cc0de4d79940e 0x1e963d287769af7) (w 0x35f600680111005 0x8f26bfc9d10e35 0x18c42b54d81859a 0x361610a83329b07))) (q (q (w 0x29326c3c1e5130d 0xd5c1994d898742 0x36363c981369b17 0x21a6c7ca2f0955) (w 0x1ed41634d9182be 0x36560fb83109b27 0x118425584ef0895 0x32a458785b69b2f)) (q (w 0xb341fa84349b33 0x35f60078d7c9b37 0x36761ed83dd12cd 0x367e032806707a9) (w 0x2a60ca80a90201 0xc82661cd0f1985 0x5d41cb432192da 0xf040344da18286))))))) (q (q (q (q (q (q (w 0x36963e988e89b47 0x76a6d3c7d312a9 0x8d60f88291046a 0x119c1c8814300d2) (w 0x198c3308a491952 0xe346544da98c1e 0xb5c4cd4da99b52 0x23a469588e29b57)) (q (w 0x1c726d6c8e711da 0x1bac6d44daf9aba 0x36c63938b8c9b53 0x36a6d9c7d31271) (w 0x36d6184830f06c6 0x1d5a6dbca9112a9 0x36e638e8715076e 0x36c62f183d91b61))) (q (q (w 0x369a6ddcab71719 0x113468985b11b62 0x32a41c6871d1b52 0x36f62f7894c9b63) (w 0x50c03482350cc5 0xe441c68db10986 0x1b5429242359952 0xc1c49f4db19a26)) (q (w 0xcb410d4dbf92a2 0x36fa196c07f03b6 0x81c6a24dbf8e4e 0x1bb46df88d71202) (w 0xe4419681fd00e2 0x18142f183d90b6e 0x13d4247865f1b62 0x11b4517846b00ce)))) (q (q (q (w 0x8d46d48017089a 0x1bb410d81da83fb 0x351651c8932865b 0x3626d8cb6712a9) (w 0x10741f689b91a46 0x1f41488295082e 0x1734477441780fe 0x36fe241841d91b2)) (q (w 0x37064ae85ef129d 0x2adc20e4dc39b7e 0x235c54e88ec9b8b 0x1e7c6e18dc49b8f) (w 0x1bb437a840d1b8e 0x15bc20b81f501b2 0x1a424c849d0cbe 0x11342d884c308d2))) (q (q (w 0x1fc03e80170026 0x1c740a183911b52 0x8d40fe8ca9071a 0x37261b283089b87) (w 0x4326d8cdb11261 0x36ec6d8410d86ca 0x7d46e28dc69b77 0x119c2b78069082e)) (q (w 0x36ec24c849d0cbe 0x370c2f1851b1a26 0xe446d48013089a 0x32a41c6871d0286) (w 0x25720fec23503fa 0x7ac4694235971a 0x105e3288b5911d2 0x2e362f187270469))))) (q (q (q (q (w 0x1946d4c14d0b6d 0x28bc009801708da 0x24226ddc1fd00fa 0xd341844dc38a8e) (w 0x1c726e3cd6b1b8b 0x35344684dcb93a2 0x37363598ab29a9b 0x373e4aa88d71202)) (q (w 0x37460ed86ef0435 0x374e4748b6711c1 0x15ba6eacad11b4d 0x7cc0ed4dd78932) (w 0x1940a68ca89bb3 0x7f400b801308d2 0x25c4894ddb80fa 0x377e0b6814c9bbb))) (q (q (w 0x25c6f0c4831229 0x377c2b74ddd9bba 0x126403e80131952 0x7f60fe8dbb1bb6) (w 0x16d26d4c0131b51 0x36a46ddc19f032e 0x5c2368a2f00ca 0xaf415a867c9b53)) (q (w 0x96c56c81da9bb7 0x37963e989569bc7 0x1a1c4aa4de78e4e 0x21cc6f14de98d2e) (w 0x28bc2d8819f001e 0x36a66d481fd089a 0x378e2028407001d 0xae46f5c25b03b5)))) (q (q (q (w 0x37be39c85b09bdb 0x11a4032814d1b31 0x37c603d80170026 0x12642b78ddf1b31) (w 0x1ec6d480131be2 0x2d9c4a94da99bb6 0x1a243704df1925e 0x33246d4800e9be7)) (q (w 0x113456c4da983fa 0x7f4664800f1bda 0x19c1e941fd9b52 0x29c6ef4da980ca) (w 0x11341ec8de69bdb 0x37d60ee823c9bcf 0x16c439c85e31bcd 0x21742364de7945e))) (q (q (w 0x21762db8011001a 0x24826fbc7d3121d 0x1f4c3fc4df992be 0x111c6eb84689bf7) (w 0x65c6f685b109e2 0x37fe6f38dfd9b32 0x37fa700c3630615 0x1fc30c4dff8e72)) (q (w 0x381663585b09c07 0xf642268b8d1bf9 0x24ca6fecdff1bce 0xcec4774dff9436) (w 0x36244754e079206 0x3626488895312b2 0x102a57ecafd11b9 0x16c439986311c06)))))) (q (q (q (q (q (w 0x10542b7849918d6 0x1c746cc87151bda 0x102e6f38cc91bfa 0x1056587844700f1) (w 0xf642268def1719 0x10542d8838d0e3a 0x102c0fe8d990296 0x2e365b389168817)) (q (w 0x22be6e18a99115d 0x24e46f3cb67124d 0x37f6344890e9bdf 0xc3a701caa71265) (w 0x744764e099ad6 0x382e489895d11ae 0x238a619cc3311dd 0x383646e88db150a))) (q (q (w 0x24e2707cdc30dd1 0x384638585cf149a 0x25544808b5d11ad 0x255c5b389329c27) (w 0x3428d8d289c2b 0x267c20a85b09c2f 0x38663938802882b 0x217270dc2bd0cf5)) (q (w 0x225c2d8485d945e 0x28bc6dd8e1b10ba 0x256c241895890bb 0x23bc16c82fa912f) (w 0x376c2054e1b922a 0x31ac6f68dd69c3b 0x19ea70fc5b10b66 0x1ce470f4c439886)))) (q (q (q (w 0x7f4205885d1992 0x5340318d3e9c43 0x3862711cc6b0b6e 0x38841ec8e2308c6) (w 0x7f4205885d1992 0x375c6214e218bc6 0x3465485231bda 0x21746648e1f1c42)) (q (w 0x217670e81fd0816 0x259615e896500ed 0x44621c5e31c31 0x259433d873b0a46) (w 0x28bc6dd8d290b62 0x217420581fd07b2 0x96439b867c8e77 0x2596205885d1ad2))) (q (q (w 0x259433e8aef1005 0x12fc4cf8d6904b2 0x259642e840b03fa 0x1c54577cad1146d) (w 0x387422687330c1e 0x1a026ddccc912ca 0x386663585b70722 0xf6470c84631885)) (q (w 0x387470b840b03fa 0x1cec664885d12ca 0x2a4c49e41fd9b76 0x1cee6f487068817) (w 0x103a42ecad112b1 0x35ac185496580fe 0x36ee1d088de9887 0x191a70cc3510619))))) (q (q (q (q (w 0xd4418446478e8e 0x38860ed80769c3b 0x2592711c34f0619 0xd4406d496580fa) (w 0x23a2712c30f0612 0x38a65648e279466 0x1c1a715c5471279 0x24526fece291bfa)) (q (w 0xe442dc4e29812e 0x1a0426886da8723 0x38b66ed82590cfa 0x1dfe30786d10efd) (w 0x42568cad112b9 0x254a717c4050c1e 0x2a4c6d94e318fa6 0x2c6e1ff8b1a9c67))) (q (q (w 0x38d615a82af0521 0xc2a292c6050a49 0x1f45874e3786c2 0x38e652485b11c3e) (w 0x23b271dc00d0299 0x125c31f4e3d83d6 0xf7c4804e3f8932 0x30543914e419226)) (q (w 0x391650d89309c87 0xd3c71182310665 0x2e4c49242318cce 0x391e0cc8dec9c47) (w 0xc3a58ccb191695 0x304403a4b4b9bda 0x387c36b80a71c93 0x4c69f4e4b8b66)))) (q (q (q (w 0x393e2db8b6b1c9b 0x28bc03280670b62 0x391c2db4e5188da 0x33403b4e538b62) (w 0x76a72ac06904c6 0x395e0fa8a4b9496 0x4f40a38e4900d1 0x39660ce80aa9c93)) (q (w 0x266a72dc25d0cf9 0x1814007499b87be 0x14745874e5d8c12 0x39866f48ad49cbf) (w 0x239a731cab71bc9 0x120c4914e65998a 0x39a60fb83089ccf 0x1d4525c1f11495))) (q (q (w 0x1b5c05386b10cf2 0x119c2b78e1f1c96 0x198c33084991492 0x292673085b30b62) (w 0x19f2735c14700e9 0x1b6a736c6d304a6 0x387c7258e6f80f6 0x39c62d884d10ade)) (q (w 0x26cc09483690381 0x39ce0f881da9367 0x393a607cc0f129d 0x11b4517806500ce) (w 0x39d672d80769c9f 0x39de0668aef0da6 0x1a42268e6d15dd 0x119c226856f1cee)))))))) (q (q (q (q (q (q (q (w 0x1dfc52486111c9e 0x198424c848f092e 0x120c6be448f9cc2 0x2b42727ca370eff) (w 0x186273bc6b10e46 0x292424789e712f2 0x399c5684e799cc2 0x21fc37880271cf7)) (q (w 0x39f62268c110cfa 0x98e03d82630cf9 0xa0413e84331cf5 0x39f413187510cfa) (w 0x1ec0ce81930db6 0x29242478e7900fa 0x39840fe844d0cc6 0x19040c68e1e84c7))) (q (q (w 0x16cc24c8497145e 0x123e3038e050b62 0x292619d83471159 0x39e62d88e1f145d) (w 0x39ee33d82b70d01 0x396c33e82531ca9 0x15bc73b8e7b0996 0x113473d8a2f1c9e)) (q (w 0x120c49e4e779c9e 0x198424c8e769cfb 0x123c73c85e30c0a 0x321a73bce6104c6) (w 0x38142d98499092e 0x98e1318e770c12 0x22f273bc72d0e29 0x39dc7314e799956)))) (q (q (q (w 0x98c71c85e3089a 0x36161a78d849cc7 0x1d5a052c0a50071 0x1c5470f8dcb0e5a) (w 0x98c3308e5108ce 0x22bc4784e519cc6 0x240c65588c0915f 0x22bc5c78e7f927e)) (q (w 0x24ec73c88fe915f 0x16dc726814c971f 0x11b4517806500ce 0x1c8c70d4e4d9cc6) (w 0x1ac44c0823d066a 0xa2c14086631a96 0x1a464e849d050e 0x394c0ba84cb18d6))) (q (q (w 0x178c302856f015a 0x1c5470f839b0c62 0x39442478e4d0e3a 0x392a247c2631cc6) (w 0x2c3c26586110e56 0x12642b7871500fa 0x123c4038a2f18d6 0x321c2d94e4b84c6)) (q (w 0x1c5472587570c12 0x1c744e88499092e 0x201c58784cb18d6 0x98e131848f00fa) (w 0x1582247c2df11fd 0x7ba643c56502ce 0x183c39e47a58f4a 0x2252725cb0f1cbe))))) (q (q (q (q (w 0x5d45724e4d8f2e 0x39464c4894a95cb 0x23d2634cc6911e9 0x14d46344e5f9472) (w 0x202a634c8f511f6 0x2d9c47e49c7938e 0x39b40344e6391ea 0x1a273cc00d0282)) (q (w 0xa7c1274e81827a 0x1b7a127c389070a 0x243213ac6e304ea 0x183c587438597ae) (w 0x1b6a5ebc5b30b6e 0x388633e89811c42 0x3a0e26886050b61 0x30fa742c9e70b61))) (q (q (w 0xd3c1844e8796ea 0x33e62688cf89d13 0x266a745c25d1c41 0xa424cdc2df067e) (w 0x134467d4e8d8596 0x3a3e069856e99f7 0x16d2748c547127d 0x36f44ad4e93832a)) (q (w 0x3a4e0ce8e929d2b 0x244c48685cf1211 0x243c44f88e89d2f 0x3a1e4e58e869d33) (w 0x243a74dc1710c85 0xc225bdcb7b1502 0x3a7e6b58e9d86ba 0x3a861868421061d)))) (q (q (q (w 0x3a8e41d8a8d0665 0x25544a583071271 0x3a9e2c58d1e9d4b 0x21da754c2030cb5) (w 0x2bb44984eab80ea 0xd9c06d4ead929e 0x2372757c30f0612 0x1bac1314b05960a)) (q (w 0x3ace729830e9d63 0x2b3673d8cfb1599 0x2c3c75ac07d1bd9 0x236a75bce531b32) (w 0xc3275cc8c31566 0x2fb446d4ebb8dfa 0x2fb44804ebd913e 0x380c49f4bed9226))) (q (q (w 0x36a456c8eb29c07 0x37a43848e129b53 0xc2a709c39b159a 0xd845688e131ca6) (w 0x11345178da90dda 0x11ac32f846d1d62 0x3af4582446d84c6 0x1bb45688bed97da)) (q (w 0x197c758844d1b53 0x11ae236826308d6 0x125c236c6f51909 0x16242b780d71a3e) (w 0xc22709c26308d6 0x35ac3a7842f050a 0x35c0348e1306c2 0x98c2c4856f03fa)))))) (q (q (q (q (q (w 0x197c6d4846b08ce 0x36a61318eb1089a 0x15bc6d48c6b1ca5 0x36a6131846b0b12) (w 0x39c443889e71821 0x1a40678da91d62 0x119c24c856f01ae 0x11ac2b78eb708d6)) (q (w 0xa2c1854e138932 0x2aca738c6fd1d76 0x235c4808eb38d76 0x36a47098ddc9d77) (w 0x36a6131865f1d62 0x1dc03c80751c9d 0x3ac6729856e9c27 0x120c6d84ebd8df6))) (q (q (w 0x31ac75e4ebf846a 0x11ae131846b1b52 0x3ea4dbc07f136d 0x2a7446340fb9d26) (w 0x36a637a8714953b 0x1b6a131c26308d6 0x3a235c67b1cf6 0x181c2d84deb9bd6)) (q (w 0x52430485b49d7b 0x3b0e68d87a69d83 0x1dc03c807515dd 0x3b146898dd49d8b) (w 0x1c45178d29089a 0x85c6f54ec784c6 0x173c49c4217801e 0xc3c08f83089d93)))) (q (q (q (w 0x343c6aa80689d97 0x113433084671d8a 0x35c131807103fa 0x3b36763856f019e) (w 0x3ec1188ebd0de1 0x15a47538c6b1a52 0x3b1c1318ecd0932 0x23c2d040fb83fa)) (q (w 0x2ad2118cad90cce 0x3ec11846678762 0x113476684990ad2 0x355470940fb9d8e) (w 0x8c62338d0f00d2 0x96c1c983b108d9 0x13d43028e13001e 0x31ac2348e05100e))) (q (q (w 0x3a9c13180710462 0x33c06b81fd0dd6 0x3b1c07d85890ade 0x35c375823088db) (w 0x2adc11a4231819e 0x31ac3758d131d7b 0x15bc1188e050bc6 0x98c763807103fa)) (q (w 0x1bac43880fb089a 0x1c40fe82311c0a 0x33c236826301f6 0x3ec37d8ec70ade) (w 0x8c6130839881f7 0x11b603483b31aa9 0x235a6aac23b057d 0x2aa44814e3d9c7a))))) (q (q (q (q (w 0x3b3665088c09d8f 0x76a767c9331206 0x11346fd4ed184aa 0x3b4e1df871c9bf7) (w 0x1a276ac2631ad2 0x16c42d984f10286 0x2fec6948dfa9daf 0x37526fdc263082a)) (q (w 0x3b5c12a8393077e 0x1f4c45d4ed9889a 0x2e3c6d98a0f1db7 0x1bbc0548da5024a) (w 0x1a40e0846701ba 0xe6c73083bf19be 0x181c007825b0726 0x127476c85e30c1e))) (q (q (w 0x7f422686610932 0x5246fd801301f6 0x3761318bd70286 0x1bc41088d55042d) (w 0xe3c6dc8605001e 0x16dc73086d50cc6 0x37476c8bfb100e 0x1c740fe82631bf6)) (q (w 0x342c57740dd9cc2 0x267c1458e210292 0x9641c982590292 0x16cc6b48ed509a2) (w 0x98c0fe844d0b62 0x2cc470b412581ba 0x1a020e0c6110296 0x2e3e2db8217871e)))) (q (q (q (w 0x385a66fcab71005 0x1a40ba8cdf1cb2 0x178c1cc825904be 0x337e5c785af0462) (w 0x8c2685c5af0729 0x4926aacd130b5e 0x36ce0fe82631a16 0x19ec398871b1d89)) (q (w 0x33ec6d98d2908d6 0x3740928d55089a 0x3b12398c1fd04c6 0x35746aa8cdf0382) (w 0x1cc42268b8f09e2 0x37413181fd024a 0x342c6948e1281bb 0x1bac0fe826316b6))) (q (q (w 0x2d3c6b4412581ba 0x98c0fe871d024a 0x15bc0ba8c8e824b 0x28bc6358d5f0932) (w 0x98c07d84f10b5e 0x4941318b8f03fa 0x19f20fec0dd1b52 0x3a2c26880770db6)) (q (w 0xe3c14586eb09a2 0x16c42d98d690292 0x98c09281fd133e 0x105c6d3412581ba) (w 0x1bac2268ebf0cbe 0x49406e80fb0e3a 0x178c2268ebc81f7 0x374375812503fb))))))) (q (q (q (q (q (q (w 0xcb220bc0dd1b52 0xa2c03f8e050cbe 0x105476b8b0f071e 0x3ec20b85b10b66) (w 0x37606e8263024a 0x201c67d8e7b0021 0x496128839281f7 0xe4a131c27d0725)) (q (w 0x794328432d8556 0x24b45538938871f 0xecc1288e8c882f 0x111c07d8e608e63) (w 0x3b4c0344aa781ba 0x111c2db8143154e 0x11946ad4b8f81ba 0x11843304cdf8e3a))) (q (q (w 0x2a0a5c7c0dd171e 0x22d267dc98705ce 0x23da3b0c8f70ec2 0x208438e4d0b867e) (w 0x2e3c55385b7100e 0x2a9e06e8447002a 0x10ba5c7c8211695 0x7f26aac3930556)) (q (w 0x111c07d8aa70dd6 0xd846aa41fd81ba 0x3b244a54d5b8762 0x23ec2e788f69b67) (w 0x2e365c6891e9bf7 0x385e30286090021 0x244c4808a851279 0x36a40fe85b09c43)))) (q (q (q (w 0x37606e8447154e 0x7f62058a331d49 0x23644ab8dcd1205 0x111e1088e728817) (w 0xdd2553c287057d 0xdd6219842f0376 0x36a6466820711ed 0x249272ccd0f1d5d)) (q (w 0x1bd43214e8b9722 0xa1c21a4e8d8df6 0x5242dc4ea58862 0xcfc6d54ebd8022) (w 0xe5c15a82649b57 0x13340084ebf872a 0x15cc06a85a09d93 0xfb46c54ed58ad6))) (q (q (w 0x28866ed8a209b17 0x190a76cc00d164d 0x3b4276ec645093e 0x15aa5b9c3b316e6) (w 0x1a2586c573161a 0x16cc2d88143098e 0x3b8669b866c9dbf 0x134433e82bb0db5)) (q (w 0x3b8e689826103b6 0x602772c4751261 0x340c5938c3d1b56 0x2c9e1ec8405080e) (w 0x36ae49385cf1255 0x100c202800d164d 0xecc6b74403880e 0x35be35d86e0964f))))) (q (q (q (q (w 0x3b9e463833f11e1 0x3ba61a283491155 0x3a8a775c0d70ae5 0x1d44208077069a) (w 0x238c19d88f69083 0x238419d88f49d47 0x3bbe16386e29ddb 0x228a4b0c58f12c1)) (q (w 0x175c5224ef181c6 0x17bc48e4ef38bb2 0x3bde30485b29deb 0x1b7a77ccb351209) (w 0x15ca449c94b1126 0x33146e94efb819e 0x26ae4d585b09dfb 0x117a77fc3ed0725))) (q (q (w 0x163c6274f018faa 0x6f2781c56b0ae6 0x372782c18d02d6 0x14246744f0789f2) (w 0x1764666870a9e13 0x1ce13f80729e17 0x3c362268ab901b9 0x301a787c5870ad5)) (q (w 0x132c27d4c078752 0xd4019865a9e23 0x1a840d6864c806b 0x3c4e12c8068835b) (w 0x3c5603481b91db9 0x196278bc4eb0c99 0x8161028f198d9e 0x24da78dc1610c59)))) (q (q (q (w 0x13ac5494f1d8bde 0xe4c0a18f129e3f 0x3c866878f13872a 0x31ca791cd6b0861) (w 0x327438e4c738bb2 0x3c4c6b38da29e4b 0x3c9e28086569b47 0x19f261ec00d1879)) (q (w 0x39246ef4f2984b2 0x16cc25f8efb0ae6 0x3cae18c86e89bbf 0x375a796cd5f1e25) (w 0x3b626ebceeb01ae 0x117a797c3ef07e2 0x6cc76e4f3198c2 0x36f66de87229e67))) (q (q (w 0x1a02661ccc300d1 0x20f279accc30996 0x10da41ec0190b9e 0x238a79bc3690376) (w 0x95c1484f398a8e 0x7cc6da4f3b83e2 0x3cfe63585729e7b 0x1e426a4f4182da)) (q (w 0x3d160fb8db49e87 0x16c27a3cedf0ff1 0xee47344f4989e6 0x3d3666289109e97) (w 0x24627a7c2f30ac9 0x11d45954f5181f2 0x21423a848a9ea7 0x61c59640858116)))))) (q (q (q (q (q (w 0x3d562d0856a830f 0x1a8c32782770e11 0x3d5e540892c8d47 0x24aa7acc5530dd1) (w 0xb644734f5b8bde 0x7dc11e4f5d921a 0x4c06d4f5f86ba 0x357c1f784329ec3)) (q (w 0x31f60088c7c9ec7 0x358a7b2c54711ed 0xe526b1c6330376 0x3cbc1ca4f67856a) (w 0x3cbe0a185b70a36 0x261a7b4c259072d 0x156c37482e705ca 0x75c79a4f6b88aa))) (q (q (w 0xd1c4604f3583f2 0x240c7488a5a9edb 0x261c5ac88049edf 0x176452287d71ed6) (w 0x1ba417282e70402 0x3dc62c78d1e900b 0x3c3a7b9c3c31cd1 0x14fc31f4f759e1a)) (q (w 0x1aec6e087229eef 0x3dee678896c9ef3 0x1ba415181d11a31 0x180c23b8f7b0e4a) (w 0x1fb42ef4d198a8e 0x34623f6c0590bbf 0x87c50089fd0a1a 0x228443588330cc6)))) (q (q (q (w 0x346673e84830d76 0x34626c0c2111b01 0x240268cc6611eea 0x7fc06f831f004e) (w 0x346455b431f87b2 0x3dee73480689a33 0x1ca2179c2f30ca1 0x120c7bc431f863e)) (q (w 0x3bba68ccd191ef3 0x3bbe0368ba90f76 0x17641d58f6b1489 0x3dae384870704ee) (w 0xbbc2738cbb187d 0x7b438487070752 0x34644924f7d91de 0x139c7b58c3e9eff))) (q (q (w 0x1c24383827702d2 0x20dc45285a305d2 0x2b4430e869710de 0x3df468c895d13da) (w 0x22942d18ad113da 0x34644ae8697106e 0x77452b4f7d8c3a 0x1a5c1ae8a5793da)) (q (w 0xbbc5c14f8192ba 0x21246b44b838e12 0x27b40f68b829093 0x20dc452848115a2) (w 0x3dfc7c088ef0d2e 0x3df44a886630cc2 0x1a2568cd1912ba 0x3444bb4d1983ee))))) (q (q (q (q (w 0x3c42700c71d1c02 0x32743898f7d8a7e 0x25dc06e871d1a0a 0x1c7434285449eff) (w 0x130c263847e8a8b 0x25fc729808e9f03 0x12a47c084fb0d0a 0x14fc1de80490b2a)) (q (w 0x151464e8f07193a 0x18246a0408f86c6 0x35a415a82610c0a 0x3c940318da31986) (w 0x19dc0ed4d4180ca 0x32c0b688290b6a 0xf3c184830f0472 0x178c25f80651e4a))) (q (q (w 0x25fc1e78e89115e 0x19479286851a82 0x1984568808f1efe 0x34dc68a408f8cc6) (w 0x390c48f85e30197 0x19847ba808f0d76 0x22be77a8ab6811f 0x1a54661408f811e)) (q (w 0xd742a246958286 0x198c0478545878e 0x25dc38e408f95a2 0x1aec786806e9a6f) (w 0x1aec36f852700df 0x165433180491a83 0x3bd63428da38cc2 0x1c62783cad10e3a)))) (q (q (q (w 0x3c1e5688f070eae 0x8f47bac35b1df1 0xa1c14589fd03fe 0x3dd40964f7f8d76) (w 0x3dfc1e881b702ea 0x3747be8d5d0d76 0x198c024808f15a2 0x3bd433085951e0e)) (q (w 0x3bd635d8f74836f 0x3dd614582870479 0x6dc3ab871515a1 0x27f477a8b50836f) (w 0x25fc35d80490dc2 0x1a144cb86610cc6 0x6de5688f07036e 0x8f25a8c71d15a1))) (q (q (w 0x27bc6d14ef58426 0x163c2b549ef836e 0x247453d891e9b47 0x6de4f781b71e0f) (w 0x18246918d9b1519 0x16545158edd0c0a 0xda4024874d0376 0x3dfe29c846a93df)) (q (w 0x16c26580dd09f6 0x1a146a04f8393a2 0x198c330804916a2 0x198456881b71f06) (w 0x1aec5a1864e96a3 0x1c7478889d09687 0x27f40ff8b430d0a 0x1245a8849f0932))))))))) (q (q (q (q (q (q (q (q (w 0x198456881b706d2 0x3c745404b518cc6 0x287c6184f1d9272 0x1bc4a585270bde) (w 0x15ac78e8d410d0e 0x3744f783690092 0x198456881b716a2 0x9c47e406f8cc6)) (q (w 0x1ca406f89a307b2 0x17bc6188c1d08ee 0x7fc5a186871296 0x2f6c4fe8a0116d2) (w 0x124037858f1396 0x2b440db89ef06d2 0x2d4435d86630cc2 0x9c3428b54804f))) (q (q (w 0x6dc1b486610092 0x12cc52c40278cc6 0x30c2037cd151502 0x6de327881501da) (w 0x76615981d90439 0x287e4a986bb00dd 0x246252cc2591a69 0x1d5c38a4b4399a2)) (q (w 0x241416c8b4296a3 0xe6c6ae88b111be 0x2d0e5a88f0f0e3a 0x2d562658f7f1e21) (w 0x15dc3914b439686 0x3746e58b4296d3 0x1984568808f004e 0x2d0e06e866116aa)))) (q (q (q (w 0x28fe51f8577156d 0x2d5650088b11232 0x34e422a829d0f85 0x26bc5408b21183e) (w 0x28fc45d86870fa6 0x2f6c01a8a0113fa 0x1bc474429d9396 0x2adc40489ce8f87)) (q (w 0x2ffc48c8a0f08aa 0x27f4458834719e6 0x272c5ed80351402 0x1d3438a48098d76) (w 0x1c741cd8809147f 0x202635d8f0f0f86 0x17d415182750161 0x2adc4e78ccb0c3e))) (q (q (w 0x2f401586bb17b6 0x252c49c8347053a 0xd435d89cb1176 0x2c635d806f13fa) (w 0x30c662787e90b65 0x20243e180b10ae6 0x198406e8b430d76 0x2c6013808f15a2)) (q (w 0x33a463d87a31115 0x280455b8b211996 0x19345338d150dc2 0x21e447388e911c6) (w 0x294c4c648098d76 0x318c4e78bcb18ce 0x3e41a389090fa6 0x215c446881f1272))))) (q (q (q (q (w 0x2d5414e8937116a 0x320214ec6bb1012 0x117413888098a02 0x193437086df1402) (w 0x12746a0488b8c9e 0x222c47185871e1e 0x202c43c84810c3a 0x9c469c87a4893b)) (q (w 0x193c3708c0913fa 0x21e4405849d11ce 0x177c60f449d8d76 0x177e22e881500b2) (w 0x28040f684e11011 0x193c3268bdb0dbe 0x83a404c6bb1396 0x1f543d6845f036e))) (q (q (w 0xa5c02c877b0872 0x28044fe81e503da 0x2f6c3708c67006a 0x20244e5864f0c9a) (w 0x55424e81b78d76 0x2c4342821f12ee 0x19842408ad1011e 0x313c6cc449d8cc6)) (q (w 0x11404987e48f5b 0x27f414b85010127 0x15437086df1402 0x1874404c80900a6) (w 0x1aec3e18685043e 0x198c24080b1093a 0x1b2a43cc661011e 0x1b7c14e85d10c3e)))) (q (q (q (w 0x87c0db880900a6 0x1dc43ea429d8d76 0x10e4087845f005e 0x28041a381a90172) (w 0x1bc02a88bb0c9a 0xa742ac81b71012 0x127435d87c310f2 0x2c4342821f0b46)) (q (w 0x1984240808f004e 0x7b42ef40278cc6 0x223a037c64f0c9a 0x185c490408f8f46) (w 0x2442058cad1004e 0x205432640b99782 0x132c72941b78c9e 0x15cc6dc8dcb053b))) (q (q (w 0x177e4cb8718893b 0x9c35d80b11b79 0x1eea013c027143e 0x3df46bf40b18f62) (w 0x2c2a365c74d01ba 0x15ca3b8c39d04e2 0x13e427987b19ca6 0x1c6438a83bd193a)) (q (w 0x20260c78bf88f87 0x6de0db82dd19dd 0x1ba43cc0271249 0x1b2c342897702aa) (w 0x1b2e30e87050b46 0x5a414b8bff1145 0x2b1c4c4806f0dc2 0x1b2c4ab86870d66)))))) (q (q (q (q (q (w 0x2f452087f10056 0x3c34787893f1d22 0x280c46088ef068e 0x187443c89ef0e9a) (w 0x1c1433086630b46 0x21bc41b88a515a2 0x2052365c02712b6 0x151433140b7816e)) (q (w 0x2a6a2a2c87915a2 0x82432c488b8f3a 0x2fa432585648413 0x2b5a4f7c02b05fa) (w 0x1947888429093e 0x12406e8dcb0e3a 0x19843318bd306d2 0x127e2a2887915a2))) (q (q (w 0x291250fca531489 0x386a4f7c69913de 0x2f41a38db91516 0x2b4449f849f1182) (w 0x151447786cb12b6 0x2b4406e849d004e 0x1b8224ec8790d96 0xa5e35f8659052e)) (q (w 0x2ce224fc0d30ffd 0x2ea436f86e50d7a 0x16cc654861902f2 0xa5c7868573189e) (w 0x24fc24f864f03da 0x1a144bb8155036e 0x87c2a288ef093a 0x229456886610cc6)))) (q (q (q (w 0x1b2c4a8886f106e 0x307c0f741b7804e 0x1edc4c3878717e6 0x9c416381c90f6a) (w 0x3794370898908aa 0x20dc4528a91052e 0x255c359868710de 0x2b47b68e1a893b)) (q (w 0x15ac2b9839b0b1e 0x198406e871d1b72 0x6dc24e893f12b6 0x198c10f86cb12a2) (w 0x9c2a288ef15a2 0x15ac2268de490f3 0x2f92563c58f1517 0x36465485b7002a))) (q (q (w 0x1f4c2268573189e 0x151443c8b33158e 0x6dc4ab849d127e 0x87c33086cb12a2) (w 0x2012013c0270cc6 0x320c2e78e97112a 0x1bbc47b41b78a8e 0xff4308873c893b)) (q (w 0x1b2e4bf830e8a8b 0x3ea402cdd700d1 0x3ca46b440fb89a6 0x16cc6f6857290f3) (w 0x1c22568ce1f158f 0x1da56bc9051b76 0x3cb259cc4051756 0x1bbc4804b4387e6))))) (q (q (q (q (w 0x151c37482df16ab 0x1d7a5ffc913127a 0x286c3fb4c638aa6 0x319e007800d0022) (w 0x1bbc640cb191891 0x33be3038b2e99a3 0x1ba2679cdb312a9 0x196a18ec65b063a)) (q (w 0x142c3394d4192da 0x291412487d70cde 0xe6c0b482770726 0x1a34544802309ce) (w 0x142e5198b59149a 0x22225acc2d70d15 0xcfc42c4085810a 0x222654288fc90b3))) (q (q (w 0x25b26bfc939121e 0x24ea6d9c5530be2 0x36f647f82df1506 0x24ec2a38a5b1221) (w 0x212626888489baf 0x16cc2b981971bd9 0x2d2e5a585b29c37 0x387e0c083a11a79)) (q (w 0x38ea6d4cda90ec1 0x191471dc18d02d6 0x267c03a4f118b66 0x161c6f6856c9e3b) (w 0x2dc448f4f298b66 0x37d66fa89ec9edb 0x28da7bec2cf0859 0x19427bfc3fb07fa)))) (q (q (q (w 0x28c22f80b303de 0x154c09887a10f9a 0x268c4b68eef140e 0x20cc16f8aab041a) (w 0x302432c88a110d6 0x253c32b847708f2 0xa3474f8c4e8147 0x15ac72486d70b1e)) (q (w 0x16cc25f8ad10ae6 0x3c3439585b10996 0x198433180270eb2 0x190424b8f0e8167) (w 0x161c2d98ad1031a 0xc22059c6610166 0x313c1ae842d0476 0x15cc2b5818d0b1e))) (q (q (w 0xff450c839b0b66 0x1984331802715a2 0x1d6405986a901ba 0x32e35980ca8263) (w 0x3c3c059813112aa 0x198405986a901ba 0x243467289088167 0x38240db88e28263)) (q (w 0x283434b81dd198a 0x4c45d789cb13da 0x1b5c1ae8f728263 0x132c098842b036f) (w 0x198c2d185b30b62 0x310a74fc7590166 0x3bc5804c4386ba 0x9c74f8bfe9ddf))))))) (q (q (q (q (q (q (w 0x20f43834e9f8166 0x3dce006800f0d2e 0x35fc4d5c6b31355 0x2c643744f838dde) (w 0x2cc7c180269f0b 0x2c41634f879d3e 0x13fc674824b0163 0x19b433786df0dc2)) (q (w 0x1acc14b8da714ce 0x3e1c4898955127a 0x87c2d18e9f1bd2 0x246274fc0b30cc6) (w 0x331427388851ed6 0x241434b89ed0c9a 0x6440cd812a9ed7 0x283401a8f6a8323))) (q (q (w 0xa041e94f6b9396 0x2cc7b543d3932a 0x2ce0138e9f0e8e 0x9c74f87471245) (w 0x11dc4d140b38166 0x3e1e0088f729d3f 0x2b427c4c4d110a5 0x31fc5684f8b80fa)) (q (w 0x3e3601380b30e7a 0x19e47558a4b00d1 0x16c40a3813d0996 0x1ac433184bf0b66) (w 0x10d2525c0270da6 0x1a41678e730472 0x634265867900ea 0x16cc2d88147027a)))) (q (q (q (w 0x2cc3318a4b097e 0x3e2c7c68ad10e6e 0x1ec5684239804e 0x3e2c7c682390db2) (w 0x36ec74b8a0c8473 0xa341478709061e 0x4c46ed86850d5e 0x65c6f684cb1ee6)) (q (w 0x12fc4ba85b30b62 0x2cc7c185a30e7a 0x1d2098c239004e 0x19e40ee81ff03b6) (w 0x16c44f68659028e 0x1b4c7c384bf0b66 0x3e0c09886b10da2 0x1932098c0270472))) (q (q (w 0x281c34d87cd08be 0x28e450886b0146 0xd044768961117d 0x28c1ee8aeb1602) (w 0x11e423b89a3041a 0x3c3460486590cae 0x228443588330902 0x240416f8559129e)) (q (w 0x9c7c686b10dde 0x244c331821f0cc2 0x9c0988bff0262 0x3b740c68f288147) (w 0x370a098c5b31c7e 0x2c6464c86e9198a 0x37b4259830b0cda 0x3b742d985b10832))))) (q (q (q (q (w 0x35fc0988a190736 0x1fc20489751bd2 0x1984051813100fa 0x9c05986ef0e7a) (w 0xb7c65d87068473 0x1a5c5778d030032 0x4469e800f001a 0x8e47b5854507f6)) (q (w 0x28c098873d0dde 0x8e601386610166 0x6233cc51d0b61 0x3c0068d03150a) (w 0x2bae69e8a4b8022 0x32ee6f48ee11afd 0x32ec3698f3315d5 0x1ac409886ef1ed6))) (q (q (w 0x2cc05182390cf2 0x4c45ff80270cc2 0x9c33080b30146 0x2ce69385b08147) (w 0x243a098c6d112f1 0x1b6211cc90716ce 0xc2a4bcc07d00f6 0x3b746f684130832)) (q (w 0x25dc7244aeb8b66 0x12fc2d8813d0996 0x3a2265dc5b315a2 0x8446ec4d2783ee) (w 0x4f40a08829001e 0x132c79289770cee 0x16cc25f89750b62 0x320437780269b77)))) (q (q (q (w 0x28c6dd80a31976 0x139c78b4c81804e 0x36ee3a18bd29977 0x320605180271902) (w 0x3204051872b165d 0x1d045974c81804e 0x320664086629bb3 0x1c7271fc6b31a29)) (q (w 0x3c0c6684e979666 0x38e459785b30e86 0x320433080a3004e 0x12cc3428b7099a3) (w 0x8f40ff89889dc3 0x1c7418283031072 0x1ec252891f1dc2 0x38e4568856b0ae6))) (q (q (w 0x38fc6bf44a58b62 0x16c437784b3094a 0x28c0138cd11136 0x28e3318c810cc2) (w 0x3d32252c743165d 0x320605189590d2e 0x20141fe818d1ef9 0x20166b5835d15a2)) (q (w 0x1d1c39e854515d5 0x201449d8a3d129a 0x132c4908c8111d6 0x198c01385b30b62) (w 0x28c4ac86970cc2 0xfec1fe8ed8900b 0x3206051892095d7 0x201601388051b76)))))) (q (q (q (q (q (w 0x33463778dd711fd 0x16c46ebc4b316e1 0x201406589529c73 0x2fc05b40cb8146) (w 0x25644d58952816f 0x1bbc5fc8dbc900b 0x39ac2d949ab8e86 0x2d0479d4dbd897e)) (q (w 0x19d44168069059e 0x16c40a3813d0996 0x256434b84bf0b66 0x1b443698ed90cc6) (w 0x320401380a30196 0x32e64080271b76 0x244464089ab004d 0x28c06588050146))) (q (q (w 0x3a419e83248147 0x201619b88ea8197 0x1cf24d5c9790a89 0x1bac0514b419c36) (w 0x39ae26185b09903 0x29b2770cf5b1ead 0x29b649986ed08ea 0xc2278bc1d50075)) (q (w 0x81c6064a97952e 0x33944a84c0d81d2 0x120c3758f29927e 0x303a79dc0a31e67) (w 0x3cee79d80a30dd6 0x3d36498845b1d59 0xaf426881b30019 0x1a0421784371c26)))) (q (q (q (w 0xa3414289850cfa 0x35ac18481f504fe 0x1d3c1b08f771e2a 0x120c4924f578b26) (w 0x3cec3328f571ed7 0x3d5e05186eb0146 0x28a7b9c4cb0b61 0x2bfc4994f838dda)) (q (w 0x3e2e2418f87927e 0x3d5e0518f570cbe 0x3d5a7c6ca1b120d 0x29fa7abc0a30dd6) (w 0x6cc06d8ded002a 0x10bc21b89650376 0x18c7388309050a 0xd847bb8f151ad6))) (q (q (w 0x3e0c7b585930e9e 0x3d5c79d80a30cca 0x24cc22d823492cb 0x197c11ac483127e) (w 0x32047ab80a312ca 0x28c3768eba92cb 0x286c498865f12ba 0x1bac051895d0d76)) (q (w 0x15aa4b2c0a312ca 0x16342b54a7f8b12 0x3432738c0a30cca 0x119c357828d0dfa) (w 0x19940518e7101ba 0x1aec35989569ce3 0x39c673889649e2b 0x381405186fb0ad5))))) (q (q (q (q (w 0x3b8237dc0a30cbe 0x29fc70a86bb1436 0x39c437d89649dc3 0x259652088c08df7) (w 0x2c1c4ae4a41927e 0x1f47374e719262 0x3cee35d895c9cdf 0x382a7abc2b90439)) (q (w 0xcdc4274e0b9b7e 0x236448188ef109f 0x382a5f6cde117da 0x3e2c7384e0b8df6) (w 0x1bac0518e0b0cbe 0x33144774e0b8146 0x1bec6f086970906 0x2b42640cc811ce2))) (q (q (w 0x125c65985b3031a 0x1bac6ee44979e1e 0x382c640865f092e 0x2bda24bc0a30df6) (w 0x1bee49286bb1722 0x25444688eb311f5 0x23c237dc6fb15a3 0x1bec48a88c71d66)) (q (w 0x243453d890e8df7 0x1d2c5014a7b922a 0x1c647bb8c9c95ef 0x2bdc37d87490b26) (w 0x28c24b86651f06 0x2e4635d8b348ccb 0x2542640c6bb1f1a 0x32ce499893f15f2)))) (q (q (q (w 0x3d2464e4c819902 0x37763a487190e2a 0x199432f8af71901 0x125c0518ddd1f06) (w 0x3a641c588c68ccb 0x255a605cc0b012e 0x302c47788d90716 0x286c5e089069817)) (q (w 0x2f4c6e98f151692 0x34bc37d4b498e96 0x199424b80a31816 0x2d2464046fb9f06) (w 0x125c05186fb0cbe 0x16c237dcf830cca 0x2d2638c89d1134a 0x19142688edd05a9))) (q (q (w 0x1ab40b781730b6a 0xa3c5a48b2307a2 0x1bec3a487190e2a 0x1bac05184970cca) (w 0x1a1c47441738146 0x2324103822a8ccb 0x25dc75b422b91e6 0x16cc2b5816d01ba)) (q (w 0x5cc58a87010ade 0x2a0a051c0a3092e 0x2a1448041739632 0x1bee65588be892f) (w 0x36e053816d01b5 0x5b660784831e51 0x1c064a7848312a1 0x3b3a0b6c6eb02d9)))))))) (q (q (q (q (q (q (q (w 0x146423f4b499d22 0x302e51784a70892 0x12c2640c6eb1ed5 0x164c0248a550c7a) (w 0x16c42d98a2f0152 0x120c3758b488963 0xdac3758bec9693 0x28c2c9870306c2)) (q (w 0x2fb60b68c810e9e 0x2d226eec5971691 0x2fb46ee870306da 0x5b4640874f0146) (w 0x165c09a4b498dda 0x39f449f41358e9e 0x32065a4892297db 0x164c38183591c41))) (q (q (w 0x32043758e710e9e 0x5b65a4816d0146 0xd6673d887b0d01 0x21ee2cb836f0e05) (w 0x297a5a4c5991851 0x1a1c3e74a5f8aa6 0x3206597816c9853 0x3a446eeca5b184d)) (q (w 0x2e4453d4e0b922a 0x1d243a58e0b0dda 0x29ee640816d0dd6 0x1ab25c8c519095d) (w 0x11bc40e4c8189e6 0x16c452e8c0a903b 0x34bc4924c0b8b32 0x382e375816d14f6)))) (q (q (q (w 0x3a664828e8b139d 0x382c3758d2f0dda 0x19620b6c16d14f6 0x1b263648a7b841a) (w 0x110c2bf85ed0979 0x82635f82088887 0x261a25ec36913f1 0x263452289670412)) (q (w 0x27e60c68d068413 0x133a674c4db19d1 0xd3451444cf80fe 0x136e26d8f089a0f) (w 0x77a705c6071bb1 0xd546cd41df868a 0x67e0cf8e2e9b37 0x3d7a0e0c1c1133d))) (q (q (w 0x1b4c59c4e2f859e 0x210603c88409673 0x726adc3ef1ab5 0x9844c9401d85d2) (w 0x2db633b8b6c9327 0x358a6aac3ef1aa9 0x13c5cd4d638c6a 0x4c60988e789737)) (q (w 0x1a24d9c58f1365 0xed479746958d2a 0x31c60118c70876b 0x27ba3f1cd010fc5) (w 0x1e5c62049ef8d36 0x3bc07683209883 0x15246b643218646 0x7ee5cd81fa9adb))))) (q (q (q (q (w 0x26ca098c1470261 0x2ebc68449b38092 0x2e0e0108b829737 0x158a653c69b194d) (w 0x26345f98d09817e 0x158a73ccbc9194e 0x24ea05fc0bf0ba2 0x3b3e0b680b98172)) (q (w 0x2c6276ec4f70a81 0x383e1748e0f0dda 0x1fda784c00f0031 0x3ca60068011001e) (w 0x2952614c6b31851 0x2eb430c819d0326 0x64e2cc80490cbe 0x3c2600680111e11))) (q (q (w 0x3cbe4608a991205 0x1bac2f18ab7127d 0x37844894f499782 0x3b3c7a48e0e9ebf) (w 0x3b3e55b895c9c1f 0x347237fc6ff0e05 0x5040bb4f498096 0xdac32f87029f07)) (q (w 0x2e670780b89f17 0x3e3668a8a670971 0x151c7c7ca5b11e5 0x26227c9c6ed1f23) (w 0x3e4c48c4f959346 0x1bac5c989149f27 0x3e4c376816d0bc6 0x1bac55b88ee9f27)))) (q (q (q (w 0x23ea7cbc16d0bc6 0x3ccc7674f9994b6 0x2bdc375816d0bc6 0x3b3e05c8f931f2e) (w 0xab410e4cd199a2 0x2ada156c2470486 0x3b3c668895b1d2a 0x1c9c52d890299a3)) (q (w 0x178c37685471d16 0x241448c816d0c0e 0x151c52d8bd49d9f 0x165c6914bd591c6) (w 0x3e4e24189009e67 0x178c57b8f6f15ba 0x5b60b686ed0c0e 0x28f27b7ccc11201))) (q (q (w 0x306a5bec95d16fa 0x1ac45d54c1b9982 0x2eae393872307b2 0x306e46f8c1b1231) (w 0x117a2aec55d13d5 0x286c32b8c0908ee 0x2ce426986829f2f 0x3af259cc6d304be)) (q (w 0x101c43b4ebd89a6 0x3af478e4f9b880a 0x8c47cec07b0c22 0x52c5984f9f8292) (w 0x101c7cf4b319672 0x302a7d0ca371673 0x18a20c9c65f0326 0x11dc32b4c0b8352)))))) (q (q (q (q (q (w 0x3e9664582649f47 0x3afa401cd291005 0x3e9e68780690286 0x1a5278ec6111e39) (w 0x1a560fb80710d4a 0x7e41468e2d1acd 0x1be418446958d2a 0xef468286951f53)) (q (w 0x3eae2698acc8d2b 0x201c7d6cb990c31 0x3eac35784f9097e 0x269c3574fab89a6) (w 0xfac2658d0e9f5f 0x35a467c861908d6 0x3eac709814b1f5e 0x3ec63798cd103ee))) (q (q (w 0xa341458e2d0725 0x33447d881f900e6 0x33e42354fb18de6 0x384c0a58faf0b72) (w 0x343c1dc84cb1f56 0x97c664840c8b73 0xd9c06d8397072a 0x3ec42dc8309061e)) (q (w 0x334460d86ed0d2a 0x38b479a45b98de6 0xe5c0a189771d5e 0x4c1de8d17021a) (w 0x3aec4ae469584c2 0x2d6c1cd870919f3 0x279c2da81491702 0x330c34284f31362)))) (q (q (q (w 0x7cc0fa86ed1e6a 0x306c2dc869504c2 0x35a234ac6f319a2 0xee41dd899513ce) (w 0xeee3798cd11b92 0x86c15c82bb1679 0x1a540ed83bb0dda 0x334460d85b904c2)) (q (w 0x378c7cf43bb8de6 0xeea2dccb31001e 0x3eb443843bb8dd6 0x13e427981490b62) (w 0x7dc7d38ebf00e2 0x1bcc66883bd1b92 0x18c0398e588d2b 0x21c675f839700ce))) (q (q (w 0x3abc0fc828d00e1 0xeec34a88710286 0x1bcc6688c1b077a 0x9fc7d487168d2b) (w 0x52c69a8ebf108a 0x306c1de83bb0d2a 0x2df234ac6f319a2 0x21c65f6870116fe)) (q (w 0x345a34ac3bb0d2a 0x2ccc75781d7142a 0x2b441dd801300e2 0x33441de810d0dda) (w 0x249434a8c1b0de6 0x1d8a1ddc3bb10e2 0x267c7a3469585c6 0xeee37583ba942b))))) (q (q (q (q (w 0x136e25c84db137d 0x1074659819312c9 0x303c2e7848311de 0xeec697870117da) (w 0x262c66849658dd6 0x259443883bb0de6 0xf6439448718dd6 0x1bec0c980730726)) (q (w 0x37044808f3b1e9a 0x33441d889b912ba 0x21c457b8bed0de6 0xc2c0568a770776) (w 0xd843798cd10762 0x21c457b8bed0e02 0x64e37586ed0776 0xf5a1ddc5df0e29))) (q (q (w 0x1a1c47e43d7851e 0x23ec61488f48bbf 0x1c7427d8d5c8df7 0x1bee37d88fc8e53) (w 0x12bc25684f50a81 0x25967b3839690e3 0x85412249bf8286 0x218c44c87a694ef)) (q (w 0x18c3574ad19056 0x120c4764b7d80ca 0x165c0de4c1b91de 0x2694322863f1d82) (w 0x63c1e08d5d09ee 0x30a63a487190e2a 0x32ce03d807d1d79 0x5244cf823100e9)))) (q (q (q (w 0x3e4c48142319966 0x330e0a48ef69967 0x3b8a69ac4bf1c25 0x3c4c98a210516) (w 0x16c47418d691a6a 0xb5c0484993933e 0x16cc0a489928123 0x49a4c9c1931852)) (q (w 0x49e1b681bb0b2e 0x30a473889930469 0x1d241dd42358326 0x178c55b8e029327) (w 0x6ec7994235846a 0xb2c7b14d3586da 0x2f565ea88dc9b93 0x2f540b68af71ebd))) (q (q (w 0x8d40b6ce0f1d9e 0x1da11ac1930de6 0x267c12d82511dbe 0x6840d78c8e95ef) (w 0x1fe207ec99f01fa 0x30f40088d0316ba 0x2d76661840c835f 0x2cf25eac28d1cb1)) (q (w 0x275c4924b3d84be 0x52c0398eae9c07 0x383e1ca83930286 0x8c272cc249057d) (w 0x14fc6424e718c12 0x1d2438c83c11aba 0x340d74eaf8b26 0x18143048d7d001e))))))) (q (q (q (q (q (q (w 0x1d2461483bb16c6 0x12c472e821c835f 0x12443d836f1aee 0x33e2258c1930cbe) (w 0x6bc2588d779b7e 0x6be37682350326 0x3abc304814901f9 0x11ec764852481fb)) (q (w 0x1c1c4ae44b18a7a 0x35ee6bd86408a4b 0x35ec1ca8f050c81 0x3f472786050a7a) (w 0x6bc75786ed0b26 0x23ba07ec193046a 0x178c3428e43191a 0x30a438a83bb16c6))) (q (q (w 0x6be0c982350e92 0xdbc68e863d1a45 0x164c32f804910f6 0x64c0d78d770c7b) (w 0x1ec03f86ed046a 0x3abc73340fd81fa 0x24940c9823501fa 0x103403f863c81fb)) (q (w 0x164c024836f0322 0x23bc3ba88c0835f 0x3abc733863d9206 0x3f41ec82350326) (w 0x273c20e4c298dda 0xe344d34c8d9246 0x1d2438c87151aba 0x1bb461481af191a)))) (q (q (q (w 0x8d40c980fd07b2 0x1c0c3a4892281fb 0x6be2c9865f06ca 0x11bc2418e910afd) (w 0x11ac2f184f9094e 0x14fc2658d691d06 0x197c0d78f2100ce 0x13ea1c6c1930b26)) (q (w 0x29444ab49a7898e 0x6bc1c6848314a3 0x3f40c9823506ca 0x10343048d68835f) (w 0x1aba1c6cddb1c5a 0x8fc34181f70996 0xaf415782b9056a 0x257211fc38d16ba))) (q (q (w 0x273c5284b5d939e 0x6bc1ec823f16ba 0x1bb41b287030e92 0x64c11a85930cbe) (w 0x286467c41af81fa 0x3f4707839b077a 0x1a0a11fc6ed035e 0x3b045c0840d056a)) (q (w 0x29645ea4a518996 0x294468786af00c6 0xe360c98993071a 0xf641c689cf0815) (w 0x3f40d786ed047e 0x1d3c7bb8f2c81fb 0x64c11a80fd0b26 0x8fe24188be835f))))) (q (q (q (q (w 0x10ac0938e7f1956 0x97c50281010732 0x6bc2f186051c9e 0x2fb43768cb31ce2) (w 0x49e07e81931316 0x1cc470984b11c9d 0x50c027806916e6 0x357c2d983930292)) (q (w 0x1aa436a899f1eee 0x8d42c9898b024e 0x13e07e81930e9e 0x357c6e489bf00d1) (w 0x3d220d7c53f0c6a 0x1d3c2c98f8b026a 0x19247c08d62871b 0x1bf46aa8d5f09f6))) (q (q (w 0x393c0d7838d01ba 0x1aa402786050c12 0x164c7c5898b024e 0x64c07e874f046a) (w 0x181429e863e809f 0xfc41f78e4f024f 0x63c11a8593009e 0x13e0c980fd0e9e)) (q (w 0x1cc0dd80db072d 0x356c6b984370616 0x13c4dc83b106c2 0x1d3c11a85931f16) (w 0x1bcc0b6819301fa 0x19c6b4404f8326 0x13e375804e81fb 0x24b20b6cc2d12a1)))) (q (q (q (w 0x1ad468a41af982e 0xe3612a8396846b 0x6ba258c6b51259 0x3e941cc41af9512) (w 0x1cc64d28d288dab 0x362496c60f13b5 0x2f5c2b949bf95ca 0x1c67b857293b7)) (q (w 0x15aa528c7c30e32 0xd947a54007800e 0x2a26635868294b3 0xb2612982c9057d) (w 0x1fd40c0814b1259 0x3e723facb311e3a 0x4401b492d80fa 0x1b444244ae5801a))) (q (q (w 0x2cc40c08b738c1e 0x1844008492d925a 0x11144384b818c1e 0x2bee0d88afa888b) (w 0x10b25eacd310ad5 0x2432165c3b30596 0x213c4754bd79cca 0x256446a891111fe)) (q (w 0x37a43368892909f 0x3ca45b387f89127 0x67c2028de3001a 0x1c620cfc6110c1e) (w 0x11346ea8c29992e 0x257c3be8dd2985b 0x2e323becdf11cc6 0xb5c19d868b18a2)))))) (q (q (q (q (w 0x47c6f88e631ba6 0x15cc2b585a10236 0x1cb43778c2d1daa 0x67e375819f0c0e) (w 0x2e345fcc74317f1 0x3bf46d84c2d833e 0x3b546168de90472 0x30b60cf86eb0c0e)) (q (w 0x1f0c0f3cb3303cd 0x2fe439687150e32 0x67c616844d1baa 0x1fe45b387f6833f) (w 0x96c6f18392985b 0x2e0426a425b801e 0x50c0ba85b712ca 0x276e4ed8c518c1e))) (q (q (w 0xc42646c6ef1a05 0x2ddc12d4cf981aa 0x46c1658edf185a 0x15cc2b58c4f023e) (w 0x16cc4cf83fb00f6 0x1bac76a84a51b62 0x2e342d8807f161e 0x2c3c03d8ac7033e)) (q (w 0xb2e0cf85b100fe 0x30b400784c308d9 0x267c0a181491d92 0x33146d8446d87e6) (w 0x8e46f488931932 0x11b425986eb1daa 0x16cc1658b8d094a 0x16c4635819f0b62)))) (w 0x2cb833e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872513348911431893),(4,68725584134173),(5,6510305350),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,954869784503271508),(13,8523702363),(14,69822948220969),(18,252231817850200084),(19,139654621634779),(20,1144037465285189742),(21,30789882634260),(22,106663500726279),(23,145140367032329),(26,7),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,12396644407632502292552),(35,13423018121),(37,11275534473),(38,13423149193),(39,16711901396),(44,15089778950057228369924),(45,1139541013624791229),(46,16980082724),(47,14497259628),(48,9408713264989821378611),(52,13691617436),(54,14942214005766452543494),(55,20605224672615081920334336379657961476),(56,139104060137653),(57,11476992165),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,2287648496959042609177),(65,32644133436415625268699177),(66,1638417),(67,23575750731575332442406918),(70,56826302738908812119932965),(71,12212172463294772527110),(72,382838957366747161),(73,1947311891813782304174056833122344),(75,1144037462735388731),(78,1270064574820999191),(81,128108004597946),(82,106663500767381),(84,12215083159),(88,1490718417781882920),(89,8670983146620136554655),(90,38388006868642906442350596),(91,25692219556204164505796614),(92,986404879109914677),(95,436895898602479645),(96,10182836931263069331474),(97,69824357457961),(101,247725470047846425),(108,810733705035423890),(109,116558635663509),(110,129758010237125),(120,70124486750212318741995656),(124,954869236425367636),(125,129758144454851),(126,1058467972921270459),(127,122607761555607),(128,100066162565266),(134,1121499673456353443),(146,855787295844196525),(147,9445746396066469241033),(152,77077728922101723442667667),(153,3579091738697908314141),(154,1121523865665151129),(156,8388976681),(171,1270046982970499095),(182,1144042963245850720),(184,864779649745617045),(185,102266796671061),(192,927840490963058740),(193,127961291594075644193300841144209903845382),(194,53332421304345),(195,51681945968671),(196,571987942693027871),(199,140754468479163),(200,7969853728537095381128),(201,136904231837908),(207,9408893442514921103560),(213,1297054836638056472),(214,1024077),(215,8633977015148269445156),(219,7527140876318724546709),(222,864779649745649816),(223,1008894837821505688),(224,1148547112294113427),(225,1008911880453079192),(226,1008911880453062808),(233,10994736877532027912235),(236,12215214247),(239,544964694721716244),(243,8744810638816933527732),(247,10773132750418941878306),(252,94569275629730),(253,71938207566065784774295717),(254,9298212978621948854340),(256,8389304397),(257,193138594917351635189179219972),(258,8523210793),(260,12961514585454191764381051145255174148),(263,10846928735012546469922),(267,8707921659766699942043),(268,95668787273890),(269,100067236446375),(270,100067236438178),(277,7084369471799384514568),(280,8670969634170040967327),(282,8523702346),(284,128656283746362),(287,138548666687512),(295,737844302162181460226912567322),(301,9408767322481753350302),(302,1058459173606678686),(305,855787295844212909),(308,1342104578082299938),(311,571989592027619353),(314,7382630445),(330,105564995961000),(331,884783),(334,1058466322714149013),(336,8389042221),(340,56826413176181623748255826),(342,70124486759215669169111176),(355,1369121227842879528),(356,71939757092565227463319718),(357,9408893443064676917448),(360,97318457409704),(361,105564995961004),(362,114912791199944),(374,4611938249145994944537),(377,37386952531989),(380,30789882757165),(383,9445872512797410001002),(387,68725986992196),(395,69826370805815),(398,45084674809879),(399,5111645116057187013840456485494807),(400,193138595692191461224688517124),(406,855787295844212911),(417,810737553594581141),(425,1957926),(428,1062978718233215141),(440,74961259993875254596665493),(442,42540326459830368907014019216789864616),(445,21103076649220553042591711637287256068),(450,1008908583192756306),(453,7181082665),(454,846779545894019226),(455,4563836963),(456,8191340768108928786603),(469,188185324230183448801647394820),(470,188186834760201105790816354310),(474,74961629050358317108666488),(477,140754468823227),(485,117111478493331),(489,76171108344352201986490524),(491,9298226471827102138524),(498,8523276335),(501,122608164495519),(513,77078171513339708974727336),(517,1144042960427745406),(522,8634076146023091626146),(523,1053958874459881566),(526,1144013272673927293),(533,116560313409685),(545,6693457641813151649445852329050179),(546,70125962651884296712265864),(547,788225053955530915),(552,69825498677327),(555,562996688169050185),(559,11953868503918762827842),(564,112163609419970),(565,1144044063496454346),(574,13826064583),(575,13826056386),(577,1040509),(580,4899495944),(583,1116992771199557683),(587,1135007169977688123),(590,140201960308790),(591,117111478526105),(594,1148557008100352193),(600,1053952272491208776),(606,70125113998057619821199513),(607,129207516225731),(615,932356736383549611),(621,99739700901477130552516674),(622,423388398255448090),(630,1040401),(645,7010604989866606018576),(650,9445746394416396435616),(658,1144052852273807452),(661,959374484850303128),(663,563003286044123209),(667,101167216959509),(672,123159329751244),(673,123159329751240),(674,9445881514500852031647),(677,210474894767211445208911839236),(682,14647124667723489001476),(686,69825498677279),(687,382836758209249316),(700,16926769440191959347150868),(717,9445881505703953752254),(719,14315164335341316472836),(722,8523571262),(732,9408897943914652590243),(742,8389042217),(750,7248535631),(751,128655075156022),(766,8523571279),(777,139653010940122),(779,139103993340097),(786,7859218298442515480729),(798,9371765743542881730622),(803,77077323035183657678020761),(810,53331615997977),(818,128654940938292),(819,959372836052836505),(821,1024017),(828,131406539481295),(831,8781713157803979694253),(837,7859195713916340969522),(839,53332421550100),(840,7181082669),(842,119988322814695694584037380),(849,1024045),(852,16913375466),(853,69825095942217),(866,8523702342),(868,7181099055),(869,103366240927852),(874,8633932013241286017178),(875,112161730027669),(893,1053965471530270774),(895,9445854489604351049781),(896,139654889996384),(902,8523571273),(916,9335115465171859439803),(920,9445872496855297253523),(925,138554169598044),(930,963146669044500538814267260934),(941,77378373745326066475860128),(942,9372081013107104423958),(943,14499438098204019703812),(944,64079783739011503143403558),(945,14647012050793696116740),(946,45084674809881),(947,14794631044877875544068),(948,15089787958356128956422),(950,8389353557),(951,3252489),(952,265743167897608237),(953,65289410679062857581273236),(954,34088551882777),(955,14610163604140780027908),(956,77379554359468630784540825),(957,14942204997467551956996),(958,614088989025558492836599922708),(959,1144027566728003709),(960,60480388046925),(961,14610172612439680614406),(962,3186987),(963,3219749),(964,869297544769216676),(966,3219755),(967,3252503),(968,1582161660512826952449269436645382),(969,3186971),(970,3219739),(971,6510329873),(974,240188780772523800456971083780),(975,77379554490080717566386329),(977,3219787),(978,1541591888941272553707278082113540),(979,1582216129875072045039775274549252),(981,3252519),(982,8634062623128440471701),(983,3219805),(984,986405429940093114),(985,9334926305739763105938),(988,671069333585567794),(990,1463696820017659944),(992,101553753776737222220382256),(993,1153060607526346933),(995,4095460943027895402502),(997,106663500726277),(999,60480388079689),(1000,3252549),(1001,876612),(1003,3187019),(1004,106663500726289),(1006,68009936495060139323367560),(1009,267424065694036752976560070684),(1011,981891382267494490),(1012,1826943),(1014,2515256503451195987853398637674500),(1015,873800593164091450),(1016,369325957850538004),(1017,927837191354384408),(1018,631420452507994005091478945844),(1019,900826588974825544),(1020,1053948976305422442),(1021,5503574038),(1022,1139516821147672730),(1023,117111478493332),(1024,6693457639697236299200673411006531),(1025,76774870129267027284869246),(1026,9150395774467387613225),(1027,14698496159),(1028,1153060607526346945),(1030,8523571222),(1032,572010484694704153),(1034,210470662604424519479910858758),(1036,140204713017569),(1038,8560194581487600410695),(1040,851282594758877330),(1042,12212086874558538317828),(1044,76473302905768810835624082),(1046,1116999371088609400),(1047,1053954476615459010),(1048,8191228156125528604762),(1050,1135013769598091388),(1052,105565801291950),(1053,113261375971486),(1054,67707668191693884584075357),(1055,873798394140835894),(1056,7158192485145968394386),(1057,810733705035440277),(1058,8744810636617775857818),(1060,8781708647058667856059),(1061,1058466322244468931),(1063,76171477058551796274102392),(1064,423388948615307290),(1065,1135037963753324746),(1066,373837805493084198),(1068,66524413354025),(1070,138555109081156),(1071,851211119455780884),(1072,9298230999067840258243),(1074,981884784526180375),(1075,10256813081834014621720),(1076,55012766377005623722573878),(1078,128657893744736),(1080,70125962651884296712274056),(1081,113262516822174),(1083,113262583988382),(1084,8781713157805322231995),(1085,9445854489604955381913),(1087,102266125508775),(1089,1459212463790161989),(1091,869295345141883030),(1092,1053942375477059643),(1093,240188780772708456838054739972),(1095,14462675240287337824262),(1099,139654890193016),(1101,140204712665269),(1103,92367500042293),(1105,21460130551753330342887428),(1107,981901275388805217),(1111,15033958527),(1174,77077691956538388189036596),(1199,864791196093849657),(1200,959377234703327385),(1201,65288746528717261354745992),(1202,103366643802266),(1203,14462598659850004201478),(1204,69825498406943),(1205,1582191371073917402547305542893572),(1206,193138595433860469253046665220),(1207,986402131136774339),(1208,69826370822199),(1209,869299194237984922),(1210,140203504918735),(1211,139104127639708),(1212,16040935583),(1213,2761035),(1214,2761003),(1215,1351788),(1216,131405465313438),(1217,1541626551262151142884897198227460),(1218,1062978719374139562),(1219,14351864145614343290884),(1220,876582),(1221,139104932602043),(1222,14499483139698522718212),(1223,252231819259592729),(1224,499930348655099951),(1225,1139547610694820027),(1226,1071985916615409820),(1227,1139541013624758459),(1228,140204712927420),(1229,572023677089407017),(1230,279253966913945625),(1231,122060489056403),(1232,986391685037809818),(1233,23576488700422420093337604),(1234,140754468577483),(1235,8707849605472270713027),(1236,119860995194963),(1237,9445881512301828776095),(1238,8523702310),(1239,7382851626),(1240,1071985917487964323),(1241,4543787174429467893747834472808596),(1242,5704851492),(1243,139653010940079),(1244,1121502422638174372),(1245,6107602949),(1246,7449755727),(1247,633883637795484599315812491410),(1248,745551),(1249,598021),(1250,671823),(1251,98959805005829),(1252,140204713017537),(1253,5),(1254,68725987041340),(1255,1040446),(1256,139101912703165),(1257,69825498669118),(1258,1148524020402397338),(1259,14966317118),(1260,118761551667395),(1261,5172593872275256592873946508140698),(1262,5704810516),(1263,696325),(1264,1139515171880214682),(1265,8523595855),(1266,8523497551),(1267,139654017581279),(1268,932357836096700611),(1269,8523620414),(1270,1024036),(1271,18112455586051093672173410494657380356),(1272,8523472958),(1273,118761551667401),(1274,16040845439),(1275,8523489359),(1276,119857573224594),(1277,1351805),(1278,1040422),(1279,1736709),(1280,1040454),(1281,140754468479157),(1282,986392784549527699),(1283,14351918195407746891782),(1284,6510157829),(1285,66524144902149),(1286,1024092),(1287,4464494909193460293657),(1288,53332488708122),(1289,53332622778400),(1290,70730351788215668036616298),(1291,58337681405931764070031520),(1292,1024060),(1293,901193),(1294,193137688850243785514731831302),(1295,7869763110936541615660325146853380),(1296,1062978717293699247),(1297,69825498406967),(1298,53332488708128),(1299,16040058974),(1300,1139516820946329748),(1301,68010047216050380687458440),(1302,14497259589),(1303,14228742341),(1304,7248453705),(1305,8389484636),(1306,70125667485964718849933448),(1307,1135020367473262716),(1308,6308905033),(1309,544968543952085028),(1310,68726725288021),(1311,139104060448961),(1312,9371900836136794947637),(1313,9298023808193998979221),(1314,14315015698961427202052),(1315,7181344841),(1316,819738703185780789),(1317,7822347328843324571707),(1318,8389484604),(1319,140754468430005),(1320,77380587629354282248241298),(1321,265743167897444377),(1322,9187383865151929393302),(1323,101167217483884),(1324,1121499123700572329),(1325,5503410231),(1326,15034097867),(1327,1751945887061426180),(1328,8389238857),(1329,959370086870974617),(1330,7248453709),(1331,7181344845),(1332,14295400556),(1333,1008926177526521949),(1334,1144051207972913278),(1335,16980082756),(1336,14295400517),(1337,5704826902),(1338,59380138057776),(1339,70124486763723117825433736),(1340,8523726945),(1341,7382425647),(1342,6174711828),(1343,136904298897604),(1344,8523702366),(1345,696370),(1346,5704736823),(1347,1825610005947136739028914172723204),(1348,1071985917353828522),(1349,1144042962709815422),(1350,113261375897751),(1351,1958087),(1352,876580),(1353,6174711876),(1354,8389509165),(1355,846777897162809417),(1356,51682549882905),(1357,6308929558),(1358,837761894231523381),(1359,828761847171620956),(1360,9999974485),(1361,102265051635863),(1362,878300893853974677),(1363,71938096881094993976311974),(1364,5503377461),(1365,7382425635),(1366,436900847075696661),(1367,13826089159),(1368,53332622934089),(1369,7382425641),(1370,959372836119945369),(1371,1040478),(1372,1941572),(1373,7248191529),(1374,118761551200325),(1375,959370086870974611),(1376,7969952737353038970921),(1377,8523309103),(1378,572010485097390135),(1379,8191340774156578275486),(1380,68725651234869),(1381,139104060186805),(1382,1144044063496560842),(1383,16039469097),(1384,579387977797812130688010534940),(1385,279253966913945631),(1386,1613932),(1387,864793395117138028),(1388,1351748),(1389,6510305302),(1390,69825297080375),(1391,6308978710),(1392,6510305353),(1393,45084070862875),(1394,927837191622869129),(1395,1957961),(1396,5503524886),(1397,9408956483562110443640),(1398,6510157892),(1399,1135020367473262660),(1400,745522),(1401,6107357237),(1402,8523620443),(1403,999919526350282923),(1404,6510256201),(1405,58337681405927365620785305),(1406,837768498012176421),(1407,8389304393),(1408,544969643463712790),(1409,68725987065885),(1410,837768498012725306),(1411,1040457),(1412,8523726939),(1413,270248416993779748),(1414,7859218306689590853778),(1415,128656686538949),(1416,129207516225743),(1417,5503410229),(1418,9445872513348911407290),(1419,9408956492909703970936),(1420,102266796671027),(1421,579413671530262612657850040474),(1422,3579091739247060246597),(1423,8389484624),(1424,8523702334),(1425,923343489412317364),(1426,51682550095951),(1427,1067459227311104173),(1428,8523276319),(1429,51681744576537),(1430,6308831254),(1431,140754468716763),(1432,1148547112294113455),(1433,15906717853),(1434,864791192536989755),(1435,571990141984759834),(1436,9408897943914652590239),(1437,11879293038),(1438,1071985916682657967),(1439,65289410679062857581273238),(1440,633902377916765231972080976058),(1441,9408897943914518421691),(1442,7969898772228406386757),(1443,981901275388715101),(1444,9187383865151929393300),(1445,67103463509295200654885022),(1446,123156108107928),(1447,1058450378654703789),(1448,9372085536505458327744),(1449,1153060608599883932),(1450,140204644991030),(1451,252230719546728493),(1452,7859195713916340985909),(1453,1058450378654703779),(1454,139654889177150),(1455,954846689523851287),(1456,69826169806939),(1457,1153058407294771353),(1458,8302034751047589240992),(1459,876617),(1460,69826371018823),(1461,1004404981955256466),(1462,71637525768281353465749659),(1463,68726725288027),(1464,7248633930),(1465,1148547112294277307),(1466,418867204697006109),(1467,1548413),(1468,60755311598650549368701076),(1469,1053944579600932958),(1470,16913375389),(1471,1040481),(1472,1148540515224412334),(1473,2535568624824052212711670583435280),(1474,188181697009966716149051817988),(1475,6308978758),(1476,8523571270),(1477,68725986730013),(1478,15705112768),(1479,6863004037123065208978),(1480,70125667467950870230540424),(1481,864793395251372126),(1482,14966907074),(1483,123160269299912),(1484,122609439637699),(1485,14315236401733527797764),(1486,9372062984418836283486),(1487,131403384914083),(1488,1008928922883293336),(1489,819747501359702073),(1490,959372835851509917),(1491,7248633898),(1492,240184850066509599230654464004),(1493,1058448727709048926),(1494,8560293671679284551816),(1495,8389091373),(1496,139653010899039),(1497,819754099503210553),(1498,864790095776915513),(1499,6107390005),(1500,5503410211),(1501,119860994990133),(1502,981901273509650516),(1503,1008926177526276180),(1504,5704736821),(1505,981883681323606068),(1506,1153061159563149418),(1507,50583239802957),(1508,53332018872397),(1509,118479416146543790858043398),(1510,188180185373013794954013704196),(1511,94015627034731),(1512,8191340774156578226328),(1513,140754468823233),(1514,74961665916828715658158227),(1515,8264979113517006028896),(1516,981897980142665818),(1517,901137),(1518,11990734953972924284934),(1519,6107455538),(1520,69825297080351),(1521,136901614280841),(1522,1067481768373346498),(1523,436899197338927177),(1524,14351949740946371952644),(1525,436899197338689561),(1526,139654889898068),(1527,1157564759191527550),(1528,7382851664),(1529,118780540864369113610452996),(1530,11879170128),(1531,69826169495607),(1532,9408979008708415070394),(1533,128657827389637),(1534,382838407678042141),(1535,1148556457673179260),(1536,1058450378587496602),(1537,4899495958),(1538,252231819058339862),(1539,68725181423645),(1540,7382769741),(1541,436900847075696665),(1542,571989591960395801),(1543,139654889996412),(1544,1071986469458256035),(1545,130305551278274),(1546,128655746392175),(1547,59379332751396),(1548,14026653804),(1549,139654889635892),(1550,1040463),(1551,50583239565331),(1552,132043682994921191422674445203847115751428),(1553,1613931),(1554,869297544567750809),(1555,139654687866934),(1556,140754468511931),(1557,14499523693536048365572),(1559,74961665934849711573115017),(1560,986387284642406527),(1561,1144042960293060660),(1562,69824491544601),(1563,544968544220520489),(1564,1148521271623278762),(1565,170157302256694907607350203853116392210436),(1566,927837192025522216),(1567,1947341606001797778061369811271684),(1568,2576175533993503016814243766910980),(1569,918840439003750548),(1570,6308929606),(1571,6510313489),(1572,14228652082),(1573,14497259541),(1574,409874300838453321),(1575,98966449619093),(1576,631420150424225653360864501909),(1577,10773146265616138952741),(1578,1967626488462991974164724006977542),(1579,5503361059),(1580,53332622778397),(1581,53332018634781),(1582,6375751703),(1583,8389091381),(1584,6308798531),(1585,14499514676990944788484),(1586,6308831299),(1587,927851486079336558),(1588,1008916279908139062),(1589,13624737989),(1590,118761551651016),(1591,68724845813801),(1592,27808430108406515471876102),(1593,68725181472797),(1594,68725986779165),(1595,8389402701),(1596,14315236404482306867204),(1597,8523227183),(1598,1008919577906888800),(1599,122060489089183),(1600,130307833028780),(1601,671751),(1602,77379554463061318086918296),(1603,46734747664413),(1604,1067456478330593434),(1605,104466155413658),(1606,1148531166355374134),(1607,76169411041232688092774554),(1608,1143997876691984407),(1609,103366643630143),(1610,436892599262306329),(1611,1153060606049755323),(1612,128654940954676),(1613,140754468577477),(1614,139101912670389),(1615,6715425557287482589209),(1616,45084876136473),(1617,959370087072440473),(1618,1121513417821560985),(1619,434221),(1620,14698537114),(1621,51682751209497),(1622,68725986992188),(1623,1724175665335251888982071854546948),(1624,215509111209993),(1625,139654889652278),(1626,77379554359468630516039833),(1627,436899746758762521),(1628,32946623168244965777489940),(1629,761933),(1630,68725584338964),(1631,68725584339004),(1632,5704704053),(1633,123709756498079),(1634,68726724976693),(1635,139103321989308),(1636,14698406047),(1637,8523620431),(1638,5704753181),(1639,5704917069),(1640,1008926727282835576),(1641,131403519197352),(1642,869299194237984938),(1643,50583239802947),(1644,1139513522209980564),(1645,562999986905301060),(1646,1139516821349032106),(1647,76473265913203121821540508),(1648,122060489056415),(1649,140202430914719),(1650,8389402709),(1651,265743168031735830),(1652,1486237360290619461),(1653,51682549882911),(1654,75263934175139728844816520),(1655,1153061709319774427),(1656,5704704019),(1657,9298212978621948969053),(1658,5503361043),(1659,851279295821291666),(1660,7859159753297432445081),(1661,117571172201285231145172996),(1662,8043739782374401204373),(1663,119989023840512291612180484),(1664,884741),(1665,927841590474686518),(1666,140754468823221),(1667,1139516820879220884),(1668,414377900465627165),(1669,7822239208911122407465),(1670,1067465274222354596),(1671,112162871140533),(1672,918837140670292132),(1673,1062978718233223331),(1674,7382851658),(1675,1139515171880214698),(1676,918833841128644764),(1677,1040431),(1678,8560262142083779338376),(1679,118761551470745),(1680,1053941277240696884),(1681,65288783480752204265234568),(1682,45084205047831),(1683,846777347407716521),(1684,120410080764051),(1685,68726658179157),(1686,68726725238869),(1687,139104932946113),(1689,68726725238861),(1690,75263934175138629668774024),(1691,139103993036956),(1692,7248076835),(1693,252231819259592726),(1694,927843789497942074),(1695,8707921659766498492578),(1696,193139804765580511097869434884),(1697,69825297268767),(1698,1144024264971370578),(1699,1013427027838517396),(1700,999919526887129244),(1701,1139541563380416668),(1702,1008906383364194343),(1703,1067456477927940244),(1704,103915929772194),(1705,269893900405549592242462785540),(1706,9445602263834016809135),(1707,65894316328748937045590171),(1708,614082641869839596455638401188),(1709,9445854468161928601775),(1710,139101912670395),(1711,112163139592379),(1712,65893504672012992762839186),(1714,864791194214801465),(1715,1139539911093215405),(1716,1058467972921122988),(1717,112163139592373),(1718,562999986905235482),(1719,8523710512),(1720,123709353566356),(1721,97318457376933),(1722,4464440851152175808532),(1724,193140408490553001469529890822),(1726,1144027566728003710),(1727,1053958873520980074),(1728,58337459986447837324140680),(1729,1157548814259364036),(1730,7010587006258986164374),(1731,117570471166451539324747780),(1732,9298276034512546070648),(1733,7121285486198660472982),(1734,14351828114618972332050),(1735,70125519893996081396629640),(1736,23575750731575332173946886),(1737,1747423596542001192),(1738,6936804533563641110676),(1739,8560212598639050645640),(1740,128657558904986),(1741,9445602261084432310432),(1742,118477608298068373619736582),(1743,1135019818724311220),(1744,986391134141128853),(1745,117111478845593),(1746,128654940602420),(1747,138554169589828),(1748,64079783811106482455773234),(1749,8265096218102433816648),(1750,9298212978621949575220),(1751,139104060276923),(1752,138554170212476),(1753,1967628965249764999721982867144708),(1754,64080005230591513344573586),(1755,138554169589796),(1756,9372085536505458327739),(1757,140204713009345),(1758,1058467972920918175),(1760,1144052858850607199),(1761,116560715472954),(1762,869298094457921700),(1763,918840439138066596),(1765,139104060276929),(1766,7181099049),(1767,1135035761173004412),(1768,9408623197396797784227),(1769,128656283697204),(1770,16913350724),(1771,13623984235),(1772,1148557008301703387),(1773,129758144225455),(1774,1144051203006152763),(1775,39549320105166630940858935885182746805),(1776,139650460000314),(1778,139653681233988),(1779,116561655193684),(1780,16913350765),(1781,7600900822769125843102),(1782,102265185853589),(1783,128657089167444),(1784,136355146956920),(1785,68726859587632),(1786,6789194545579405934717),(1787,128655343255610),(1788,1116998272919437369),(1789,8265096208206829166646),(1790,1053944579466698844),(1791,139651399532654),(1792,9335110950575706284185),(1793,139652943577150),(1794,122060489162949),(1795,9371765743541136859193),(1796,918840439003709588),(1797,140204712927451),(1798,954865387799216180),(1800,1053958869426643004),(1801,1144052856837652626),(1802,139653681840254),(1803,1013432526403297454),(1804,824258248618221716),(1805,8191340774156578316474),(1806,846777347407642777),(1807,62266542709692423493099581),(1808,1135023666813649020),(1809,1144019870952112222),(1810,64080005239605309669081234),(1811,1053941277240557620),(1812,9371954898027645567102),(1813,138552693194835),(1815,7121258459103539544200),(1816,136355146301508),(1817,128657088282692),(1818,8707723493685574607012),(1819,1121502422705283220),(1820,122060488409195),(1821,927843789497966747),(1822,1135006073419169829),(1823,876618),(1824,9297996782744386895935),(1825,128655746392158),(1826,138551887888494),(1827,122608030015637),(1828,589330793994154389098380648603),(1829,77380661348776582005170366),(1830,15033155601),(1832,128657893621798),(1833,120410080755861),(1834,527424119110546807894410805397),(1835,815246651719704686),(1836,8781505959783715618859),(1837,8781713157804248031390),(1839,900819987341131830),(1840,16913350853),(1841,128656283713590),(1843,16913006719),(1844,846777897163530409),(1845,122060489220301),(1846,1148547663123570861),(1847,17047609503),(1849,779216205366214819),(1850,589330793994095836804391616658),(1851,140204713017567),(1852,118780540828338667928027140),(1853,129758144315567),(1854,138552693219412),(1856,986400480124199067),(1857,129207717552335),(1858,1144045712025805002),(1859,15952622436366727397946310883994337296),(1860,846777347407683748),(1861,1144019870682701883),(1862,1121524415421202592),(1863,118761551274137),(1864,139652204838995),(1865,120410080534679),(1866,1144050659827318879),(1867,139103925928093),(1868,1144019870952112255),(1869,633893310382795275449702482069),(1870,869298094323605668),(1871,23576673167863157188853764),(1872,869294245764432020),(1873,7822239241349198676025),(1874,9445602264933327020192),(1875,123709353795737),(1876,193139804765517460703086247940),(1877,7600932362260839678098),(1878,1135030264822464580),(1880,986407079945781434),(1881,8523276329),(1882,113811936993429),(1883,1053962722549907605),(1884,819754099503120436),(1887,8633923006041897058458),(1889,2576059161281104684444008994357252),(1890,1135013769598091332),(1891,1144014369366622261),(1892,986399931912011934),(1893,977384485380456601),(1894,9371630605862548611127),(1896,842268249215500451),(1897,139104060137645),(1898,9150593983987880329397),(1899,999919527021469868),(1900,1117005968963780728),(1901,128653061554200),(1902,130307161989326),(1903,999919526887252140),(1904,9372067514408823750852),(1906,138551887888455),(1907,6863008542919232012345),(1908,810731503931039785),(1909,117111143178397),(1910,7379517383580169338937),(1911,544969643463712799),(1912,175801389479963286017694367748),(1913,117270416607518954876960772),(1914,55617340003330373889319048),(1916,864793395251372142),(1917,117111143178387),(1919,869298094726373546),(1920,15052921508301967499330),(1921,959377234703319195),(1922,105563922063512),(1923,128657894408319),(1924,954876382378442836),(1925,8389304349),(1926,15638159557),(1927,123709353959620),(1928,633893310382808795047899119790),(1929,8670956115124821655739),(1930,17047568495),(1931,106663836426386),(1932,8523210790),(1933,436899746759024669),(1935,59929088598084),(1936,8670956115124821647541),(1937,77378779596217534714912928),(1938,139104060276917),(1939,7382638671),(1940,927851486079336520),(1941,45084205047847),(1942,8670956115125022998715),(1943,9371765728147973849170),(1944,11953913544313351503941),(1947,77379554359467530467483801),(1948,116560312819764),(1949,139654889177199),(1950,64080005230591513277464722),(1951,117111613096084),(1952,959378334483194011),(1953,8633995072433504403602),(1954,64080005230593712703373458),(1959,3136315825087020687397),(1960,116560783286356),(1961,51681945903129),(1962,9150593983987880329368),(1963,105015575634082),(1964,409619),(1965,1008916276217372744),(1966,1008908583192756275),(1967,139654889685050),(1968,954852741670437013),(1970,116560447037494),(1972,1058449279075852442),(1973,17047224445),(1974,128655746236490),(1975,1135007169977688117),(1976,117111478722713),(1977,129207516225741),(1978,6973698017312745242760),(1980,139654889996415),(1981,7527118359970660556956),(1982,58337681405931763935813792),(1983,9408974497960619925628),(1984,120410282221767),(1985,8080520668986196787347),(1986,102266796671058),(1987,1144030867007455357),(1988,9298230999068242993356),(1989,9445854480807251943593),(1990,99740438883837766871400514),(1991,105565330751547),(1992,105565330776123),(1993,138550679953462),(1994,32341643664034642633293828),(1995,1459226758917816389),(1996,1008906378532241467),(1997,1148531167563604155),(2000,631425591033135778060691685500),(2001,901187),(2003,70730241040197231972810914),(2007,1135037412923506842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464624 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297a236c6eb1241 0x37a438448938416 0xe4c1d889be985b 0x15cc57b82b10b16) (w 0x392c28e86d90ad6 0x16cc1f9814b0e7a 0x30fa158c7470b62 0x282c5ba82790d26)) (q (w 0xcec1d08a3b198a 0x8e46fe80851ba6 0x3a1c6fe46939b62 0x28ec66282790d3a) (w 0x2264474833b0742 0x36c411c8e630d26 0xc2c20c864484f3 0x392c5878d6b0a26))) (q (q (w 0x37b413c8ac709e2 0x15642d189ab0562 0x16c46ec85b30c3a 0x67c5c686ef0e8e) (w 0x67e3758df10596 0x28407785051a81 0x319451c84870cae 0x31a4050c475165a)) (q (w 0x2144af8b19138e 0x5d479f85b684f3 0x1c5438c897702de 0x21da158c19f0e5a) (w 0xb2e308860f1662 0x3aaa20cc6d310ed 0x1a43428c111cda 0x248c06480d315ae)))) (q (q (q (w 0x1ec426584190ae6 0x212c30882b10596 0x3d540cf860f08fa 0x9e2158c6eb0c0e) (w 0x245c2f1844d0dde 0xac4303819f0596 0x247450480a084f3 0x178c04286ef18d2)) (q (w 0x9e476a844d122e 0x1bac49086070dd6 0xac65ea857284f3 0x316462a42cb80ee) (w 0x3bc32b86bd0d7e 0x11d459680e90a6a 0x3ca40078c8d005a 0x2cc45c08c7d001a))) (q (q (w 0x181c308860f0bc6 0x5ec08380868d27 0x14d435e848b0c56 0x286c23a8b2d18b2) (w 0x41e435894f1262 0x18ac150817b0411 0x1b6629a86bd0aa6 0x195c51c8c6518b2)) (q (w 0x23742978475165a 0x1ec64868813109a 0x29d424582251709 0x14bc63a83a30a6a) (w 0xb2a112cbd70e12 0x196c11286851cb6 0x1b4c30889c308ea 0x2fe414981070f62))))) (q (q (q (q (w 0x1bac13c8693010a 0x11f442585e30c0e 0x31a2112c19f0c1e 0x2144e180a10dde) (w 0x181c11280a1889a 0x317c48342258bc6 0x41c11282cb91c2 0x181c3498bf90bc6)) (q (w 0x41e0cf829304f2 0x28e463286d91435 0x1f643e5802d165a 0x60451b852f18ea) (w 0x34f40068f29001e 0x2fe40838b8118fa 0x183c2f1819f0d26 0x41e30382790c22))) (q (q (w 0x1bac08380a11da9 0xc32050c5e30c0e 0x15bc2d0835f15b2 0x304c72d87f7019e) (w 0x183c76a844d10c2 0x1b4c37586070c22 0x9e40cf8b3117f2 0x3502050c1070142)) (q (w 0x1af4681855301de 0x11d45968a3918ca 0x3c50d87cb0dde 0x2845c0800d1e52) (w 0x184430785e3010a 0x41e7028ac68143 0x67c050807b1662 0x9e65038c78844b)))) (q (q (q (w 0x100a245c6a71da5 0x1984572883b0482 0xa34203884904b6 0x21e439e83d70512) (w 0x35a4245875900c6 0xf5e375819f0142 0x1ac43688b3918cd 0xf5e0cf822507ae)) (q (w 0xf5c1f983b31e25 0x2840cf8d6900ce 0x25dc3958e4887af 0x41c2658403827a) (w 0x2cbc2d984bf0b62 0x1022203c0a1033e 0x284377873d18fe 0x101c3758759044a))) (q (q (w 0x317c0c0440987ae 0x1022297cd3d146e 0x67a204c91715ce 0xa24216469392ea) (w 0x1b5c06c811f1c92 0x132c71d813d0736 0x1a2c2b9856b0562 0x47e42585b10b66)) (q (w 0x3ab4480844d0676 0x14bc58c847d11da 0x121c226811e8db3 0x23c423a85350676) (w 0x2c6423e890d11ba 0x16cc2658e48823f 0x3314342867b097e 0x71c52f86e88f63)))))) (q (q (q (q (q (w 0x202c42382b100ea 0x11d4243844d1096 0x202c473853518f2 0x2c6423e811f0f62) (w 0x1ec4483411f810a 0xff436c811f11c2 0x8940cf86ef0a5e 0x1bac20484070142)) (q (w 0xb2a08fc3d70d26 0x47c3588e4515ce 0x3b5208fc3d7080e 0x113476a42259c0a) (w 0x284112811e8563 0xac4326411f8dd6 0xd046028744844b 0x122c7d042b181d2))) (q (q (w 0x67c6b48b3116e6 0x28408342cb8142 0xe4c1ec832087af 0x286c143844f0d7a) (w 0x30f40ee824115de 0x18419d85cd0c9e 0x2b9434b87d90f96 0x323412c883b1e52)) (q (w 0xb2c0e085b90fea 0x25d46ec8d691662 0x47c0cf80a1097e 0x28408386eb0cc2) (w 0xb2e1f98f9a8383 0x25d40e081071e42 0x2840cf85b10996 0x162c7028bd0820f)))) (q (q (q (w 0x16cc083818d0c82 0x25d42d884cb05aa 0x706050811f033e 0x143c3d086bf140d) (w 0x196432d803503de 0x7fc10f86850c9e 0x1cac0ed8dd10cfa 0x2140e082e903ea)) (q (w 0x99c03a81c704ae 0x2ce405981471e22 0x16cc083807b02f2 0x16c426582d5097e) (w 0x67c08f89750142 0x47e59c8ed8820f 0x67c3758b3116e6 0xc861eb81c1820e))) (q (q (w 0x10b45e883691ba1 0x352c144828d0eb2 0x65c724873d132a 0x3b5403d81c11c76) (w 0x4f4034825700fa 0x51c41685b10996 0x28425f86eb0b66 0x3814573819f020e)) (q (w 0x41c190892f0142 0x1d1c490413d8dd6 0x2840e08e051682 0x2b9c3758107027a) (w 0x2863758107125e 0x41e1fd86d30e79 0x4f600a84631619 0x119c2798f030b6d))))) (q (q (q (q (w 0x34a412d8076833f 0x4f40cf84d51aba 0x4f6308860f0142 0x2624370827118a5) (w 0x1cb43e1419f8d66 0x1aa4599813d0383 0x2c32190ce77027b 0x1942338c8f0296)) (q (w 0x50c56a8b0c87af 0x276c64744078296 0x101405083d7080e 0x15b21ebc3211bd2) (w 0x286448044078b1e 0x292417d82d70813 0x23a452688ec889f 0x15cc6288b0c88fb))) (q (q (w 0x357c12d807708c6 0x143e050860f0c22 0xe541cd844f08f9 0x15cc0a583cb015a) (w 0x2840328467161a 0x143c0a58394889f 0xf5c377844f1abe 0x247a1ebc321080a)) (q (w 0x2fc2227c9230a16 0x3a42bc450f8d66 0x255446989ed0dca 0xd7428788bb11fa) (w 0xaac293842d066a 0xec42d7839309f6 0x393422789730dde 0x119c0df8573015a)))) (q (q (q (w 0x18442f185a300ca 0xc846f4813d080a 0x3e9a09ec0a11ee2 0x343c12d839304a2) (w 0x183c20283d7027a 0x194628413d8c22 0x340508573161a 0x96e22686110c1e)) (q (w 0x88c3c4835d1879 0x2a64085885510ee 0x2b41a080e91656 0x96c7b885730fe6) (w 0x2a440ee864d089a 0x3c64687f90d0e 0x28409e8b81001a 0x4f6308860f0bc6))) (q (q (w 0x88e03284671619 0x96e331804b0955 0x1ce47b682cd137d 0x1c746f4825b0e5a) (w 0x2ccc25984d50892 0x2c342c78e5302ea 0x4f4375856b0ae6 0x183c05082230a82)) (q (w 0x2ccc38e8dd48643 0x11346cc8b6b1042 0xc8609e86110642 0xf5e5fc8b230e39) (w 0x36dc4358d8711d9 0xe8c1d388dc889f 0x28645eb85d50eee 0x1f343e8844f1bfa))))))) (q (q (q (q (q (q (w 0x1ba421e8e4d08be 0x2c646f48dd50046 0x13cc1eb86ef0ab2 0x15cc72984d509b2) (w 0x5430785e30902 0x22a21d1c0a1012a 0xafc12381ff131e 0xa2c1408733186e)) (q (w 0x1c7438a839b050e 0x37dc32686850bbe 0x1bbc6b283731b4a 0x1a46ea86eb17f2) (w 0x15bc0a084990936 0x11342338eb71b32 0x28419083cb0746 0x13843134321827a))) (q (q (w 0x11245ca43a389ce 0x113e0e0832087af 0xd74166872d0869 0x3db41fd83d704b6) (w 0x394c0df84b314ba 0x4f430885731dd6 0x1bac05083211ee2 0x1b2a27dc44f1bd2)) (q (w 0x13ec75b8d991042 0x113c6f483210c22 0x32746a7444f827a 0x1a46ea84fb9e4a) (w 0x11342338d990282 0xc842278efb019e 0x375c72943218142 0x19342268573089f)))) (q (q (q (w 0x3400787f90d0e 0x183c09e83211702 0xa3c356413d8c22 0x141e2838ce88643) (w 0x19ca09ec7350279 0x281469482490966 0x2841da8b0c8af3 0x1a1c58b84050af2)) (q (w 0x4f44a9846d0dd6 0x2fe449043b58dd6 0x4f41da8d890dd6 0x4f471843b58dd6) (w 0xed4236c44d0dd6 0x7042858958876b 0x2c5c44e85a3080a 0x15cc22786eb12a6))) (q (q (w 0x4f437589530d0e 0x13ec356413d876a 0x11b409e41c19e4a 0xed61a3868a827b) (w 0x11341118d5d14dd 0x267c2d98143161a 0x2c342268dd50142 0x16cc0a1899f0142)) (q (w 0x13cc7a14223827a 0x113e03885b11df6 0x1acc14b824d0ce1 0x71c0f787a10f0a) (w 0x3b2448f844f0c9e 0xe4c6ac8405043e 0xa0c14684b304ce 0x16c40a486851902))))) (q (q (q (q (w 0x12941de80710dde 0x88c17483790b66 0x2852227c6eb027a 0x2bdc0ed446d96e2) (w 0x11b4007821103e6 0x1b5c2618f8104b6 0x2846f489610dd6 0x16c452e84b30ae6)) (q (w 0x30e2108c5b30292 0x8cc739446d95ee 0x3444148825b0467 0x135412a81f50a32) (w 0xee42368ec91e86 0x29740a4821100ce 0x25842d885b31df6 0x1bac09e82230142))) (q (q (w 0x492108c44f0d52 0x2ae40384125880a 0xee61118211089a 0x34441f982330529) (w 0x9540fa83930522 0x343c20a8ed708da 0xee435480a108ce 0x846111813d0422)) (q (w 0x532111cda317a1 0x8ce03284c700ea 0x282148c369167d 0xee609e82958446) (w 0x4f425287d3123d 0xee2227c3b9089a 0x247a1dcc44f1cc2 0x12942d884b31c7e)))) (q (q (q (w 0x2dc44aa444f827a 0xc240f9823289f7 0x96a0dbc35d036e 0x28641cd81b7155e) (w 0x25e439e875909f6 0x15cc2598a5d00fa 0x16cc77d8ac71c36 0xee44b0813d0b62)) (q (w 0x113c6f482110142 0x3adc0e0413d8dd6 0x8441dc84671cc2 0x28209ec0a1027a) (w 0x15ba0dbc13d1e1e 0x1d1c0b581bd022e 0x146431f8641095e 0x2c3c06e807d0a7a))) (q (q (w 0x37642d886a9036e 0x4f430385870b66 0x1cb41dd413d8142 0x11dc6318d9c82d7) (w 0x2cac23c87751532 0x237c01588f31162 0x257c4e38905006a 0x6de4908e4d1632)) (q (w 0x2b46dd85e30dde 0x3bac4bb8f24837b 0x5ac72984cb037a 0x1bac2b585730b1e) (w 0x25b20b5c13d0142 0x110442a8479034e 0x2a6459580250aa6 0x15cc2c780ad0fe6)))))) (q (q (q (q (q (w 0xa845c141a78ad6 0x120434b8aef13da 0x4f45988a370142 0x69c1a087f2837b) (w 0x2840de892d1ee2 0x4f459885b9191a 0x3463e87d90f96 0x2cc42dc8b171702)) (q (w 0x183c2f1813d0dd6 0x396a0d3c16b0c22 0x2c3403b80631f5e 0x15ac2c78573189e) (w 0x292464f88aa837b 0x10cc1478e6c8383 0x3341668ba100d2 0x1bac12d81bd036e))) (q (q (w 0x5ac308860f0bc6 0x2b4050856b0b1e 0xf5c52e84cb09a6 0x1b4c0d385731ca6) (w 0x1ce4377872d027a 0x387c16c83b4836f 0x28dc69e81810fe6 0x15ac2c781b7162e)) (q (w 0x184430780a10dd6 0x39d20b5c1a702d6 0x18c42986af09a6 0xf7415841b780ca) (w 0x23b446d8c79133a 0x211c47388ab11ba 0x94c22341bd9632 0x38bc43b421180ee)))) (q (q (q (w 0x84441d800f15ca 0x4f405086eb04b6 0xf5c03486110c1e 0x394c26984cb14ba) (w 0x3dc47758efb0ae6 0x69c09e80a102d6 0x1844307852e82d7 0x8ce1588c78834f)) (q (w 0x532129c16b0529 0x21da12dc07b1662 0x4f40a48f2107e6 0x34341a98dde852b) (w 0x76c25581ff046e 0x95c051847f1ba2 0xa54563807503ea 0x3bac77d806904b6))) (q (q (w 0x16cc2658a5d04a6 0x2844ba84bf0b62 0x263a0b5c16b027a 0x22fc4768901068e) (w 0x30241a38a1e84a7 0x22fc47689010562 0x20cc450894f1226 0x1cb438c42959632)) (q (w 0x1dc55c8e5a86a7 0x118c2268877076b 0x18443078dbb0832 0xee6050813d02d6) (w 0x18443078b3115dd 0x69c36983b487af 0xee41eb86110c1e 0x5ac22680a108c6))))) (q (q (q (q (w 0x122c0a641a7827a 0x5bc53743b580d2 0x119c226813d076a 0x69c2d9816b0142) (w 0x2c2c0f588c8876b 0x16cc20183b48773 0x119c231813d165e 0xed6050816b034e)) (q (w 0x9743698ab90cf9 0x113409e8ec5001e 0xed4050816b08c6 0xf5e55c8c1084bb) (w 0xbec57e83a11c79 0x2ecc58c8eb90ca2 0x100c05687fe8807 0x12442783d70d62))) (q (q (w 0x163c24f844500d2 0x100e0518467089a 0xdca20cce810b65 0x7c41208243059e) (w 0x21d411988a88883 0x2c1443489c7040e 0xcc58c8ba31a9a 0x111e24d856e8467)) (q (w 0xcc14a82330882 0xf5c358865903fe 0x99c0518179089a 0x100a019c4670832) (w 0xed459c81a70dd6 0x118c12e80750dde 0x8ce09e80a102d6 0x217411980d90065)))) (q (q (q (w 0x1d4377841900c6 0x4f41da825d1672 0x69c2338463089a 0x2c4437580a102d6) (w 0x2a72019c13d034e 0x354415688df0772 0x1934342871d0736 0x69e1b9892112be)) (q (w 0x237c24d8c4b05f5 0x1c7406e839b034e 0x11344af864d0d0a 0xf2c37789211632) (w 0x5ac05086eb1b76 0x18440068b310026 0x69e09e860f0066 0x8ce05083cb0065))) (q (q (w 0x97632686971245 0x111a14ac69711ad 0xb2415f82411caa 0x94a120c46708c6) (w 0xb3412081ff0d2e 0x39340de81eb052a 0x193432881dd1396 0x1a5c47641bd889a)) (q (w 0x193478681bd1492 0x9741fd844d04ba 0x21742f186d30026 0x2cc40d386eb0466) (w 0x183c0198611001a 0x5ac22680a1027a 0x4c42d941a78dde 0xcc2338ab90263)))))))) (q (q (q (q (q (q (q (w 0x113405081a7027a 0x1cb4682403382d6 0x6fc2198370834f 0x34347b88211061e) (w 0xa340db872d0e72 0x1bbc3578289051e 0x1bac36980771cb6 0xcc0d386110c1e)) (q (w 0x2840b5846308ce 0x4f40d38aef027a 0x183c019816b089a 0x3e0c4bb41a78c22) (w 0x3c9464e83cb0386 0x6f606780a11b76 0x6fe147828d157d 0x16bc0a080690cfe))) (q (q (w 0x1bbc1e580ff0156 0x69c067800d0da6 0x119c09e860f0c22 0x3fe01980a102d6) (w 0xc3c18581f306ed 0x25dc41480d70dde 0x12947928c9d1ee2 0x16ca0a0c0a10dd6)) (q (w 0x396c357828d171e 0x1ec59886d300ee 0x118c23381411622 0x11120d3c13d0142) (w 0x76c6e88569046e 0x7d44ca8309061e 0x1064051806304ae 0x11345778b3900ea)))) (q (q (q (w 0x118c23381411622 0x3fc0d3813d0142 0x2bba0e1c16b0066 0x119c0a08b11089a) (w 0x69c050813d08c6 0x5060b5803301fe 0x1d420c82571cad 0x4f40e186b10282)) (q (w 0x3fc019846708c6 0x6f20a0c0a102d6 0x1aba0d3c0131b7a 0x3fc0d38131037e) (w 0x119c0198141027a 0x96a019c0a102d6 0x2bbc03d86d3036e 0x1cac55c8e4881ff))) (q (q (w 0x113407f818d0c86 0x12fc4ba85871e1e 0x132c0508dd90b66 0x4f401986070b62) (w 0x3fc053856e81ff 0x181c05085b30b0e 0x46421740338066 0x2dc32640a18866)) (q (w 0xd420b8a3b1bce 0x37c437d80851ba6 0x1c541cd86850efa 0x330473140858e32) (w 0x1bbc0428dad1bde 0x2162f180330e5a 0x3fe33885070c99 0x4c638c81e70e29))))) (q (q (q (q (w 0x3e345f8897b0089 0x1154533886d138a 0x3fa09ec5470fa6 0x1f5c610824d0d6e) (w 0x205452280eb0f0a 0x2a6c05b813d18b6 0xde42a38c83188a 0x340453386910fa6)) (q (w 0x246454881e50d0e 0x315c4c340ff9c9a 0x11dc5228ad101d6 0x2a6c65384791792) (w 0x252c62d8547188a 0x3fc49c882b10c6 0x3fe14988df1c9a 0x1ea4076820f1311))) (q (q (w 0xe1405f8bf3102a 0x151c6418a9b18e2 0xe2c3488d0103ca 0x24643438a910fa6) (w 0x3fc46f891f1c9a 0xb0472c40ff8526 0x23ea0a0c6e10cde 0x11dc4d1816b8dde)) (q (w 0x3fa0c6ce5108f2 0x120401985e30b46 0x27147ca4085810a 0xd4a0d3cb5501ff) (w 0x101428581a7077a 0x23c2042c0850b46 0x136c5b840ff81fe 0xb9c17280050fbe)))) (q (q (q (w 0x1bbc64180ff0dd2 0x1a1c3e98455010a 0x151c72685a314ce 0x178c48c8a9b13be) (w 0x78c32740858066 0x3b410488a30d36 0x247a0d3c47701de 0x3a7c4c44085810a)) (q (w 0x1bac04241b7938a 0x24e4285893c810b 0x21a0dec5a3111a 0x1ef20dfc17b020a) (w 0x26247cb82710442 0x1a1c54887d30dc2 0x24dc0e1c9390d66 0x1d0c0c741e38066))) (q (q (w 0x3fe23b80fe83cf 0x3fc589889b1c19 0x21437781e70066 0x17445568a7c810b) (w 0x23f44e28bc9034e 0x320c4ef80851296 0x1bbc7268c450a8e 0x178c14981e31536)) (q (w 0x1bbc0db8900810b 0x277c2a3818d1a56 0x3fe54d8c451c9a 0x41423c817b1b21) (w 0x29f454d8c450c52 0x3fc431894b19e6 0xa4c2f181e3010a 0xcc48c40858066)))))) (q (q (q (q (q (w 0x228c1708a8281ff 0x15fc2c080ed01de 0x3e446e1881311e2 0x2145988e4d0526) (w 0x3fc37780330bc6 0x4167c7890481ff 0x1bbc0c6c9190a8e 0x1e745d48c3a836f)) (q (w 0x78e2c28b2b01de 0xf742c088930651 0x78c23c8a0701de 0xb7c5818baf18f2) (w 0x24f4484849d03c7 0x207c4468857126e 0x3fc6dd82930bc6 0x8460428b310066))) (q (q (w 0x2cc447d8a851219 0x244a119c211010a 0x14040df4237892e 0x2a6c64186270c52) (w 0x151c5818a7d188a 0xa4c11b81bf8b9e 0x3fc6dd85e30466 0x1bbc10880851662)) (q (w 0xc60188790810b 0x2f240d386bf0cb1 0x11dc077896d0a8e 0x2fc07fc0ed08f2) (w 0x311443b87b30302 0xb42a385e31536 0x2e0400687d90f96 0x183c3088f09001e)))) (q (q (q (w 0x183c3088d030066 0x183c3088c7d0dde 0x57c07f41a7810a 0x29f454d8c450c52) (w 0x343ec87cb005a 0x32340198f09001e 0x178c0d38a37107a 0x2e040068c7d0066)) (q (w 0x18443078085001e 0x69e52e8d8e810b 0x36ec0e142118b62 0xcc14989371232) (w 0x17c473c89668387 0x151c44c894b11d2 0x8de1de846c8467 0x33fc45184550885))) (q (q (w 0x484185424185c2 0x69c253859d023a 0x134c265847f193a 0xcc2d88a5d145e) (w 0x252c523813c823b 0x316c3c381ee8243 0x9c41638b850f6e 0x299c0e486e10442)) (q (w 0x4f65ed8a910d0e 0x277c0e4c6b31312 0x15fc07f88fc83df 0x8cc3778c5b0b02) (w 0x4840f7889911d2 0x151c4ef8c83138a 0xa4c2d18b31046e 0x3e1207fc0850386))))) (q (q (q (q (w 0x3e62119c5470dde 0xa4c0e4890d0dde 0x247a0e4c54713be 0x72611981c91136) (w 0x39e44b38d9d15a5 0x277c2a388df12be 0x47447982df110a 0x247457c89c5122e)) (q (w 0x7246dd86ef120a 0x320c051829300fe 0x151c07f8cd1010a 0x2a1a07fc0330386) (w 0x174c2ea827309fe 0x2dc437086df1f46 0x1a243598a331c22 0x70e49c888d103e))) (q (q (w 0x6f20e4c5f119d5 0x3fc2028b310066 0x7bc6728954837b 0x2cc42d182930242) (w 0x238a0dec1bd01fe 0x33140ee839b1696 0x21434b89ed0e12 0x242407f893d00f6)) (q (w 0x24320f7c033037a 0x388467282339f32 0x6f401980ff0dde 0x129a07fc1ef0a8e) (w 0x28bc52e81a7185e 0x3fe37580fe834f 0x6020dec6b717e1 0x31120f7cd3d1782)))) (q (q (q (w 0x3b43fd42378bda 0x24da129ca07130e 0x83409e425b8242 0x277c47986b31312) (w 0xcc2d1891904b6 0x2a4473c819e827b 0x8344b387870d0e 0x27144c489df0392)) (q (w 0x67e3598bdb0a8e 0x1ba46788bc90481 0x151c44c88631056 0x9064b387830f46) (w 0x226443185a30d7e 0xcc49c85470392 0x218c120425b9296 0x29ec2a381c91132))) (q (q (w 0x24e44a585a304b6 0x11e411b42418066 0x252c47e8241046f 0x4f6019813d1272) (w 0x4f2120c27f04c9 0x19e439e413d8dde 0x214252813c84b7 0x34ac0cf8900827b)) (q (w 0x24dc0e1893c84bb 0x94c0768c048387 0x3b63bb8a450ec6 0x2552129cacf0e79) (w 0x976435894f04ba 0x2b42090c5a30241 0xa5c4f6845d04ee 0x8dc47e81650392))))))) (q (q (q (q (q (q (w 0x38cc53e8d2b0e22 0x4842e785471bd2 0x4f42d181c304ba 0x173c39d41218066) (w 0x12f40ea821c827b 0x48637781208387 0xeec6b4872f1acd 0x28da12ec0850242)) (q (w 0x31f40198f0919ca 0x214090823101fe 0x8c6090897504ba 0xe44341425d8596) (w 0x8c439b825d09a2 0x237a118c121010a 0x69c01f895f0456 0x2be448b84ab023a))) (q (q (w 0x24645178a5d123a 0x16c426980a308fe 0x8c409080851b76 0x48458886ef0066) (w 0x1414315403f810a 0x32543cd86570356 0x25b452f88a30bda 0x154c2a8820d0416)) (q (w 0xca41ed81e2823b 0x47432d857b0aee 0xb7c0bc86e918ea 0x24f448488f71e12) (w 0x207c4468857126e 0x3fe07f8033023b 0x38820d5c6bf14f5 0x33940198231007e)))) (q (q (q (w 0x8c407f85470466 0x2e6a01fc6ef007e 0xfa07fcbaf1de6 0x334409080851622) (w 0x24f201fc0330462 0x1bac01f4085941a 0x8dc0e487a6807f 0xcec17c8c5b1792)) (q (w 0x37a40a041218a8e 0x26240ff89550d66 0xfc3a0840512aa 0x4941288aa68283) (w 0x1fc6f580771dbe 0x101401f860700f6 0x78e5bb8392824b 0x193c0ee81250566))) (q (q (w 0x181c4cf8de9080a 0x1cac0a0803f0e82 0xcc01f8747031a 0x33bc01f41258dde) (w 0x299c13880928283 0x37a46db850f0dc2 0x18745b3865708f2 0xcc49e86b10526)) (q (w 0x373c10f8955007e 0x101439e86ef0282 0x24e092803f0c0e 0x38820a0ce0b007d) (w 0x24c0a086ef0066 0x1cf415b81e28127 0x24c01f8607080a 0x181c71c4125824a))))) (q (q (q (q (w 0x24c0f1c689007e 0x1bbc09280331afe 0x1d1c3a089228127 0x19e451b4125807e) (w 0x248c1f989ab0e7a 0x4940a0803f0c0e 0x5040198bff0126 0x181c6708876824b)) (q (w 0x82e01f87470126 0x2092106c7050e75 0x17642eb84b904da 0x28cc5268b710cde) (w 0x1a24359865708ee 0x168c48c8885102e 0x13f401f87470066 0x247a105c1250416))) (q (q (w 0x82e105803f0e8e 0x8ae2ee8b250dbd 0xfc0198747036d 0xd2445841b78416) (w 0x3c3fc420b9192 0x492118c011001a 0xfcc12d412583c6 0x181c0928231123e)) (q (w 0x6dc6718093007e 0x243c37788888127 0x24c01981251272 0x2cc459c88768127) (w 0x6de2748f1e824b 0xfc3a381250319 0x1b7a0f1c0930066 0x78a0dbcccf036e)))) (q (q (q (w 0x78e04989750dde 0x181c09280fd1685 0x2acc46b40fd807e 0x23b46b58433059e) (w 0x22840db80ed17fa 0xb7c2a3886b1066 0x4961338aab1f46 0x2cc09283351d49)) (q (w 0x3dcc51b81790366 0x3dfc39e86b10da6 0x1bbc48989231202 0x3f40a08033127a) (w 0x261a092c03f0c0e 0x6dc52280ed05c6 0x3b9c167843481db 0x2aac78580ed066a))) (q (q (w 0x2cc35882671f46 0x5e41fe81b30a8a 0x22046e188f11a7a 0x4944848813109a) (w 0x3f4377818d020e 0x3b601f86070066 0x292a092ca851a05 0x1bbc0c681070a8a)) (q (w 0xfc303803301fa 0x7fc220414181da 0x36a43b080191886 0x51c16a84a101b6) (w 0x16cc78886430f3e 0xb7c7b984bf100e 0x2cc0d980ed11ee 0x1bbc0c681071e12)))))) (q (q (q (q (q (w 0xfc30380fd0146 0x28e04981e30066 0x28c19a8f231d45 0x41c7b98f090366) (w 0x181c07e86ef031a 0xcc0a08737007e 0x682051c09303c6 0x37444c280a501b6)) (q (w 0x9f41448ea106be 0x10cc21882cf050a 0x6cc08380331ad6 0x2ce01f86070166) (w 0x1cdc051812502e6 0x3dcc08380ed0282 0x181c37780fd031a 0x24c0f18033007e))) (q (q (w 0x24c01f86071622 0x24c598811e8147 0x28c49040ed8146 0x41c0598ed881fb) (w 0x2e44758f7315d6 0x24c0f1803301da 0x3f4051803f0c0e 0xfc30380931622)) (q (w 0x2a044aa40338dd6 0x2dec4ab403f92ba 0x28e01989248127 0x3bba059c5e31c86) (w 0x1d3440440b987ce 0x2dc66682fa81db 0x1a1c548806f05ae 0x24fc70388ef1bca)))) (q (q (q (w 0x21bc452890312ae 0x1be01985a3106e 0x1bc3a6818f16f5 0x1d34501861d0bc6) (w 0x1602037c0b301da 0x3e5c4d187cd14be 0x11dc6f286591556 0x21bc41b865708f2)) (q (w 0x2ce78a8951114a 0x15642f180331206 0x67c49f40fd8fd2 0x21bc481895712a2) (w 0x3f42f18ab70066 0x178c019803f00de 0x254c540895a807f 0xfe2f18033007e))) (q (q (w 0x1be0be817b0645 0x12cc48f82350145 0x3b42ac80b28147 0xcc01f85b10146) (w 0x281c55d8d928167 0x21bc76a85f111de 0x1ae41388951114a 0x24cc29a8bf10dca)) (q (w 0x1a1c2ee8a9112a2 0x35e207ec03312ae 0x2fc437286b90452 0x3a4012810b0c46) (w 0x163c46085f10682 0x2cc2ee80fd0902 0x11342b58573015a 0x25443438a911bca))))) (q (q (q (q (w 0xcc43788a512ae 0xfc2d880a301da 0x16c42598234804b 0x252a059c025007e) (w 0x3b401280b316fe 0x9601f85b10146 0x94481823511f9 0xfc2d884b30066)) (q (w 0x33a414f808e804b 0x369c3378a810e4a 0x168c68a8bf109fe 0x255435a8de910d6) (w 0x96012803312ba 0x216c44882791215 0x242c66288e4807f 0x28e40a8564811f))) (q (q (w 0x2ce30e8bb11531 0x344406b828d00d1 0x72445140fd8616 0x1b9c17182e10b06) (w 0x42e3a48714820f 0x260a08fc5491291 0x1922092c09b02ca 0x20720a0c71509ee)) (q (w 0x2a4c0058627089a 0xb7405782fc828f 0x6c45bc40af868e 0x29ac710417381e6) (w 0x13e40198d3f03fa 0x12ac0d386f1089a 0x1dcc29c80f50b2a 0x345b186250246)))) (q (q (q (w 0x1241668427084a 0xc2c1e183b11452 0x1cea0b9c36902e6 0x2654710818d94d6) (w 0x1bc410e80330576 0x48c3b983310b2a 0x28a40248b490c4a 0xf0c1d8887f078a)) (q (w 0x4020cfc3690616 0x1fc438847f002a 0x12408a8331043a 0x13e469f8dd4822b) (w 0x36da0d3c44d145e 0x26543808bed027a 0x14e40d384ab0a42 0x21fc10e883b0dde))) (q (q (w 0xcc30a873c827b 0x1fc10a82bb0de2 0x2d8c08a89b3027a 0x6ec0d884130852) (w 0xec46218a290092 0x77418583c50786 0x4561b4830d03e6 0xda418681f3033d)) (q (w 0x2a3c6cb4115822a 0x67437880390e7a 0x166a09ec0f701e6 0x40400a8173172a) (w 0x2d8c09e8a8d0dde 0xc340f98411084e 0x109409182cd1886 0xda41858115048a))))))))) (q (q (q (q (q (q (q (q (w 0x11ec6cb41738092 0x5cc37880f50072 0x2d8c091813d151a 0xb342088427084a) (w 0x310c0f98115048a 0xda4024830b061a 0x7cc10982428073 0x1a209ec101022b)) (q (w 0x10b20b9cd6b1b2a 0x1ec166824510e6 0xcac10e419f80fe 0x69e0cf8245085a) (w 0x6de53585bb128d 0x28a438089ed0eb9 0x44c2ca80df06d2 0x28a20f1c1dd0b1e))) (q (q (w 0x32b43ae41fd86d2 0xe6c1e38bed0e02 0x165406f81e30622 0x78e1b481130b1e) (w 0x251a0ffca6b0e15 0x7fe0ff894f15b6 0xcc2c7859501be 0x78e1e3839b03c6)) (q (w 0x251c2dd85e5028d 0xc2a0a3c93d129e 0x44e089836903c6 0x1a20f1c5390955) (w 0x69a114cd6b1efa 0x11846b58069059e 0xb3453b41a7814a 0x12b423d8a8d0202)))) (q (q (q (w 0x44409e80a5034e 0xda402480c701a2 0x51a080c0390226 0xe541ac871d031a) (w 0x1a429f84f71d26 0x12b40fb83050892 0x66c05281a7055a 0x12403e8d1d032a)) (q (w 0x1dcc068862501ee 0x44c1b481010362 0x4f400b8a34827b 0x40403e81b10c4a) (w 0x7fa080c1130092 0xf1c6da413d8736 0x29ac506414783e6 0x4f479e418d929e))) (q (q (w 0x51c06f8a2f1d26 0x151c0db8562827b 0x69e56d8934832b 0x3a4c0dbc18d032a) (w 0x2d9409e84a914ba 0x8a40ce80df028e 0x2b2c0db413d8336 0x14fc27b84ef1d26)) (q (w 0x4f405284610952 0x66c11480ad01be 0x10b411d8db4814b 0x65408e413d878e) (w 0x3a4c09e818d12e6 0x1ec03e80a90c82 0x2fb208ec19b033a 0x112408e413d94e6))))) (q (q (q (q (w 0x344052849108fe 0x3cc0d88773015a 0x44c1b4804900fa 0xcc01340a58202) (w 0x2fb45d88a9a81e7 0xc1c5a2862c823b 0x2b6c237894714d6 0x6340d3818d14e6)) (q (w 0x6ec0888a29034f 0x1240528d230346 0x3cc08980df06d2 0x2967b881010cbe) (w 0x341c0d181bb034d 0x37c1b480490ee6 0x40432f80f30226 0x4720dbc0a51ee2))) (q (q (w 0x197c07980df0dde 0x4760528f710202 0x389411d832f0859 0x1bbc09e41ff878e) (w 0x7fc06f84a908de 0x3dc40db80d10222 0x44c08080a501ea 0x8a2089c04906d2)) (q (w 0x14f429f8a8d07ea 0x1bbc4ee8bec8463 0x4741188113089a 0x2b4068811103fe) (w 0x3dc07a8f71036e 0x2960808369014a 0x34407ac1b50ee5 0x3b7438e410186d2)))) (q (q (q (w 0x44623084a90a72 0x4460888f4500d1 0x51c3d983c71456 0x4a406380d50202) (w 0x44e0248369014a 0x2843a1874b0de1 0x4444382cd078e 0x51c3d981b108f6)) (q (w 0x4a406380d50202 0x294148804906d2 0x24e54880928143 0x2ec411e8b5303ba) (w 0xfec439841f07de 0xb341e38a2b0142 0x6c423d8011110e 0x4040a387b30522))) (q (q (w 0xda409480c701aa 0xab2050c0a50092 0x64c6a4802703ee 0x4444380a10066) (w 0x6c4515811308f6 0x4040a387b30522 0x29409480c701aa 0x1862013c04906d2)) (q (w 0x11ec050c6150066 0x51c3d980270222 0x3540808a2b078e 0x1241b48129018e) (w 0x9e05282910362 0x4460f98d81001d 0x6c40248a2b0141 0x24f2089c0a50522)))))) (q (q (q (q (q (w 0x4760ca862914d6 0x2eb432f80f3031a 0x2b451585e30226 0x1241b4812901aa) (w 0x9c05282910346 0x24d42be800a8227 0x69c0c6811d032a 0x3540568a2b034f)) (q (w 0x68c02483690252 0x6de01380a50522 0x7dc23d8d9700d1 0x91425e81d50076) (w 0x64c07980c70202 0x28ac1b4812901aa 0x1a201dc0a50092 0x6dc01d82cf1cd6))) (q (q (w 0x69a01dc1130202 0x11242d881a3015a 0xec0d88111007a 0x28ac06a80270226) (w 0x1241b48129018e 0x21c201ec0a50522 0xf40d3819301e6 0x3540d180270076)) (q (w 0x4a45158291015a 0x9e05283690092 0x166402480f30421 0xee2ca80a10b1e) (w 0x63408e81951779 0x163c2ca803b007b 0x3cc01e403b804e 0x1240e182448203)))) (q (q (q (w 0x3cec371411186d2 0x158c25585cf0a4e 0x1c042a38565089a 0xb0401e803317da) (w 0xfdc57d41138202 0x12f40888305023b 0x16542cc81010226 0x48c03d80270b1e)) (q (w 0x29402483690362 0x3440da8b788247 0xe2094c0a506d2 0x163c2ca85990202) (w 0x1d443ad4193804e 0x44425e86ef060a 0x166402481010226 0xec03f858f0b2a))) (q (q (w 0x9c0c9811b0246 0x8bc08e821c8077 0x31142e78dc08203 0x2fb438085470ac6) (w 0xec237803d0066 0xee013858f0b2a 0xf60c68b471419 0x63401e81951279)) (q (w 0x9c2c785950066 0x1d7418f89fc807b 0x173c310895d1e76 0x2fb438085470ac6) (w 0x9c2c78595007a 0x11ec0f1403b8076 0x2dba01ec4610022 0x275401f41118d2e))))) (q (q (q (q (w 0x179447c85f10356 0x18b45d885030dde 0x289201fca6b0c52 0x24f44a381138b76) (w 0x5441d8830a823b 0x3cc0c6811d007e 0x2de40d181b10072 0xda401d801f015a)) (q (w 0x4a42c78595014a 0xf200fc0270b32 0x46c78b819f0202 0x7c1e38027018e) (w 0x7cc1b48049048a 0x4a425e81f700d2 0xe600f83691452 0xee3a183fd0861))) (q (q (w 0xec37883f70665 0x1ecc01e8ecb045e 0x7f4063811b028e 0xe416782cd00d2) (w 0x166405283690092 0xf1c09480270b1e 0x27a40084039803e 0x389411d842d07ee)) (q (w 0x103c7008ebe807b 0xda411d84370e86 0x3b2c11d842d078e 0x19c1e38369029e) (w 0xfe06381470236 0x24c4bb84c90cf5 0x77411d842d07e2 0xec5d8807d0db6)))) (q (q (q (w 0xf401f830901e6 0x46c07983c706d2 0xee06381470f66 0x2ec40ee8d4b0125) (w 0xad41f783fb047a 0x221c21682b9057a 0xda408d803b059a 0xda451480f3078e)) (q (w 0x8a47448f568077 0x46c0fb8e2f028e 0xec0b98069018e 0xf1c01c84990926) (w 0x2941b48049003e 0x9c2c785950b32 0x29e46be401f8252 0xe60ce80a0804f))) (q (q (w 0x24f201dc4670ae9 0x29ac4a3894f0b76 0xfe55b8950807b 0x34e413882210f49) (w 0x117a049c64f0dc2 0x1ddc3d287d10006 0x4062e08c0a814b 0x167a08dc04f1291)) (q (w 0x290c1ca411d8d32 0x171448c41239916 0x151c4d441299246 0x54622d8930828f) (w 0x24120b9ccbd0aca 0xcc0a3418d9d16 0x37ec48041939d22 0x25242a780b2832b))))))) (q (q (q (q (q (q (w 0x67e2c4856e8167 0x2742095c19d0255 0xcc47c419d89f2 0x69e2f785e51206) (w 0x35b442885090975 0x1ba2000c0010132 0xbc437440998136 0x1d9c3c580990182)) (q (w 0x158413d816509d2 0x2662a48cbf0e0e 0x26e44880331149 0x3e2a060c0fb1005) (w 0x19b20dbc74f0b26 0x24fa0e1c4b50d8e 0x75605680d50ac6 0x78e09a81bb1d19))) (q (q (w 0x25720fec0bb0ac5 0x1c0a0ffc93f0b9e 0x4d43a78c4f06c2 0x266414788188423) (w 0x152422d8cda843b 0x1ba403081808453 0x35f435d8026845f 0x17e455b42318dd6)) (q (w 0x8de0278bd90467 0x8cc3f38a511c25 0x3c0068011046e 0xdc3768d351afa) (w 0x1d3c007800d0022 0x21dc375823118fa 0x63c0f780188463 0x343d9874d01da)))) (q (q (q (w 0x1dfa076c011001e 0x3b43f341ef8e3e 0x7bc41a8ab70bf2 0x3b6008800f001a) (w 0x2f642a780610dd1 0x20ec6fa41ef8066 0x1ecc51b835d006e 0x8de0068011001e)) (q (w 0x5a42e282770149 0x1c24372848109c2 0x19845778a0d13da 0x443ec87cb0d2e) (w 0x28dc118800f001a 0x8dc16089fb0486 0xba43d9835d146e 0x2f6441d821f006e))) (q (q (w 0x3c00680110066 0xdc0f78180806f 0xde008800f001a 0x1fba052c0ed1afa) (w 0x18416f818113aa 0x3b6008800f001a 0x7be22880870c51 0x8de01b86bb1af9)) (q (w 0x29463e8037004d 0x10fc25d4027846e 0x153c2fc81830afe 0x9e0138876806f) (w 0x3c00687b310ed 0x3c006822f0022 0x49438740a58022 0x8042b084550c96))))) (q (q (q (q (w 0x355a092c5c5197a 0x60401980ed0762 0x3c16f87ef00c2 0x323443b8011001a) (w 0x7740f081250032 0x4e43ec87cb005a 0x28dc3748027187a 0x340198bd9014a)) (q (w 0x28dc4f68011001e 0xcc5ec854f014a 0x30742bb8ea880c3 0x343ec87cb0c06) (w 0x1846be8011001e 0x35f455b8027187a 0x2962a9855100c2 0x1846be86bb1f45))) (q (q (w 0x35f400e818081db 0x1fbc0138c3d00c2 0x496008800d001e 0x1c9c2d285e31061) (w 0x21045d283d9029a 0x44007800d069a 0x20fc0308d7d024a 0x496008800d001e)) (q (w 0x1d8c1018f190f05 0x30d437482db05ba 0x362c42087f30302 0x3b460e812507da) (w 0xb4546883b107e 0x3c00687d90f96 0x30f40308d7d0022 0x1972076c0a5004e)))) (q (q (q (w 0x4964f186cd0a1a 0x196a052c0a50dd1 0x9c61e820708ee 0x394193414d81da) (w 0x5343b1878307ce 0x1fbc36786670fe6 0xb8c1708ab30302 0x49405282d705be)) (q (w 0xb4076833f040e 0x3c00687d90f96 0x30f40308d7d0022 0x2961188ed9004e) (w 0x3c006801d0fdd 0x6040138c3d0022 0x1841028d7c81cb 0x1b2076c027187a))) (q (q (w 0xb41f487c90c02 0x44007800d0fb2 0x3b4559818b06f2 0x30f40308d7d0e42) (w 0xc6c541402d804e 0x3405280191536 0x3b6016800f0022 0x151c3f88ef11889)) (q (w 0x3ba405e81df1536 0x21046c581810fe6 0x1c8c36780ed107e 0x2a3441d83d9005a) (w 0x1846be87d90f96 0x8c476c8027187a 0x4400680a50032 0x1846be89cf001e)))))) (q (q (q (q (q (w 0x21041ec89ce8033 0x1fbc072899b107e 0x44007800d0032 0x9c61e82311db2) (w 0x3643b80611afa 0x15ba007cd611a2d 0x2a84185401181ae 0x13c4a4893f0b76)) (q (w 0x25441b383bd1946 0x3a00cc7490e7e 0x1d4118400f877a 0xe52013c07900ee) (w 0xb60a78965081a 0x25dc2648a270cf5 0x2ec4016807b04ca 0x1d2c39f86ed0032))) (q (q (w 0x9c13f80690e92 0x13c068800f03ae 0xc2c06383091946 0xef438c83bd06ce) (w 0x15bc27c86d6801f 0x1bdc2b540198ad6 0xef437c80fd09f2 0x15aa016ca4f00e2)) (q (w 0x1be4527406189f2 0x20442d288b6814b 0x3942d288f881cb 0x23dc5af880c81cb) (w 0xfc79780e5126a 0xf640278bb1028e 0xc2c06d83950dda 0x3c1de802d014a)))) (q (q (q (w 0x3e527873f0e92 0x1c72016c4630ad5 0x102a01fc06900c2 0x32a43538bb11c86) (w 0x7d418483610e3a 0x33c0168027021a 0x9e2b780d7007e 0x15045f186fd1a39)) (q (w 0x15bc06b803f00ce 0x1c5c37a8d1c814b 0xc24734828d0096 0x19c6528541014a) (w 0xfe2b780d7007e 0xfc03e8ded004d 0x9e375800f0ade 0xfe1b0874f0e05))) (q (q (w 0x1c9a025c5490d55 0x246a052c723054e 0x26ba072c9250066 0x3b64c486b3039e) (w 0x10c207ec27d05a1 0xa42092c74d13a2 0x5a44f7414d8b2a 0x5360dd814c8303)) (q (w 0x25220c1cc910b05 0x15ca0efc95116de 0x11c121420389f2 0x1e403b800c840b) (w 0x2e946b58f7a80ef 0x1d403b407986ba 0x1de2a78a5a80eb 0xe4a117c3f10019))))) (q (q (q (q (w 0x17a4499423787e2 0xa340fc423b9256 0x9461308396848b 0x1c5a066c0cd00e9) (w 0x51c554425b9666 0xe4c0cb840c84bb 0x2c6c1ca4197872e 0x9e6241893084cb)) (q (w 0x24a13ec537197d 0x1bfa049cca70d36 0x377213fc7490b26 0xa1600789150a8e) (w 0x163401389f31939 0x1d24142893f0dda 0xa160c98a5a804f 0x1bb438189030b1a))) (q (q (w 0xd940078915004e 0x2d8c52040278cbe 0x25242dd89250e96 0x9c477827f12a2) (w 0x156402785590cbe 0x23bc5f786fe84ff 0x24fc2c6865f004e 0x2b844a4402784fe)) (q (w 0xa4e1ff8c0084ff 0x1b7a14acc4f0729 0x64a159c6bd1e4e 0x5a465742b58b0e) (w 0xac32580af0602 0x602015c0bd068e 0xac2b28a0f0dce 0xae05e83470d36)))) (q (q (q (w 0x32057c1df12b9 0xabc16841818c1a 0x2820efc431086e 0x182c0c042b78a46) (w 0xaee3a4887a8303 0x2f0c2f7803311dd 0x96e1e7825a857f 0x196a164c74d0e35)) (q (w 0x19220e8c6e903a2 0x2362165c1bb0b2a 0x227c46342d58dde 0xb6e1fc83ed11b2) (w 0x2cf435d8df311a5 0x227c46383b711ae 0xb4466982d505b6 0x10d421882c1050e))) (q (q (w 0x22a40dd88c305b6 0x98c19682d085ab 0x120c46c4263885a 0xb543a6874711ae) (w 0xd1c5da8bb3066a 0x98c46342d19186 0x1c2c56481a30736 0x233216ac5bf0c52)) (q (w 0x29c2dd88cb0ffe 0x68c4fc86291426 0x233c2f287fd04c6 0x1bbc04b88c7076e) (w 0x230c16d82d511ae 0xb5646888cf0bca 0xb540198b7f11b1 0x2ed446183471152)))))))) (q (q (q (q (q (w 0xb4446883351766 0xb5652d88f685a3 0x3e1216dc1470dd1 0x47c49f42f18dda) (w 0x245416c88ee823f 0xc061fe843285fb 0x2522055c0ab00e9 0x153c47c43078a9e)) (q (w 0xc6e343894a861b 0xc7e36886d30019 0x86a11fc23f1181 0x2aa446f421b8572) (w 0x35743988a508573 0x13c00387190b22 0x186466486d48647 0x52c4cf8ca9136e))) (q (q (w 0x308c2b543298066 0x36467b8e968657 0x364009832881b3 0xcac2c88c230ae6) (w 0x3661918749001e 0x252c0198b7f12ad 0x36606c83230e92 0x2c5475b86f70add)) (q (w 0xc141e8432381b2 0x2c52194c1750516 0xc8c2b580d90dee 0x2ccc79240d9809e) (w 0x1eb453f432380ca 0x69c47d432d833e 0x3640198c0e834f 0x3641cd8c2c865f)))) (q (q (q (w 0x369a197c32f0663 0xcbc53f844d0662 0x2e42197c0d9009e 0x31ac58785130092) (w 0x29542418e148663 0x369c19885b10c6e 0x11340cf8589189e 0x366405480d90066)) (q (w 0x1d2054c04f14fe 0x39a40868fa708ca 0x3adc6cc80a70152 0x67c53f87030dda) (w 0x2a6197804f0b12 0x1e406789d900e9 0xcc608686f70616 0x16d21a9c5690615))) (q (q (w 0x2e5c2a18edf1d6a 0x1d403484c7134e 0xd4c77d85731dd6 0x11c35482ad03ee) (w 0x2a41988754855b 0xcbc01980d9009e 0x16442c682ac8663 0x43419887030dda)) (q (w 0x36402780a9065e 0xcbe5bf8e14855b 0xcc601980d90e02 0x1240f8c1f1048d) (w 0x29c6278075059e 0x119c6cc84630dae 0x1c0c3aa856b0ade 0xab401983310b1a))))) (q (q (q (w 0x2a602780a901b2 0xcc42c68e670dfd 0x306c1b5804f0eaa 0x36401980a906ca) (w 0x2a41b78365065a 0xcc77040a9809e 0x1aa4054865f01ba 0x4ca054c04f01b2)) (q (w 0x16413485eb0aae 0x1f543c28a07130e 0xfcc21842ad8f9a 0xcc606f880c865b) (w 0x10da002c0051e01 0xec43c48d5b1ae6 0xb5c19b8ac086a7 0x2184609867a866f))) (w 0x35470c436798d6 0x34d409581e286d7 0x95c36d0376 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6693504686254801415542853827993619),(2,1703910595355922394415119149875204),(3,9445872513348911431893),(4,68725584134173),(5,6510305350),(6,13825851550),(7,139104932552885),(8,118761551470749),(12,1067471873238204571),(13,8523702363),(14,69822948220969),(15,905329640121639065),(18,74962034878738933499265145),(19,9372085537052864880766),(20,1144037465285189742),(21,2454441461081077825434729570156548),(22,118761551634627),(23,145140367032329),(24,193134968324319696343904960528),(25,2089179),(26,7),(27,3679795838814065491658518570914565929669099526),(28,123160269275287),(29,972894631259349140),(30,1135030266031145053),(31,9187523507530461880501),(33,145138219417609),(34,12396644407632502292552),(35,13423018121),(37,69825095966793),(38,13423149193),(39,16711901396),(44,15089778950057228369924),(45,1139541013624791229),(46,16980082724),(47,14497259628),(48,130306625151181),(52,13691617436),(54,14942214005766452543494),(55,252231819058225183),(56,139104060137653),(57,11476992165),(58,13020446866),(59,6107390007),(60,959378883769442473),(64,2287648496959042609177),(65,32644133436415625268699177),(66,138552692932692),(67,23575750731575332442406918),(70,56826302738908812119932965),(71,8043618184632491409498),(72,382838957366747161),(73,33248264147184931743858692),(75,1144037462735388731),(76,309512818472886445774813134852),(77,8456454161),(78,1270064574820999191),(80,123160269275294),(81,1724207854496467083467676778102790),(82,8523595823),(84,136904902926505),(85,873787398487720084),(87,9372081019710482661484),(88,1490718417781882920),(89,9371927843438961549337),(90,38388006868642906442350596),(91,25692219556204164505796614),(92,572023676820955167),(95,436895898602479645),(96,628944875251286556795171258494),(97,69824357457961),(101,247725470047846425),(102,959373384130732181),(108,139104932937947),(109,116558635663509),(110,129758010237125),(114,12885934170),(118,876579),(120,70124486750212318741995656),(121,16644907227),(122,534850852614991881575043637396),(124,954869236425367636),(125,129758144454851),(126,97318457401512),(127,14315236397885237100548),(128,436900847008587801),(130,105565600006226),(131,29318480497211736777162756),(133,139104932954337),(134,1121499673456353443),(136,8389402715),(137,53332421550112),(138,70124486763725866201800840),(141,1144051208777875546),(142,1747456580682645508),(143,1144034166347645011),(144,20106541040444838153815629638540509188),(145,76169411041232688092758165),(146,76472860044298904206246048),(147,9445746396066469241033),(148,1135023667215573083),(149,75263934278727470022860936),(152,9445872505100762038452),(153,3579091738697908314141),(154,1121523865665151129),(156,8388976681),(158,1144052858044858390),(160,9445872500154570481824),(163,14631469139),(166,8301940162808614428822),(168,1135017065582338117),(171,1270046982970499095),(181,140202765713462),(182,1144042963245850720),(184,864779649745617045),(185,9298059783108572102676),(192,140202833862830),(193,9371630605862548586551),(194,53332421304345),(195,51681945968671),(196,571987942693027871),(198,1144019870952112191),(199,140754468479163),(200,7969853728537095381128),(201,14228111443),(202,9298167936026592124982),(203,76773873942032803559751850),(206,1139541011074654397),(207,136904298897556),(211,123157516902454),(213,450607),(214,1024077),(215,8633977015148269445156),(219,1121520015763841193),(222,7181303887),(223,563003286044188718),(224,819754098429468729),(225,59380809293903),(226,1008911880453062808),(228,53331817324575),(232,5503500323),(233,10994736877532027912235),(234,76773467956016300511952978),(236,12215214247),(239,77378373745326615627628704),(243,140204712665275),(247,2576106208444534676650056919220230),(248,70124486732196270763696264),(252,94569275629730),(253,71938207566065784774295717),(254,414377900465430553),(255,9372081013107238641757),(256,8389304397),(257,130306423758996),(258,70125077064033227263738008),(260,12961514585454191764381051145255174148),(261,864783497633407033),(262,15704498268),(263,10846928735012546469922),(264,75264192573689543724851349),(267,8707921659766699942043),(268,95668787273890),(269,105015575642279),(270,140204712927405),(273,8191340774156913901748),(274,9150593983987880206444),(276,68725584339017),(277,60480387956815),(279,927847638929727662),(280,136903023509662),(281,1040475),(282,8523702346),(283,869298094726267039),(284,128656283746362),(285,9371954905718522077256),(287,139654889406488),(288,1053937981793280162),(290,130303403532450),(295,737844302162181460226912567322),(296,1058449279075770522),(297,9445881505702811721769),(301,1153060608532717725),(302,119860994957365),(305,58337681405933413941444768),(306,70729097265501268687995034),(308,1342104578082299938),(311,571989592027619353),(314,7382630445),(316,138551887913032),(318,6789217039383253393429),(319,1144034160576045129),(322,116556688744503),(328,65289410719595254227607702),(329,1058448729051619482),(330,7010609527555993305237),(331,884783),(334,1058466322714149013),(336,8389042221),(340,56826413176181623748255826),(342,243202733820328651448662172066333514453707729506713604),(344,7890156946628487349641347596419078),(345,884815),(346,1013429226659889235),(347,131406673731742),(348,105565196533815),(349,9335174025162698072217),(351,98962556837940),(355,1369121227842879528),(356,1139540463197888700),(357,9445746390018148540569),(360,810740300024061992),(361,105564995961004),(362,954863182198489147),(365,14631469106),(374,4611938249145994944537),(376,136901681381458),(377,37386952531989),(380,30789882757165),(382,1144016572014116915),(383,9445872512797410001002),(384,77380661164111953040507039),(387,139652607492179),(390,119858981920822),(395,69826370805815),(397,128657893728352),(398,45084674809879),(399,140203773485214),(400,130307833036989),(401,139103925870749),(404,864795044787560597),(405,14497259627),(406,77380661164111953778901152),(407,139653681840225),(408,10134478939),(411,972894621191807017),(417,810737553594581141),(425,633900562867671198163900104864),(428,1062978718233215141),(435,9298230999067840282821),(437,959367338091905177),(442,42540326459830368907014019216789864616),(445,21103076649220553042591711637287256068),(453,7181082665),(454,846779545894019226),(455,4563836963),(465,53332622811205),(469,188185324230183448801647394820),(470,188186834760201105790816354310),(477,140754468823227),(489,76171108344352201986490524),(498,8523276335),(501,122608164495519),(515,959377234703098004),(516,138550679404598),(517,1144042960427745406),(522,8634076146023091626146),(526,1144013272673927293),(533,116560313409685),(555,562996688169050185),(559,11953868503918762827842),(564,112163609419970),(565,1144044063496454346),(574,1135035761037901876),(577,1040509),(580,4899495944),(581,139103993028781),(583,1116992771199557683),(600,1053952272491208776),(615,932356736383549611),(622,423388398255448090),(630,1040401),(650,9445746394416396435616),(658,1144052852273807452),(661,959374484850303128),(677,210474894767211445208911839236),(682,14647124667723489001476),(686,69825498677279),(687,382836758209249316),(722,8523571262),(742,8389042217),(750,7248535631),(751,128655075156022),(766,8523571279),(777,139653010940122),(779,139103993340097),(798,9371765743542881730622),(803,77077323035183657678020761),(810,53331615997977),(818,128654940938292),(819,959372836052836505),(821,1024017),(837,7859195713916340969522),(839,53332421550100),(840,7181082669),(842,119988322814695694584037380),(849,1024045),(852,16913375466),(866,8523702342),(868,7181099055),(869,103366240927852),(874,8633932013241286017178),(875,112161730027669),(895,9445854489604351049781),(896,139654889996384),(902,8523571273),(916,9335115465171859439803),(943,14499438098204019703812),(945,14647012050793696116740),(946,45084674809881),(947,14794631044877875544068),(948,15089787958356128956422),(950,8389353557),(951,3252489),(952,265743167897608237),(953,65289410679062857581273236),(955,14610163604140780027908),(956,77379554359468630784540825),(957,14942204997467551956996),(960,60480388046925),(961,14610172612439680614406),(964,869297544769216676),(966,3219755),(967,3252503),(969,3186971),(970,3219739),(971,6510329873),(974,240188780772523800456971083780),(977,3219787),(978,1541591888941272553707278082113540),(981,3252519),(983,3219805),(988,671069333585567794),(992,101553753776737222220382256),(995,4095460943027895402502),(999,60480388079689),(1000,3252549),(1001,876612),(1003,3187019),(1006,68009936495060139323367560),(1009,267424065694036752976560070684),(1012,1826943),(1014,2515256503451195987853398637674500),(1016,369325957850538004),(1022,1139516821147672730),(1024,6693457639697236299200673411006531),(1026,9150395774467387613225),(1027,14698496159),(1030,8523571222),(1034,210470662604424519479910858758),(1036,140204713017569),(1047,1053954476615459010),(1052,105565801291950),(1057,810733705035440277),(1058,8744810636617775857818),(1064,423388948615307290),(1065,1135037963753324746),(1068,66524413354025),(1071,851211119455780884),(1072,9298230999067840258243),(1074,981884784526180375),(1075,10256813081834014621720),(1087,102266125508775),(1089,1459212463790161989),(1093,240188780772708456838054739972),(1095,14462675240287337824262),(1099,139654890193016),(1101,140204712665269),(1103,92367500042293),(1105,21460130551753330342887428),(1107,981901275388805217),(1111,15033958527),(1200,959377234703327385),(1201,65288746528717261354745992),(1202,103366643802266),(1203,14462598659850004201478),(1204,69825498406943),(1205,1582191371073917402547305542893572),(1206,193138595433860469253046665220),(1207,986402131136774339),(1208,69826370822199),(1209,869299194237984922),(1211,139104127639708),(1214,2761003),(1215,1351788),(1216,131405465313438),(1219,14351864145614343290884),(1220,876582),(1221,139104932602043),(1222,14499483139698522718212),(1224,499930348655099951),(1225,1139547610694820027),(1227,1139541013624758459),(1228,140204712927420),(1232,986391685037809818),(1234,140754468577483),(1238,8523702310),(1239,7382851626),(1240,1071985917487964323),(1242,5704851492),(1244,1121502422638174372),(1245,6107602949),(1246,7449755727),(1248,745551),(1250,671823),(1251,98959805005829),(1252,140204713017537),(1253,5),(1254,68725987041340),(1255,1040446),(1256,139101912703165),(1257,69825498669118),(1258,1148524020402397338),(1259,14966317118),(1260,118761551667395),(1263,696325),(1264,1139515171880214682),(1266,8523497551),(1267,139654017581279),(1269,8523620414),(1270,1024036),(1272,8523472958),(1273,118761551667401),(1274,16040845439),(1275,8523489359),(1278,1040422),(1279,1736709),(1280,1040454),(1281,140754468479157),(1283,14351918195407746891782),(1286,1024092),(1288,53332488708122),(1289,53332622778400),(1291,58337681405931764070031520),(1292,1024060),(1293,901193),(1294,193137688850243785514731831302),(1296,1062978717293699247),(1297,69825498406967),(1298,53332488708128),(1300,1139516820946329748),(1301,68010047216050380687458440),(1302,14497259589),(1304,7248453705),(1308,6308905033),(1310,68726725288021),(1311,139104060448961),(1314,14315015698961427202052),(1315,7181344841),(1318,8389484604),(1321,265743167897444377),(1323,101167217483884),(1324,1121499123700572329),(1325,5503410231),(1327,1751945887061426180),(1328,8389238857),(1329,959370086870974617),(1330,7248453709),(1331,7181344845),(1332,14295400556),(1334,1144051207972913278),(1336,14295400517),(1338,59380138057776),(1340,8523726945),(1343,136904298897604),(1344,8523702366),(1345,696370),(1348,1071985917353828522),(1349,1144042962709815422),(1352,876580),(1353,6174711876),(1354,8389509165),(1355,846777897162809417),(1356,51682549882905),(1357,6308929558),(1359,828761847171620956),(1361,102265051635863),(1362,878300893853974677),(1364,5503377461),(1365,7382425635),(1368,53332622934089),(1369,7382425641),(1370,959372836119945369),(1371,1040478),(1373,7248191529),(1374,118761551200325),(1377,8523309103),(1378,572010485097390135),(1381,139104060186805),(1382,1144044063496560842),(1386,1613932),(1389,6510305302),(1390,69825297080375),(1391,6308978710),(1392,6510305353),(1393,45084070862875),(1395,1957961),(1396,5503524886),(1398,6510157892),(1400,745522),(1401,6107357237),(1402,8523620443),(1407,8389304393),(1408,544969643463712790),(1409,68725987065885),(1411,1040457),(1412,8523726939),(1415,128656686538949),(1417,5503410229),(1418,9445872513348911407290),(1420,102266796671027),(1422,3579091739247060246597),(1423,8389484624),(1424,8523702334),(1427,1067459227311104173),(1428,8523276319),(1433,15906717853),(1434,864791192536989755),(1435,571990141984759834),(1437,11879293038),(1438,1071985916682657967),(1446,123156108107928),(1447,1058450378654703789),(1448,9372085536505458327744),(1450,140204644991030),(1451,252230719546728493),(1452,7859195713916340985909),(1453,1058450378654703779),(1454,139654889177150),(1456,69826169806939),(1459,876617),(1460,69826371018823),(1462,71637525768281353465749659),(1463,68726725288027),(1464,7248633930),(1467,1548413),(1468,60755311598650549368701076),(1470,16913375389),(1471,1040481),(1473,2535568624824052212711670583435280),(1474,188181697009966716149051817988),(1475,6308978758),(1476,8523571270),(1477,68725986730013),(1478,15705112768),(1481,864793395251372126),(1484,122609439637699),(1486,9372062984418836283486),(1487,131403384914083),(1489,819747501359702073),(1490,959372835851509917),(1491,7248633898),(1492,240184850066509599230654464004),(1493,1058448727709048926),(1495,8389091373),(1496,139653010899039),(1497,819754099503210553),(1499,6107390005),(1500,5503410211),(1501,119860994990133),(1503,1008926177526276180),(1506,1153061159563149418),(1507,50583239802957),(1509,118479416146543790858043398),(1510,188180185373013794954013704196),(1511,94015627034731),(1513,140754468823233),(1518,11990734953972924284934),(1519,6107455538),(1520,69825297080351),(1522,1067481768373346498),(1523,436899197338927177),(1524,14351949740946371952644),(1525,436899197338689561),(1526,139654889898068),(1528,7382851664),(1530,11879170128),(1531,69826169495607),(1533,128657827389637),(1534,382838407678042141),(1537,4899495958),(1539,68725181423645),(1540,7382769741),(1541,436900847075696665),(1542,571989591960395801),(1543,139654889996412),(1544,1071986469458256035),(1546,128655746392175),(1547,59379332751396),(1548,14026653804),(1549,139654889635892),(1550,1040463),(1551,50583239565331),(1554,869297544567750809),(1555,139654687866934),(1556,140754468511931),(1557,14499523693536048365572),(1560,986387284642406527),(1561,1144042960293060660),(1567,1947341606001797778061369811271684),(1568,2576175533993503016814243766910980),(1570,6308929606),(1571,6510313489),(1572,14228652082),(1574,409874300838453321),(1575,98966449619093),(1577,10773146265616138952741),(1579,5503361059),(1581,53332018634781),(1582,6375751703),(1583,8389091381),(1584,6308798531),(1586,6308831299),(1589,13624737989),(1590,118761551651016),(1591,68724845813801),(1593,68725181472797),(1594,68725986779165),(1595,8389402701),(1596,14315236404482306867204),(1597,8523227183),(1600,130307833028780),(1602,77379554463061318086918296),(1603,46734747664413),(1604,1067456478330593434),(1609,103366643630143),(1611,1153060606049755323),(1612,128654940954676),(1613,140754468577477),(1614,139101912670389),(1616,45084876136473),(1617,959370087072440473),(1619,434221),(1621,51682751209497),(1623,1724175665335251888982071854546948),(1624,215509111209993),(1625,139654889652278),(1626,77379554359468630516039833),(1627,436899746758762521),(1628,32946623168244965777489940),(1629,761933),(1630,68725584338964),(1631,68725584339004),(1632,5704704053),(1633,123709756498079),(1634,68726724976693),(1635,139103321989308),(1637,8523620431),(1638,5704753181),(1639,5704917069),(1642,869299194237984938),(1643,50583239802947),(1644,1139513522209980564),(1646,1139516821349032106),(1647,76473265913203121821540508),(1650,8389402709),(1651,265743168031735830),(1652,1486237360290619461),(1654,75263934175139728844816520),(1656,5704704019),(1658,5503361043),(1660,7859159753297432445081),(1661,117571172201285231145172996),(1662,8043739782374401204373),(1663,119989023840512291612180484),(1664,884741),(1666,140754468823221),(1668,414377900465627165),(1669,7822239208911122407465),(1670,1067465274222354596),(1672,918837140670292132),(1673,1062978718233223331),(1675,1139515171880214698),(1676,918833841128644764),(1677,1040431),(1679,118761551470745),(1680,1053941277240696884),(1681,65288783480752204265234568),(1682,45084205047831),(1683,846777347407716521),(1686,68726725238869),(1687,139104932946113),(1689,68726725238861),(1690,75263934175138629668774024),(1691,139103993036956),(1693,252231819259592726),(1697,69825297268767),(1698,1144024264971370578),(1699,1013427027838517396),(1705,269893900405549592242462785540),(1706,9445602263834016809135),(1708,614082641869839596455638401188),(1709,9445854468161928601775),(1710,139101912670395),(1711,112163139592379),(1714,864791194214801465),(1715,1139539911093215405),(1716,1058467972921122988),(1717,112163139592373),(1719,8523710512),(1720,123709353566356),(1721,97318457376933),(1722,4464440851152175808532),(1729,1157548814259364036),(1730,7010587006258986164374),(1733,7121285486198660472982),(1734,14351828114618972332050),(1737,1747423596542001192),(1740,128657558904986),(1741,9445602261084432310432),(1742,118477608298068373619736582),(1743,1135019818724311220),(1744,986391134141128853),(1745,117111478845593),(1749,8265096218102433816648),(1751,139104060276923),(1753,1967628965249764999721982867144708),(1755,138554169589796),(1756,9372085536505458327739),(1757,140204713009345),(1760,1144052858850607199),(1762,869298094457921700),(1763,918840439138066596),(1765,139104060276929),(1766,7181099049),(1773,129758144225455),(1776,139650460000314),(1778,139653681233988),(1780,16913350765),(1785,68726859587632),(1787,128655343255610),(1788,1116998272919437369),(1791,139651399532654),(1793,139652943577150),(1795,9371765743541136859193),(1796,918840439003709588),(1802,139653681840254),(1803,1013432526403297454),(1806,846777347407642777),(1809,1144019870952112222),(1811,1053941277240557620),(1812,9371954898027645567102),(1813,138552693194835),(1818,8707723493685574607012),(1819,1121502422705283220),(1824,9297996782744386895935),(1825,128655746392158),(1827,122608030015637),(1839,900819987341131830),(1841,128656283713590),(1843,16913006719),(1847,17047609503),(1853,129758144315567),(1854,138552693219412),(1857,129207717552335),(1858,1144045712025805002),(1860,846777347407683748),(1863,118761551274137),(1866,1144050659827318879),(1868,1144019870952112255),(1869,633893310382795275449702482069),(1870,869298094323605668),(1873,7822239241349198676025),(1875,123709353795737),(1880,986407079945781434),(1881,8523276329),(1882,113811936993429),(1883,1053962722549907605),(1889,2576059161281104684444008994357252),(1891,1144014369366622261),(1894,9371630605862548611127),(1896,842268249215500451),(1898,9150593983987880329397),(1901,128653061554200),(1906,138551887888455),(1910,7379517383580169338937),(1914,55617340003330373889319048),(1916,864793395251372142),(1919,869298094726373546),(1922,105563922063512),(1923,128657894408319),(1925,8389304349),(1929,8670956115124821655739),(1930,17047568495),(1933,436899746759024669),(1941,45084205047847),(1942,8670956115125022998715),(1944,11953913544313351503941),(1947,77379554359467530467483801),(1948,116560312819764),(1949,139654889177199),(1951,117111613096084),(1952,959378334483194011),(1959,3136315825087020687397),(1960,116560783286356),(1961,51681945903129),(1964,409619),(1965,1008916276217372744),(1966,1008908583192756275),(1967,139654889685050),(1968,954852741670437013),(1970,116560447037494),(1972,1058449279075852442),(1973,17047224445),(1975,1135007169977688117),(1976,117111478722713),(1978,6973698017312745242760),(1980,139654889996415),(1982,58337681405931763935813792),(1986,102266796671058),(1987,1144030867007455357),(1988,9298230999068242993356),(1991,105565330751547),(1993,138550679953462),(2001,901187),(2007,1135037412923506842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464624 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78e0b081690c51 0x35ca0dfc0a5037d 0x156c32642af855e 0x165432043718e0e) (w 0x151c4f243738376 0x7fe0ff895086ef 0xabe21b82af0861 0xe1646885e9119d)) (q (w 0x1f3a1c8c1b90a29 0x250449483b58d76 0x17944a743b99292 0x3bc54d43c3928e) (w 0xf16024896281df 0x53a1e5c5491899 0x540a740138026 0x5600a8152829f))) (q (q (w 0x1d204ac09500e9 0x52c03a40a7814e 0x31e06380748297 0x1d2064c0c900e9) (w 0x51403a40c5818a 0x4fe09f8074828b 0x36203ac0cf00e9 0xcc56640cf9a5e)) (q (w 0x30601980c082a7 0x822049c0570125 0x1b9c2af4209806a 0x26604c8cbc87af) (w 0x7f21edc1ad1d85 0x1ac25d41fd8bb2 0x16a42d38001026e 0x169c21d868d0a92)))) (q (q (q (w 0x9ec52287d70f26 0x158438384e91102 0x16ec2b1870b02ca 0x252000c8130a92) (w 0x7a460b406b8992 0xa6c50341378d36 0x372c5a843e78a22 0xfe665d8bc687d3)) (q (w 0x9a2201c17512ed 0x26bc370804512fa 0x1b7c07684e10386 0x243c35986871bee) (w 0x120430e80331216 0xf5c62b40ed8472 0x1bb477c426983ca 0xf5e37589150d76))) (q (q (w 0xbc2000c0011225 0x3784489874b1406 0x1bac482890b0a92 0x2452178c909009e) (w 0x67438a440595ea 0x1d242c4856b0e32 0x101448683d7033b 0xbc66f0891305e2)) (q (w 0xbc448580cf1209 0xc92178cde11226 0x1bac1784107820e 0x27b4177870885e3) (w 0x2f402142ef8dd2 0x13ac2728567091a 0x7945f4876b148a 0x194451881eb03da))))) (q (q (q (q (w 0x6cc180404388b6 0xf5e0c0873c8603 0x774202ca710ca1 0x32206c36b01aa) (w 0x350a1fbc3f507ee 0x171404c440f8c06 0xfc40a483948133 0x29141be8d8c8823)) (q (w 0x1ba42d4817b013e 0x16040f18629188e 0x16fc385827b0a9e 0x61c393409f8bca) (w 0x37606e8a7e82f7 0x195a0c3c3511945 0x27a0f1c65b054a 0x39c2c0409f8d42))) (q (q (w 0x23ea152c54f0bf6 0x163402f437d94f2 0x22dc05e8934882f 0x121c36e864c8833) (w 0x107e22d84751436 0x1a431f84f50ad5 0x10a67c3895c884b 0x179c2de85290c4d)) (q (w 0x110e23a89168883 0x3962f285ef01c9 0x1b94138829b1709 0x8547ba44458dbe) (w 0x111e1fb800d1efa 0x32227c1491341 0x25942d985b70a36 0x7746e2444f889e)))) (q (q (q (w 0x46e2e2811a88a3 0x250a230c6eb1e29 0x1a7c53a446d8d6a 0x32c481447b858a) (w 0x156408d87068197 0x37fa08dc9570d12 0x1bb4205447f88c2 0x2574205c47f004e)) (q (w 0x38c4b5411b8236 0x2ec451c40e781ce 0x4444a4447f860e 0x123634487ce890f) (w 0x118424684171265 0x25743448951127e 0x105e4ab811b0816 0x1c6408584f91939))) (q (q (w 0x4c2246c74914fe 0x1d240ce8a7f1852 0xb5c18386e8833b 0x1bfc06e86ed1206) (w 0x162447789250e9e 0x1aa408d893f082e 0x178c212440b8816 0x6dc03c8d4500ce)) (q (w 0x2a418389250e9e 0x105c2c4840b0022 0x236208dc11b127e 0x1bb4481811b1566) (w 0xffc006411b88c2 0x24921ffc3930802 0x1c027440b9cce 0x105e5cf86da800f)))))) (q (q (q (q (q (w 0x132212c6eb0815 0x5d43248ced0946 0x10c46cf828700d2 0x4d41b681bb086a) (w 0x11864c9811a850f 0x185c4ae82e90839 0x3220ec9250236 0x6ec06d8cfd024e)) (q (w 0x1cc71b8397046e 0x26e46ad83b106a6 0x2302093c59306c2 0x1ba2065cea70196) (w 0xb7c065804f023e 0x81c492812705e2 0x107447786ed1206 0x1d3c49240cb91b2))) (q (q (w 0x2b9c54440cb8196 0x29b21a9c93304be 0x2b9c1b340cb8196 0x9fa20ec11b1266) (w 0x25dc66f4491809e 0x15bc2b580d3092f 0x81c0d581068933 0x1bb4481833d01d2)) (q (w 0x254445288371182 0x24fa083c8d90196 0x257434b8a3d1ee2 0x41c08d8d2f12a2) (w 0x32e49280cb14da 0x47c083c6ed1d8d 0x47e06588ef009e 0x32c4778337184d)))) (q (q (q (w 0x29b408f858d11b2 0x13c5d88ab68197 0x2b74065411f8196 0x120c4a343379966) (w 0xcdc24ec5f90937 0x13c501812705e2 0x32c08f874f0dda 0x1a208fc0cb1cce)) (q (w 0x242a093c28b02ea 0xa2e46788e5003a 0x5860b08165021d 0x16c20dec52d0379) (w 0x3cb2050c8070142 0xcde1f78e7b0996 0x11143e8861f1e61 0x2ea224fc5d30eee))) (q (q (w 0x117c63085f1052e 0x21bc3bb84450fa2 0x12042ac88a5106e 0xa6c6c944a1843e) (w 0xe8c37285f107ce 0x193425084e11812 0x193c0f6821f10de 0x1c42250c8a50d2e)) (q (w 0x2362252c3a90baa 0x129432781eb0942 0x25444ae869711de 0x281c16186e48943) (w 0x31843f885dd0c3e 0xd240f0845f14be 0x1ddc24f80ad0fa2 0x174c13b8573148a))))) (q (q (q (q (w 0x230450687090baa 0x27b4326844d12c2 0x1564452883710de 0x256c25084810d2e) (w 0x894161c95d12a2 0x1112112c95d0d2e 0x12944f68abb14c2 0x24cc29a822511de)) (q (w 0x254445288370586 0x1492112c95d0d2e 0x257434b822503fe 0xc241a6890283ff) (w 0x89641b886f19fe 0x240c48a8d9d0705 0xd74744852d0f12 0xeb40e588d9088a))) (q (q (w 0x894374854d17d2 0x1dec4c687c5075e 0x20dc4378a450eee 0x7743828951114a) (w 0x115447783c70c9e 0x2362112c64d127e 0x77411281e91d3a 0x23bc49283c70c9e)) (q (w 0x35c69b422583fe 0x23641ae8f150622 0x77413881e90dc2 0x3846ba42c3878e) (w 0x117c29a8445075a 0xb0c46087770fa2 0x21bc18880ad01aa 0x240c2ac88a5106e)))) (q (q (q (w 0xb0e0ee83c71b8a 0xc9422f822114e9 0x1ddc17180e10fa2 0x236446081e9075a) (w 0xb0c19a835d06be 0x1564452883710de 0x7741e38dc51206 0x10e455a818283d3)) (q (w 0x371448181e9087a 0x254447783c7044a 0x77432681ff124a 0x31820c1c95b0c9e) (w 0x43e1a3810f0c46 0x2b40878da31181 0x11342ac845f0ae6 0x20dc45287770fa2))) (q (q (w 0x33d2087c5351266 0x43c49f881517d2 0x1ddc29a876f005e 0x7940f68445148a) (w 0x20dc437818303d6 0x19343278951114a 0x384192402f92b6 0x1d8c6e3890305c6)) (q (w 0x7841a4822111de 0x1b43dd82c71576 0x5fc14d80870f06 0xe8c31686e50bba) (w 0x139c22984e11812 0x21bc017805709b2 0x24944a888a5106e 0x256c32781dd0c9a))))))) (q (q (q (q (q (q (w 0x754615893e805f 0xf1c1af831101aa 0xb1c55d81e111de 0x230403689670f76) (w 0x189c0d481a50bba 0x229441b886f0c5a 0xa6c029864f03ba 0x92070c6df0dca)) (q (w 0x1c141e38dc51a6e 0x1ed42f883e6804b 0x9447781eb058e 0x17443158949127e) (w 0xa6c07081630b82 0x229443786e50dbe 0x14c4ad864f03ba 0x25400240e182aa))) (q (q (w 0x2a941a181e518c2 0x15ac012858f11de 0x17444a4893f0ae6 0x20dc437861f0b82) (w 0x15422681dd12b6 0x1629a893302aa 0x163c2f18c0b1181 0x2564a4856b0446)) (q (w 0x117c0d2829717b9 0x21bc5d88c610c52 0x168c02a8951114a 0x11344a8893f012a) (w 0x254462d82e91266 0x2561af830880ab 0x24fc05d81930ac5 0x7fc1e380951182)))) (q (q (q (w 0x945d840bb924a 0x23040d486290176 0x15447783c7012a 0x38429a852d000a) (w 0x19340ee802f02aa 0x7fc49289510c9e 0xb7c3e3400592b6 0x2acc1038325064e)) (q (w 0x4040718208804b 0x14b42f38626805f 0x158405f8cae80ab 0x13c5dd4095983e) (w 0x38601a837a8177 0x300c7a986551b65 0x3a419c8d3b0eca 0x22942c6893308ea))) (q (q (w 0x23044818951106e 0x24cc24889508203 0x5fe0278486821f 0x1bb402780b31205) (w 0x43c2cc88c112a2 0x16c426580788167 0x43c2f18f52821f 0x4044778697015e)) (q (w 0x34bc4ae86ed1206 0x164446080cb0236 0x2494059858d1266 0x2ce1dd8b14815f) (w 0x24cc013817f12b9 0x40606589510922 0x12406481f100d1 0x43e32f836f1d1e))))) (q (q (q (q (w 0x1a5c08080af00bd 0x125c0a5417f92ba 0x3ac44f381431362 0x15ac63585b10b6e) (w 0x5fc013893308fe 0x40408d80af0196 0x201c1a98230804f 0x2a46358e831d62)) (q (w 0x9c53f85890196 0x296403086ae815f 0x1ba416f891508c2 0x309c01385890196) (w 0x2bc183810711de 0x42c20e856a815f 0x2be01380af0b12 0x10a2080cecd1265))) (q (q (w 0x9c06581010576 0x2bc0c986ed1206 0x341417e86e88203 0x46c57f895d1326) (w 0x9c0c981010dea 0x2be057893f1266 0x9c05781b71249 0x50c22740278196)) (q (w 0x32e4f98068815f 0x1a2080c58713e5 0x344c0604107859e 0x357c208800c8183) (w 0xcdc06084cb09a2 0x42e1ae87888183 0xb1a08dcf691f5d 0xf1c6e2417f98f6)))) (q (q (q (w 0x1aec37788a48307 0x226044808b0dc6 0x26a045c9d70c89 0x22820d2c5e50bde) (w 0x6943cb41a98cd6 0x7561418018834b 0x1de20f0c74d031d 0x7840d441e986d2)) (q (w 0x4fc03441a9910a 0x6a40d2889483e3 0x6a637986f0834b 0x153c0448a5b10f9) (w 0x694276809b1102 0x26e2eb8bc68113 0x1ec03e83ff032d 0x4ec2648068834b))) (q (q (w 0x4ee1308259028a 0x242a0a2c2bf11cd 0x8264848913197e 0x88654d8d250e4d) (w 0x1a111c2e10d29 0x1e02785890e92 0x15ac7478c9707a1 0x1d0410e89991d4e)) (q (w 0xef44cc42258b16 0x345c0398cd88463 0x2ad401d8d6a8577 0x77a01dc58f01aa) (w 0x23f215fc4370512 0x3440ee8a911a6e 0xb0e1af8a290612 0xb0c48081951419)))))) (q (q (q (q (q (w 0xf1c1614307956a 0x1c2c1cd83068587 0x652183c2c31202 0x65616183071ee2) (w 0x30c4b38c6f1319 0x180c2f183730a4e 0x2244078ab70c02 0x23dc2ec85d7006a)) (q (w 0x23140198ea71206 0x6541618901003e 0x171475388f68187 0xb0c48080c311f2) (w 0x283448040c3832a 0x354a061c0c30586 0x65604489df199a 0x242c48480011219))) (q (q (w 0x29458181ee8003 0xec419641ef806a 0x38d40c086428587 0x77c15782bf0862) (w 0xe6c52d820883bf 0x16543a382c303be 0x51c00f835f0376 0xb6a0efc0330076)) (q (w 0x8040ca420985be 0xba45df870b0e0e 0xcc1e18033007a 0x3f615580fc832b) (w 0x18a449b88511281 0xe4c07e842d0346 0xec44ea83f3025e 0xf410481950002)))) (q (q (q (w 0x7c1af81df0066 0x606181a90076 0x201ec7430e31 0x2442000c1a91136) (w 0x66415b40c3891e 0x1c143768f92832b 0x23e20ccc6eb004e 0x122c03441a98466)) (q (w 0x6a406c84cb03bf 0x66448086eb004e 0x25dc0a942098dda 0x9c10481a901b2) (w 0x1bb40cc89010dd6 0xaae1e080ae8413 0x66448082090352 0x82637580270dda))) (q (q (w 0x1bb437581a9004d 0x6a40678b348353 0x240435d820905e2 0x1bac01386ed0332) (w 0x16dc35380188333 0x1bdc2b58c6b02a6 0x2ce02780d90166 0x347c484d11d09)) (q (w 0x1bac79683ef07e2 0x15cc4b780a68353 0x279c28f84f91362 0x16dc6b481530142) (w 0x1bac0d480670996 0x288c7af40a1809e 0x9c0cc8e670142 0xcbc05986eb0e02))))) (q (q (q (q (w 0x28605986eb0e02 0x1bac01380d91ef1 0x366072891c8167 0x1bac01380cf1ef1) (w 0x3a6415581de819f 0x394067842481cb 0x2cc37580270dda 0x13c050858d13e6)) (q (w 0x105c05340a1819e 0x19f42658123024e 0x54c6ed8a21066e 0x67c00386eb01f6) (w 0x13c661800d04be 0xaf442940a79d06 0xa3c08d8f1316da 0x368405384f900d2))) (q (q (w 0xbc4661800d04be 0x1bac0138c1b113e 0x13c53f819f000e 0x102a053c0a11d06) (w 0xa3c146830906c2 0x2ce37584f900d2 0x1a40fa84171821 0x3ec0a980750996)) (q (w 0x1bac05380110166 0x162453f819f000e 0x29e0508e83009e 0x434688841707a5) (w 0xfc03a84cb03e6 0x1bac06e80fb02a6 0x44741819f000e 0xfe1b2804f0b12)))) (q (q (q (w 0xfc27c8d191a19 0x162453f801106ca 0x43c618403f809e 0x1624013836710c2) (w 0x1bac053803f033e 0x29fc27c86af0512 0xfe0508007009e 0x19d415e8f131d61)) (q (w 0x1abc147803f0db6 0x29fc00386eb09f2 0x284741804f0b12 0x31ac0db8e66807f) (w 0x9c053803f02a6 0x28453f80070dd6 0x1c212403f809e 0x67c06e82110142))) (q (q (w 0x29fc01f8d990b12 0x390a003c04f0142 0x105470b85e307de 0x2a410d8ed10296) (w 0xa0c1c98a7f004e 0x1c00c828f051a 0x162401f8d991d6e 0x1bb4050819f14fe)) (q (w 0x25b2003c04f0dd6 0x22452240198112 0x13e044898c807f 0x162050c0890eed) (w 0x2243b340598112 0xd4044806c814f 0xd4044876880db 0x22401a8a068153)))))))) (q (q (q (q (q (q (q (w 0xd404487828167 0xd40448966819f 0x39601a898681bb 0x1d7a07dc0350ec5) (w 0xd4620410d806a 0x46e01a8ba8821f 0x30fa043c035010d 0x22407041238112)) (q (w 0xd40448bca81c3 0x67e01a8be8824f 0x228a0d4c0351855 0x22463c41df8112) (w 0x82601a888e83eb 0x84601a80890759 0x152a10dc0350aa9 0x2246a942ab8112))) (q (q (w 0x22401a80b4855f 0xade0448b82816b 0x1fb215ec0890755 0xd405b42bf8112) (w 0xd467d40b78112 0xb6e0448b848587 0x3fa018c0890061 0x22409040ff8112)) (q (w 0x2243d24121806a 0x22401a82b0860f 0x22401a80a28563 0xd40448cae8147) (w 0x22401a8036864b 0x476044811c806f 0xae01a80890055 0xf6a049c0890125)))) (q (q (q (w 0x2872193c089006a 0xab2196c0350112 0x39a156c0350112 0x262073c0350112) (w 0x22402140998112 0x2245e64043806a 0xd40448024865f 0xbe044802e804b)) (q (w 0x22601a80890129 0x9a01ac0350445 0x9c35d86eb0e46 0x88e24188d6812b) (w 0x1c5438c84030339 0x16242b78749091a 0x1860308068833b 0x9c0ce849d156d))) (q (q (w 0x22aa0cec0070dd6 0xfa19bc8e11942 0x286c494434d8166 0x22d4650892686a7) (w 0x1aec392802686cb 0xae21b3c6eb004e 0x6347338147001e 0x1bac01386ed06ce)) (q (w 0x3e0ce80070332 0x4aa08fc1b7023d 0x1341b2812b8b2e 0x1c0a381990dda) (w 0xbc215cc19d001e 0x66415c80f914b6 0x3c08f8007028e 0x2a5a15cc6eb033a))))) (q (q (q (q (w 0x9e452d82f10762 0x1c0a38199004e 0x674007811f06c2 0x4aa08fc2b90dd6) (w 0x972095c00f0dda 0x9760cc8007033a 0x9c12e804b11c1 0x88a025c11f0dd6)) (q (w 0x1bac013804b036e 0x1bac013849b001e 0x2ec178404b800e 0x12c47188cd01f2) (w 0x12e08f800f033a 0x1bac0ce8e7d004d 0x1274655823e8177 0x66400386eb004e))) (q (q (w 0x3f41cc40bb8176 0x6442158287086a 0x6743768d3519da 0x12c10f811f0e9e) (w 0x2ec0dd836d0b26 0x128c1654191801e 0x1d3c05d81350322 0x97419b40bb801e)) (q (w 0x87c05d804d0256 0x51c0cc811f0096 0x3e12025c007033a 0x51c376898b1406) (w 0x12c3a78007033a 0xc0c123400f801e 0x2ec404a404b860a 0x1e3758007001e)))) (q (q (q (w 0x2472007c0fb019d 0xc742c1409595b6 0x235440288fe8177 0xcc4a2411f9766) (w 0x4ae4a68e950bca 0x23f209ac0c30dd1 0x51e4a988e90676 0x48a0c8c4010da9)) (q (w 0x7cc085419982d2 0x6460c8800c833b 0x1fc1aa83f7142d 0x7ce63d86e0836f) (w 0x3ac07242238d76 0xf1c66340eb8166 0xa1e747897684bb 0xb2215cc0750add))) (q (q (w 0x1b9c05d42c993a2 0x33c3d5820e8177 0x22f4650892e841f 0x1b0406e42cb91fe) (w 0xc161ad87728607 0x220a07bc0f70789 0x19bc60486e1055a 0x1942156c6b316e2)) (q (w 0x1a1c5d34337957a 0xd863c780ce86b7 0x3207ac36901e9 0x34c07a43659732) (w 0x254413f893281eb 0x54a13fcdbb0c2e 0x3d6c55b41538996 0xdb630b8367960e)))))) (q (q (q (q (q (w 0x25dc060829d07d1 0x11344a4857301a6 0x25444998aed15c2 0x36ec30b8d2f06da) (w 0x108c0788e28853b 0x1c7406083c9084e 0x185c07980050d0a 0x9fc6978dbb17a6)) (q (w 0xe12060c29d008e 0x3ce2d18ab71576 0x14c40598ca7007d 0x2adc36f85ff0476) (w 0x34042fe86bb0446 0x239c1da88e08447 0x109c21180f08477 0x55469b40f18792))) (q (q (w 0x36ec07980f10446 0x8ec330829d008e 0x185c5e980c11a5e 0x16c0a989d081e7) (w 0x1b8c3da817e82a7 0x17cc1f080b304ea 0x7439189cf0bea 0x239448585350d76)) (q (w 0x5fa111c9411252 0x2cc3da8d6f0ee2 0x9fe56189691996 0x1b84653853105b5) (w 0x9fc35d892b0dbe 0x76561801d1a02 0xd1c45c83b51165 0xed4486401d803a)))) (q (q (q (w 0x7411d427f920e 0xed4497401d84fe 0x554342801d129a 0x185c0a98d370e3a) (w 0x76060829d1a5e 0x1c720a9caf51219 0x1984079868501e2 0x88c0a98097008e)) (q (w 0x34bc060829d003a 0x7630b8bd31b76 0xee204bc0af1a6d 0x34bc6dc868501e6) (w 0x741db80971b76 0x106c15d401d8c2e 0x1a945d280d700f2 0x34bc6dc8bd312ee))) (q (q (w 0x33e204bcdbb0c2e 0x2b2c00e40af86be 0x3c606b8e088183 0x11a400b80790489) (w 0x1a9406b80f10ae6 0x7600e80c112ee 0xe8c22f80eb0f99 0x77a060c64d052e)) (q (w 0x3943d040eb8d92 0x3ce3c680dc81e3 0x11602280590fc9 0x54e22e85c31525) (w 0x1eea111c79501b9 0x17ac163823b80da 0x16f437286270536 0x110460486990a66))))) (q (q (q (q (w 0xd04137405780ae 0x2392122c8b71216 0x98a137cc5f016a 0x6ec1a883b107da) (w 0x43c27282ae84c7 0x2c0c31387070e16 0x70c25b82ac821f 0xc3472f41c396e2)) (q (w 0x27c5b7427f8066 0x23ec04fc80f1202 0xa5c0e880e68537 0x122423a89c115d2) (w 0x22b447a830d0082 0x16fc47d858b0b0e 0x203c4808a0d0d2e 0x23ca020c03311f2))) (q (q (w 0x106020829d9b76 0x78e32d81e3041d 0xa944e0847503a2 0xcc18688ad11f2) (w 0x1062c3804111ea 0xcc47c829d0535 0x69c13f40418082 0x106020858b0b1e)) (q (w 0x10e406041d19cc6 0x2a440de81cd0fa6 0x156440786e90bbe 0x2c56d848111fa) (w 0xcc186803311f2 0x161c060c1a711f6 0x7ba020c04103a2 0x33403441bd8aba)))) (q (q (q (w 0x3362b5856f08ce 0x19f4737851d1301 0x8041a641d18d02 0x26f411541ef93ca) (w 0x26c52d82bc841f 0xba400088b703fa 0x1a5c1b883131046 0x1c4a28aff1252)) (q (w 0x28a0fec91b04ee 0x23941d482f719e2 0x28e34b837103fa 0x7f61cd81dd1c39) (w 0x24a40fe80011235 0x7f6003894515fe 0x2aec16d8a61056d 0x8ac53a82b68457))) (q (q (w 0xe9c1d48823052e 0x24d2115c64f1282 0x7741cd81fd015e 0x5960b282bc815f) (w 0x920fec8a71281 0x233c67e817910ca 0xd0408589d5061e 0x251448d8dc511f2)) (q (w 0x202012c8b7000e 0x7d416f80b307ba 0x23e41a080251216 0x2bc45b81fd1b8a) (w 0x27b40ee82970566 0x208c48d822b11ca 0x250400389450736 0x2522012c4831292))))))) (q (q (q (q (q (q (w 0x2062f18181156e 0x193c057c2f50e11 0x3da0fec69703eb 0x7f447240f78362) (w 0x8ae60e832683fb 0x2cc07f427f92d2 0x276415c40ff9586 0x15ac27886808537)) (q (w 0x2512030c06700c2 0x251a122c007048a 0x1e8c104429d84ba 0x138421d84b9053e) (w 0x19bc5908a8113ee 0x1ad45f887d3046a 0x28c0cc42ad8d0e 0x28343848cbb04ee))) (q (q (w 0x23e44f686971046 0x28e14e861d0dde 0x28c157c4831291 0x1c6c4a340a3853a) (w 0xb0437286850d2e 0x239462f8946853b 0x104c38c42b78146 0xfec0c087470c8a)) (q (w 0xaec29e83528577 0xadc30b89430d66 0xff41fd890b001a 0x274438c42b787e6) (w 0x8ba15dc74d0a76 0x13dc38d422f87de 0x564111809c858f 0x62456189f11602)))) (q (q (q (w 0x331c1cd82fb166e 0x23e416b822f1216 0x28c47282bb07ee 0x25241ec8007128a) (w 0x104c045409d856e 0x250a0acc74d07b2 0x19438d89771642 0x25240ac8cc68313)) (q (w 0x2c0204ec09d056e 0xfb447c82d718ba 0x208c137890b0e4e 0x251c1ec80a311ca) (w 0x251415b8949013a 0x204322409d800e 0xb0437240818376 0x274416484370d0a))) (q (q (w 0x6ec04085270a76 0x22dc3a683f507ee 0xcec1a3894711f2 0x239404e833503fa) (w 0x27600389450146 0x24a433d8b671285 0x49429f84f709de 0x56604e83570376)) (q (w 0x19ec21a846d17e9 0x13dc277800d0366 0x1d34293809d0a76 0x10bc0dc81068367) (w 0x41e3a689d1024a 0xb3410a81fb0479 0x4961aa810700ce 0x4941eb81b31291))))) (q (q (q (q (w 0xd54083853f008e 0x5643a6809d0146 0x6e46b38068824b 0xa741c584331286) (w 0x252414583b7058e 0x239409288cf0dde 0x1d34293809d0146 0xedc14e8374824b)) (q (w 0x1c3a6809d0516 0x2fdc4a141598146 0x13bc1db890b0cf6 0xda4083843109ee) (w 0x23e43a6809d0376 0x7ee293812502b2 0xb344e884210365 0xa74293812502b2))) (q (q (w 0x2fc20acc5270e9a 0x1c6c353894308da 0xb1c21981b900d2 0x9120d9c74d0a4e) (w 0x7ec0ac81b3076e 0x49447c809d1292 0x331c0a08320824b 0x185c31786351032)) (q (w 0x2743a681250e7a 0x2cf458f8942824b 0x1d1c1eb8c5f1216 0x149c04e80a311ca) (w 0x251c1578125128e 0x9245d34125824a 0x2934047839b0726 0x250c344809d0146)))) (q (q (q (w 0x13c10486de811f 0x1c8c392878103e6 0x1c1c35d81419046 0x131426781f082b3) (w 0x97c12c813b001a 0x56634b81588277 0xf5c59e8c5f1215 0x27405188e50e8e)) (q (w 0xea450c408f811e 0x6cc15081588367 0x28c472808f1292 0xda412288f8811f) (w 0x185c4a3415986aa 0x6ec20c41b3811e 0xe6c17d84350d16 0x1c5466382cd09f2))) (q (q (w 0x28c472894907ae 0x251c04e81070e9a 0x1a2c49a41f1811e 0xbec327844d016e) (w 0x2de4a186870fa6 0xe7c28180e10311 0x2fc4391839b073a 0x13640f8846d016e)) (q (w 0x1d3404e8823020e 0x6cc4a1808f128e 0x28c472890b05b2 0x15aa05bc159013b) (w 0x113449a8929056a 0x1f4c5418b6714b6 0x2741aa88f9016e 0x242c16c81b31286)))))) (q (q (q (q (q (w 0x233a04ec0a311ca 0x28c472809d0716 0x20204ec1b31286 0x233c45b81bb1b36) (w 0xcec1a2834711f2 0x28c4728007128a 0x23c4a3874d024a 0x23c4a381e1013a)) (q (w 0x1c241d481408103 0x28c47287070542 0x1912047c0810d62 0x1d3404086b11832) (w 0x276342808f128e 0xa6405bc23b02fd 0x1a4437085dd0316 0x250c1c58a811642))) (q (q (w 0x239404e81b912ee 0x251c04086b10146 0x1d3438a8685011e 0x251c34b808e813b) (w 0x2c4674408f813a 0x19b437082b3052e 0x329c1c586870fa6 0xb5c7ac8018813b)) (q (w 0x23e40bc8fa308f2 0x2744a186ef063e 0x239441186590cae 0x6604086b10146) (w 0x2044fa808f1292 0x32200cc0191292 0xb415c40818932 0xb601680cc811f)))) (q (q (q (w 0x34c2b6849908d1 0x3362051c0650b16 0x6448d40b192fe 0x2ba423a831c8033) (w 0x3861798564819b 0xa207dc2e701f5 0x1c22014c6bb0032 0x9634b864d004a)) (q (w 0x226c014c0291291 0xc2c1ae81f8824b 0x920a0c3b1061e 0x4944a380198032) (w 0x496151832c804b 0x9447286b30139 0x251c6dd8028804b 0x6601289430032))) (q (q (w 0x18aa012c1ab0241 0x1a2a014c11b065e 0xb0a08dc71d0736 0x6448d41219772) (w 0x77c16e8f588033 0x206040856e82b3 0x2442013c02712b5 0x97c10c417985e2)) (q (w 0x1f403d81908313 0x6465b7891c80f7 0x6ce29185170c81 0x6e648c85bb1239) (w 0x9320f8c1851161 0x75c12040f381e6 0x7ce019801883af 0x24ea0fcc39b08a1))))) (q (q (q (q (w 0x23aa0fdc92f1462 0x7ea0fec00715e6 0x1c09a41fb800e 0x1c6b28920826b) (w 0x640618af08433 0x253a019c0070066 0x239a061cee50016 0x207a111c8ed0b7e)) (q (w 0x198a11dc0231526 0x1c3304241800e 0x93600386f0848b 0x23aa12cc0071179) (w 0x1c49d426f800e 0xa6600385a08517 0x256214ec007125d 0x1c3a842af800e))) (q (q (w 0xade00388fe856b 0x1d5a15cc00712a5 0x1c49042bb800e 0xb1e003894c8587) (w 0x1d4a164c00711a9 0x1c17f42f1800e 0xbde0038db885e7 0x225a17dc0071ab1)) (q (w 0x1c76a42ff800e 0x160038004861b 0x7fa190c0071739 0x1c16541ff800e) (w 0x4ae003812a8597 0x37e208fc007023d 0x1c0a3434d800e 0x1b343678360800f)))) (q (q (q (w 0x51e23a865710ce 0xb221a8c5b10031 0x381c01342d185a2 0xd86751828a86a7) (w 0x4ea1b6ceed0539 0xd3c08a413b84c2 0xc063a38300822b 0xc1a07ac58f01e9)) (q (w 0x8c19240218042 0x39e4e580e6860f 0x32a0d2c2370349 0x1941c840cb8b0e) (w 0xc961aa8446846f 0x62028c0510125 0x134c00c40938996 0xdbe2618018869f))) (q (q (w 0x621b9c4d10031 0x182400c43758c0a 0xe0e263801886f7 0x620a4c1490031) (w 0x133400c41438286 0x52e0a58018870b 0x621c8c5b30031 0x168c30940198b6e)) (q (w 0xe762d184d68733 0x4a0a7c5a3029d 0x168c00a40138b46 0xe7e2d1861a802b) (w 0x6fa0b9c54902e5 0x14c02841bf8bde 0x14e301817a80a3 0x5ee19a8cb50381))))))))) (q (q (q (q (q (q (q (q (w 0x6ec1d1ca991155 0x7cc2a785e3086a 0xe9e0c083fb0e8e 0xb341d383690745) (w 0x6040f9854f0bc6 0x7847c2436991b6 0x23720f0c1f30a9e 0x23a43588b3d10b2)) (q (w 0x6041378dcd1566 0x230c12988c311b6 0xb6a129c8db0e8e 0x37cc0b4826d0b92) (w 0x11f471386c90cde 0x23b440588e91a42 0x23b459d830084db 0x1ac4136831f16ee))) (q (q (w 0x94c10f83690e7a 0x23b446d874703e6 0x3c462941e183c2 0x193c55585570496) (w 0x2f7c374866f1312 0x2c6447486651932 0x7841f9861711ba 0x3c646d880b03e6)) (q (w 0x1f3c55580510385 0x152464c86c91312 0x23a4332864d0dd2 0x236c07888e71b76) (w 0x146377880b03e6 0x14437781e71631 0xfec166817a80a3 0x2bc2078c11f0e8e)))) (q (q (q (w 0x92e0f983f31632 0x782129caf103e5 0x1e720f0c6ef0496 0x2dbc581870b04f6) (w 0x2b6c02888ed0446 0x202c0f98145030a 0x1bbc46d81e111ce 0x7862a780cc80a3)) (q (w 0x94a028c05111bd 0x1a2415c42239632 0x94e34382b88497 0x282136caa904dd) (w 0x163c4f942cd8436 0x2c3c75a83908603 0x391c00c431f97f6 0x2b7415b436986a2))) (q (q (w 0xe5c4b281d68747 0x53c00980c6874f 0xeae2598350818f 0x3ca087c5e9021d) (w 0x2c4c13740f3853e 0xeb6224882e853f 0x190219cc33904b1 0xdec1c843af86ea)) (q (w 0x52c1c843b58292 0xba41a282d08773 0xbe2f2802e85a3 0xd821e1c1430031) (w 0x2de41b643c59526 0x2b406f8b1d0346 0x158c54d8c450c52 0x47c19a8547078a))))) (q (q (q (q (w 0xf1615b81c106c2 0x6ec515819b1a45 0xcd408f8049069a 0x1d34324419b8b2a) (w 0x16540dd8f9307a7 0x3c40c0864687af 0xd4a078c1c1069a 0xd342ca80f107ae)) (q (w 0x41c65940f18382 0x3c419a819b0a7e 0x1c7c08f834d056e 0x5d46af83d48303) (w 0x1d1c0bd8431059e 0x14fc08381811206 0x1654078812d0336 0xadc1a683350376))) (q (q (w 0xf12078c11f0092 0x163c1b081a70b76 0x23ec08f83350ee6 0x69c56f410781e2) (w 0xd342c7829101be 0x4b607881f3023e 0x2b4096868f06c1 0x3c447d81f3020e)) (q (w 0x44e08981f2820f 0x7940f682970385 0x203c096ca910c9a 0x1c2ef81f311f6) (w 0x120446d81131b76 0x41c0d180f111f6 0x27c1a682b70382 0x70407888fb03e6)))) (q (q (q (w 0x1aec1be409f856e 0x704078809f06a6 0x2d9c003409f856e 0xdb41a68f65003a) (w 0xedc58c86e9013e 0x3c61cd8409069a 0x6f2083c09306a1 0x23c2089c5e90b7e)) (q (w 0x10c41f984090742 0x44447d81bb0e8e 0x236c1a683350e0a 0x7cc15b80f10382) (w 0x5ec01e890082f7 0x2da0bdc0f1069a 0x1c84371827518f6 0xa205bc5f50be6))) (q (q (w 0x1b8c34d86990d86 0x5f421682c10dca 0x2ac450981a302c6 0x1c9a014c535016e) (w 0x2de0bd8353034e 0x2dc014c3d90051 0x87c1a6833511f6 0x236c1a3880f023e)) (q (w 0xd4c078809f06da 0x1c2205bc2b702f6 0x14c4027817d8752 0x37434b817f0dca) (w 0x1b0c4f880b30f6a 0x203c08f821f0e4a 0x27c1b689010542 0x180c0bd835311b6)))))) (q (q (q (q (q (w 0xd4c393817b06a6 0x149c045409f82f6 0xb0438d86850dca 0x47c04f874d1e6e) (w 0x6ec0bd835301e2 0xadc0e0834d016e 0x102417a864e8117 0x10c43a689010d2e)) (q (w 0x2dc0dd808b07b2 0x7041a6833501e2 0xd42045c2b711b6 0x2de1b9809f86ea) (w 0x1b841f2827305b5 0x3cda078c7090402 0x3fa0bdc2cf051e 0x202c47787270c06))) (q (q (w 0x9cc38440ff91da 0x28342ea85d305b6 0x14d43e786e50d86 0x9cc53082da8303) (w 0x2d407f85da8337 0x29c15e87eb07be 0x5a447688ef1016 0xfac1b240ff89c6)) (q (w 0x97c2b686410192 0xd8434189b10b16 0x237460b84f309f2 0x99c5d7827700d2) (w 0x1aa45be852701fe 0x202c0c088e70376 0x1b04358834d043e 0x23b4384839b0e0e)))) (q (q (q (w 0x22c19d805111de 0x66c3728685023e 0x87c383870902d2 0x1b0c476880b0d0a) (w 0x22c19d805111de 0x3df207fc36d023e 0x190427b86af1abe 0x25c42f183d911ba)) (q (w 0x6ec07f87230e4a 0x202c1b6818111ce 0x23bc476821f0d0a 0x47c045833b00a2) (w 0x3c20cdc335069a 0x162c50683610bb2 0x60447380ff0336 0x23bc342821f11da))) (q (q (w 0xcec405811f00a2 0xb6a078c36d0116 0x1b8413884e318f6 0x2a4c3298c870dbe) (w 0x162c1b0845b0a8e 0x23bc4058685043e 0x47c045833b00a2 0x8dc27b806881ff)) (q (w 0x30ca0c0c74d07a6 0x5ec0c080ff0c2e 0x1441a681bb0e9a 0xdb4045833b023e) (w 0xa44f540ff81e2 0x1a143e78c3300b6 0x3fc473836d01e2 0x202c081805111de))))) (q (q (q (q (w 0x47c10f808b0676 0x62014c335069a 0x9440bb80c5069e 0x2bd447740c58286) (w 0x288c04540f180a2 0x237207fc05111de 0x239c07880ff018a 0x25dc02d81b50c2e)) (q (w 0x16e045833b069a 0x23bc30e81451501 0x316045833b00a2 0x5ec35684f707a5) (w 0x239c0dd85950e9a 0xd3402d8007018a 0xa4045833b023e 0x22c19d80511836))) (q (q (w 0xa2c2c7805e800f 0x22c55486850a8e 0x22a014c00704de 0x16e0f9800703fa) (w 0xabc062cb6f058d 0x272c0be803e81e3 0x1a1422c82a10166 0x1a1432982af053a)) (q (w 0x2ca41f280af183a 0x7ea057c685055e 0x1d340bd81810b16 0x47c29a82c70376) (w 0x1c014829d0d0a 0x7b40bf40ff869a 0x1ed407f864f0dca 0xa405786850166)))) (q (q (q (w 0x47c10f808b04de 0x2ca4003805b06a6 0xd4c04583e5183a 0xce4137400780b6) (w 0x1e003808b0382 0x13c1bb8b2901b9 0x23bc35d83168053 0x16e045833b00a2)) (q (w 0x1c92057c6c30605 0x3fe1f287230412 0xabc34b81f504dd 0x27241a6411f80b6) (w 0x22a0a2c11f000e 0x1c17b8179158a 0xd4c02d861d023e 0x2fdc0bc417b828a))) (q (q (w 0x640ca835082fb 0x5f415c80930cf6 0xbdc0bd871d13a2 0x1c045834d0c3a) (w 0x5141a9811f00b6 0x1c51f834c8117 0x16c08f808b058e 0x16e53c82c6800f)) (q (w 0x34da045c0930d01 0x4ac540411f9e82 0xb1c5b08026828b 0x15bc0ba871c82f7) (w 0xd420bfc6ad00d2 0x15bc2b9863109e2 0xe442788d828303 0x6560c08c4f0032))))))) (q (q (q (q (q (q (w 0x3a620cdc3bd1945 0xcd40cd81a38e3e 0xc5457841b58432 0x6d449288f303e6) (w 0x249456f81f2836b 0xcd40cd81b50346 0x66e10c8ea701b2 0xc2c2b984671939)) (q (w 0x11c12282468347 0x6f615d8718836b 0x35c03481f70415 0x32740c3830b0612) (w 0x706161819b066a 0x34dc0ee8a91123d 0x70403283350612 0x77419484048387))) (q (q (w 0x20e20f6c1c3077a 0x9140da8243042a 0x82c06581c3008e 0x19c19a819b0586) (w 0x3a9c0f681c100ca 0x70e206819a836b 0x15ba0f6c467080d 0x4520d1c1a30532)) (q (w 0x11c14c829b048a 0x364393892483eb 0xdbc01c839083ef 0x37c551809506d2) (w 0x684006403980ca 0xe0c26080150732 0x12c38c401580ca 0xaec1698493092a)))) (q (q (q (w 0x84c03a80150896 0xf6401c83331b0a 0x1940e2806703ee 0x68c0fa84670ad6) (w 0x70c10581b50382 0x5619a819b0586 0x540da83bd0379 0xda200ac19b0dde)) (q (w 0xf3c06540398126 0x1bbc013404b879a 0x1d606a81ec80cb 0x8d400d85e30755) (w 0x256492891f1c86 0x27a0cdc5f91c85 0x66c492409f870a 0x1a1456a830c8347))) (q (q (w 0x25604a871d1332 0x34dc06b868514d1 0x25604a81b58e3a 0x7064a881851205) (w 0x11342f18e431bc9 0x1fc26a856b06a2 0xe340d281970026 0x32c00b806704aa)) (q (w 0x2542c3808f01ae 0x4c29e83ae802f 0xe340d283ff1e0a 0x35c00b80cb04aa) (w 0x5e04a8587011e 0x35e1b4831f0ad5 0x70e0c689cf1249 0x161c00b81a301ad))))) (q (q (q (q (w 0x4a00bc1bd012a 0x4e12a838d034a 0x6f600c8bfb0721 0x5c38e86850d95) (w 0x298c0ee8336802f 0x5c0e2c0d50b1e 0x7c448e4017812a 0x25406081f303db)) (q (w 0x5c37780171332 0x3060978a10802f 0x6d404a81c5002d 0x15cc0c08c9a802f) (w 0x6344e78e14812b 0x5c0258017077a 0x35e06b856e836b 0xef40c681b503ed))) (q (q (w 0xda404a41b5802e 0x25664e83bd0126 0x6340e2c5a51249 0x5c0da8095077a) (w 0x24c701835083e3 0x5c64e83bd031a 0x274c48e41b5836a 0xef40da8925031a)) (q (w 0x2e320dac1f1002e 0x5c3a08d050096 0x7b4479404b836a 0x6d40f9804b03db) (w 0x11cc2fb8b868097 0x2e320dac5fd1266 0x39a04ac017012a 0x20345c48bb908e2)))) (q (q (q (w 0x241460e8ac30a9e 0x25448b89251162 0xf340658017077a 0x15ba04ac017079e) (w 0x249201cc0d70072 0x319407341f19e0e 0xf842a78adb13ca 0x247448280d90b4a)) (q (w 0xe448b89251162 0xef414c829b038e 0xe604a8017193a 0x15cc1b4809303e1) (w 0x327401c8467077a 0x16b201cc095002e 0x39c21f86e90702 0x2ee44f2800b15b6))) (q (q (w 0x3642d283e10a9e 0x2494458891d120a 0x5c1de80950072 0x3a9c01cc04b0dde) (w 0x25a451181468097 0x245c025891d01b2 0x40c1de8925120a 0x5c64e803900ea)) (q (w 0xcbc4c882748097 0xb7c0378473010e 0x2c29a81331426 0x247406c88f30a9e) (w 0xef440b8905122e 0x3a9c0f9810309b2 0x327401c80750096 0x12c3778015002e)))))) (q (q (q (q (q (w 0x247c590863c802b 0xe607989ae802f 0x79405c8c1d002e 0x23cc48f8c150c9e) (w 0x1a141bc88df124a 0x12e0ca86ad04ce 0x5a037cc4f0721 0x1c6438e804b031a)) (q (w 0x14ac00c4017802a 0x35740ca89a5192e 0x1d6590891e8097 0x5400b804b0385) (w 0xe440de8d82802f 0x2e66c18390812b 0x4ce1e1814318d6 0x178c1c8811f06a1))) (q (q (w 0x34dc09989251726 0x3cfa00bc0170e32 0xe440a3c351189e 0x12c4928b930bc6) (w 0x240a00bc015002e 0x66c0cac8ef15e6 0x71e00b80150387 0x7c66278c930b49)) (q (w 0x2bc26e87af0bc1 0x2c242fc840f0b52 0x18ec0bb812f0a9e 0x18742ac81f10ade) (w 0x24942d2818d02aa 0x5c3828d370e32 0x19ea0aac015038e 0x2eac3d1803700d6)))) (q (q (q (w 0x103c35882a7015e 0x19a42a78b090bf2 0x16940da84d906f2 0x169201bcd5d132e) (w 0x249401b806b831a 0xb0c0e3801702aa 0x15bc62781bc802f 0x540e180378ad6)) (q (w 0x2592057c0170b0e 0xdec0068e230096 0x641c883730bc6 0x161c00a856f189e) (w 0xb20aac0af002e 0x18e69b825100c6 0x5d41df83430059 0x15bc016cc4f00c6))) (q (q (w 0x2bc00b858700d6 0x5e492801502aa 0x35740bf8c890e39 0xd442f18e4280c7) (w 0x66c2b58c6b00d7 0x162c54580170b16 0x344c06440af802e 0x5de049818102ab)) (q (w 0x162c040826100c1 0x1860518d371aba 0x1694040cc6d06a1 0x1840c68b930bc6) (w 0x249405780170b16 0x28e635868080c3 0x34dc4bb83d10502 0x1fc587806a815f))))) (q (q (q (q (w 0xa0c06481970026 0x35740bf84630e3a 0x35c4180856b01a6 0x1ae03080170b16) (w 0x1ac06bc19b01ad 0x237a035c0170b16 0xa1c6d74181802a 0x217c69b418d8602)) (q (w 0x65e6b880ad01a6 0x1ac0c0818d1632 0x5c2c58015000e 0x65c545406180c2) (w 0x184477890305ae 0x5c2c58015000e 0x32145ac8040802f 0x1ab459984f909ee))) (q (q (w 0x14440c821d000e 0x26641cd8741002a 0x18600b8225002e 0x1844bb817514d1) (w 0x5c40c86851332 0x351c0a7809e802f 0xe5c1ff81a5189e 0x992030c0690506)) (q (w 0x13e42b98c4f0686 0x712030c06100ce 0x1fc36a806b87b2 0x5c4322839f00ff) (w 0x15cc627834300f6 0x1c4c6ae8c2909ee 0x5c00a80610096 0x6c47440619666)))) (q (q (q (w 0x1fc1ce401b91de 0x15a455283430e52 0x1c741e08015189e 0x315c0738eda80f7) (w 0x29425889bd08e2 0x2c244068b890a9e 0x15ca03fcde50bf2 0x6c03f844d00f6)) (q (w 0x1c5438e86390096 0x252030c01500c2 0x540988631028e 0x1fa030c0610346) (w 0x18401b801b145a 0x4cc69b401b802a 0xe5201bc3bb0096 0x313c534404b80d6))) (q (q (w 0xdc34289970096 0x682025c01b002a 0x1ca4262800d0802 0x313c2b488430526) (w 0x18638e83c11aba 0x2aa035cc6b042d 0x31ac689806b0662 0x24941e0857319be)) (q (w 0x6c01b804b0e3a 0x18c40304037802a 0x1861dd863b0c72 0x19ea035c07d08d5) (w 0x1ac0b8800d0366 0xa4c030856b18d6 0x5c0258037189e 0x15ba01bc0150036)))))))) (q (q (q (q (q (q (w 0x12e1b483510c62 0x12c635811f0171 0x31ac00c40618e32 0x1ae0ba816f0ae6) (w 0x28c2b98d8300dd 0xf444bb82810e2a 0x18600a806100d6 0x6c03084431711)) (q (w 0xffa00dc925006e 0x385201bc71d03aa 0x1c4c2328177156e 0x178c1ba80371aba) (w 0x5c63580810032 0x6c2c5856b1852 0x1ae1198e1480c3 0x1ac143849902a9))) (q (q (w 0x15ac6358d7100c2 0x3792030c01b0b16 0x1841b480af0336 0x15ac069844d18d6) (w 0x6c2c580151ae2 0xb462780628037 0x902030c56b08ce 0x46408b84af1dea)) (q (w 0xdd41a88641075a 0x4c14682890a7a 0x324031817f006e 0x1c74030818d01a6) (w 0x118c233856f1aba 0xe42009c5870ad6 0x15bc00a8c4f0fd2 0x35c49240378466)))) (q (q (q (w 0x161c00b80150026 0x7440ed40618036 0x34dc4bb82570652 0x34c06480cb00c2) (w 0x118c2b78925006e 0x6c00985870ad6 0x2bc2009c015002e 0x1c34470401b85fa)) (q (w 0x5c3778012806f 0x5e16b88f28027 0x562030cc6b06d1 0x4c457406398ae) (w 0xc740d3406b924a 0x153c23a8ae90dde 0x4c03581f31256 0x1be03581f30bca))) (q (q (w 0x7cc2a78aa91cbd 0x1ac03780510dde 0xb5c0b5406f802a 0x4b203dc1f315e2) (w 0xb5c37788fd0bbe 0x1444e585590dd2 0x1ac0f9854f002a 0x15bc0c6802c80fb)) (q (w 0x1ba402882d70082 0x1f437781f30a9e 0x144037807b0902 0x4e0358013002a) (w 0x88a016c5c1196d 0x1bbc00a806b0026 0x36c422401380d6 0x62c01c40159ec2))))) (q (q (q (q (w 0x2a0459086b50bba 0xee40a182508073 0x24c1a78d5d00d2 0x180c077404186a2) (w 0x1be1bd800c80d7 0x24ca03dc5470441 0x13ac372407d883e 0x3d3c4da407f8a62)) (q (w 0x9c401c40818dd2 0x31245488d6f039a 0x1a141bc8013123e 0xc241b18014812b) (w 0x25449240a399b2 0xef4051409580e2 0x315c34880388147 0x247c04e88de8073))) (q (q (w 0x25449286bb1612 0x3e22a800e812b 0xb9417383e103bd 0x3124482865707c6) (w 0x4c35d881700ea 0x3203ac925012a 0x1044b283eb06ea 0x1c469b86a70286)) (q (w 0x15dc0314041877a 0x103c660812480c7 0x196460e85470e4a 0x1aec584804111be) (w 0xde403a80131232 0x13c08e8a648083 0x312204ac0dd0166 0x103c32b81df05ce)))) (q (q (q (w 0x24142a38bb91586 0x4c35d88171232 0x112020c9250082 0x171c6844045999e) (w 0x1a4401f409d8a92 0xb7418380e0814b 0x2be1de87168157 0xc6415182d90659)) (q (w 0x17d42f987251506 0x341446f872313fa 0x4c48c891d0d76 0x1d402082bb124a) (w 0x1d653380a48083 0x1ba2052c2ab1e55 0x9a405cc19f0156 0xd203ac0750d22))) (q (q (w 0xd637486e719ae 0x3b2064c2310081 0x4c47b80c9050a 0x3b2064c0410e3e) (w 0x3242a482311f1e 0x104377804103e6 0x32602087411a0a 0x2ccc0518dcd1199)) (q (w 0x34e03880131272 0x77406980771211 0x7cc49c88f71522 0x2342069c0130082) (w 0xc8c03882110146 0x158c47d85c719e2 0x54c66c80ad0d1e 0x1f4c22a8a9103ba)))))) (q (q (q (q (q (w 0x1040f980d30a92 0x28e48280c90026 0x16ac25d80350fb5 0x336422a83a7025e) (w 0xef4056856100aa 0x23f4487868f0b76 0x54c2a480a31296 0x7cc06480d31376)) (q (w 0x15247c740358082 0x1040f980d3006a 0x28e3778040806b 0x3440584035806a) (w 0x7cc2f28a99116a 0xef469b80130082 0x1c7c0c980710d0a 0x3240208035126e))) (q (q (w 0xd600988f70026 0x3240f980130371 0x6ac04340718082 0x40c31481c902be) (w 0x152447981ed01b2 0x7cc347807100aa 0xd4064891d0082 0x24642a48104806b)) (q (w 0xd402081f30026 0x296c0bc40358146 0x64c00b86e880ab 0x4c38f803500a2) (w 0x329c04440138082 0x28c00940178b76 0x27441b482028027 0x1c5438c828f1902)))) (q (q (q (w 0x4c3a6818f0c2e 0x10612e8012806b 0x6c01b8bb70471 0x8cc1958bc48037) (w 0x63c020801b0b0e 0xd400986170e9a 0xd445938c808037 0x2a0459085e307b2)) (q (w 0x1c630b8012806f 0x72c1bf826b01e5 0x2c844d7820f081e 0xe2043ca910dd2) (w 0x151c49c40398d0e 0x63c4874089855a 0xe60098b130072 0x1d3401c8b090111))) (q (q (w 0x21a01cc6bb0026 0xe447486651e72 0xe600d86bb0082 0x4c589818f1229) (w 0xe40c9804111de 0x185c00d80130e9a 0xa542b9401b8026 0x15ac030856e8073)) (q (w 0x19dc1178cdc80c3 0x1c7469b83c306e6 0xaa2043c013076e 0x4a044c5490b76) (w 0x118c09f40a3803a 0x2d6c69b8573003a 0x4c3fe83ed076e 0x41a00ec7fd189e))))) (q (q (q (q (w 0x25dc034867b0a46 0x4ec0a48143001a 0x1ff46b38cdd04be 0x8cc058c01307da) (w 0x2adc2bb8b128193 0x239c064890d1402 0x34da064c24d0036 0x2dfc06440d393a2)) (q (w 0xfb45e78cdc8193 0x49c39240d78026 0x15442a9810d183a 0x209c54886e903ca) (w 0x239c06b890d1eba 0x6c4a5816d0636 0x1aec53c80c9049a 0x4c1f68cdc8193))) (q (q (w 0xf1c0ee805c81af 0x93406480130306 0x21fc1ac823c80bb 0xf24213808b0126) (w 0xb6a064c01313a2 0x1f3c372899116ae 0x70206cc53505ae 0x38602e88c10036)) (q (w 0x472030c29900c1 0x18f41ee80050562 0x254448182d7106e 0x384043891514a6) (w 0x23bc00d80071182 0xac65c40e180ba 0x1740ca402b817a 0x3d418080d2817b)))) (q (q (q (w 0x34e71480a38146 0x17400d8013010e 0x10c37440bd817a 0x254441b80248087) (w 0x24fc477890305ae 0x6c02e80e1017a 0xb429a845e804b 0x86c07280a10f9a)) (q (w 0x2f7c02b86e90aae 0x6428d8be4805b 0x2ccc6278aa50722 0x1564016811b0ae6) (w 0x240c16b8951106e 0x379422686910716 0x1a1c32781e5000e 0x23bc01289570036))) (w 0xcc05d1182 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7416460412427028340857),(2,139653010145388),(3,12215287865),(4,68725584134173),(5,6510305350),(6,13825851550),(7,210473383277854998450246139908),(8,118761551470749),(9,2072768),(10,586854308603983972906508157077),(11,29319808815927224485298180),(12,76776124557397037895843961),(13,17047724257),(14,626468692129487051507941933208),(15,905329640121639065),(16,22971509232241996432949276),(18,9372085529355008508025),(19,17046683768),(20,314462462456306223169417740292),(21,299614435871845248420769112068),(23,16118735341307655415227633251966443524),(24,23576045938027306682605586),(25,140200216281208),(26,139103322153050),(27,71637488757690815614902362),(28,64382531873943193541574808),(29,959377234502000793),(30,140204712665276),(31,1747438439814627332),(32,16980385973),(33,3136275284443835629572),(34,237710180205183683947848237060),(35,13423018121),(37,9482639880914413764698),(38,13423149193),(39,1769956437951479812),(40,17114234932),(41,8523423775),(42,102262635118647),(43,53332421484584),(44,1842014031989407748),(45,123153826119790),(46,17047724159),(47,14497259628),(48,8265100721706155311194),(49,3505201158718503501828),(50,12281954424),(52,13691617436),(53,69824693067807),(54,222656339492894),(55,1013432525530710106),(56,16980467937),(57,11476992165),(58,3947986068532053114884),(59,6107390007),(60,959378883769442473),(61,69825297293367),(62,139651399532629),(63,51132458672176),(64,382851053202735157),(65,32644133436415625268699177),(66,138552692932692),(67,139103993028698),(68,6936818014670608359509),(69,1062978718434410586),(70,56826302738908812119932965),(71,972894630990749858),(72,382838957366747161),(73,129206375243866),(74,25692551566076142780907524),(75,9335110964320407085237),(76,562999986904825860),(77,68725181661261),(78,50033483751453),(79,123708951257178),(80,1783467236833591300),(81,9335110964320406937753),(82,25692551642643384364154884),(83,1805985234970443780),(84,224855362748446),(85,25692699171557779079184412),(87,1153060608666984629),(88,1139539910891855962),(89,213860246470686),(90,572025878260178948),(91,129207717453914),(92,117571172142730189652328452),(93,4698071091),(95,436895898602479645),(96,85218661466203),(97,1135030264822464603),(98,1008875044061675611),(99,54709723211336026663592027),(100,42706581398598876197960940241795743834),(101,1013427027637010588),(102,5503524919),(103,217708537167902),(105,42208120897700329006522553649861959806),(107,139100771770538),(108,17946545525016869430101350338982543364),(109,116558635663509),(110,215509513912350),(114,1751936541212688388),(117,32341385360066470396182532),(120,1135030259453624411),(123,65289410719602951413031065),(124,954869236425367636),(125,14647012064539806285828),(126,11879669928),(127,1765480880300236855),(128,123709353992393),(133,869297544567791780),(134,1769950939722170372),(135,38388006895682651181973508),(136,8389402715),(137,572025878663094296),(138,8560113508450185797768),(141,76473265913202562736496690),(144,14351949740398764056580),(145,237712598388891330329757057028),(148,1135023667215573083),(149,15033368671),(154,102266796179538),(155,46734143496233),(156,8388976681),(158,1144052858044858390),(160,7121285485099551572116),(162,123153826119787),(165,873801142919979098),(166,8301940162808614428822),(168,1135017065582338117),(171,1270046982970499095),(176,274750365541539848),(178,22971841336692315527487492),(185,1135017063367745556),(188,12483231802),(189,1144037458708357211),(190,837739357733216311),(194,53332421304345),(195,959370087005331609),(196,8670811981793327374498),(199,140754468479163),(200,1008911878036750427),(201,14228111443),(204,237712598388891330330898038788),(206,869297544567791779),(212,1769961388371099652),(213,450607),(214,1024077),(215,8633977015148269445156),(219,7121289989798891954336),(223,69827377766485),(233,10994736877532027912235),(235,128654538793125),(236,12215214247),(239,2619644842743326457860),(240,6107504695),(241,2878007357162104569886),(243,140204712665275),(244,77379554359468630784417945),(247,2576175530366282628938758151700484),(249,2089050),(252,869295345543651365),(255,139654889996414),(256,8389304397),(258,70125077064033227263738008),(262,15704498268),(268,105565331324985),(273,140200216281268),(276,68725584339017),(277,4686035968866916728836),(281,1040475),(285,14227832837),(287,139654889406488),(290,1908936),(293,128651250040941),(294,2080950),(295,737844302162181460226912567322),(297,15704457325),(300,10201530392),(301,1153060608532717725),(305,68009198638809090744451225),(308,46733002711075),(310,98964100235319),(311,12080578612),(316,138551887913032),(318,6789217039383253393429),(319,38388006895664506085801988),(325,14228062292),(331,884783),(332,123159866572952),(333,972894631259185314),(334,13422755912),(335,98964100235323),(336,8389042221),(338,6107160601),(343,16912449656),(345,884815),(346,141304291885280),(347,12214796342),(348,15704457322),(350,22971841336692315527544836),(351,307038147393944822736010575876),(353,1572984),(355,15033368672),(356,11275272232),(357,900819991233757266),(358,27506124898046812728033284),(360,92367097372725),(362,954863182198489147),(365,22971398560786952654913540),(374,4611938249145994944537),(375,68726725165109),(376,141304291885248),(377,1153060605780754538),(380,30789882757165),(381,64382384290980105672786084),(382,1144016572014116915),(383,17047715960),(386,65289410674559257953902740),(387,3136257265096450080786),(400,1144016572148285534),(402,510089633608660625748821000328),(403,38388006810087865889030148),(406,2877975834164675854366),(424,14899822682),(429,876586),(435,15034024063),(437,959367338091905177),(440,68726725189715),(442,123710025097306),(443,8523522127),(453,7181082665),(455,4563836963),(456,14899429466),(465,819724959223627835),(474,123707608784986),(485,50033483948105),(498,8523276335),(508,5704925261),(517,17047716032),(519,8523497503),(527,696393),(555,562996688169050185),(559,11953868503918762827842),(573,563003284634574889),(577,1040509),(742,8389042217),(766,8523571279),(779,139103993340097),(819,959372836052836505),(837,7859195713916340969522),(849,1024045),(866,8523702342),(875,112161730027669),(896,139654889996384),(902,8523571273),(946,45084674809881),(950,8389353557),(966,3219755),(988,671069333585567794),(992,101553753776737222220382256),(1000,3252549),(1006,68009936495060139323367560),(1009,267424065694036752976560070684),(1022,1139516821147672730),(1024,6693457639697236299200673411006531),(1093,240188780772708456838054739972),(1101,140204712665269),(1202,103366643802266),(1209,869299194237984922),(1215,1351788),(1238,8523702310),(1242,5704851492),(1250,671823),(1251,98959805005829),(1253,5),(1254,68725987041340),(1255,1040446),(1256,139101912703165),(1258,1148524020402397338),(1264,1139515171880214682),(1270,1024036),(1278,1040422),(1279,1736709),(1280,1040454),(1286,1024092),(1288,53332488708122),(1292,1024060),(1293,901193),(1297,69825498406967),(1298,53332488708128),(1315,7181344841),(1323,101167217483884),(1340,8523726945),(1345,696370),(1354,8389509165),(1359,828761847171620956),(1370,959372836119945369),(1371,1040478),(1373,7248191529),(1377,8523309103),(1389,6510305302),(1392,6510305353),(1393,45084070862875),(1407,8389304393),(1412,8523726939),(1417,5503410229),(1424,8523702334),(1446,123156108107928),(1447,1058450378654703789),(1450,140204644991030),(1453,1058450378654703779),(1454,139654889177150),(1460,69826371018823),(1463,68726725288027),(1471,1040481),(1476,8523571270),(1477,68725986730013),(1489,819747501359702073),(1490,959372835851509917),(1495,8389091373),(1500,5503410211),(1520,69825297080351),(1523,436899197338927177),(1525,436899197338689561),(1526,139654889898068),(1534,382838407678042141),(1539,68725181423645),(1542,571989591960395801),(1543,139654889996412),(1549,139654889635892),(1550,1040463),(1554,869297544567750809),(1579,5503361059),(1581,53332018634781),(1583,8389091381),(1593,68725181472797),(1594,68725986779165),(1595,8389402701),(1603,46734747664413),(1619,434221),(1624,215509111209993),(1625,139654889652278),(1629,761933),(1630,68725584338964),(1631,68725584339004),(1634,68726724976693),(1642,869299194237984938),(1650,8389402709),(1651,265743168031735830),(1664,884741),(1669,7822239208911122407465),(1677,1040431),(1679,118761551470745),(1683,846777347407716521),(1686,68726725238869),(1689,68726725238861),(1706,9445602263834016809135),(1717,112163139592373),(1733,7121285486198660472982),(1741,9445602261084432310432),(1749,8265096218102433816648),(1755,138554169589796),(1760,1144052858850607199),(1762,869298094457921700),(1766,7181099049),(1778,139653681233988),(1780,16913350765),(1802,139653681840254),(1812,9371954898027645567102),(1813,138552693194835),(1824,9297996782744386895935),(1869,633893310382795275449702482069),(1875,123709353795737),(1881,8523276329),(1906,138551887888455),(1919,869298094726373546),(1925,8389304349),(1933,436899746759024669),(1949,139654889177199),(1960,116560783286356),(1967,139654889685050),(1973,17047224445),(1975,1135007169977688117),(1976,117111478722713),(2001,901187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2464624 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2fc0b081a91961 0x24fc523809100ea 0x254441b88c10032 0x7941c580071206) (w 0x255c00d86870c9e 0x6602e88ef004a 0x116406c81691e35 0x1a2c2c789330a6a)) (q (w 0x1a1c16b88370ad6 0x255c4a8844d0716 0x24fc62d8074805b 0x255c6f28019005a) (w 0x20dc4818007004a 0x174477801b12a2 0x271423b802e8033 0xa940058adb05f2))) (q (q (w 0x20dc10f80570a9e 0x2e47788c1068e 0x274200ec01d0025 0x1a1438e811b08ce) (w 0xbf40058061000a 0x64009801d1c52 0x23041a3801b12a2 0x12005c05d11de)) (q (w 0x2c00ec9570d0e 0x12005c01b00ba 0x20dc05882fd0056 0x24fc5f583470032) (w 0x254447788c10016 0x6c00e801b00ba 0x28c009400b80ba 0x362c5ad8188804b)))) (q (q (q (w 0x38a41db83ed01ae 0x254456d80df004a 0x6c009800b0032 0x2c4069402580ba) (w 0x17400d8013004a 0x6c00e800b0032 0x329c445402580ba 0x20dc04e85bb0bca)) (q (w 0x316c021402b8206 0x32438e402d906e 0x2c400983570e2a 0x24cc02480050d0a) (w 0xac05882fd005a 0x24fc00c800b11de 0x17400d8951004a 0x1ff42dd80c08017))) (q (q (w 0x4c0058e290162 0x2544012893f0032 0x6c00e805d0036 0x1a14002400b80ba) (w 0x2c1e3801b0e3a 0x88a002c05d0026 0x1bbc002801303ce 0x1444d800b800a)) (q (w 0x2a0c14540058026 0x63c09a401985ae 0xc8200dc0350a9e 0x1c40958233010e) (w 0x15200ec71f000a 0x9c0f981e70a9e 0x1415b8013003a 0xadc00c826e803b))))) (q (q (q (q (w 0xae40a280050082 0x6a00cc005003a 0x51400280130e9a 0x1400e82b90032) (w 0x6e44d80128033 0x9c0f9854f04da 0x6600282b70032 0x1435d807100b5)) (q (w 0x5e4020829e803b 0x151c009874d031e 0xae40a280050516 0x512012c005003a) (w 0x5ea015c005006a 0xa72016c2b90e3e 0x349c5d2870d0196 0x5e4589826f078e))) (q (q (w 0x153c016874d031e 0x4c00c83550056 0x1400e82b9004a 0x66002801900ca) (w 0x1401386bb00b5 0xe2c164401d8dde 0x2c13780190572 0xadc7598026804b)) (q (w 0x2c00c82c9003a 0xb60f380128057 0xac3a1838b05e5 0x4c00582c904de) (w 0x152409a400b8032 0x96c00a80ae8057 0xc3c06d89e10836 0x193c0ee8c250612)))) (q (q (q (w 0x9c0be8013078e 0x94c00e82b70016 0xaa00ac0050572 0x7400a81f3005a) (w 0xb1a00ac0050516 0xf4013828b0112 0x2c0028013078e 0xf41908015010e)) (q (w 0x2c0028013078e 0x56002812b003a 0xae002817b0571 0x641648c0d02f1) (w 0x9c55a8259006e 0x1438e82b70572 0x4c1e3801d0056 0x6600580150036))) (q (q (w 0x25c0bc801d0745 0x4c00c8005004e 0x4ac00580150036 0x185c0124005800a) (w 0x140208013000a 0x33147a88908800b 0x7ba005cabb119a 0x2e401f4013881e)) (q (w 0x561508c070402 0x544040401984d2 0x6e0028e2b1262 0x272c00a854718ad) (w 0xb5c5aa40158036 0x8ec04c401b8dd2 0xd14176401d8b8a 0x160c0f1803103d6)))))) (q (q (q (q (q (w 0xb5c16e81df064e 0xa843748c57081e 0xe3a012cd1b183a 0xfc3ea80e508be) (w 0x9e2a8855300b2 0x1ba41508c070155 0xa8c0ef402b84d2 0xb636289ad1642)) (q (w 0xaa017c2eb0ca1 0x271c00c402b8dce 0x1449140198056 0x25746e0807a8057) (w 0x1f843e04031800a 0xddc00980b304e6 0x4e1f2870900d6 0xcb201ac0051835))) (q (q (w 0x143404a80a517fa 0x1c8c6538d1b0316 0x257432c87250cae 0xde00289cb1e76) (w 0x5d40db40198032 0x14fc006832500d2 0x11bc22684a90a7a 0x2b42a3813d0aca)) (q (w 0x534024830501be 0x8fc2ca81bb01ee 0xd400382d1068e 0x6601a8019000a) (w 0x5600c80150069 0x6600286ef1edd 0x6401ac76d03e5 0x5600a801980a2)))) (q (q (q (w 0x6401ec0050815 0x1a5c0054015802a 0x1400a88e3127a 0x23b467288e68017) (w 0x152400b4015800a 0x7cc01b401784d2 0x144a78833002e 0xb74183802e802f)) (q (w 0x38ac62d8c570dd2 0x544a78ca7002e 0x7fa00ac0050016 0xd40028701037e) (w 0x21200ac00b002a 0x24f45f681f30b7e 0x140058015126e 0xabc01a828a8017))) (q (q (w 0x1400582ff000a 0x32ec13b81228017 0x1f8a00ac1690c9e 0x194c372822d090a) (w 0x172415e8277058a 0x5a42fe80b50222 0x5e50686970e12 0x34ca00cc6970029)) (q (w 0x1400d402f8d3a 0x200408640358a9e 0x2a406e8b890fbe 0x1b9c173840f03be) (w 0x1c8c0c58062806f 0x20cc79d8a01139e 0x23b4002895d1a36 0xe940044041800a))))) (q (q (q (q (w 0x5a416681988013 0x27b43848cbb03ca 0xa8434b8a0d05de 0x10460d89cb0087) (w 0x1430e800b0ab2 0x14401a81f28083 0x1a5c17740358082 0x10402881f30a9e)) (q (w 0x14c0134035806a 0xa845c5822b004a 0x7fc4e58701035a 0x3cec53c4025800a) (w 0x2c2ac8c1b004a 0x1401a81ff0e02 0x9e3dc8570804b 0x1564021811103e5))) (q (q (w 0x272c01280510016 0x7cc2a7801a806b 0x1401a802500a2 0x9600289128037) (w 0x24c201ac00511ad 0x144ae4041800a 0x126002894e8087 0x22fa028c0051279)) (q (w 0x141574053800a 0x15e002890080ab 0x255202cc0050569 0x14178405b800a) (w 0x186002883280bb 0x37a2031c0051c81 0x1417f4065800a 0x1c60028dc080d7)))) (q (q (q (w 0x2fb203ac0050e01 0x1479d407b800a 0x21e0028cb28103 0x212044c0051b6d) (w 0x147154085800a 0x25600281508123 0x4a204bc00502e5 0x1413c409d800a)) (q (w 0x2a60028b5c8147 0x7fa055c005047d 0x1477240ad800a 0x2c60028c0e815f) (w 0x3d7a05cc0050185 0x1407840bd800a 0x2fe00d806a800b 0x2fc0f9811100a9))) (q (q (w 0x152060c01b058e 0x16fc49b40c398be 0x34e63a827e8193 0x35e0568b7f00e9) (w 0x1b8a06cc1111219 0x13e02782db01fe 0x284456d81571449 0x3863018be081bf)) (q (w 0x2de1da80b70019 0x13e35d83e5009d 0x102072cb690cad 0xe6c01340e79436) (w 0xe2013c58b03d2 0x1d1c01387090736 0x11342e682c907e6 0xb5c02a86970c9a))))))) (q (q (q (q (q (q (w 0x30c0bc86ef056e 0x30400d80bf04de 0xecc5a7400b8016 0x1c377806a804f) (w 0x6c161801b0016 0x43a005c2e9000f 0xdc4090401b8b7e 0xe940cc8455007e)) (q (w 0x1a8c38387090c9a 0x32fc0b28cbc8073 0x7e438440bf8016 0x934003869713da) (w 0x1c2c3808e8183 0x1ba45dc80fa811f 0x1840408fa301ca 0x9456180e1019e))) (q (q (w 0x3060608043183a 0x2b0c016800f006d 0x3074173840f07f2 0x15fa007c6e91772) (w 0x77c1c386570e42 0xb63748bb903a6 0x93c1c481cf0cb5 0x38c01686e70af6)) (q (w 0x247475388b10212 0x1c2c0b3815d02c6 0x374115878d074a 0x34c01c868d01c2) (w 0x272c0d680bd016a 0x30460e8d1b0d46 0x31cc48c402d800e 0xb448280e10456)))) (q (q (q (w 0x249406089cb0d46 0xb6060802b0182 0x6a01bc6bb1529 0x1a8c15e401b8016) (w 0x2472060c00b0073 0x3a9c00340c38b7e 0x1c3778000819f 0x37603b805681a7)) (q (w 0xb401281f30dde 0x396088892a81c7 0x39457081e111f5 0x30e0618a0c81cb) (w 0x30c06986ef01c9 0x2e2061c02d03e6 0x30c01681f301a6 0x3b67b8800681a7))) (q (q (w 0x30e06180d30055 0x27342a78ae31421 0x34e0f980d90b7e 0x1bbc069807711f5) (w 0x34e01681f301b2 0x366377818500ad 0x30c029804903e6 0x302061c0d3005a)) (q (w 0x1a5c50687090b96 0x7cc01789cb0183 0x1dc45640d3805a 0xfc15280b280ef) (w 0xacc14b85cb007f 0x272c03b8697141a 0x34c5d781f3005e 0xb406180cf0dde))))) (q (q (q (q (w 0x64c3b682d4805f 0x7cc38f86ef01a6 0x2832016c02f005a 0xb4071402f813a) (w 0x1c0808078805b 0x6c05a890c80ef 0x1714064401b815a 0x2d634b8d008167)) (q (w 0x30e48382291211 0x2c38581650acd 0x6c08988268193 0xc402b401b815a) (w 0x234419f88fa8063 0x1a14045806481a7 0xe6c6b580730e12 0x22e003818706d6))) (q (q (w 0x38e47b83411169 0x3be46c83491181 0x1a037c37500dd 0xd24029403b8076) (w 0xd0402940f1806a 0xcfc02b40f380ae 0x18c05440f5806a 0x21c1a080aa80c7)) (q (w 0x384561806c81ef 0x204073406d86ee 0x1efc036807c81c3 0x7c753834b00f6) (w 0x2c189821f0206 0x18cc6cd406d800e 0x24c1a8804b00de 0x1c34025c00700f2)))) (q (q (q (w 0x286458480148127 0x24c35d8065041a 0x272c2ac861d0146 0x1b402381150536) (w 0x19c0658245017a 0x35c0168335174a 0xfa032c00700f2 0x2ebc35f86bd0012)) (q (w 0x3854499804b1436 0x272c26c80ab00ca 0x1b402381150536 0x19c0658245017a) (w 0x35c0168335174a 0x32c070800700f2 0xcd45d2807900ce 0x26003802d01ae))) (q (q (w 0x26c3518bb90041 0x2c2a38f0b13da 0xfc0078042807f 0x2403d89cb0a8e) (w 0x3da004c21f017a 0x2406b802d019e 0x12e0518932808f 0x1ec01f80630085)) (q (w 0x11c004821f017a 0x22c51180868013 0x6c0568075017a 0x6e05881030012) (w 0x6c00381bb0fb9 0xb419a803b009a 0x120c078401b8012 0x24016801b01de)))))) (q (q (q (q (q (w 0x3e2a3800e8037 0x89c4e280450dc9 0x107c4f681390d2e 0x3c02188d918e6) (w 0x2f403d89ff0a8e 0x187400d8009005a 0x1bc1c8400981ae 0x6e68588cc801f)) (q (w 0x1bbc004c0090079 0x9606e80248077 0x2e201fca57000d 0x7cc00f80cf01ca) (w 0x116003803b0012 0xb40798335007d 0xb402280f30d2e 0x9f404b403f8076))) (q (q (w 0xcd4061854f05aa 0xec00481f3005a 0x116003801f007e 0x11e2a48be70091) (w 0x240f980450049 0x1db407140258076 0xec01280f3007e 0x9600481f3005a)) (q (w 0xcd406985bf153d 0x1bbc01680d503e6 0x33c00380250012 0x1bbc3b6801a8077) (w 0x240f9802d0076 0x1bbc07a403b804a 0x94004802d0076 0x158401180988077)))) (q (q (q (w 0xec3778ba2807f 0x960048025005a 0x94004802f03e5 0x240c881f28077) (w 0x1a5c75380250056 0xec00380250056 0x86201dc0250056 0xb401d80090dde)) (q (w 0x5a401c4009804a 0x1a5c10687091976 0x2c4e5800906f2 0x1a8422d80c8804b) (w 0x1c1c13d800906f2 0x6dc05b402d8e16 0x13a01cc0070762 0x115c01c8087006e))) (q (q (w 0x272c2a3807d1e16 0x6ec07c821f0096 0x7c004866701ae 0x9dc0d74037800e) (w 0x34042ec85d7057a 0xdc34b820d1432 0x2433380f906f2 0x74003800b003e)) (q (w 0x2433380f90206 0x1d1c0f44037800e 0xdc00e81f28073 0x2433380f90206) (w 0x7c070401d800e 0xf940144037800e 0xde00e80368053 0x7cc1f98039008d))))) (q (q (q (q (w 0x3e400e8041006e 0x2433383b1003e 0x3f477f401d800e 0xd7c1d883ed085e) (w 0xaf4384401f800e 0x11ec34b8c770baa 0x23344938937010a 0x2c0048379103e)) (q (w 0xe66d58a0c806f 0x1d44e585cf0059 0x7c00080370072 0x74004866700b2) (w 0x64384402d800e 0x6640f8a0d0d2e 0x8042ec83710025 0x206c47a8a0d0d2e))) (q (q (w 0x6457f861d1266 0x98c00086670c3a 0x1c00e8009005a 0x24fc00d80168027) (w 0x1db4005881f119a 0x199c01682630026 0x4e003801d0012 0x10b406881b1018d)) (q (w 0x335403980fd0622 0xec40f989d507e6 0xc200bc00706be 0x199c0288059003e) (w 0x2400e80170026 0x20c03f4019800e 0x321a00dc6990a62 0x18400d82bf0122)))) (q (q (q (w 0x10402881370c3a 0x6c04689b48037 0x98c0008041012a 0xd41af83b10032) (w 0x7400b801300a2 0x6e00380090cce 0xf2c64381370051 0x402b8041012a)) (q (w 0x6c2a4801904c6 0x18401a80510086 0x199c00e80170026 0xac000c0070012) (w 0x24642a4803e8027 0x6605980010206 0x1a00dc0010139 0xec4003401d86ba))) (q (q (w 0xa64b98006803f 0x82016c2fb000d 0x44003400b8016 0x864ea80068023) (w 0x1a018cdc5000d 0x335400340378216 0xee68f80068073 0x1a01fc19d000d)) (q (w 0xd9c49240078282 0x29a022c1f301da 0x1e6413d85a709be 0x1c2c2f2854f02b6) (w 0x16fc5b78a1101be 0x2d448e800906f2 0x3daa022c001008a 0x64000c1f30002)))))))) (q (q (q (q (q (w 0x6c3834019808a 0x1a5c00c80cf0002 0x8cc02140018026 0x660ef80ba8027) (w 0x1a5c004897f006d 0xc240845e8037 0x28400582990fa2 0x1a8c326864f00be)) (q (w 0x1c240b485590002 0x1c1c48e85d30e0e 0x153c00a40039396 0x73437480030c3a) (w 0x32ec351864f0016 0x1c1c4e5870902d2 0x6c34b821f0ab2 0x8c27480be8007))) (q (q (w 0xde4385856104f6 0x2e2a485c50012 0x561f7825f0071 0x2e2e2800b0e0d) (w 0x7ca00dc01b0079 0x246400480f90016 0x7cc00580030036 0x1cc01840038036)) (q (w 0x934005c01f1dfe 0x6e0018009007a 0x1c36b84d90181 0x841f98b5b004e) (w 0x6c0f98379003e 0xb2011c9cb0012 0x1c241cd897f0dde 0x6c00180230d2e)))) (q (q (q (w 0x9c5ad80068007 0x841f980db000f 0x240008023803e 0x6c0f98003005e) (w 0x25940074003804a 0x19641038056801f 0x3aa005c0350016 0xb8405d82e3054a)) (q (w 0x14c030854f0dd2 0x3f200dc0030002 0x2d342198431003a 0x2a41ec80390052) (w 0x2400f800100b2 0x54006402583e6 0x52c0ee809f0112 0x3c1da803f006e))) (q (q (w 0x204012800b003e 0x2e00181f30012 0x14a006c0030026 0x2c024800101b2) (w 0x23a007c00d0006 0x33402d804116b6 0x1bbc02b854f0036 0xc00683f3001e)) (q (w 0x2e0058009003e 0x241da8e9b0add 0x2bc2c385f90002 0x280439185e300e2) (w 0x36021808100ba 0x6ac17082e30031 0x153c15280570dd2 0x402980610dde))))) (q (q (q (q (w 0xc005800d03e6 0x346c052832c8017 0x195c0c5850d13fa 0xde455b80810152) (w 0x2c02880610012 0x16a006c0030086 0x36c1f9801f000e 0xd6c00080090042)) (q (w 0x7c1f983930492 0x2c006802b0012 0xe02a80018006 0x5e2003cd2d0515) (w 0x2600082b719ce 0x1bbc005c00100d5 0x3e0888002801b 0x3c1638077000d))) (q (q (w 0x4003c69703e6 0x1d9412c400f8006 0x2bfc23a828b019e 0x153c007829d000a) (w 0x3415b800b03e6 0x3e00180010d2e 0x434b80c503e5 0xfcc01340138006)) (q (w 0x96419e80e90012 0x404008803b00d2 0x4600082b70b0e 0x81c00880cf0595) (w 0x7cc2a782b70592 0x5c09a40118002 0x7cc006800f0a9e 0x2200ac0010016)))) (q (q (q (w 0x96419e80e90046 0x2c0098011002a 0xadc00782c9040e 0x7ca004c001001a) (w 0x2a002c001000a 0x3e000800d0066 0xc00080070015 0x46e682b6800f)) (q (w 0x7640eb82048023 0xe46aa824503d2 0x74003801f07e6 0x1d1c00882c9001e) (w 0x92c005800d000a 0xc00080090572 0x10586 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h32 h43 h44 h50 h51 h52 h56 h58 h59 h61 h64 h110 h114 h120 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464624 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3901,(R u1 Z16 1),(R u1 Z16 1)⟩,Z900,Z1572,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3987,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1799,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z526 u107 107),Z4075,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1965 7),Z3095⟩,⟨(R u7 Z697 7),Z1440,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3918,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,Z1624,Z2439⟩,⟨⟨(R u1 Z383 1),Z4011,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1843,(R u50 Z2770 50)⟩,⟨⟨Z573,(R Z4099 u32 32),Z573,Z573⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2003 71),Z3231⟩,⟨Z735,Z1488,(R Z2274 u107 107),Z3488⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,Z1000,(R u1 Z1655 1),(R Z2483 u110 110)⟩,⟨⟨Z442,Z4031,Z442,Z442⟩,Z1163,Z1879,(R u56 Z2814 56)⟩,⟨⟨Z613,Z4132,Z613,Z613⟩,Z1385,(R Z2060 u120 120),Z3293⟩,⟨Z789,Z1517,Z2333,Z3598⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3964,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,Z1720,(R (R (R Z2694 u114 114) u115 115) u120 120)⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,(R u57 Z1231 57),(R u6 Z1918 6),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z647 6),Z1414,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨(R u50 Z849 50),Z1549,Z2355,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z911 51),Z1581,Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u56 Z2755 56)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4079,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z704 7),(R (R Z1453 u61 61) u157 157),Z2261,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z963,Z1629,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z405 65),Z4015,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1132 u151 151),Z1847,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,(R (R Z1348 u59 59) u155 155),Z2013,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z752,Z1500,(R (R Z2299 u61 61) u173 173),Z3500⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z1004,(R u65 Z1679 65),(R Z2487 u110 110)⟩,⟨⟨Z451,(R Z4035 u32 32),Z451,Z451⟩,Z1190,Z1884,(R u51 Z2819 51)⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1395,(R u57 Z2070 57),Z3302⟩,⟨(R u1 Z795 1),Z1522,Z2337,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3974,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1060 6),(R Z1742 u114 114),Z2700⟩,⟨⟨(R u43 Z484 43),Z4058,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1269,(R u6 Z1924 6),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z653 6),Z1418,Z2158,Z3328⟩,⟨(R u50 Z858 50),(R Z1555 u32 32),Z2385,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1615,Z2424⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3997,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1831,(R u50 Z2760 50)⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z720 71),Z1468,Z2265,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z981,Z1636,Z2467⟩,⟨⟨Z425,(R Z4019 u32 32),Z425,Z425⟩,(R u71 Z1146 71),Z1851,Z2806⟩,⟨⟨Z586,Z4111,Z586,Z586⟩,(R u123 Z1368 123),(R u56 Z2023 56),Z3245⟩,⟨Z771,Z1508,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3519⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3953 u32 32),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1032,Z1698,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,(R Z1212 u120 120),Z1892,Z2846⟩,⟨⟨(R Z630 u69 69),Z4146,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,(R u57 (R u43 Z2078 43) 57),(R Z3311 u120 120)⟩,⟨(R u1 Z806 1),Z1528,Z2342,Z3635⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3978,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),(R u43 Z1748 43),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,Z1275,(R u70 Z1938 70),(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨(R u70 Z670 70),Z1423,(R (R Z2167 u105 105) u122 122),Z3359⟩,⟨Z872,Z1563,(R u43 Z2389 43),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3914 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z947 u115 115),Z1619,(R Z2433 u107 107)⟩,⟨⟨(R u1 Z373 1),Z4005,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1839,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z565,(R Z4091 u32 32),Z565,Z565⟩,Z1333,(R u71 Z1997 71),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z727 71),(R (R Z1480 u89 89) u125 125),Z2269,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,(R u1 Z1644 1),Z2478⟩,⟨⟨Z433,Z4024,Z433,Z433⟩,(R u71 Z1153 71),(R Z1874 u5 5),(R u56 Z2810 56)⟩,⟨⟨(R Z602 u5 5),Z4118,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,Z2038,(R u123 Z3256 123)⟩,⟨Z781,Z1512,(R (R Z2328 u105 105) u125 125),Z3547⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3958,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,(R u50 Z1705 50),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z468,Z4047,Z468,Z468⟩,(R u57 Z1223 57),Z1905,(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u6 Z638 6),Z4165,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1408,Z2117,(R Z3316 u120 120)⟩,⟨(R u65 Z830 65),Z1534,Z2348,Z3663⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3983,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),(R u51 (R u43 Z1763 43) 51),Z2742⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R u123 Z3085 123)⟩,⟨Z686,Z1428,(R u43 Z2183 43),Z3376⟩,⟨(R Z894 u114 114),Z1567,(R u43 Z2394 43),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3902,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u51 Z902 51),Z1573,(R u43 Z2401 43)⟩,⟨⟨Z315,Z3988,Z315,Z315⟩,(R u70 Z1093 70),Z1800,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z527,Z4076,Z527,Z527⟩,Z1307,(R u7 Z1967 7),(R Z3104 u122 122)⟩,⟨(R u7 Z700 7),(R (R Z1450 u61 61) u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z954,Z1626,Z2444⟩,⟨⟨(R Z391 u137 137),Z4012,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1127 7),Z1844,(R u50 Z2771 50)⟩,⟨⟨Z574,(R Z4100 u32 32),Z574,Z574⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2004 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z739,Z1490,Z2276,Z3489⟩⟩,⟨⟨⟨Z162,Z3945,Z162,Z162⟩,Z1001,(R (R Z1661 u49 49) u161 161),(R Z2484 u110 110)⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,(R u56 Z1170 56),Z1880,(R u56 Z2815 56)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1389,(R Z2061 u120 120),Z3294⟩,⟨Z790,Z1518,Z2334,Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3969,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1051 u69 69),Z1721,(R (R (R Z2695 u114 114) u115 115) u120 120)⟩,⟨⟨(R u43 Z478 43),Z4052,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1232 57),(R u6 Z1920 6),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z648 6),Z1415,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u50 Z852 50),Z1550,Z2382,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 Z913 51),Z1584,Z2416⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u56 Z2756 56)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4081,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z706 7),(R (R Z1454 u61 61) u157 157),Z2262,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3929,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z975 u52 52) u148 148),Z1633,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4016,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1139 71),Z1848,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z578,Z4105,Z578,Z578⟩,Z1365,(R u56 Z2017 56),(R u123 Z3242 123)⟩,⟨(R Z760 u32 32),(R Z1502 u32 32),(R (R Z2301 u61 61) u173 173),Z3501⟩⟩,⟨⟨⟨Z188,Z3950,Z188,Z188⟩,Z1013,(R (R Z1687 u105 105) u113 113),(R u50 Z2560 50)⟩,⟨⟨Z453,Z4036,Z453,Z453⟩,Z1191,Z1886,Z2820⟩,⟨⟨Z625,Z4142,Z625,Z625⟩,(R Z1396 u32 32),(R u57 Z2072 57),Z3303⟩,⟨(R u1 Z798 1),Z1523,Z2339,Z3613⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3975,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),(R Z1743 u114 114),Z2704⟩,⟨⟨(R u43 Z487 43),Z4060,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1271,(R u6 Z1925 6),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u70 Z661 70),Z1419,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3351⟩,⟨(R u50 Z860 50),(R Z1558 u32 32),Z2386,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1616,(R Z2429 u107 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3998,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1833,Z2761⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,Z1322,(R u71 Z1988 71),Z3199⟩,⟨(R u71 Z721 71),(R (R Z1476 u89 89) u125 125),Z2266,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,Z1637,Z2468⟩,⟨⟨Z427,Z4020,Z427,Z427⟩,(R u71 Z1148 71),Z1852,(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,(R Z1369 u89 89),(R u56 Z2025 56),Z3247⟩,⟨Z775,Z1509,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3524⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3954 u32 32),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1034,(R u50 Z1699 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,(R Z1213 u120 120),Z1895,Z2847⟩,⟨⟨(R Z631 u69 69),Z4159,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1405,(R u57 (R u43 Z2080 43) 57),(R Z3312 u120 120)⟩,⟨(R u1 Z809 1),Z1531,Z2343,Z3639⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3980,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),(R u43 Z1751 43),(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨Z501,(R Z4064 u32 32),Z501,Z501⟩,Z1277,(R u70 Z1941 70),Z3052⟩,⟨(R u70 Z673 70),Z1424,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3372⟩,⟨Z873,Z1564,Z2390,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3915,Z35,Z35⟩,(R Z949 u115 115),Z1620,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z376 1),Z4006,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1840,(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z566,(R Z4093 u32 32),Z566,Z566⟩,Z1334,(R u71 Z1999 71),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u71 Z729 71),Z1481,(R Z2270 u107 107),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z990,(R u1 Z1647 1),Z2480⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,(R u71 Z1155 71),(R Z1875 u5 5),(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z609,Z4120,Z609,Z609⟩,Z1379,Z2039,Z3257⟩,⟨Z784,Z1513,Z2330,Z3550⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3961,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R u50 Z1707 50),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,(R u57 Z1225 57),(R u6 Z1912 6),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u6 Z641 6),Z4166,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,Z2122,Z3317⟩,⟨(R (R Z840 u89 89) u113 113),Z1545,Z2351,Z3665⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3984,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),Z1773,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z522 u107 107),Z4069,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1292 u58 58) u154 154),(R Z1952 u110 110),(R u123 Z3086 123)⟩,⟨(R u7 Z691 7),Z1431,(R u43 Z2185 43),Z3378⟩,⟨(R Z896 u114 114),Z1569,(R u43 Z2395 43),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u51 Z905 51),Z1575,Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3989 u32 32),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),Z1812,Z2753⟩,⟨⟨Z528,(R Z4077 u32 32),Z528,Z528⟩,Z1312,(R u7 Z1968 7),Z3158⟩,⟨(R u7 Z701 7),(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z957,Z1627,Z2450⟩,⟨⟨(R u65 Z396 65),Z4013,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1845,Z2787⟩,⟨⟨Z575,(R Z4101 u32 32),Z575,Z575⟩,(R (R Z1346 u59 59) u155 155),Z2005,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z743,Z1491,Z2280,Z3491⟩⟩,⟨⟨⟨Z163,Z3946,Z163,Z163⟩,Z1002,(R u65 Z1670 65),(R Z2485 u110 110)⟩,⟨⟨Z448,Z4033,Z448,Z448⟩,(R u56 Z1176 56),Z1881,(R u51 Z2817 51)⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,Z1390,(R Z2062 u120 120),Z3297⟩,⟨Z791,Z1519,Z2335,Z3603⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3970,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1053 u69 69),Z1724,(R (R (R Z2696 u114 114) u115 115) u120 120)⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,(R u57 Z1234 57),(R u6 Z1921 6),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z650 6),Z1416,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3326⟩,⟨(R u50 Z854 50),Z1552,(R u43 Z2383 43),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u51 Z916 51),Z1585,Z2418⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2758 50)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4082,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1457,Z2263,Z3422⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R (R Z977 u52 52) u148 148),Z1634,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z421,Z4017,Z421,Z421⟩,(R u71 Z1142 71),Z1849,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,(R u123 Z1366 123),(R u56 Z2019 56),(R u123 Z3243 123)⟩,⟨(R Z763 u32 32),(R Z1505 u32 32),(R (R Z2302 u61 61) u173 173),Z3505⟩⟩,⟨⟨⟨Z189,Z3951,Z189,Z189⟩,(R Z1025 u5 5),Z1693,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,Z1194,Z1889,(R u51 Z2823 51)⟩,⟨⟨(R Z627 u69 69),Z4144,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1402,(R u57 Z2074 57),Z3306⟩,⟨(R u1 Z800 1),Z1525,Z2340,Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3976,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1065 6),(R Z1744 u114 114),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u43 Z490 43),Z4061,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1272,(R Z1926 u166 166),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u70 Z664 70),Z1420,(R (R Z2165 u105 105) u110 110),Z3352⟩,⟨(R u50 Z863 50),Z1561,(R u43 Z2387 43),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,Z1617,(R Z2430 u107 107)⟩,⟨⟨Z368,Z3999,Z368,Z368⟩,(R u7 Z1113 7),Z1834,Z2762⟩,⟨⟨Z560,Z4089,Z560,Z560⟩,Z1325,(R u71 Z1993 71),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z723 71),(R (R Z1477 u89 89) u125 125),Z2267,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z984,Z1638,Z2470⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,(R u71 Z1150 71),Z1866,(R u56 Z2808 56)⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,Z1375,(R u56 Z2028 56),(R u123 Z3254 123)⟩,⟨Z777,Z1510,(R (R Z2326 u110 110) u125 125),Z3545⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3956,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1035,(R u50 Z1701 50),(R u51 Z2613 51)⟩,⟨⟨Z463,Z4045,Z463,Z463⟩,(R Z1214 u120 120),(R Z1901 u69 69),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z633,Z4160,Z633,Z633⟩,Z1406,(R u57 Z2081 57),(R Z3314 u120 120)⟩,⟨(R u65 Z821 65),Z1532,Z2345,Z3641⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3981,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),(R u51 (R u43 Z1754 43) 51),Z2729⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,Z1280,(R u70 Z1944 70),(R u123 Z3083 123)⟩,⟨(R u70 Z676 70),Z1425,(R (R Z2169 u110 110) u122 122),Z3373⟩,⟨Z876,Z1565,Z2392,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3916,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z950 u115 115),Z1621,Z2435⟩,⟨⟨(R u1 Z379 1),Z4009,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),Z1841,(R u56 Z2767 56)⟩,⟨⟨Z568,(R Z4094 u32 32),Z568,Z568⟩,Z1336,(R u71 Z2000 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z730 71),Z1486,(R Z2272 u107 107),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z998,(R u1 Z1649 1),Z2481⟩,⟨⟨Z437,Z4029,Z437,Z437⟩,(R u71 Z1156 71),(R Z1876 u5 5),(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z610,Z4121,Z610,Z610⟩,Z1383,Z2042,(R Z3261 u125 125)⟩,⟨Z786,Z1514,Z2331,Z3551⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3962,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,(R u50 Z1710 50),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,(R u57 Z1226 57),(R u6 Z1914 6),(R u56 Z2862 56)⟩,⟨⟨(R u6 Z642 6),Z4167,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,Z2124,Z3318⟩,⟨Z845,Z1546,Z2352,Z3668⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3985,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R (R Z1797 u107 107) u115 115),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z524 u107 107),Z4072,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1293 u58 58) u154 154),Z1958,(R u123 Z3087 123)⟩,⟨(R u7 Z694 7),Z1434,(R u43 Z2188 43),Z3380⟩,⟨(R Z897 u114 114),Z1570,Z2396,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 Z907 51),Z1576,Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3990 u32 32),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R Z1316 u89 89),(R u7 Z1971 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z703 7),(R (R Z1452 u61 61) u157 157),Z2260,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3923,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z962,Z1628,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z399 65),Z4014,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1846,Z2788⟩,⟨⟨Z576,Z4102,Z576,Z576⟩,(R (R Z1347 u59 59) u155 155),Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z746,Z1499,(R (R Z2297 u61 61) u173 173),Z3495⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,Z1003,(R u65 Z1673 65),Z2486⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,(R Z1184 u32 32),Z1883,(R u51 Z2818 51)⟩,⟨⟨Z619,Z4138,Z619,Z619⟩,Z1391,(R u57 (R u43 Z2067 43) 57),Z3300⟩,⟨Z792,Z1520,Z2336,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3973,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,Z1730,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u43 Z481 43),Z4055,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1235 57),(R u6 Z1923 6),(R u57 Z2928 57)⟩,⟨(R u6 Z651 6),Z1417,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨Z856,Z1553,Z2384,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,Z1586,Z2422⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1828,(R u50 Z2759 50)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4085,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u71 Z717 71),Z1462,Z2264,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,Z1635,Z2466⟩,⟨⟨Z424,Z4018,Z424,Z424⟩,(R u71 Z1144 71),Z1850,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,(R u123 Z1367 123),Z2022,(R u123 Z3244 123)⟩,⟨Z769,(R Z1507 u32 32),Z2317,Z3517⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R Z1027 u5 5),(R u50 Z1696 50),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,Z1200,Z1890,(R u51 Z2824 51)⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R u57 (R u43 Z2076 43) 57),Z3309⟩,⟨(R u1 Z804 1),Z1526,Z2341,Z3633⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3977,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1746,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u43 Z493 43),Z4062,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1274,(R u70 Z1935 70),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u70 Z667 70),Z1421,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3353⟩,⟨Z866,Z1562,(R u43 Z2388 43),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3913 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,Z1618,(R Z2431 u107 107)⟩,⟨⟨(R u1 Z370 1),Z4000,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1837,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨Z564,(R Z4090 u32 32),Z564,Z564⟩,Z1327,(R u71 Z1994 71),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z726 71),(R (R Z1479 u89 89) u125 125),Z2268,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z985,Z1639,Z2471⟩,⟨⟨Z431,Z4023,Z431,Z431⟩,(R u71 Z1152 71),Z1869,(R u56 Z2809 56)⟩,⟨⟨(R Z601 u5 5),Z4115,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2033,(R u123 Z3255 123)⟩,⟨Z778,Z1511,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3546⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3957,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1037,Z1704,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z466,Z4046,Z466,Z466⟩,(R u57 Z1220 57),(R Z1904 u69 69),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u6 Z635 6),Z4161,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1407,(R u57 Z2083 57),(R Z3315 u120 120)⟩,⟨(R u65 Z824 65),Z1533,Z2346,Z3661⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3982,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),(R u51 (R u43 Z1760 43) 51),Z2736⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,Z1286,(R u70 Z1947 70),(R u123 Z3084 123)⟩,⟨(R Z682 u110 110),Z1426,(R u43 Z2181 43),Z3375⟩,⟨Z882,Z1566,(R u43 Z2393 43),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3917,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,Z1623,Z2437⟩,⟨⟨(R u1 Z382 1),Z4010,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),Z1842,(R u56 Z2768 56)⟩,⟨⟨Z569,(R Z4097 u32 32),Z569,Z569⟩,Z1339,(R u71 Z2002 71),Z3211⟩,⟨(R u71 Z732 71),Z1487,(R Z2273 u107 107),Z3472⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z999,(R u1 Z1653 1),(R Z2482 u110 110)⟩,⟨⟨Z440,Z4030,Z440,Z440⟩,Z1158,(R Z1878 u5 5),(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,Z1384,Z2048,Z3291⟩,⟨Z787,Z1516,Z2332,Z3586⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3963,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1715,Z2693⟩,⟨⟨Z474,(R Z4050 u32 32),Z474,Z474⟩,(R u57 Z1229 57),(R u6 Z1915 6),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u6 Z644 6),Z1413,Z2126,Z3319⟩,⟨Z847,Z1547,Z2353,Z3670⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3986,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R (R Z1798 u107 107) u115 115),(R Z2750 u125 125)⟩,⟨⟨(R Z525 u107 107),Z4074,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1962 7),(R u123 Z3088 123)⟩,⟨(R u7 Z695 7),Z1439,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3382⟩,⟨Z898,Z1571,Z2398,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
