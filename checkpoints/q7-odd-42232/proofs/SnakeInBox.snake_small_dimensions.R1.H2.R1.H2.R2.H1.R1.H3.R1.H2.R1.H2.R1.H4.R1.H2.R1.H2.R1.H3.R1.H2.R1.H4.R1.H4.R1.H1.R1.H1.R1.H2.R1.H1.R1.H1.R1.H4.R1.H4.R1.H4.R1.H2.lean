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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 292768064666533920) (lf 68726792478765)) (node (node (lf 1433735) (lf 136354072559706) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 8560262142083443769540) (lf 2039929)) (node (lf 13745439023113) (lf 279253966913945622) (lf 16174948559) (lf 3277089)) (node (lf 14966579351) (lf 1548349) (lf 2072781) (lf 14630821978))) (node (node (node (lf 303109) (lf 138549740404776) (lf 303109) (lf 303109)) (lf 1400875) (lf 9445602263833815416992) (lf 1135039063399416012)) (node (lf 1812111379) (lf 91882494649641645356941328) (lf 129207314800843) (lf 140754468831420)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 5704925252) (lf 3277117)) (node (lf 7084274890716363292816) (lf 95509714830349899919622172) (lf 2105567) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 128655075131446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020251173) (lf 46734412161093) (lf 909359)) (node (lf 46731190542357) (lf 3557187603) (lf 15906513101) (lf 3162371)) (node (lf 1286173) (lf 106115288719529) (lf 16711885013) (lf 3318163)) (node (lf 3557072931) (lf 139100905971885) (lf 901158) (lf 16912449543))) (node (node (node (lf 1679505) (lf 131954281152576) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 5302198343) (lf 132507192074417)) (node (lf 1237015) (lf 270246767524986900) (lf 16040730831) (lf 3326221)) (node (lf 4228128799) (lf 7084382990303170461848) (lf 14967070923) (lf 10201636888)) (node (lf 2751782947) (lf 4228341807) (lf 131407546245323) (lf 14228267092)))) (node (node (node (node (lf 1335429) (lf 136349643374616) (lf 1335429) (lf 1335429)) (lf 252227970163589128) (lf 106115691389105) (lf 68727060930637)) (node (node (lf 1695919) (lf 138554169589866) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 8560262142083443769480) (lf 16711884985)) (node (lf 252219172996694036) (lf 12819308727) (lf 8855378520966094717072) (lf 3162411)) (node (lf 35736342749209) (lf 33539064504349) (lf 1135026967093543068) (lf 16107217008))) (node (node (node (lf 1351813) (lf 109963242962996) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 5033746499) (lf 1135039063399170220)) (node (lf 3422740499) (lf 132503030849705) (lf 1679437) (lf 770110)) (node (lf 10404224882845128286226) (lf 35737953542185) (lf 5704810516) (lf 3350935)) (node (lf 3422855203) (lf 106115557187741) (lf 1777825) (lf 12886007872))) (node (node (node (lf 6198790635083801870468) (lf 105565599039546) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 97926090784102505085681668) (lf 131957436268718)) (node (lf 83418980732527781374738436) (lf 3959840803) (lf 1695823) (lf 3227907)) (node (lf 4093878293) (lf 136901614297257) (lf 136903762026649) (lf 3309933)) (node (lf 3557138469) (lf 9298023808194401632412) (lf 136905372803241) (lf 11274616849))) (node (node (node (lf 1417373) (lf 119860189937736) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 113812943986883) (lf 141303419314353)) (node (lf 2080579607) (lf 846777897163456660) (lf 14966972615) (lf 3260687)) (node (lf 6375596059) (lf 34638710399027) (lf 1794261) (lf 12080685108)) (node (lf 3691307043) (lf 96111964126363120197550110) (lf 130857723322538) (lf 16107044881)))) (node (node (node (node (lf 1597575) (lf 102265856147496) (lf 1597575) (lf 1597575)) (lf 101716705222793) (lf 106115557105825) (lf 110016824881924623630434348)) (node (lf 270353) (lf 35737416622121) (lf 12175256455500821782594) (lf 2072701)) (node (lf 88520954929301) (lf 855785096552431766) (lf 5704933395) (lf 3178801)) (node (lf 10805829789) (lf 35738221977645) (lf 6376087631) (lf 16912523388))) (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 13356277955) (lf 925807)) (node (lf 10403094675) (lf 132504104607917) (lf 7315529805) (lf 141304224751809)) (node (lf 102814874558611) (lf 66524279119913) (lf 6376022039) (lf 3342661)) (node (lf 11208532131) (lf 139100906021045) (lf 17248690337) (lf 14228185172))) (node (node (node (lf 368657) (lf 128655343566906) (lf 368657) (lf 368657)) (lf 11879686315) (lf 117111747322053) (lf 62129789829200)) (node (lf 99516339626131) (lf 31339638579237) (lf 6375989323) (lf 3178761)) (node (lf 10805813397) (lf 136902151184565) (lf 136903761928345) (lf 3187075)) (node (lf 99517413499043) (lf 35738356244535) (lf 136355549880488) (lf 12215001142))) (node (node (node (lf 253969) (lf 138551887888456) (lf 253969) (lf 253969)) (lf 3154468903) (lf 1646665) (lf 8892402629997261095088)) (node (lf 84022336846697872777953286) (lf 103366241058964) (lf 1712209) (lf 3227925)) (node (lf 3468267126628559306774) (lf 279256166205636650) (lf 14698586317) (lf 12483338298)) (node (lf 100617059377319) (lf 106115691372719) (lf 1941613) (lf 16912449553)))) (node (node (node (node (lf 873787397950718084) (lf 119858042454056) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 9445602264933595545776) (lf 139104127639757)) (node (lf 1319057) (lf 62126769446953) (lf 129206375243971) (lf 8389492796)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 6107586627) (lf 3162419)) (node (lf 106113677893785) (lf 68723839311901) (lf 14967070927) (lf 10201653272))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 46734143692867) (lf 7449960495)) (node (lf 29138736029715) (lf 8855301943827497320592) (lf 1679563) (lf 17249018097)) (node (lf 120409073901723) (lf 66524279021593) (lf 5503500310) (lf 3293515)) (node (lf 1351717) (lf 106115557138589) (lf 884772) (lf 16107044871))) (node (node (node (lf 630813) (lf 109964048269376) (lf 630813) (lf 630813)) (lf 11879686309) (lf 1630279) (lf 132507192107241)) (node (lf 117110136316053) (lf 29140480991253) (lf 7449862223) (lf 3195149)) (node (lf 1286293) (lf 106115288604825) (lf 51683154083914) (lf 1187845)) (node (lf 810740302977712260) (lf 4362592311) (lf 61030211084363) (lf 12886089792))) (node (node (node (lf 9961593105864873607174) (lf 136353669906516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 43985364615176) (lf 679987)) (node (lf 711652314142883974) (lf 34638307680295) (lf 114912858317001) (lf 3195163)) (node (lf 10671579287) (lf 104466222637226) (lf 16980336797) (lf 13422862408)) (node (lf 1384489) (lf 864796144299262110) (lf 8389501035) (lf 100065759117336))))) (node (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 292768064398032928) (lf 8389533805)) (node (node (lf 1695879) (lf 138553095848026) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 7969930299079227113608) (lf 17249018089)) (node (lf 18143619768329) (lf 252231819058266134) (lf 14027432137) (lf 3227941)) (node (lf 14966841503) (lf 35738222026805) (lf 2072733) (lf 15704342533))) (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 4765294659) (lf 1135039063399415980)) (node (lf 3422724115) (lf 106114751783085) (lf 129207314768067) (lf 7449862207)) (node (lf 1269787) (lf 31339772715033) (lf 5704925204) (lf 3309885)) (node (lf 1335331) (lf 95509714816837451367415836) (lf 14967054545) (lf 12482723847))) (node (node (node (lf 79791760533807327459983364) (lf 131953610063926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234859) (lf 5167980613) (lf 132507192090831)) (node (lf 46732801155093) (lf 3959873587) (lf 1679557) (lf 3187075)) (node (lf 1946378261) (lf 106115288719513) (lf 14564368537) (lf 3178861)) (node (lf 29140078370853) (lf 139100905971869) (lf 573478) (lf 16912539772))) (node (node (node (lf 1286277) (lf 136352327729216) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 598087) (lf 141303419347177)) (node (lf 30238247673875) (lf 252230719546621972) (lf 13893198023) (lf 3162383)) (node (lf 6375612447) (lf 9150449853405433594024) (lf 14967070875) (lf 11274616837)) (node (lf 3154452519) (lf 4228341791) (lf 130307900137643) (lf 14630469649)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 252227970163572744) (lf 141300197744825) (lf 68727060930605)) (node (node (lf 927837191354318982) (lf 136355548954736) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 8560262142083443753096) (lf 141303956185273)) (node (lf 252215324504653832) (lf 105015642742935) (lf 696403) (lf 3195179)) (node (lf 35736342732825) (lf 68723570860085) (lf 1826911) (lf 16643981317))) (node (node (node (lf 1613957) (lf 116560312827956) (lf 1613957) (lf 1613957)) (lf 10994736881380318609451) (lf 5570617411) (lf 1957999)) (node (lf 5570224147) (lf 132504104607919) (lf 5167996997) (lf 7382745150)) (node (lf 10404368998033204142098) (lf 35737953542169) (lf 14295802005) (lf 3178821)) (node (lf 2886000675) (lf 139101174472891) (lf 2105553) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 109963645616186) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 112713432342723) (lf 131957436039342)) (node (lf 83418980840616371454885892) (lf 3959840787) (lf 5436465223) (lf 3260675)) (node (lf 10537361557) (lf 136901614297241) (lf 16711885001) (lf 3342701)) (node (lf 88253503491431971867082756) (lf 9298010295745849426076) (lf 132506789159081) (lf 12080021521))) (node (node (node (lf 1679517) (lf 128656283091016) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 109964519030918) (lf 132506789224625)) (node (lf 3691192343) (lf 103366442524836) (lf 16040714439) (lf 3293455)) (node (lf 4228112407) (lf 34638710399019) (lf 1794253) (lf 12214255621)) (node (lf 3691372583) (lf 106115691405495) (lf 1071986469458493610) (lf 16107315312)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 141300197728433) (lf 139104396091627)) (node (lf 401425) (lf 62126769446959) (lf 12175328513094859710530) (lf 1024108)) (node (lf 101715094446217) (lf 1515577) (lf 745555) (lf 3211569)) (node (lf 106113677910169) (lf 35738221977629) (lf 6376087583) (lf 1187847))) (node (node (node (lf 319495) (lf 136351522422836) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 13624713411) (lf 7584211023)) (node (lf 10403111059) (lf 132504104607913) (lf 7315497029) (lf 17249050865)) (node (lf 120407060603027) (lf 66524279119897) (lf 6375923735) (lf 3162443)) (node (lf 11476967587) (lf 139100906021037) (lf 1153043564894748832) (lf 14630838362))) (node (node (node (lf 630801) (lf 131953878499386) (lf 630801) (lf 630801)) (lf 11611234469) (lf 918844288368394372) (lf 62129789829168)) (node (lf 117110136283283) (lf 31339638579221) (lf 7449731147) (lf 3211529)) (node (lf 12684894365) (lf 101716973658265) (lf 1117012018828214424) (lf 3219847)) (node (lf 99517413531813) (lf 4362592315) (lf 131957033337000) (lf 12482723857))) (node (node (node (lf 385041) (lf 119860995244116) (lf 385041) (lf 385041)) (lf 4228243499) (lf 43985364631620) (lf 9445818464107209818288)) (node (lf 100615582834835) (lf 846777897163456660) (lf 62127843418185) (lf 3277077)) (node (lf 10805829787) (lf 279256166205636634) (lf 16980336853) (lf 12885426181)) (node (lf 783718705347707014) (lf 106115691372703) (lf 7584194667) (lf 16912621692)))) (node (node (node (node (lf 1089541) (lf 128654135607336) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 9445602264933595545760) (lf 139104127639725)) (node (lf 1450129) (lf 91880723694654925561987088) (lf 129207314784459) (lf 17249050861)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 6107586579) (lf 3195187)) (node (lf 10805813401) (lf 68723570810925) (lf 14967070879) (lf 11274616839))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 4899512387) (lf 7449960527)) (node (lf 46730922074131) (lf 3691421747) (lf 15906480331) (lf 141303956250817)) (node (lf 120409073868947) (lf 106115288719541) (lf 6308806678) (lf 3342667)) (node (lf 29139809902627) (lf 139101174472885) (lf 557092) (lf 16107233392))) (node (node (node (lf 630829) (lf 116561118134336) (lf 630829) (lf 630829)) (lf 12685025453) (lf 4899528771) (lf 132507192107185)) (node (lf 117110136348821) (lf 33538930286629) (lf 14027448523) (lf 3244301)) (node (lf 1548445) (lf 136902151184553) (lf 51683154083866) (lf 1089553)) (node (lf 810742502000967812) (lf 4362592303) (lf 60480388161610) (lf 13422362641))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 128107132035269) (lf 671794)) (node (lf 819738705199775878) (lf 34638307680279) (lf 14027448525) (lf 3277083)) (node (lf 12819095707) (lf 104466222637210) (lf 1745101) (lf 14227767301)) (node (lf 26940786663461) (lf 864796144030826654) (lf 7315742797) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 128653061865496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163589156) (lf 292766964886405152) (lf 7584194637)) (node (node (lf 1433759) (lf 131957099724906) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 8560226109437932765320) (lf 16712016089)) (node (lf 31337759301641) (lf 279253966913847318) (lf 16174948557) (lf 3227943)) (node (lf 8191210140627843104918) (lf 68723839311931) (lf 16980287693) (lf 15704563818))) (node (node (node (lf 1122437) (lf 102266661453876) (lf 1122437) (lf 1122437)) (lf 58827831861283) (lf 5033730115) (lf 1080994218401956012)) (node (lf 5570207763) (lf 132503030849709) (lf 981897982156300482) (lf 901214)) (node (lf 50031738724379) (lf 66524279136297) (lf 46734747664404) (lf 3277119)) (node (lf 2617548835) (lf 106115557187765) (lf 1777873) (lf 12483354682))) (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 5704851525) (lf 132507192090799)) (node (lf 46732801187861) (lf 3691405347) (lf 15906480325) (lf 3195139)) (node (lf 4093878299) (lf 136902151184567) (lf 136903762026697) (lf 3195245)) (node (lf 3020234789) (lf 9298023808194401697964) (lf 7382548518) (lf 10200743953))) (node (node (node (lf 1417349) (lf 138551351017536) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 581699) (lf 132507057856721)) (node (lf 1677910035) (lf 270245118056103956) (lf 14966972619) (lf 3211535)) (node (lf 2080595991) (lf 9150449853405433495704) (lf 14698504347) (lf 11275378728)) (node (lf 3691323431) (lf 4228309039) (lf 131407411765419) (lf 14630920282)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 106115691323553) (lf 8389501005)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 58829979623499) (lf 136904835801273)) (node (lf 252219172996694024) (lf 12819292311) (lf 6107603027) (lf 3260715)) (node (lf 10625473221738958618640) (lf 68723570860077) (lf 778331) (lf 16644087928))) (node (node (node (lf 1105927) (lf 119858847760436) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 5570650179) (lf 7584211051)) (node (lf 3422773267) (lf 106114751766697) (lf 7315497035) (lf 141304224751857)) (node (lf 10404369013426366930962) (lf 66524816023605) (lf 118761551593620) (lf 3195205)) (node (lf 3422871587) (lf 103916399665325) (lf 1712289) (lf 13422878792))) (node (node (node (lf 7379454313395251101828) (lf 116560715481146) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 117111478853827) (lf 131407344681134)) (node (lf 99516071190675) (lf 92484965266054652776169490) (lf 6376005711) (lf 3326211)) (node (lf 12684861595) (lf 106115288703145) (lf 14564270233) (lf 3285391)) (node (lf 95119098552483) (lf 9298023808193998979228) (lf 136904835670185) (lf 12080783412))) (node (node (node (lf 1679533) (lf 131954818023496) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 113263121064070) (lf 9445818464107210014928)) (node (lf 3691175955) (lf 103366442524820) (lf 16040845519) (lf 3326223)) (node (lf 6375596055) (lf 34638576115755) (lf 2072795) (lf 12214902838)) (node (lf 88858040197222780681601030) (lf 106115691405487) (lf 129758144315562) (lf 16643981329)))) (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 106115288670369) (lf 132507057873101)) (node (lf 663569) (lf 35737416605737) (lf 12175328519692063703115) (lf 8389492796)) (node (lf 101715631349897) (lf 35737953558581) (lf 680003) (lf 3244337)) (node (lf 10805829785) (lf 68723839311925) (lf 778319) (lf 1105937))) (node (node (node (lf 581639) (lf 138550545711156) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 111063963566275) (lf 7584210991)) (node (lf 84672462880915) (lf 7084346957107568115856) (lf 14027432139) (lf 141304224686273)) (node (lf 120409073885339) (lf 66524816023593) (lf 6308905030) (lf 3195211)) (node (lf 11476983971) (lf 139100906021021) (lf 7315431461) (lf 15704342535))) (node (node (node (lf 368645) (lf 136351925076026) (lf 368645) (lf 368645)) (lf 12684992683) (lf 954875284410613892) (lf 62129789599792)) (node (lf 99516339658901) (lf 33538661834789) (lf 6375989319) (lf 3227913)) (node (lf 1319069) (lf 136901614280873) (lf 1794139) (lf 1105925)) (node (lf 6641602578041397330052) (lf 35738356211759) (lf 136355079848104) (lf 12483436602))) (node (node (node (lf 647185) (lf 128657088397396) (lf 647185) (lf 647185)) (lf 4228243495) (lf 40136872591368) (lf 9445818464106941382832)) (node (lf 100615985504407) (lf 1499191) (lf 12396576851988690042896) (lf 3227927)) (node (lf 10805829783) (lf 105016045559963) (lf 14698586269) (lf 12885991488)) (node (lf 819750800968704134) (lf 105015911309487) (lf 68727060930667) (lf 92369177608216)))) (node (node (node (node (lf 73733) (lf 131952670539816) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 9445602264933595480224) (lf 139104396091597)) (node (lf 1712273) (lf 91882494582086001678942224) (lf 120410416439491) (lf 17249050813)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 1744981) (lf 3227955)) (node (lf 12953329821) (lf 68723570810909) (lf 122610177917086) (lf 11275395112))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 46734412128323) (lf 7449960495)) (node (lf 46732801122323) (lf 3959857203) (lf 14027432133) (lf 17249018049)) (node (lf 837756402579759250) (lf 101717107974313) (lf 51682550005782) (lf 3178833)) (node (lf 2751766563) (lf 139101174472877) (lf 7449665575) (lf 16643981319))) (node (node (node (lf 9887797121271134814212) (lf 119859653066816) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 4899528771) (lf 141303419363561)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 14027448519) (lf 3260685)) (node (lf 1302559) (lf 136902151184537) (lf 51683154018330) (lf 1187973)) (node (lf 1368103) (lf 4362592287) (lf 60480388161578) (lf 13422960712))) (node (node (node (lf 1695889) (lf 128657491050586) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 128107668906181) (lf 2039991)) (node (lf 819742003734659206) (lf 34638307581975) (lf 14027448521) (lf 3211553)) (node (lf 14966579355) (lf 103366643761306) (lf 2072789) (lf 14228168788)) (node (lf 31338833174565) (lf 1581121) (lf 7315742765) (lf 105563317338136))))) (node (node (node (node (node (lf 1204357) (lf 131951596797976) (lf 1204357) (lf 1204357)) (lf 252224121671548936) (lf 106115691421873) (lf 7584194605)) (node (node (lf 1695903) (lf 136355146301546) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 8560262138234951729288) (lf 16712016057)) (node (lf 18143619751945) (lf 279253416822489110) (lf 16174948553) (lf 3309863)) (node (lf 1318945) (lf 33539064504365) (lf 16980287645) (lf 16107044869))) (node (node (node (lf 1220741) (lf 105565196386356) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 5570601027) (lf 1135037413930401964)) (node (lf 1812127763) (lf 106114751783081) (lf 1053955576194228418) (lf 901182)) (node (lf 50031738707987) (lf 66524279136281) (lf 46734747664404) (lf 3309887)) (node (lf 2885984291) (lf 106115557187757) (lf 2105561) (lf 12885426183))) (node (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 5704884293) (lf 131957436268750)) (node (lf 83417800140907063963435012) (lf 3691405331) (lf 1941709) (lf 3219847)) (node (lf 2214830101) (lf 101717107875993) (lf 119311307448473) (lf 3244397)) (node (lf 3557105701) (lf 9298023808194401697948) (lf 136905372803273) (lf 10201735192))) (node (node (node (lf 1679493) (lf 116561655005256) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 647239) (lf 132507057660081)) (node (lf 30238650343447) (lf 270246767524872212) (lf 16040714443) (lf 3244303)) (node (lf 4228112411) (lf 1531963) (lf 122060489179290) (lf 12080021509)) (node (lf 3154436131) (lf 4228309023) (lf 130857723322570) (lf 15704342545)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 141300197744817) (lf 8389500973)) (node (node (lf 139273) (lf 138555109113976) (lf 139273) (lf 139273)) (lf 1450033) (lf 58829979607107) (lf 1153058409375531192)) (node (lf 252219172996677640) (lf 12282290327) (lf 5704933443) (lf 3309867)) (node (lf 106113677910173) (lf 68723570860061) (lf 6376087583) (lf 16912449541))) (node (node (node (lf 73735) (lf 128654940913716) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 369335856072785987) (lf 7584211051)) (node (lf 10134659219) (lf 132503030833321) (lf 5436448837) (lf 17249050873)) (node (lf 102815008792731) (lf 31339638497305) (lf 6376022087) (lf 3227973)) (node (lf 225203073663139875) (lf 103916399665309) (lf 14564335777) (lf 14227767303))) (node (node (node (lf 237585) (lf 119859250413626) (lf 237585) (lf 237585)) (lf 7315365933) (lf 117111747289283) (lf 1974385)) (node (lf 117108257235091) (lf 1482805) (lf 7449747535) (lf 3350935)) (node (lf 1286299) (lf 106115288703129) (lf 16711884953) (lf 3252619)) (node (lf 99517145063587) (lf 1564735) (lf 136355549880520) (lf 12214255633))) (node (node (node (lf 918828892453732484) (lf 136352864600136) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 113263053914246) (lf 9445818464107210014896)) (node (lf 3691241495) (lf 101167217803412) (lf 8781650092566125297862) (lf 3195157)) (node (lf 6375858207) (lf 34638576115739) (lf 1794205) (lf 12482723845)) (node (lf 100616656707747) (lf 106115691405471) (lf 130857655943338) (lf 16644186232)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 7121298999747529801888) (lf 132507057873069)) (node (lf 1187977) (lf 62126769446957) (lf 129206509478091) (lf 1024060)) (node (lf 6789122479188201341064) (lf 31339772813353) (lf 679955) (lf 3309873)) (node (lf 12953329823) (lf 68723839311917) (lf 778271) (lf 1187975))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 1613893) (lf 909419)) (node (lf 1220629) (lf 8855234388183685070992) (lf 13758980293) (lf 17249050817)) (node (lf 102815008776339) (lf 66524816023577) (lf 6308904982) (lf 3244363)) (node (lf 93469629776035) (lf 106115557138605) (lf 884804) (lf 15704580202))) (node (node (node (lf 368669) (lf 138550948364346) (lf 368669) (lf 368669)) (lf 15906218155) (lf 954875284611965060) (lf 62129655382064)) (node (lf 117108525703317) (lf 33538661834773) (lf 7449731143) (lf 3178765)) (node (lf 12684861589) (lf 136901614280857) (lf 52232909905947) (lf 1089543)) (node (lf 774711505958748292) (lf 35738356211743) (lf 1925227) (lf 12885426193))) (node (node (node (lf 647199) (lf 131955623329876) (lf 647199) (lf 647199)) (lf 7449468967) (lf 43985364631560) (lf 9445818463007429755056)) (node (lf 100615985488019) (lf 34638441930791) (lf 12396716465226540220432) (lf 3277079)) (node (lf 12819112095) (lf 105015911211163) (lf 16980336845) (lf 13422362629)) (node (lf 819750800901554310) (lf 105015911309471) (lf 62129722712109) (lf 98966247473176)))) (node (node (node (node (lf 172037) (lf 136350717116456) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 9445602264933327044768) (lf 139104396091565)) (node (lf 1543675923) (lf 91882494649641645491191824) (lf 129206509461699) (lf 16980484285)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 46734814781461) (lf 3277107)) (node (lf 12953329817) (lf 95507501207548606221221916) (lf 1827033) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 119858981978166) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 5704818755) (lf 909391)) (node (lf 29139004497941) (lf 3557187619) (lf 1712333) (lf 17248952513)) (node (lf 981871590655615122) (lf 101717107974297) (lf 14564368585) (lf 3342673)) (node (lf 29140078338083) (lf 139101174472861) (lf 901190) (lf 16644104312))) (node (node (node (lf 1286289) (lf 128655746220096) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 5302198343) (lf 132507192074449)) (node (lf 7822230220957683957892) (lf 270246767524986916) (lf 14966989007) (lf 3293453)) (node (lf 2214846491) (lf 136901614182553) (lf 50033282596890) (lf 10200743941)) (node (lf 30239321546787) (lf 4228341815) (lf 60480320782378) (lf 14227767313))) (node (node (node (lf 1302663) (lf 131956025983066) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 128107132035209) (lf 2031798)) (node (lf 1253401) (lf 279253966913945638) (lf 132505178595529) (lf 3244321)) (node (lf 12819095703) (lf 104466155389082) (lf 1745053) (lf 14630469637)) (node (lf 22542605918217) (lf 292768064666533936) (lf 68726792478797) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224618d8321104d 0x224441c832d1045 0x225619688389127 0xbba44bc0d90a59) (w 0x34c2964899839e 0x22761a3811e9137 0x1e244fc4330bcd 0x1d4c37248a18dca)) (q (w 0x228e00280790d8a 0x1a520f5c1e903d6 0x229e30188a5872a 0xdea454c3df0d4d) (w 0x186403748ab874a 0x1d4436b46198c36 0x14456c05d0d82 0x17b2458c0c5115f))) (q (q (w 0x1b0400248b38946 0x1b1e36386d88d83 0x22de37288b580ba 0x1ba45cc289036d) (w 0x17a42f782630976 0x22f62bb806e9177 0x22b600281c91159 0xc0245fc1e505fd)) (q (w 0x10fc2db48c181d6 0x231605b85229187 0x231e07780ed03d5 0x12ee25d825700dd) (w 0x232625182390031 0x176a465c28d0115 0x17cc2ee48cd8bf2 0x232e27588ca919f)))) (q (q (q (w 0x172468c50d0cf5 0x16ea469c6090c16 0xc5c17148d5888a 0xe2c16f48d78576) (w 0x1d3438648d9857a 0xeec350470d8df6 0x14d426c85be91b7 0x7c17148dd88ce)) (q (w 0x1d3c38248df8042 0x8c01085ba8e0b 0x238e23085be91c3 0x1ba472c6310d4d) (w 0xacc10e48e7877a 0x1e2475c35b11d3 0x1082476c6e50c82 0x162c35448ef8566))) (q (q (w 0x23ce1c2869691e3 0x7c47ac50b0a49 0xec41bd48f78046 0x23ee159841e91f3) (w 0x16e247ec3ab06f5 0x1d4c37c48ff8c06 0x1aa426c86a69203 0x24160c183fa9207)) (q (w 0x1a92483c61f00dd 0xa2404544cf899e 0x242e31885c09213 0x170a486c8f70ef5) (w 0x18c42df490f88c6 0x241e30e89069223 0x1a4a489c63f0d49 0x1b3c37649158c06))))) (q (q (q (q (w 0xe9417546cf80f2 0x245e15384168ddb 0x23ea477c34d11dd 0x13342674919869a) (w 0x246e3018694899f 0x1c9248ec4630b7d 0x1e41f486e90e9a 0x247e1ec86a88e4b)) (q (w 0x1e0a490c3d90d4d 0x18ac35249238bf2 0x19dc140866c924b 0x24a61598418924f) (w 0x16ca495c155120d 0x67c08f492d8a9a 0x15e445e492f86b2 0x24c635083bd117b))) (q (q (w 0x24c6498861f1179 0x189a499c4c308a9 0x24d6263806f0b06 0x241a1dfc3bf11cd) (w 0xefa473c6a10b0e 0x24de35a88e70b0a 0xf161e380690789 0xf1e21984b708a9)) (q (w 0xb8a25bc7510e65 0x1cce06181c7065e 0x49c247848d115d 0x8942ad8559024a) (w 0x11142db41258446 0x88e2fa8692824f 0x1a5a112c0c305c1 0x17e4349448d872a)))) (q (q (q (w 0x24e62318534891f 0x24ee1e783810839 0xde2360c6c30d81 0xb0436046c3879e) (w 0x24fe0618522927b 0x1b5c02e49418a16 0xaf41c182de8daf 0x7742e04943865a)) (q (w 0x251e1c18400928b 0x252610a81dd121d 0xb824a5c0c311e9 0x18dc490494d817e) (w 0x17742568490929f 0xaec18049518bbe 0x2556075830292a7 0x255e12582450809))) (q (q (w 0x1e24acc0eb0a71 0x1d4c36248b7916e 0x256e2f985b68d8b 0x19ea4aec3d905fd) (w 0x17e434a495f8586 0x258e22385b692c3 0x7942e149658bf6 0x25a622d847492cf)) (q (w 0x10824b5c4430b6d 0x18dc2e0496d8676 0x10741d587d492df 0xc024b8c3cf07be) (w 0x142c29149738586 0x25de31b85be92eb 0x1a92253c4a70acd 0x142c33d49798c5e)))))) (q (q (q (q (q (w 0x16e24bec2c312f7 0x18dc352497f8bf2 0x260e1a287d09303 0x16e24c2c3cf0d51) (w 0x142c29049878be6 0x262e22285209313 0x14da4c6c2990ca5 0x142c29b498f81d6)) (q (w 0x1f842c580e11323 0x26560e382e29327 0x16ea4cbc98b0fb9 0xe0434b4999838e) (w 0x46405b89749337 0x1fca4cec099012e 0x10841c083bb0d2e 0x1f4406187cd0676))) (q (q (w 0x26c04c898f12ea 0x162c4ce87c70a16 0x16862d087e11326 0x19ea4c9c50b1271) (w 0xe0c1b9499d8576 0x26860f485c0933f 0xe043eac37b0fa9 0x1aa434b83cf07a6)) (q (w 0x158c2d087f30fb2 0x1ec2ce859f0ada 0xb7a2cfc58b00fa 0x7942e045a1838e) (w 0x269631886a49347 0x14b24d3c1c70b71 0x3641b249a9886e 0xd9417749ab86c6)))) (q (q (q (w 0x26a605b89a8935b 0xb7a4d7c5f10d41 0xe2c34b49b18576 0x26d62f886929367) (w 0x19ca4dbc99b0839 0x1a94349862b0be2 0x1faa4dcc09d0136 0x15a42ce49bb922a)) (q (w 0x1ee2cf807d00f6 0xbb203ec9b50ce5 0x38429d459f9336 0x26fe30185b6937b) (w 0x129a4e0c4830fb9 0x16ea253c0150276 0xf7c35449c38372 0x271e3158672938b))) (q (q (w 0x50c094836f0cf5 0x51446949c992ea 0x26e434986970fd6 0x27243f0857d0fe6) (w 0x1b943a986f90db2 0x135c0b580a700f2 0x1aa429a853704f2 0x2343ac855b0d4a)) (q (w 0x1f9428985a70f26 0x1b96315891c8db3 0x1b62373c6e700f1 0x1a9a36cc7e50b1a) (w 0x14344c546f987a6 0xf3c1b787d491a7 0x19ec2ad86a90246 0x24e23eac58d0a26))))) (q (q (q (q (w 0x18ac35349b98a26 0x26ee35c89ba9393 0x1fcc34b83810fa9 0x144c33d49cb8fca) (w 0x25c24e7c2bb139b 0x107a4b8c09b0132 0x2641e789711306 0x1a743ea49718136)) (q (w 0x1f562be89ca8d3b 0x1f542c4869d0b65 0x17c03087e50db2 0x17e03d809d0132) (w 0x14a2030c44508e5 0x18ac2f4469d888a 0x1f5649d86a68db3 0x24ee15d831b0601))) (q (q (w 0x244246bc1c711ad 0x152c4cb498388c6 0x1f8428589bb0b66 0x1fcc03d809d0132) (w 0x116423189c0932f 0x170a4ddc09d012e 0x15a44cb49c183ba 0x265e02f856d00be)) (q (w 0x1824e5c56d00bd 0xaf416f49d188c6 0x1ba43a686f693a7 0x1b8a4eac07901e2) (w 0xaf433d46e38ea2 0xaf415d883693af 0x242601d890893b3 0x276e428838510bd)))) (q (q (q (w 0xbbc175815701b9 0x16042c1806e93bb 0x161c2c2806e93bf 0x278e2cb86a893c3) (w 0x3ac29d49e587ce 0x27a6231853a93cf 0x1a9c4f5c3d31071 0xf7c1b949ed9152)) (q (w 0x1b431149ef8586 0x17c42f446218c42 0xde40a688ba8c47 0x23242b3414d86fe) (w 0x3de09c80f706fe 0x232635f85070ce9 0x21da4f8c51310e5 0xea406f49f38c06))) (q (q (w 0xe0434a49f5874a 0xb54376882a93ef 0x19ec2dc86950372 0x244443d852f0c06) (w 0x18c41a086a50d6e 0x8dc250808a85ab 0x3e4059837f0ace 0x27e4111887493f3)) (q (w 0x21da111c7b10fc2 0x48216ac2d50d7e 0x67c2a6841b13ea 0xd043be80f3008e) (w 0x23f443d49f585aa 0x1ec407c82230166 0x21d411088ce8447 0x88c0bc80f706fe))))))) (q (q (q (q (q (q (w 0x1a942c5858d10e6 0x3de31887b10efa 0x27d4111c91d10cd 0x3e207bc63101ee) (w 0x85c02381db0026 0x21ca47ec5cb043a 0x219c4f4858d0ad6 0xe941d3806f11fa)) (q (w 0x107c20c817502a6 0x1df407b88770566 0x3841a087b10fc2 0x232207bc2d5061e) (w 0x18ac16ac2b30b96 0x77448585c110ee 0x23f61a080f70622 0x77447e890f10cd))) (q (q (w 0x3de1a080f70622 0x23f60cb81390309 0x1a5414783810831 0xde24fac6030ca6) (w 0x26bc32949f98472 0x21ec1d58419051e 0x21ea4d7c63113ea 0x27ee35b89f5922a)) (q (w 0xde24fec25306f1 0x1af433f49ff836a 0x6cc0ed4a0181ee 0x2c40a580de9407) (w 0x17342a8868e940b 0x28261d586a0940f 0x1a3a505c0f70cfd 0x283650085cd0a96)))) (q (q (q (w 0x19fa396c7530e59 0xde2506c0f7141a 0x9ac17f4a0f846e 0x1d3c3974a1184da) (w 0x17436387128e5f 0x27d443b46c78536 0x28341ad8a0a93eb 0x1b1636280049417)) (q (w 0x17c4309869310f5 0x21dc15985cb0cde 0x18ac31b863110ea 0x284e0ce841c941b) (w 0xaec07583190605 0x17244c18876942b 0x219a50bca0b10ce 0x19d250cca0b1306))) (q (q (w 0x19da260c66f0982 0x16a43474a1b8b5e 0x21dc159841f06b6 0xd6c35e8a171432) (w 0x28762fa8694942f 0x287e2c685130a69 0x1b7e02e87410dbd 0xbde35382f71215)) (q (w 0x8f2510c39d0d2d 0x1b8c03c4a2384ae 0x26be50089ae8dc7 0x19cc10a862b1289) (w 0x1a5416f85f10372 0x12c15d831b0a0a 0x67c415887b00de 0xe941d583a9074e))))) (q (q (q (q (w 0xacc20c841f0702 0x1f843be89af10ee 0x285c43c8a0b0f62 0x251650080f7107a) (w 0x1a824d7c23506f1 0x185c0374a178c32 0x8d40374a258c2a 0x289433983790a0a)) (q (w 0x10740ce863710ea 0xacc50087e10efa 0x289e3158a1910ee 0x1bc2f885050ce5) (w 0xe041d483a70d2a 0x28043f0877d144e 0x18ac50c88770566 0x107449586a0944f))) (q (q (w 0x289c495c87b0756 0xacc50087e10efa 0x422513ca1910ee 0xbf423081eb0172) (w 0x19ec2e085bf0856 0xaec3ef877b0f5e 0xf9c500841d030e 0x21dc1598a270d4e)) (q (w 0x20041a6882b1432 0x219c4a2831306b2 0x266c07b883d1416 0x286443b82b31256) (w 0x2e650087e10efa 0x21ca07bc17d06f5 0x11c09042fd8b1a 0x24ae18c88c08857)))) (q (q (q (w 0x13ba4a2c2350bd9 0x11c2444a018942 0x19bc27086769417 0x13b426f86749433) (w 0x28a60ce8420944f 0x289443a4a2b8752 0x1df431586370ce6 0xf3c51586a70fc2)) (q (w 0xfbc04585010566 0x1ec43f080b907da 0x5b407181ea9457 0x1aa417f83010876) (w 0x19cc43385f10b6e 0x1dec3d7862b141a 0x1a9c15d82b30fbe 0x27ee4fd887681c7))) (q (q (w 0x1a9a506c91510ed 0x186c43a8a2d8c5e 0x21ec1d586a113be 0x1f841e7877d141a) (w 0x27ee4fd88770172 0x11c08f4a0d8d7e 0x27ec5068a2a945f 0xf3c28080e2941b)) (q (w 0xfb41f7808b0992 0xc4c4fd87b10fc2 0x20f41ac88010816 0x28341a6882b07d6) (w 0xac1e340b98172 0xf1e0138a0481c7 0x7620eac02903a9 0xa40eb41d98052)))))) (q (q (q (q (q (w 0x76e01481da83af 0x114a205c02b08ad 0xac22a44538056 0x7ce01d81f288ab) (w 0xae20fbc03b03ed 0xe407e42b98136 0x7d601d81f481fb 0x3e207dc03901f5)) (q (w 0xf446540f98072 0x12e01b804a88af 0x682024c0370091 0x26c15a41a18132) (w 0xade04d82b6856b 0x37206fc02701bd 0x27428440dd804e 0x13601b804c8993))) (q (q (w 0x11aa236c03d08d9 0xf4237446b807a 0x1426015893288df 0x2822465c3510dd9) (w 0x94c50149338d62 0x31e00f80c693f7 0x13da022c01d0089 0x7402044f7812a)) (q (w 0x7600e80428083 0x1122021c09509e9 0xcc0f644498046 0x3c601880f083db) (w 0xa6a0e5c0210395 0x7c065429b8126 0x32600f80c88197 0xa820c6c0910319)))) (q (q (q (w 0x24c14e42a18126 0xa7e049829e853b 0x247227ac35f140d 0x1ad4498462d8c5a) (w 0x7ae01981ea9263 0x12463c031118d 0x1b2c00246c98d92 0x1636680048d97)) (q (w 0x172366c6dd00b9 0x1b8402e46db8db6 0x1b76374807880bb 0xb3203cc6eb00f1) (w 0x1c6416646e18e3a 0x1bae38d82cc8dd3 0x1c22166c71f0599 0x1d4437447098ea2))) (q (q (w 0x1bbe3a986ee8dd3 0x1cd2385c7530e15 0x1d4c3a247198ea6 0x1bae3a986ea8e37) (w 0x1bc236ac74f0da9 0x1d3c37a46f18e9e 0x1c0e3a787028deb 0x1b82364c74f0d91)) (q (w 0x1d3436546e18e9e 0x1b363a686cc8d97 0x1ce236ec74d0db9 0x1d0403c471d8e82) (w 0x16394800480f3 0x6202ec72900b9 0x20c00c40398072 0x1c7e3aa80188107))))) (q (q (q (q (w 0x62016c02d0031 0xec00c4037806e 0xf601e80188077 0x6203fc07f0031) (w 0x1e5400c40818102 0x1cd63cb80188e53 0x6239cc7b30031 0x1e7400c47418f4a)) (q (w 0x1d363cc80188e8b 0x623a7c79f0031 0x1edc00c47518f5a 0x1d563df80188ea7) (w 0x623cac7c30031 0x1ea400c47978f42 0x1e763d880188f33 0x22a00cc7bb0031))) (q (q (w 0x3c045400d801a 0x46008808a801f 0x102022c02f0089 0xbc00e4041805e) (w 0xbe0478044803b 0x72020c08f0081 0x94025401d811e 0x1260128048808b)) (q (w 0x27ea025c0250099 0x6c38f404d8052 0xb63ab802c8117 0x1ca201bc025006d) (w 0x1d7439a471f8eb6 0x1cd63c087388e53 0x1d1239cc7710e81 0x1d843a647418eca)))) (q (q (q (w 0x1d363b4874e8e8b 0x1d4a3a7c7790ea1 0x1e343aa47518f0a 0x1d563c887948ea7) (w 0x1e623aec76d0f2d 0x1df43ce47818eea 0x663c480188f23 0x22fa3cac1c50b71)) (q (w 0x1e5e16183d1063a 0x17ba0eac25303a9 0x10d23ccc5e704ae 0xca42d0479d8946) (w 0x97c0eb45a1857a 0x34c3cfc2ef05da 0x15d43cc806e8f43 0x71c46c45618ac2))) (q (q (w 0x7560d981d48f4b 0x1ea62f387990c51 0x17a23d0c0130f41 0x15c42b047ad84a2) (w 0x3ac41f456180f6 0x25c02547b19006 0x197433185e68097 0xa401382ee8cbb)) (q (w 0x180c2fc88848f67 0x212448f88368f6f 0x1efe2fc85b68f77 0x1f0e35489c513d5) (w 0x23661e983df1071 0x8ea3ddc7c30f75 0x22427285ef0f32 0x27ae51285e68f87)))))))) (q (q (q (q (q (q (q (w 0x27ee11c8a250bd1 0x280e19c803f0415 0xbb2502c5f91081 0x532503c0db0772) (w 0x13a42444a098472 0x8bc2f54a0d89be 0x28ae16182fe8bd7 0x203a2d0c3830b41)) (q (w 0x208a518c80d0636 0x28c651883250662 0x28ce4098331104d 0x28cc19a832d1019) (w 0x28d606189949467 0x25ea51bc9cd10e5 0x14344eb4a39857a 0x28f622385209477))) (q (q (w 0x20f251fc67d107d 0x28e451b4a418cfa 0x19f44114a37857a 0x29162fe87949487) (w 0x1cd2523c1250bb9 0x1f94008800d001e 0x18641df86a08fcb 0x16162c385851493)) (q (w 0x22da2c3c32f13a5 0x1a3a525c3e307c2 0x4941b84a4d86ba 0x293e14c8654824b) (w 0xb7a528c1e512dd 0x29561c38a538386 0x295e0f181e11145 0xb8a52cc5190cf5)))) (q (q (q (w 0x71c4d4c5bb1352 0x29761f186a894b7 0x1d2a52fc3d30d51 0x22d2530c61100ba) (w 0x298e2dd88a10966 0x29960e389a71226 0x296433d851b0d91 0x29a652f882694cf)) (q (w 0x29ae28785110d81 0x16ea536c50d127d 0x29be171851f8a3e 0x295619882bd14a9) (w 0x2922538c63d0d4d 0x211a524c5770af2 0x71c4e94a738cfa 0x298a53bc38114eb))) (q (q (w 0x298e0e389a70c82 0x11e253cc5fb0bb9 0x3401d4a7b807e 0x3141704a7d8022) (w 0x2a0615e838914ff 0x8a2541c2330bd1 0x1482386c12b0e1a 0x148a21ec50f087a)) (q (w 0x275a542c511017a 0x29be15e81c714de 0x14a453584470dad 0x9dc1024a878a46) (w 0x24c1054a8984de 0x741034a8b811e 0x1b6c36086d503c2 0x2a3606280bd0dae))))) (q (q (q (q (w 0x8ea539c3df14e5 0x10f436b41b5836a 0x2a3e37186e70d92 0x2a4628785110d89) (w 0x1b12549c7191141 0x30405d86d7087a 0x2a5e5488520952b 0x20c254cc44508e9)) (q (w 0x111c45b4a9b8c62 0x2a7e2ca8912953b 0x29d2550c4d70a69 0x19f43e74aa38662) (w 0x27c28b8536954b 0x14d405580f0954f 0x3c3a94aa98a76 0x2ab600787409557))) (q (q (w 0x4aa557c9010255 0x1d32053c165014e 0x1f340068011001e 0x59622084788257) (w 0xe343e6c60f0d29 0x2ace30787949563 0x2ad61f183e11141 0x2ade06182bd1329)) (q (w 0x253615e83891299 0x1a9a55cc1bb05c5 0x1b1455a4abb94c6 0x2afe33e88d8957b) (w 0x2232560c63110c1 0x142c29a4ac3934a 0x2b1e33e8842958b 0x246a564c32f0f49)))) (q (q (q (w 0x145429a4acb8716 0x2b3e55f86a8959b 0x1122568c32f0449 0x116c5664ad38e5e) (w 0x2b562318472959b 0x170256bc38b1545 0x182c34a4ad983c2 0x1b6a1c6c38d15b7)) (q (w 0xe3c34b4add8e5e 0x1b5c304869295bf 0x18d43534ae195be 0x28e42b4887a95c7) (w 0x216a572c58d1106 0xca443145a18b42 0x11042904ae78662 0x269452f886095d3))) (q (q (w 0x2bb64bd885a95d7 0x144c43b857310fd 0x223415e867b0a16 0x9ac14f4aef934a) (w 0x292a578c20b040e 0x15b44394af3895e 0xaf42c6897b0afa 0x26404e85b295eb)) (q (w 0x2be61de89de95ef 0x2bd45724afb942e 0x15f43be4ae595de 0x1ee03d8af695df) (w 0x235257ac44108e5 0xd0c20d4af7838e 0x71c5454afd833e 0x2c064bd877c95ff)))))) (q (q (q (q (q (w 0x1952581c3e115c5 0x1942582c0950126 0x2bea583c62f0be6 0x30c34e4afb8b06) (w 0x2c2e0e389869613 0x2a62586c6370d4d 0x2b5c4454a99807e 0x2b1a587cae51596)) (q (w 0x2c4656587a5062e 0x195a589c6311609 0x2540498b158c06 0x2b945888b0e962f) (w 0x2c46565881c961f 0xdc40d382410451 0x2b945878b108453 0x15f42b488828483))) (q (q (w 0xf8c1c48a6495cb 0x1eba532c38707c2 0x237a588c7c10afa 0xaf45888a650662) (w 0x2c46158867294cb 0x219440586bf15f9 0x299453a4b19908e 0x24dc3eb4a658662)) (q (w 0x1d6c04687f10fbe 0x29961e9824114ca 0x16ea4d4c2bd1351 0x164452585b90966) (w 0xcc40e389a89637 0x15b458d88729353 0x1f7c1c48387038e 0x29d443d877b0f5e)))) (q (q (q (w 0xe1e1988a651352 0x223c43c893710c5 0x9041c3878d0fde 0x14342ad438787a6) (w 0x26a628f867a8f5f 0x2c6e0e38a6585c6 0x29da537c33114dd 0x56c1e54a778662)) (q (w 0xd0c20f8b1d84b6 0x1ccc4044b1f833e 0x1cce42286b315fa 0x1fbc447886315f2) (w 0xaf41c38a6f0f1a 0xf4c1ef83cf0482 0x107415889de870f 0x15b402f877d15f3))) (q (q (w 0x1acc1e7857d0b52 0x1f64473885a95fb 0x1acc1e98afd0eea 0x2be62d48af891cf) (w 0x2202473ca6f11cd 0x21e257ec573139a 0x239c4318afd0e66 0xf4c1ef83cf057a)) (q (w 0x11d42678af28e67 0x21c401f846308ee 0x1e3c3f887c10a7e 0x239c537887a91cf) (w 0x2c641988a55129a 0xf7c1e78733111e 0x1644352473387a6 0x23c23c87da94df))))) (q (q (q (q (w 0xcbc53a4af3812a 0x220257ec5431012 0x1fbc3c6893111a2 0x29dc4318afd10f2) (w 0x1fbe1c083d3057a 0x150c405894d11cd 0x2af2473ca550662 0x264429c859508b6)) (q (w 0x21c408b850b01c2 0x15340cf83430096 0x21ec11280bd1016 0xb840dd80b711ce) (w 0x2194447833105be 0x1f043f8878f108e 0xe1c39983810fde 0xf4c1ef8241057a))) (q (q (w 0x116e2be8a40870f 0x28fa399c5411481 0x19f43b6893111a2 0x1ae403d83df057a) (w 0x1ae457c47ef957e 0x1d84584877891cf 0x1ae41e7897111ce 0x2162473c54b0a9e)) (q (w 0x152c47387fd1612 0xf7c22d87ef0a9e 0x1ec49b445b87a6 0x2bbc5208abf0d72) (w 0x1cce1ef873307be 0xe045688af70ffd 0x1ccc3f7854b0a9e 0xe1c53982bd08b6)))) (q (q (q (w 0x67c40443878482 0x116e18983310836 0x29d2399cac9070d 0xe2c1e7873308b6) (w 0x116e12086bf070e 0xe2c22d8ae714e9 0x2a8c404445b870e 0x239e2c889128fdf)) (q (w 0x1fba4b8c19f0241 0x2a8c4228733163e 0x1afc1c583df079e 0xe1c348845b078a) (w 0xe21c3c24106ce 0xc0a1e2c00f0022 0x228222dc30104ea 0x1fbe26a873382de))) (q (q (w 0x7aa51fc34f0dd9 0x22d43f74a4181ce 0xafc33d4a73806a 0x1f361cd87cc94eb) (w 0x288a456c1c11159 0x29de1bd837d050a 0x9c613881ab044d 0x2af61bd825506fd)) (q (w 0xdec1bf82550799 0x2b260a7837c957f 0x2b460e3839505bd 0x122257cc43108dd) (w 0x30c2924afd8a0e 0xf041e1806e9613 0x119423388a28787 0x2c7e2e3848a9633))))))) (q (q (q (q (q (q (w 0xbc2590c46312b1 0x1a43134b238702 0x3641764b2580d6 0x2ca60e485b8964f) (w 0x183c595c3970d31 0x2cbe285898e965b 0x2cc6223843f115d 0x3a452b4b33818a)) (q (w 0x7943a04b358b86 0x2ce62c6891e966f 0x86c10f827d0571 0x2cee03280250052) (w 0x9401482b3043d 0x299e5338490967b 0x17a259fc5730f21 0x29cc2df4b41846e))) (q (q (w 0x18ac35386a507ca 0xb7a5a1c75b0036 0x22825a2c1c90722 0x5244ba4b4787ce) (w 0x10040a389749693 0x12bc4c44b4b9692 0x2d3e2868522969b 0xada112c3330449)) (q (w 0xe941bc4b518502 0xa41dd82f096a7 0x1c841cf4b55804e 0x17c434c439f8d9a) (w 0x2d66212849096af 0x9c014899b05e1 0x2d764d9874c96b7 0x2c004800716b6)))) (q (q (q (w 0x153c4b84b5f8ee2 0x9c012897096c3 0x2d8e306869292e3 0x25c25b2c50b15dd) (w 0x2d9433d4b6786ba 0x1db43b882c316cb 0x240058b5f0eaa 0x1ad44944b5f800e)) (q (w 0xe8436687209253 0xf3c091837a8e43 0x2d943aa41238ab6 0xaec0058009000e) (w 0x9cc1154b658eda 0x1b040f481af05fe 0x29416e85bb0876 0x1c2415d87570036))) (q (q (w 0xc0422d8b46835f 0x118422e86c10156 0x11cc3ad87570036 0x6bc17181c10b6a) (w 0x2d0c33984f10cf6 0x18342fc86d7116a 0x1a4c3e6839d0be2 0xaec3ad801b0d2e)) (q (w 0x245400c40ab8636 0x2c0048007035f 0x232414581f683d3 0x2ac3a785cb0432) (w 0xa40f482b30d7e 0x940058009000e 0x2d945af83670eda 0x7a61ac89708157))))) (q (q (q (q (w 0x19ea115c39b15b5 0xb8c4d480c9014a 0x1a4c30686db0de2 0xaec16f839d0eb6) (w 0xe6e18d87cd0036 0xe6a230c0a10251 0x5b4354439b838e 0x1c261f3816d8602)) (q (w 0x11245018a11053d 0x269c2dd8603084e 0x1cbc1cd80c3133a 0x2d8c45a86db0e26) (w 0x1f3417182df073a 0xaec1fe875b0036 0x1a821cdc1c70636 0x1b7c30287890d6a))) (q (q (w 0x17c412783a10e46 0x1d541fe875b0036 0x52400380090016 0xaec17182df134e) (w 0x11221d0c1c70636 0x1cac368801d0186 0x1d541d583a08e57 0x2c00480070736)) (q (w 0x133c021439b86ce 0x18ee31d86e28743 0x1c055839b0e81 0x2d7c3b6800b0012) (w 0x1da41d282f08157 0x2d7c01380290156 0xe6e06188d68157 0xd6c397c5c91679)))) (q (q (q (w 0x24543c4839b0eca 0x2ac3c688cb0e9a 0x1c005802916be 0x1a3a1cdc76d0012) (w 0x6bc46bc6bb0b8e 0x2c00480070aa2 0x153c5b3497186ba 0x1cbc4df80189353)) (q (w 0x1de42228af70eca 0xe6c3b0835d12e2 0x2ac3c688cb0e9a 0x1c005802916be) (w 0x1504296439b8012 0xe6c3c8802b004e 0x1c00580ab0f1a 0x25043a2439b8012))) (q (q (w 0x1d5457789a90e5f 0x1e34465874d0736 0x1c0148b5f0156 0x1d52055c00b0012) (w 0x242be839b891a 0x25c63ba80070016 0x25043be49a98156 0x1b143f749bf9352)) (q (w 0x2d0e1ec88c095b7 0x4840bac17501f9 0x9c0128007023a 0xf441bd8738968f) (w 0x3f40bc830102fe 0x2c004800701c2 0xaec0558775062a 0x182434c4b5f8eda)))))) (q (q (q (q (q (w 0x1b8c45a8711053a 0xf541eb88dd1142 0x61c200840512ae 0xb7c0628b5f0232) (w 0x1d541e6839505c2 0x2c004801b000e 0x1940318027004a 0xaec167875b0eae)) (q (w 0x1df428589bf0ec2 0x1dd43b683151352 0x15b409f49578156 0xdf25b3c37b16cb) (w 0x1c1fd828516ca 0x1c5b380ab00c6 0x26fc3b0819500c6 0xe041ec840096cb))) (q (q (w 0x2ac3ba831516ca 0x251a5b2c1870eda 0x1ce24a3c31507a2 0x1c0c3894716ca) (w 0x1dd43b6800b0012 0x69458c41878156 0xe0417082df017a 0x116c181853902ba)) (q (w 0x46407080fd16be 0x6c0038957030e 0x1d6c3ab8027004a 0xaec0558775062a) (w 0x142c3b689bf0ec2 0xd8c0fc89a90efa 0x2ac4df8761168e 0x2d340b2415d859e)))) (q (q (q (w 0x10e44c44165916a 0x6fc0208164830f 0x6c0c386c50376 0xb7c05e875b0eae) (w 0xb742dd416585c2 0xe4445a84410a4a 0x142c3ad801b02ca 0x61e1c98a7e82cb)) (q (w 0x1b141c881bf05bd 0x11cc22084390db6 0x14d429c84cd01da 0x1b4436a86e308be) (w 0x1d6c3ab801b02ca 0x15340c387790a16 0x1df44df876102ba 0x1db418a82bb1352))) (q (q (w 0x1820ddc0ab0eea 0x228422f8535099a 0x142c3ad87570376 0x1d840ae854d0ef2) (w 0x1864d4877d137e 0xaec18a83d702d9 0x1bfc36a816482db 0x2844201818d0dfa)) (q (w 0x61c0b6806107aa 0xc540ae854d0ef2 0x1d8415d80ab0eea 0x26a43be876d137e) (w 0xaec18a88be80c3 0x153c5a3835f0e82 0x1c4df876100c2 0x1db41ec800b0012))))) (q (q (q (q (w 0xfea030c0ab0eea 0xa0c2f4415d851a 0x5b611b837e82cb 0x6ee15d81e50605) (w 0xffa0dfc5330b85 0xe445294363848a 0x10e6075874487ab 0x111c2dd81bd152d)) (q (w 0x170426b88a1116a 0x1d6c3ab801b0b86 0x1da418987b28883 0x14b4580445b80c2) (w 0xbc222fc02b004e 0x1da4013802913ee 0xc12239c60300c2 0xbc226bc74501d6))) (q (q (w 0x9c01486ff8762 0x11ce2398754928f 0x251c4abc6970ea9 0x117c16189a98e72) (w 0x1db400380090016 0x9c01482f10702 0xbba22fc0610ed2 0x1da401380290d12)) (q (w 0x1d52344c45f00c2 0x1843b4894716b6 0x2ac3ba83d10e72 0x1c00580090eda) (w 0x1d941a98438937f 0xb0c18083ff0532 0xbbc17887710702 0x1da40138029128e)))) (q (q (q (w 0x26fc3b6845b00c2 0x2400380ab0eea 0x2400384730016 0xa459144398016) (w 0x11ce0308769004e 0x1b6c17f81a50d91 0x19e4288850f0a3e 0x11142948521028e)) (q (w 0x10043ad87570036 0x116c4df876d08e6 0x1d8228fc0ab0eea 0x2ac3ba818b0a86) (w 0x150c1b249f788be 0x2ac135829d03f2 0xbbc21c868908be 0x9c01480610ed2))) (q (q (w 0x6c4fb88b50e26 0x251c3aa43658eb6 0x1da451589a893ef 0x1c22d89bf00c2) (w 0x26a63b6800b0012 0xffc28f83650f21 0x1dd422d89bf0802 0x1c23989a90156)) (q (w 0xc021b2c00b0012 0xd4c16187450206 0x251c3b282ef0ee2 0x183423c87550402) (w 0x26a41b284430962 0x1843b480270052 0x11cc1ff82490802 0x1db40058009000e))))))))) (q (q (q (q (q (q (q (q (w 0x116c0558775137e 0x132e26584f68207 0x28ac39c869513ed 0x116c4df80610ed2) (w 0x1db40058009000e 0xffc12285b88a3f 0x116c0558775137e 0xd924a3c4730206)) (q (w 0x40e081894712d6 0x9401485cb0431 0xa42a389ac86cb 0x1843b480ab004e) (w 0x2cda344c68908be 0x1e2428f81dd06ca 0x11cc1ff828f0872 0x2ac3ba89bf0eda))) (q (q (w 0x24081874f08b6 0x19ea28fc00b000e 0x1dd24a3c2c70a22 0x116c4df80ab1696) (w 0xb1c076830092d7 0x26a64df876d08b6 0x14e426a81df151d 0x3ac0c4898f060a)) (q (w 0x1dd43ad87570036 0x26fc3b6845b0156 0x15343b0498f8a16 0xa443be896b131e) (w 0x147c12487410d12 0x40c3a789a907fe 0x1c22f84730802 0x116c4df800b0012)))) (q (q (q (w 0x135a22fc0ab0eea 0xd9410f81dd06a6 0x40c3a7845f0b96 0xa423983ff051e) (w 0x1da40558775004a 0x26fc3b6845b00c2 0x2400384390f12 0x69416f40618016)) (q (w 0x5bc39240ab835a 0xeac4e987708207 0xb0433d43658702 0x116e13f82b88873) (w 0x5860b081630d51 0xcb422fc2ef0ed1 0x142c29c44738eea 0x1c5aa895689af))) (q (q (w 0x147e1c0800b0012 0x1d541d58a390ee1 0x1c28f874d1336 0x148a28fc00b0012) (w 0x1d344bd867905a6 0x2c014802705d2 0x1a261898009000e 0xc443b4c1dd1215)) (q (w 0x147c344476d80c2 0xc4c013802908e6 0x128432185e688e7 0x11cc33e878c8a3f) (w 0x19f4030447380c2 0x7a62a181e88d13 0x1d823c6c9c10435 0xcc43b2833303d2))))) (q (q (q (q (w 0x1d4c18987b30e9a 0x2423987910d12 0x25220f4c0070016 0x1dd2239c7790566) (w 0x1ecc3a681e9065a 0x1c18986890ea6 0xe6a0f4c00b0012 0x1634354439b95de)) (q (w 0x25261ee88b68ec3 0x2c3d9848d0e99 0x15f43aa8009000e 0x2c00380090eea) (w 0x116c3b4821492d7 0x193c03280250052 0x1da6187806088b7 0x1954278854d0905))) (q (q (w 0x214318846f01f2 0x85414782b90112 0x173c22d876d0ed2 0x19401580250052) (w 0x193c00580070d12 0x3e6344864f0ba2 0xb8c1ea80c31519 0x71c3ad87570036)) (q (w 0x2a34124820a8573 0x1d5c00d80c30e56 0x10fc22381c70eb6 0xe441c986da88b7) (w 0x1b04364845b05ce 0x10fc15c82c1057e 0x2bdc4d385bb088e 0x1d6c3ab801b038e)))) (q (q (q (w 0x1b0402089688573 0x6c45a86d70da6 0x10222dc75b0eae 0x11e436085cf8da2) (w 0x31422d84b1087a 0x70429480bd0186 0x11142db88d5049a 0xae43b285cb0ef2)) (q (w 0x1d5c00d80f90f12 0x7a44b5877d0eea 0x3e6013802908be 0x121221ec58d0a6d) (w 0x1164231874f0a0e 0x3e401580250b7e 0x116e0058009000e 0x19b426d856d0949))) (q (q (w 0x1acc00580f900ce 0x18dc3a886130bce 0x1ecc1e6845b0c56 0x24003806500c6) (w 0x27443bc40638016 0x1d92032c4f10a0e 0xa457b84630f1a 0x25ac3be80f9004a)) (q (w 0x122c2a6872e80cf 0x9403280670e9e 0x3e44b5877d0056 0xa401382e90e9a) (w 0x18c00480070016 0x1d3c278848480c7 0x24442318a4f08b2 0x2c00480070c62)))))) (q (q (q (q (q (w 0x2cec3a0802b004a 0x1dd407c80630032 0xae0058009000e 0x6c16082bf0d81) (w 0x10ec2dd40638eae 0x19e147867080cb 0x1d5207cc5130879 0x3e439a85731366)) (q (w 0xba60058009000e 0x1a9a0b2c28b02c9 0x1c5c14f826f04da 0x1f3451082050dbe) (w 0x1d6c00d81c716c6 0x5960b281f2887b 0x1e1222dc5cb1679 0x240ee816512de))) (q (q (w 0x165c28b8a5682cb 0x6c29c853b0a2a 0x1a9222fc75b0eae 0x117c2de86a70206) (w 0xbd43ad875703c6 0x7a43d2802b07fa 0x2c3d9874d00c2 0x10f2081c009000e)) (q (w 0xff40f48103122a 0x2a7c3d9874d0056 0x40e00580070012 0x94014845b08e5) (w 0x3840b28310804b 0x1d044d381030be2 0xac48a8789004a 0x2403087b30e9a)))) (q (q (q (w 0x1a82081c00b000e 0x71c4d385f106ca 0xd962b6873482cb 0x643b680e101f2) (w 0x1d540b28765004a 0x1d3401581e90206 0x2c00380090f66 0x245435b8754804b)) (q (w 0x2c00380090056 0x1afc3c44103804a 0x9601580250206 0x142c29882e90f21) (w 0x1dc415e86a90cf6 0x1d3401283cf07d6 0x24003802b0f66 0x2aea012c0610016))) (q (q (w 0x6c1c3894d14aa 0x1d043a6875b0eae 0x2c00480070ea6 0xe7405f82e68057) (w 0x6c53186110207 0x18dc0e385bb0966 0x1d5c32088a10e36 0x30c59f41658eb6)) (q (w 0x93c3e682e70eaa 0xba60058009000e 0x1c920b2c63102c9 0x5942e086a703c6) (w 0x1d6c3ab802b05d2 0x269c0e3806105ea 0x24003874d0e82 0x165c39a802b8016))))) (q (q (q (q (w 0x1d141fe85950b1a 0xcec0f483410686 0x1c0128061068a 0x2b720b2c00b0012) (w 0x4242328449017e 0x5844f4853b1322 0x6c01582e901d2 0x5942dd84b30eb6)) (q (w 0x71c0f489a7153e 0xd0c3a283410e82 0xd141fe833b0e9a 0x24003802500c2) (w 0x39458c402b8016 0x29d429a80bf81d2 0xac39a851301f2 0x59435486a504f2))) (q (q (w 0x1d143ad87570036 0x18419d874d0686 0x2c0048007004a 0x5961cc86968057) (w 0x1102174c4631531 0x81c10481c50522 0x3a4072818b14ae 0x1d5c00d810b021e)) (q (w 0x142c292843f0eb6 0x12b42ec8494887b 0x10fc21787190b6e 0x3940f18a571142) (w 0x14e42e185bf01d2 0x23743ad87570036 0x2c00480070e82 0x6c05f445b8a16)))) (q (q (q (w 0x25d205fc75b0eae 0x6c58c845f8176 0x78c0f0875b0eae 0x434100840288e7) (w 0x2644239818902de 0x7a40f181e1017e 0x1c3a0802b0eea 0x80622d800b0012)) (q (w 0xa441018a9d0b75 0x1d6c3ab801b052a 0x9e40de8b188407 0x2ec1018403040a) (w 0x6c084810d0182 0x1dd40f4875b0eae 0x2400387410056 0x71410244738016))) (q (q (w 0x19042204531852a 0x26442cb84730316 0x170422d850b11ba 0x15543a282010a62) (w 0x2c00480070e82 0x11060f4802b0eea 0x6f4103810112e9 0x17042208641017e)) (q (w 0x7a43a2845b0402 0x2c00480070e82 0xae43a640bf8aaa 0x1df405f8201867e) (w 0x940f480610ad2 0x1c3a0802b0eea 0x18205fc00b0012 0x1dd401281e90402))))))) (q (q (q (q (q (q (w 0x2400387410056 0x163c4c842018016 0x81408082030573 0xae2080c0c1040e) (w 0x117c52b420381d2 0x23743ad87570036 0x2c00480070e82 0x25d215cc2030a26)) (q (w 0x7a446e82b90202 0x1d14289802b0eea 0x1d042dd843f0402 0x4060058009000e) (w 0x22843718a950879 0x1d5c00d81e303fe 0xae60de81c50eb6 0x9e410481070805))) (q (q (w 0x6c05d8b190522 0x17044ba875b0eae 0x237410182b90b86 0x8043a28101037a) (w 0x1d04015877503d2 0x144c0058009000e 0xe042be89568203 0x1c013802905e2)) (q (w 0x1d32013c00b0012 0x4043c880270736 0x2400380bf0e6a 0x9e01587750016) (w 0xcf43a6802b12e1 0x1c0308025004e 0xb9a014c00b0012 0x43a05fc3910392)))) (q (q (q (w 0x1b4436b802f0316 0x111c222843f00c6 0x1d6c00d86790a4a 0x704543402f8186) (w 0x61c3ad87570036 0x7e406180bf005e 0x1d14014877d03d2 0x1d340158775068e)) (q (w 0x1840128027067a 0xb8c003800b0012 0x1df406180bf005e 0xcf43a2874d0052) (w 0x1dd401381f9068e 0x2c00480070056 0x1e01281e900c2 0x235a004c5c90d1d))) (q (q (w 0xd04188400b8a96 0x70415f82e28037 0x9e0de88ae804b 0x1adc57d4029838a) (w 0x14dc0b181088057 0x2a242e0402f81d2 0x92445a406183c6 0x18e52b88a1040a)) (q (w 0x9e2dc8795004d 0xa4013806100c5 0x18e24a842e804f 0x108c0d6827515b5) (w 0x1a9435385bf0b82 0x10fc45641018146 0xf7435541c5888e 0x1b0c35341e98b2e))))) (q (q (q (q (w 0x80600380811446 0xbb2015c0070055 0xd540eb420382b2 0x564148c2ed05e2) (w 0x1ca430d89de8573 0x1cec533439b800e 0x1ce436786e706da 0x69c139842502de)) (q (w 0x1a9c10084cf095e 0x16e446785db12f2 0x6431786510b6e 0x1c7c0458583120e) (w 0x1d442f88729005a 0x69e003869f0736 0x26c2100c4cd0e65 0x53c09f42738636))) (q (q (w 0x5460a8841c8737 0x1a9221ec61f0d41 0x69c35044418b1a 0x98417541a78776) (w 0x116e35084c70c4a 0x114a0d3c6b7034d 0x1c30c445f898a 0x133e00388ba88e7)) (q (w 0x12ea037c00700dd 0x1c45e44bb800e 0x186600389308a63 0x24da1dfc007077d) (w 0x1c4834625800e 0x1b0e00389348d13 0x2892369c00713b9 0x1c0a6471b800e)))) (q (q (q (w 0x1ca600389de829b 0xf2395c00713c1 0x1c01d403d800e 0x20e00380828077) (w 0x1fa01cc0070071 0x1c2b0407f800e 0x1cbe00389ea8ac3 0x2822040c0070101)) (q (w 0x1c4fd4733800e 0x1d360038a7c8e83 0x16123abc0071491 0x1c50b4585800e) (w 0xf1600383c48eb7 0x22da003c0070785 0x343a243c3852e 0x1d163e3800f0022))) (q (q (w 0x1d9606980db027d 0x1d7e3af87c50dbd 0x240c0b0826f1141 0x443ae426f8d4e) (w 0x1da63e8800f001a 0x1ca434483b30d41 0xb2433d476d8b06 0x1bec36481290ee3)) (q (w 0x50c13c86dd0dce 0x1aa426981670142 0x1ba3bac5590f5e 0x1223bcc4c702b6) (w 0x2cd23bec35506ae 0x14ec31f85150a2e 0x1ba29dc5bf0a6a 0xdec1bf815b04aa)))))) (q (q (q (q (q (w 0x1e261368ae28f0b 0x178413088b90299 0xeb41d7806e8bc3 0x1e9611c85ec8f1b) (w 0x19ba3d9c3b106f1 0xcec17647d18566 0x22b40a588aa915b 0x1c1c0f648b987d6)) (q (w 0x2be424548bb80f2 0x2bc07e48bd8912 0x2ae2483c121023e 0x4ec1be4931857e) (w 0x24de12483fe926b 0x19424abc5f1024d 0x1dd2266c4cd09b2 0x148c29086a5087e))) (q (q (w 0x142c3c9808d0eb2 0x24543f947758b1a 0xf740b849699396 0x5c6074859702c2) (w 0xf6c4b5c6410d4d 0x23454f88a112e3 0x1bec09681710f26 0x12cc12786cd116a)) (q (w 0x148434b869311e6 0x1f6429180bb0182 0x1d644b487eb0d7e 0x1f1c4e587f3011a) (w 0x2a82096c7750a16 0x1e2432a417189b2 0x22d439f88a10742 0x1e4c046875900ba)))) (q (q (q (w 0x1a5412386528743 0x165c29b44d98c16 0xf94353460b81d2 0xaec5a147758c6a) (w 0x18c41d047d9863e 0x1a5c304824f1692 0x1ec2a984710d26 0x182c46e851d025a)) (q (w 0x142c4e587f3132e 0x40433d407b8f8e 0x1a4c2f886730c56 0x2343ac85230a42) (w 0x1fcc3c9809d0136 0x1ec3f5850b1396 0x142c4c5407b825a 0x26e2a687dd011b))) (q (q (w 0x14e405b80e10231 0x26404b89bb12ea 0x6340b18aa6812f 0x26c03d4099818e) (w 0x142c4c48437012e 0xa4c1e1407b80f6 0x1aa40b58536812f 0x1f842b4805e8137)) (q (w 0x163449c405f80f6 0x1b5a04ec51300f7 0x6e417541018c0e 0x17e44b085b90702) (w 0xa4e1ee86a8825b 0x1012123c2470539 0x28f2124c249049e 0x2be424443a18a16))))) (q (q (q (q (w 0xaec49543c3963e 0x18261a78b268aa7 0x190435382750b81 0x1e4e0d285b88eb3) (w 0xa72181c2bb0605 0x1f1e200840504da 0xd4c2a380d90855 0x1f861e889728fbb)) (q (w 0xbca3f5c2390bd1 0x6e43f9c529016e 0x75a495c8d5088a 0x1aec52649698366) (w 0x3641a982ee92e7 0x1d36007874c931f 0x1e02484c05f1211 0x17c007800d0022))) (q (q (w 0x121c26e848a932f 0x6d614181b489bb 0x802141c0350fdd 0x13b43e14201812a) (w 0xca619483d48f87 0x2c621eac03314ad 0x840e247ef806a 0xa60108028838b)) (q (w 0x19221c3c1f9070d 0x1ba323c6470112 0x2ca2324c05f0296 0xb3c1c349a98bfa) (w 0x1d3602f874c870f 0x11c10e49ad8516 0x26ee023821e9363 0x121c24484bd08a9)))) (q (q (q (w 0x343aa446f88de 0x26fe02f800f0022 0x270628781c11161 0xf1602f800d0789) (w 0x20c44e5c48d10c1 0x2ce059813c93a7 0x277641282c31045 0x12062e3854b0901)) (q (w 0x2c7c24484310a11 0x235c1ae835b0092 0x17c2e385070a96 0x1bc2f0808093bf) (w 0x128c24d81350276 0x118c4bb45e180be 0x1aa40b5853c93c3 0x13a4484453d8b2e))) (q (q (w 0x2b6056812893d7 0x27de33782510569 0x4aa4fdc9151061 0xb0c1834a09832e) (w 0xd7c2154a1187be 0x17c1088048942f 0x19b21e1c3c30423 0x1ca2512c5f109e2)) (q (w 0x292602f866f0562 0x19da529c2b10841 0x5a42304a578b96 0x16ca230c55f0ab2) (w 0xc9c4114a63833e 0x26c62e589b094cf 0xdf253ec637105d 0xf3c4784a7f826a)))))))) (q (q (q (q (q (q (q (w 0x2ce0bc80b2950f 0x5e600b849f0479 0x261ad86bb0011 0x8f602f86b10ead) (w 0x17c2bd857f00dd 0x3de0c180f68eaf 0x2a2602f80111559 0x1bf2298c05f0a61)) (q (w 0xd3c17646ef8dde 0x17c3c64a8d81aa 0x16cc25f84c88f1b 0x2a3e1ec88608993) (w 0x2a5602f80111555 0x1c350826105e1 0x97c0ed4a9980be 0x15d42b8806e953b))) (q (q (w 0x93c16f4aa180be 0x7aa553c1c90b72 0xe6a555c50f0a22 0xe6e1be837902f6) (w 0x11ca556c24f073d 0x17c267447380be 0x1be02f806e899f 0x11222bc05f08ad)) (q (w 0x17c024404580be 0x12ee02f84ba8093 0xefa30cc05f0c31 0x17c31243bf80be) (w 0x1a2602f86888c4b 0x1c6a361c05f0d85 0x17c0a6471b80be 0x1ca602f8728829b)))) (q (q (q (w 0x42395c05f0e55 0x17c006401180be 0x3e02f800e801b 0x1cca397c05f0e5d) (w 0x17c3a0473380be 0x161602f85848e83 0x1a3adc05f0eb5 0x17c015400780be)) (q (w 0x1db602f876c8057 0x1df23c2c05f0f09 0x17c3bc477d80be 0x190c322800c80bf) (w 0xb140ef895c8ef3 0x92c1b141df863a 0x24de127893686c7 0x2576231858d10d1))) (q (q (w 0xbc23b6c6b30ed9 0x1ba4d5c2eb1356 0x1ba1dac3b50766 0x4fa55cc3a9074e) (w 0x2b8255dc37d02f6 0x240c2c98adb8dc6 0x2b76581838d0d52 0xe361f1838d15b5)) (q (w 0x2b741c6863314dd 0x15fc38d438d9606 0x116e1dd845a87c7 0x1ba319c3b3135d) (w 0x99256dc3b9076e 0xbb2331c6690cc6 0x2d3457a466981aa 0x18ee31e863a95bb))))) (q (q (q (q (w 0x974037814f06f5 0x95c1bc463d898e 0x10740aa806f15c3 0x18f626386b10c7a) (w 0x2b8e06a81d705e5 0x81a577c259056d 0x75a57ac339007e 0x2bee36980dd00d2)) (q (w 0x132e23a84cb08f1 0xad2381c7030db5 0x2c0633a866d04ba 0xdea58cc27f0ce5) (w 0xd0c1884b2387d6 0x2cde0e982f2966b 0x19a2496c5071259 0x10d2334c06f15b6))) (q (q (w 0x12d62258485096a 0x148221ec3c10879 0x235454285291382 0x2cee1f8841e9383) (w 0x18e60f186390b81 0xfea531c6bf14c5 0x1e3453f4b3d8512 0x17a430a871b14ff)) (q (w 0x1bc24d872e967f 0x2d1e26385e69687 0x22225aac1eb05fd 0x22fa5adc88d12b6) (w 0x256c43b4b5f8576 0x118c436495b90ea 0x2d9e4b7888496cb 0x2da641089991069)))) (q (q (q (w 0x2d964428b6512ed 0x221a5b5c637110d 0x12344174b6d961a 0x269a5b8c85f16df) (w 0x71c40d4b738bf2 0x1efe2dd87bf105e 0xbaa5bac50b1099 0x2de656d8b778676)) (q (w 0x16da5bdc50b10ed 0x1ba5adcb5b0f6e 0x2df65bc80db03a2 0x19ca5bfc91510a5) (w 0xa142f44b818d7e 0x17cc4464b83851a 0x194a5c2c7b71112 0x12f420545f58bea))) (q (q (w 0x1ad4339447b88f6 0x22464488894897b 0x2244422831510c5 0x225600680189123) (w 0x22225c3c1d904c9 0x154c4054b898c6e 0x2c3442f4b8b906a 0x267e15e899e971b)) (q (w 0x21d4433862d10ed 0x2e3e5ba867a8c5b 0x22244238a511041 0x2e4e3c682f09723) (w 0x2e560a7817b0279 0x159a5cbc98910f5 0x142400a8b95972a 0x2e143494b9981c6)))))) (q (q (q (q (q (w 0xf3c4788b989737 0x12f615884bc9733 0xbb25cec6bb1621 0x15a45cc4b9f95b6) (w 0x2c661468b189733 0x2e861c58385104d 0x425d1c1af0ea9 0xcfc1774ba589da)) (q (w 0x2ea619f82ea974f 0x2eae4268b750a41 0xbc25d6c0eb0ff5 0x8925d7c15902b6) (w 0x223c41a880b057a 0x2ec634b885710f6 0xbc4175833f01b9 0x2ed6285887a9767))) (q (q (w 0x2e525dbc56f00dd 0x216a5cac0150946 0x26cc4194bb991e6 0x5fc1e24bbb90aa) (w 0x17b4250864a977b 0x2efe5c182350bd2 0x425e0c5690a11 0x99458c866109de)) (q (w 0xdd403789c30cc6 0x159c2b7813906ee 0x10c423d8437150e 0x130c5cc8bc10866) (w 0xdd44e182648cc7 0x10cc543856706ee 0x175415784371732 0x198c5508bc1089a)))) (q (q (q (w 0x10dc4c4895a86eb 0x60c5d2466386ea 0x2e0c44f83770ace 0x2d6a1bbc4330bda) (w 0xdd4331895b8ae6 0x2e645e08377086e 0xa1413f826486eb 0x270e2e384528cc7)) (q (w 0x270c21b895b08a9 0x2a824adc4c306ea 0x270c5cc8455177e 0x256e4ad84c306ea) (w 0x1bc09a88f10acd 0x1a0c35049c3879e 0x16642774ba58766 0x270c5d28b5a89df))) (q (q (w 0x130c21b840b0b8e 0x256c1bb843306ea 0xd4417643759732 0xdd62b4837486ef) (w 0x10ce31886371109 0x221634b848f13b5 0x20d2487c90f10e1 0xf4c432495b838e)) (q (w 0x5d408e49c390ae 0x20f20bac1210f42 0x27644ee47a187be 0x276e49c887093b3) (w 0x22fa4eec9a30ed1 0xf6441b43df87be 0x24544304b999092 0x210a5e1c865174b))))) (q (q (q (q (w 0x74c1754bc5922a 0x26fc00781ae978f 0x271442941af801a 0xc6c19987f89793) (w 0x179c14385ec9797 0xf461e8885a979b 0x2112057c0af0071 0xf4441e4bcf8586)) (q (w 0x72e38181ca87a3 0x1a409980810475 0x5460ab81508267 0x259a11dc9391075) (w 0x237c3b3470388c6 0x2f461ca884891bf 0xf7a5e9c33d05d5 0x9921efc2c3064a))) (q (q (w 0x2dc17842a38546 0x1d341e2831097ab 0x2f664c4887497af 0x107a5edc6a50c6e) (w 0x1be44134bdd8cd6 0x2f861ea85c297bf 0x1a5c5d08bd11049 0x2f464c4885a9743)) (q (w 0x20f25f1c6310df1 0x3725f2c8170f2e 0x2f9e17882eb06ae 0xbb25f4c68705dd) (w 0x1a1e3438be904be 0x208442386311345 0x24545b24be9911a 0x179c5e6864a96cb)))) (q (q (q (w 0x2fb63ac88b697d7 0x2fbe44489e110e1 0x18225f8c5f910bd 0x27f45c94bf3874a) (w 0x8e41bf49fd8f1a 0x28761ca8a1c97eb 0x20d2547ca8f1085 0x20825fbc821134e)) (q (w 0x8c40db495b92b6 0x2fee18b895497f3 0x2ff642083d910bd 0x19ca5ffc981110d) (w 0xde226fc4df09da 0x9441bc4c01845a 0x301613d83789807 0x1ff2603c1c10b75))) (q (q (w 0x8b41514c09965e 0x71c40b42a3874e 0x25544004c0b9056 0x17e44284955907a) (w 0x303e55c8378981b 0x206c4178af710e9 0x9ec20c4c1190d6 0x24545474c1386f2)) (q (w 0xe941a88c12982b 0x305e1a882ea9827 0x208260cc0dd0f3d 0x25f443d4c1b931a) (w 0x1e124bec857108e 0x162c35245638ac6 0x2f0444f862b183b 0x307e247882e913f))))))) (q (q (q (q (q (q (w 0x227c2c5843717b5 0x1e5c42c489f8ad2 0x2f6e42588151076 0x992610c5c70815) (w 0x27e40ec82b11572 0x13ba0eccab9046a 0x79441e4c238a02 0x16b420e4c25902e)) (q (w 0x30a63c68be6984f 0x2e5c5d588f317a1 0x2f4634b8b969757 0x132634286830991) (w 0x30ae43183951065 0x19fa616c7bf172d 0x1e341bc82531766 0x541ba8437185a))) (q (q (w 0x11542b7806f128a 0x130c20585cb01c6 0x10dc4a28b5b0ad2 0x15a42b7806f01c6) (w 0x1afc5d54c2d8986 0x19745f54bab96b6 0x21c0b985b31756 0x11ec21b8c2d027a)) (q (w 0x159c00a840b08fa 0x115444f856f01c6 0x2d6a32ec4c30ad2 0x10dc2b7806f128a) (w 0x130c32e8c2101c6 0x22145c84b5b8ad2 0x16cc34586bd0622 0x2140b98beb03e6)))) (q (q (q (w 0x15bc059813d010e 0x38c44f83750ace 0x5c00a847d08f6 0x19742e68c2108aa) (w 0x2d6c2b484c30816 0x4e42b340b38ada 0x97c1e640e38022 0x2c342468888827b)) (q (w 0x5ce5c686a714fa 0x420f9cb1100dd 0xfac59a4375893a 0x12762b58bb688fb) (w 0x2d0232ecb83141d 0x3454a468b8c8a 0x19a61a78668913f 0x27fe1d389ff17f1))) (q (q (w 0x4ec54acabd0939 0x2d062318870966b 0x2b825adc50b1641 0x10cc3534b8d874e) (w 0x1a943188a8e9757 0x12a40374bb78d52 0x11dc25784f68953 0xce43fb447588ea)) (q (w 0x1cfc23a44af8662 0xcec5eb44758d9e 0x13de03f87810102 0x1e06414831b1075) (w 0x1fba5ebc0f30071 0x2f7c4124beb81ca 0x213437c885a97bf 0x30862478b7097f3))))) (q (q (q (q (w 0x108c13884910bbd 0x16ec2fd870b0e32 0x269c26a8c2d8506 0x256c1b383db1352) (w 0x2e2441a896f12ee 0x270c43288211302 0x5cc61087f11112 0xfac1bc4c2f8aaa)) (q (w 0xb0451088ae9863 0x1efc21f897b057e 0x21d44d3860f0c1a 0x1ed43c1882f1036) (w 0x1c92457c48f0fce 0x2c3426a816f070e 0x108c39684489867 0x1a942df86a70506))) (q (q (w 0x30de3988448986b 0x25da457c569115d 0x17040f181e51866 0x20845c488350d4a) (w 0x22bc3e087f11112 0x30b2457cc2f07fa 0x2bfc1c389a7038e 0x30b64d4827509aa)) (q (w 0x1c1c062802503d9 0x1e41ec89650dae 0x1f2440988170dc6 0x135401989a9185a) (w 0x9c2616c27502de 0x12442ed85df0bfa 0x19ec248c6eb0002 0x259438587191522)))) (q (q (q (w 0xa0c5288ad907a6 0x1f2c40688271056 0x28cc2aa88e1185a 0x1a944bb84d50066) (w 0x25bc58682750c6e 0x22bc30c88af0ae6 0xf5454884388bfb 0x1a9c26a816f0506)) (q (w 0x2b642df85c10d4a 0xcc42dd843f00c2 0xe4c2004439838e 0x1d2437186df02c2) (w 0x1bae49b86110e86 0x15c55382c1004d 0xcc437187430c22 0x9c1ee86ea804f))) (q (q (w 0x12cc03084390c7e 0xcc42dd843f134e 0x24f417146eb838e 0x1d2436f80c51262) (w 0x1d0e19886110e86 0x10fc3a1823f0a61 0x16ec2b984b310ea 0x20bc40d89a7038e)) (q (w 0x17f43f387b50f06 0x17f632788af0d22 0x1afc3a1c19f1259 0x1c6438584908e93) (w 0xda44b089c28923 0x10a42ef48af86ce 0xdb6165836d07aa 0x1fc449ec33b0259)))))) (q (q (q (q (q (w 0x89c53c49618f9e 0x22bc248c49100b6 0xa0c385852f0cf6 0x123c3f848af89aa) (w 0x19ea457c555115e 0x1c9c1f4852f06da 0x7940f1803300f2 0x25841b6c16f09aa)) (q (w 0x1a9416788af07fa 0x17040f081e503c6 0x2c344bb88e10c6e 0x14bc248867a915f) (w 0xa0c1b6870b0df2 0x7840f281e30c6e 0x1d7a1b6cb0d09aa 0x1c8c05b833f021e))) (q (q (w 0xe8c3e986ff05d6 0x101437c81b90702 0x24c3e787d71516 0x13c0488053011e) (w 0x1a4430c836d00a2 0x7944708977115e 0xb3c2aa85c10d4a 0xdb44bb43a38c6e)) (q (w 0xb3c2aa88e112de 0xdb409687f086db 0xdb2248c3131302 0x124430c86a50fae) (w 0xdb631b83a3066a 0x19ea1d1c48f1041 0x1c1c0f6852f035a 0x13541ed816f00f2)))) (q (q (q (w 0x17044bb8b0d129e 0xe8c30c88130c6e 0xdb435287c90f36 0x2d621b6c5fd0c6e) (w 0x111c5ec43a389a2 0x1f9c35185bf14e6 0x1a5a248c8750f06 0x2acc24887239692)) (q (w 0x1c8c45a449190ea 0x240c3afc5971142 0x1ed43f38491115f 0x2d8c3ac8ab30f06) (w 0x13543af449190ea 0x206c2b4849092c3 0x24dc3ca44919112 0xdb42b6849094f3))) (q (q (w 0x25260b289488923 0x1fbc39382c907d1 0x2a429a82fb00f2 0x26444bd850b02d6) (w 0x2acc5b18949154f 0x244c35486a50c82 0x22243f387b50f06 0x94c4b44bd990ea)) (q (w 0x4d409d8bb312d3 0xf3c5fe87b311f2 0x297c42886a90762 0x206c5ec861910be) (w 0x17f41b684910ad2 0x12462a68a6286db 0x216c35f8b110939 0x30d4315848d0bfb))))) (q (q (q (q (w 0x269c5b185bb0be2 0x11c44158c0b0fbe 0x2bfa30cc7590a0e 0x258247cc7cb0662) (w 0x1a8c2e085bf0066 0x25865b1875911c2 0x2d8c3ac88e10ebd 0x298e55989611206)) (q (w 0xce01a80330b85 0xd60198a630c31 0x12cc21f8597004d 0x269c03085bb0c7e) (w 0x21ec4ad83310872 0x193c47c8035106a 0x9e01988e10bae 0x29cc224839917a1))) (q (q (w 0xfa43ef8ab311c2 0x14bc393867b0596 0x1e439684650fde 0x2b642df84d50506) (w 0x2384351816f1346 0x17f201ac7df0066 0x22d40a0871b02ca 0xcc28385971142)) (q (w 0x1a9c31589030fbe 0x2acc4708471006a 0x127201acb630eb2 0xe04030c379046a) (w 0xf3c1e984050fa6 0x1ba21cc0930122 0x22e41bc85fd846a 0x2c4230ccadb07d6)))) (q (q (q (w 0x141c35f849d0c2e 0x22be4b088ae8e5b 0x1d64559803311c2 0x10e420148b996c6) (w 0x1f5a21cc0930122 0x7943e7843916f2 0x23c54582090372 0x12443e244398126)) (q (w 0x10e419a83390fae 0x22e401a44918a0e 0x21ec2238b96806b 0x165c5a588b69173) (w 0x29e42ca887b1172 0xbc245cc03311c2 0xdec11a81d70c92 0x270c3c6837913f2))) (q (q (w 0x19042e04649879e 0x25b25cbc1e314c7 0x268c4df8847032e 0x18ac33086430c8a) (w 0x198635f8adb0e5a 0x219432483351171 0x124401a8b970cc2 0x162c1b680270ad6)) (q (w 0x59445a40278baa 0x58c20140359142 0x240c38b88a1053a 0x2cb44b086df116a) (w 0x58e3ac8b6302ca 0x18ac11f89610d4d 0x1986409872d093a 0x1e6c3b18b2d115d)))))))))) (w 0x19843ac8b630f92 0x9c41088170f92 0x9e2b6836d0baa 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,1121528812863496361),(5,1121528811856863416),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,7121298996997744017558),(14,145140366901257),(18,30789882634260),(19,614091105863349540984294678623),(20,188186834760201105790816354310),(21,16980467905),(22,106663500726279),(23,369325957850538004),(25,7),(26,20770769650274928057660222369867808772),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,145138219417609),(33,1513254010252525640),(34,13423018121),(36,11275534473),(37,13423149193),(38,12080996517),(46,15089778950057228369924),(47,15906349228),(48,1058466321707532475),(49,6693457639697236299200673411006531),(50,4899495972),(51,8892402629997261094961),(55,13691617436),(60,14942214005766452543494),(61,6107578441),(62,9445818464105330507901),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,106663500726277),(70,696393),(75,18776927656597554358921924727409786884),(76,87052841849187312695705621),(77,6308904991),(78,745545),(83,1270064574820999191),(85,270246767524896803),(86,10404224894390134603803),(87,106663500767381),(89,129758010237125),(92,954869236425367636),(95,292764765661798420),(99,10182836931263069331474),(100,10182981046451145187346),(101,10182981059645553156114),(110,954848893111279762),(111,954862087519248530),(113,67103463590368790980288686),(120,10256632915856673923090),(123,122608164495519),(124,745494),(125,100065759912082),(126,100066162565266),(128,117269973957713831009583108),(129,4611938249145994944537),(145,6936817996528263774271),(146,145656473317014449963139841713502645436420),(147,7248453705),(149,927840490963058740),(150,101167217483883),(153,66195846798365096429199515),(158,9298023808193998921884),(166,1071985916682657962),(168,9445602264932790018197),(174,1076465876877099166),(176,270367),(177,20771459299249219037427483662501330948),(178,8389140509),(182,1058450378587496602),(184,7449755727),(185,1135035761844191294),(186,4381527892462799515929387417632904),(188,7637866384454172639403),(195,3136239257296285614109),(198,1297054836638056472),(208,864779649745649816),(211,9334926305739763105938),(215,9298239990322901139614),(218,102266125508775),(221,252231819259617302),(223,6375653399),(226,210470662604424519479910858758),(229,1541591888941272553707278082113540),(234,98967523492005),(235,94569275629730),(236,40047780603580533267675313730252808360),(237,98967590576290),(239,35737819226147),(244,7382507551),(245,193138595433860469253046665220),(246,10846928735012546469922),(249,633898146676459625116834734236),(250,100067236446375),(251,100067236438178),(256,14462675240287337824262),(257,103366442524829),(264,101716705083529),(273,116561655218260),(274,4464494904794943995929),(276,737844302235972945069583220773),(277,68727060471853),(285,900819987341131830),(286,1139547610694770881),(288,131952670105653),(291,11216124833512066236456),(292,490928097269751840),(311,14462526603905435041798),(312,1342104577746755623),(313,544968543952085028),(321,14462675234789779685392),(328,9187325324954648723604),(329,6308765727),(333,11215908654132681343016),(334,11216124826914795126824),(335,11216124835161333678124),(336,11216124835161333661736),(337,8707732500335073534116),(346,864788446912544936),(347,1080961229026328744),(348,9187325324954648723613),(358,120894722026998438381764626),(362,1085498365570457769),(372,46734143463449),(379,62129789411383),(382,119860995285076),(385,252231819259592726),(404,292763116193030185),(433,292768064398008357),(434,1139517369225461850),(438,9150670556727692558457),(442,986399931912011934),(443,1121502422705283220),(451,1116927346164015145),(454,37783101236977822825758724),(461,981888085410529426),(463,1541621604640814286542195166150660),(464,696397),(465,12175278980096028401733),(474,139101912670395),(479,139101912703165),(481,41377110003989454494152190267160404120),(482,113261375897751),(483,116560313409685),(488,7822284278442500808763),(490,193138594917351635189179219972),(495,66524413354025),(497,132507057873109),(517,116561924391109),(533,65289410679062857581273236),(537,16108044399),(540,71032472495097582341922833),(542,1153060609002479789),(544,901211),(548,11953868503918762827842),(553,112163609419970),(554,116561924366530),(555,131404995747998),(557,77380587588830130597200053),(559,130305551278274),(560,85232627959588627222331413),(565,13423403202),(566,13826064583),(567,70125667485964718849933448),(569,139104127639708),(570,2271823016320594566124354790293510),(573,128107333427397),(574,7121285486198660472982),(576,9187564030580252786884),(582,8389140533),(583,1024107),(584,40047760288989022472286463410045263889),(590,1794220),(595,70730351788226115544768659),(596,11544002637),(599,810731503931039785),(602,8560212598639050645640),(603,3187019),(605,130305752391836),(606,76473450493255290950525101),(608,9445818464106941358256),(612,75264487757626819504308384),(613,12396716462477425541128),(614,62129655504975),(615,1071985916615409820),(619,5704826902),(620,68727060938797),(622,8560262141533687939208),(623,9445818463006825767088),(631,8781636581767243186374),(634,1153058407294771353),(635,510089936098414989031525990464),(644,14228693186),(655,1085497268340744399),(664,16980336812),(669,28412339489775434634149892),(670,5503500319),(681,34088551882777),(688,1071985918897512661),(689,1004423127118627003),(706,1153060608600088769),(707,2213875030362970947609),(719,101167217672317),(720,7822284224564753244201),(743,213307940339721),(752,586854611093760847591421329563),(757,8781713157803979694253),(762,563012083211132976),(766,1058458075168858268),(772,959372836119945369),(773,5503180825),(780,8670888555082895777973),(784,138554573168874),(785,130857655681133),(786,139104395894977),(790,1080992567658086484),(793,1139539911093215405),(796,7181033513),(797,14352066847730554765318),(798,76473745636633229967982779),(803,16108085482),(804,623992811718870390732202410047),(814,1062978717293699247),(817,8707723493685574607012),(820,918840439003775129),(835,1121524412468011156),(836,139104396091548),(837,1085497268340482223),(846,5704851476),(864,14351864145614343290884),(865,15906717868),(866,14499438098204019703812),(867,1541621601013594069809542570573828),(868,14647012050793696116740),(869,14794586003383372529668),(870,14794631044877875544068),(871,15089787958356128956422),(873,7822248249101095469202),(874,3252489),(875,14315015698961427202052),(876,129758144053359),(877,14610163604140780027908),(878,14794640053176776130566),(879,14942204997467551956996),(880,119988027662287466500734994),(881,14351918195407746891782),(882,1957961),(883,14610172612439680614406),(884,117570176023058208151322642),(885,168800160838114069319799045722088048476164),(886,869297544769216676),(887,2367765),(888,3252501),(890,3252503),(892,7382507579),(895,1139513522209980564),(897,4899397673),(898,3252519),(900,30790016974879),(901,3219755),(902,17614096474918247351157474233877225490),(908,3219787),(909,132507057873052),(910,3318091),(911,106663500726289),(912,2515206977083842388215272709423108),(913,8389304349),(914,1582186424452580546205703156662278),(916,2072748),(917,16980287660),(918,8892402629446632808641),(919,1085498367852232860),(921,1071985916682657955),(922,981891382267494490),(924,873800593164091450),(928,8892402629444485013660),(929,9445818455308767862937),(930,927837191354384408),(932,1085489569477435545),(934,113261375971486),(935,900826588974825544),(936,1053948976305422442),(937,1116999371088609400),(938,1135013769598091388),(939,1745068),(940,47),(941,1153060608599883932),(942,873798394140835894),(943,20771114473525040958921681284550934532),(944,745534),(946,8043739782374401204373),(948,927841590474686518),(950,16980517051),(952,5503410211),(954,7583752239),(956,1085498917607686291),(958,136901614280841),(960,7379517383580169338937),(962,112162938249370),(964,7583703087),(966,112162871140533),(968,954869784503271508),(969,7248076835),(970,7248125993),(971,35738087776297),(972,130857655943341),(974,1058466322244468931),(975,828761848514101396),(976,954863182198333499),(978,1062978718233223331),(980,9298240007917838893258),(982,1071986469458288813),(983,51683154108442),(984,981884784526180375),(985,1139515171880214698),(987,131957099831405),(989,105565600006238),(991,1053941280126509124),(993,1058468521871622306),(995,752701396206807393104721936416),(998,8389042221),(1000,77380144857966264442167465),(1002,9445602257235134496829),(1004,35737819324441),(1006,7859218298442515480729),(1008,292766415130648598),(1010,981897980142665818),(1013,1071986469458370723),(1015,21460130551753330342887428),(1017,6936804533563036442692),(1090,128655746875517),(1096,9150449851756030926901),(1097,864791196093849657),(1098,72543150109230114912059504),(1099,972894630655205529),(1100,828761848581218452),(1101,972894630655205523),(1102,65288746528717261354745992),(1103,1117005968963780728),(1104,14462598659850004201478),(1105,1582191371073917402547305542893572),(1106,68726725025845),(1107,68727060570165),(1108,7382458423),(1109,869299194237984922),(1110,869298094457921684),(1111,2535536434756400804345484247351300),(1112,115708633757849303062952939926953771712516),(1113,1062978719374139562),(1114,14499483139698522718212),(1115,1582216129875072045039775274549252),(1117,1582161660513195954890786157494278),(1118,8560262142083779338376),(1119,279253966913945641),(1120,279253966913945625),(1121,7248453699),(1122,9999917138),(1123,23576488700422420093337604),(1124,8892402627796157341872),(1125,1121502422638174372),(1126,68726859587658),(1127,62129789820970),(1128,6107602994),(1129,6107603017),(1130,5704851492),(1131,9187564034978299257016),(1132,105565330595899),(1133,1153060608667033781),(1134,671823),(1135,98959805005829),(1136,5),(1137,7382622281),(1138,925758),(1139,745551),(1140,72846340790327503503016072),(1141,75264524646595421894131848),(1142,14462747296229893472262),(1143,77380144655277889508679840),(1144,1826878),(1145,8389140539),(1146,5704810516),(1147,696325),(1148,98964167008273),(1149,77380144655278989221634208),(1150,67103463531815398217605270),(1151,8389533732),(1152,3219739),(1153,647230),(1154,1004408282839171246),(1155,65288783480752204265234568),(1156,113262516822174),(1157,925734),(1158,1736709),(1159,138551887888422),(1160,925766),(1161,770127),(1162,1024113),(1163,58337681405931764070031520),(1164,77380144655278989020307616),(1165,8389533756),(1166,901193),(1167,6308765751),(1168,7382507575),(1169,128651249950725),(1170,1957982),(1171,9445818463007429755055),(1172,76473450290568017609162921),(1173,846777897162809417),(1174,9445818455308767592601),(1175,7969862727489610236040),(1176,252230718942634004),(1177,1139547610761666747),(1178,986391685037899923),(1179,490928097672495149),(1180,6308905033),(1181,544969643463712790),(1182,869295345544175723),(1183,46734747541529),(1184,5704687641),(1185,544971292999589924),(1186,1062978718233223341),(1187,5704704019),(1188,20770769650274928684858535771828699140),(1189,46733808017433),(1190,265743167897444377),(1191,7181180983),(1192,99740438883837766401540138),(1193,279253966913970198),(1194,64079783739011503143403558),(1195,15905497161),(1196,45084674809881),(1197,1135006073419169829),(1198,119860189978695),(1199,5503410231),(1200,4612113907125460500496),(1201,7248453709),(1202,7181344845),(1203,4698071081),(1204,11476992165),(1205,507951),(1206,77378373745326066475860128),(1207,876582),(1208,532527),(1209,9187564043775398912153),(1210,696340),(1211,876614),(1212,7584178270),(1213,696370),(1214,1135023666813649020),(1215,8389484580),(1216,876638),(1217,925769),(1218,1564766),(1219,7584178212),(1220,696388),(1221,5704925257),(1222,508967238280683561),(1223,959366237774971033),(1224,6308929558),(1225,6308929609),(1226,252230719546662932),(1227,927847088032825408),(1228,4563836969),(1229,1548413),(1230,5503377461),(1231,292768064599400474),(1232,7382425635),(1233,7382425641),(1234,925790),(1235,7248191529),(1236,7181082669),(1237,614082641869839596455638401188),(1238,131405465313438),(1239,1058450378654703789),(1240,72845197051658138817970329),(1241,8389091381),(1242,1941629),(1243,9445602264932790042749),(1244,6308978761),(1245,70125113957525223174865049),(1246,10134208582),(1247,1135020367473262716),(1248,1724193005261768567713278543839236),(1249,1135012671696896063),(1250,6308716599),(1251,9445818463005818880111),(1252,1957950),(1253,1080969472074711093),(1254,745522),(1255,6107357237),(1256,5704908873),(1257,1080969475765805168),(1258,1582161660512826952449269436645382),(1259,5503410229),(1260,102266796671027),(1261,1135017065582411858),(1262,7600878309168632414249),(1263,1121528812595126465),(1264,876617),(1265,507935),(1266,450591),(1267,51681744576537),(1268,6308831254),(1269,1004412131129745566),(1270,105565330980923),(1271,32989308706842),(1272,119860995194963),(1273,1080980467190964308),(1274,138554572963924),(1275,5192893617573557357036902855041192),(1276,1058450378654703779),(1277,131953475952692),(1278,7527127368819182772372),(1279,7121298999197035692195),(1280,71939757236704607144108230),(1281,4464440855001540362265),(1282,1053942376752324662),(1283,959372835851509917),(1284,7600927852064142532660),(1285,70125667467947571359850649),(1286,8560293671679284551816),(1287,1058450378654703791),(1288,32439284318230),(1289,9445602264933595480221),(1290,30240126844953),(1291,75263602169766953224446100),(1292,9445818463007429746864),(1293,77380144848956865157398689),(1294,563012083009462325),(1295,745542),(1296,8389042205),(1297,1067481766225600674),(1298,9445818464106940571729),(1299,9445818460807802511536),(1300,9445602263833815416989),(1301,279255616248537126),(1302,7584178238),(1303,65289410679062857581273238),(1304,819754099503210553),(1305,864790095776915513),(1306,3136198723250170437657),(1307,119860994990133),(1308,5704736821),(1309,50033483800629),(1310,5704925261),(1311,869297544567750809),(1312,1582191373794184941605709058015236),(1313,136901277696052),(1314,7181017129),(1315,18279075707227369154342205017261391876),(1316,77380587593335932133900481),(1317,1582216135013560243774555336785924),(1318,9445854489604351598745),(1319,508967236401635369),(1320,7181099049),(1321,77380144655277889710039200),(1322,544967994061987881),(1323,77380144848943669944123561),(1324,6107455538),(1325,7969952737353038970921),(1326,6308716575),(1327,6308765755),(1328,2515296122368746694291070814126084),(1329,385062),(1330,382836758209249316),(1331,6715425557287482589209),(1332,864790090810351668),(1333,14351949740946371952644),(1334,50033483751449),(1335,7382720591),(1336,7181156399),(1337,1927017100693637863179502787624964),(1338,5503361059),(1339,8744810636617775857818),(1340,292768064398008361),(1341,360328106927792153),(1342,128654940954676),(1343,8080592741425252483229),(1344,382838407678042141),(1345,1071986469458256035),(1346,5704687635),(1347,1827007),(1348,7600842277073078861864),(1349,30789077336081),(1350,869298094323507353),(1351,1080969475899916351),(1352,14499523693536048365572),(1353,12212095882857438904326),(1354,120409275457690),(1355,14499523685289711157252),(1356,9445872488607349317780),(1357,131953475838004),(1358,103915929772194),(1359,79),(1360,14698586284),(1361,544968544220520489),(1362,16710549521),(1363,1906756976126350483976544566951940),(1364,10256813081834014621720),(1365,210474894767211445208911839236),(1366,2210970833029067331860461986643972),(1367,14499546182396724600850),(1368,8389091373),(1369,8388976681),(1370,14462598669197799194630),(1371,3136212235698521317401),(1372,112163139592379),(1373,65893504672012992762839186),(1374,104466155413658),(1375,76169411041232688092774554),(1376,131954281144384),(1377,138554572243038),(1378,6308929606),(1379,136905304703030),(1380,103366643761309),(1381,68727060521013),(1382,6308831299),(1383,136902083330107),(1384,4611978783193049743401),(1385,14647093138680357363778),(1386,5369307204),(1387,563016477834649641),(1388,7382310947),(1389,112163139592373),(1390,46734412161094),(1391,8389091357),(1392,1067457577909444781),(1393,465521072037501322492722258073),(1394,14295203930),(1395,1116998264529788969),(1396,46734747738185),(1397,131954281005115),(1398,116561117970482),(1399,1080961229026295973),(1400,752701396169895883961522225160),(1401,13422329873),(1402,4464440851153048338457),(1403,46734143561769),(1404,13826056389),(1405,524942193923181557990164701330),(1406,8892375597402300137608),(1407,30789882683409),(1408,633898146676441610717519790248),(1409,7583785007),(1410,7584202769),(1411,7584178256),(1412,382851052867067929),(1413,62129588052009),(1414,876606),(1415,131945355190313),(1416,77380144857966262831554733),(1417,925713),(1418,68727060693040),(1419,8389533713),(1420,9445818463005819003055),(1421,382836758209249321),(1422,1135011022429913265),(1423,75264524574546076341141640),(1424,45084876136473),(1425,869298094726373530),(1426,138554371817629),(1427,959370087072440473),(1428,7248191533),(1429,68726725025837),(1430,8389140525),(1431,51682751209497),(1432,1724175665335251888982071854546948),(1433,14124447072712326717601454937149063172),(1434,120409275457683),(1435,6936804533563641110676),(1436,6107439159),(1437,77378373727311667630825632),(1438,864796144030769310),(1439,72846562340426815028764842),(1440,138551887888455),(1441,8892402629446632571036),(1442,292764765661839405),(1443,130857655967946),(1444,5704753181),(1445,382841706615603229),(1446,5704917069),(1447,6107602964),(1448,1080995314088116392),(1449,869299194237984938),(1450,12961311751458262633288902835557236740),(1451,15905824828),(1452,12175256455500821782597),(1453,46734143578137),(1454,7158147437602473484347),(1455,279253966913970217),(1456,9187347844600777834632),(1457,1024077),(1458,131957100445821),(1459,131957099724838),(1460,1135006073419169860),(1461,136355146301551),(1462,136355146301502),(1463,1053941277240672321),(1464,1053947878001582186),(1465,68726657818665),(1466,116560715472954),(1467,869298094457921700),(1468,918840439138066596),(1469,131955623329875),(1470,64382827035356422594650261),(1471,131953878605882),(1472,8892402629995650359472),(1473,129758144225455),(1474,138554573144173),(1475,584364524697841972512619298978),(1476,138554169589871),(1477,9297969744653746421815),(1478,1067459227311104173),(1479,116560715268146),(1480,1135035761173004412),(1481,918837140468826260),(1482,8670969634170376544442),(1483,385065),(1484,864793395250847802),(1485,138554573144189),(1486,75264524673640661775818925),(1487,918840439205175444),(1488,105565599989885),(1489,1135039060513144978),(1490,131954281259072),(1491,824258248618221716),(1492,846777347407642777),(1493,16108044350),(1494,837753097467387927),(1495,12148048029),(1496,76171477175647585608859708),(1497,64080005239605309669081234),(1498,138552693194835),(1499,131954281726046),(1500,954868682508107835),(1501,1116994974249885816),(1502,113262516879511),(1503,72544257098546863165366445),(1504,14698455234),(1505,138554572800064),(1506,131953610170422),(1507,846777897163530409),(1508,1080966172667265079),(1509,819738703185780789),(1510,129758144315567),(1511,1116992771199557683),(1513,846777347407683748),(1514,103366241058837),(1515,873798943896707223),(1517,7379562422879072354376),(1518,633898146491870578942523408544),(1519,864793395117015092),(1520,193139804765517460703086247940),(1521,7583834171),(1522,7822239234749645725755),(1523,75263454537274165730443410),(1524,1135039059707887740),(1525,175801389479963286017694367748),(1526,193141617342540602708081033220),(1527,138554170212476),(1528,1053947874310463552),(1529,959372836052836505),(1530,1058450378587398298),(1531,1135006073419169900),(1532,954868686601961556),(1533,2029380566378843783193),(1535,136355146301534),(1536,855787295844196525),(1537,855787295844212909),(1538,855787295844212911),(1539,4563836963),(1540,7084234323130579419191),(1541,954862088324022309),(1542,1053944575775580218),(1543,918840439607877802),(1544,8634031099580316450922),(1545,77380439803184168775884975),(1546,1080969475900022847),(1547,1121502422705283236),(1548,524942193923181557990433161362),(1549,76168525300238887999602753),(1550,1826926),(1551,128654941069364),(1552,128655746826365),(1553,8892402620649734488262),(1554,954863187835650087),(1555,9445674324177035165872),(1556,616558220159672806966648078482),(1557,9150449850652828827709),(1560,869298094726373546),(1563,15052921508301967499330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d2330cb631291 0x1984324c6490dd6 0x23842eb89130d52 0x193c1fe8b970066) (w 0x192453c46eb8ad6 0x175c32786eb1566 0xff401988e10ad6 0x4ec45987908c93)) (q (w 0x1bc5418abd046a 0x228445a81410e36 0x1aa431583cf07ba 0x2d8c55986a51226) (w 0x15ac324887b109a 0x297c5cb803311c2 0x15ac21c88f88c93 0xde409a85fc8873))) (q (q (w 0x22e63c686eb86f6 0x244c47ccaa70d51 0x25265cb803311c2 0x252442d89250e59) (w 0x175401384390c92 0x1c6c0f9443986da 0x2a437a80f083e7 0x5ac33d86498dce)) (q (w 0x244c35489910a16 0x18ac396885a9293 0xcc5cb86a51292 0x1aa40b586489293) (w 0x237413389910cf6 0x19263d389970a16 0x1a94315856f03e5 0x19240f9c6bf0a0e)))) (q (q (q (w 0x1084158849c8c93 0x200435f8adb033e 0x1f2a53cc85b1056 0x12462b589490922) (w 0x166432481f30fad 0xce453c84910b36 0xc4c19a83250662 0xdb42ea856b0872)) (q (w 0x2b7c52541f3804e 0x10e655c8a0e86db 0x12464898a4b0d51 0x190459686610d51) (w 0x1e6c3b186a50c7e 0x190447c46498f92 0x1e6c3b186a50c7e 0x208440b86490f92))) (q (q (w 0x2a22013c02703e6 0x15b401341f3801a 0x192611a85e8804f 0x100a3b1c3cf0dd5) (w 0x19ea3cdc0910126 0x15a401342f985f2 0x23e655c86ea804f 0x1e924a4c01d0415)) (q (w 0x24d41be87530aca 0x1e3424e82351166 0x1d4c47988548ea7 0x1d4e431856b111e) (w 0x65c4b689a31089 0x18ac3218645113e 0x1afc24e872d0562 0x227a4b6c56b15b6))))) (q (q (q (q (w 0x1d4a507c3ed07de 0x9c40f85d512da 0x223c24688628ea7 0x283c0ec496d9066) (w 0xe2c4968bb083b3 0x76444f8855032e 0x1cb424e86430c8a 0x223c2b5896d0d7e)) (q (w 0x22c20ecc58b1066 0x9c4b6472d8582 0x2ae43b186a89163 0xe1c42a47638ad6) (w 0x20cc40f86a90ec6 0x175401381d91162 0x17720ecc5690ea6 0x2b6411347538bf2))) (q (q (w 0xf6c450870b0ea6 0x1ef42ca859716da 0x18dc4478ab30fda 0x221c31b86f9110e) (w 0x294449e88448ec7 0x269c41948b1910e 0x207c3b188631162 0x2ffc44788870bf2)) (q (w 0x7662b6802703b2 0x9c0ec89b5111d 0x76430f8530804f 0x74c1324027804e) (w 0x7661d682af046a 0x23543a74763893a 0x99449a81b9039a 0x20aa458c99b039b)))) (q (q (q (w 0x22c449ec85b091a 0x10425884789163 0x89436886d70083 0x19e453585b7030e) (w 0xcb40e085210702 0x20d446a8445039a 0x1fc4438887b10ca 0x8fc0fc878f0f82)) (q (w 0x73405c41879162 0x22cc0c341cd9572 0xabc45981cd046a 0x1d8c24e856b046a) (w 0x1ba0c3c0270b96 0x1ac5a141cd94fe 0x147c34580e2844b 0x1a8c48e44798946))) (q (q (w 0x61e2b481868d17 0x21ea458c49b0f49 0x2a844da8871024e 0x172c0c385f10c2e) (w 0xd344cb4187804e 0xdc01d88f3042a 0xee39c807f0106 0x2162459c0b105e1)) (q (w 0x22ba4b6c84b11e6 0x1a4c306844515e6 0x25b4019875911c2 0x22bc5dc884c915f) (w 0x1afc0cb88ee915f 0x128400688af915e 0x8bc01d88b30ace 0x162c4cd82650466)))))) (q (q (q (q (q (w 0xee0e982af047e 0x8ce438808d10f5 0x8bc28f88af0021 0xabc4cd803b04ca) (w 0x61c11f823303a6 0x1e6201dc0270b96 0x2d7439c422f8946 0xd640cf842084cb)) (q (w 0x16b43bc8b808f33 0x142c4154779832e 0x19ec5ba89b3115f 0xe04210834113b2) (w 0xabc5d086bf0d2e 0x190c322800e9167 0x16b43bc8b8104ca 0x2e8415788b3032e))) (q (q (w 0x10740cb801084cb 0x128c5ca851f179a 0x1a5c35f838104ca 0x996157858b1742) (w 0x14a430880c30081 0x29ac2db87470da2 0x704288850f0d92 0x20d422288d50a42)) (q (w 0x1e3c3e0887110f6 0x193c01d82650083 0x175c01385cb03f2 0xee2b4823f030e) (w 0x1e64179877901b9 0x61e1a686bf11de 0x1272132c6bf11dd 0x1a4c119403b8076)))) (q (q (q (w 0x17c401385cb1542 0x58a01dc03b0c2e 0x5241798aad0626 0x18342228529016e) (w 0x1ed43c1886b10ea 0x123c34986970fce 0xb742944163859e 0x21d441788d5088a)) (q (w 0x8ce247869710d6 0x9d40d28a970505 0xd3422287f285bb 0x266c442886b10ea) (w 0x123c43a450f891e 0x135454b8ab48a23 0x25bc4bb8b0d034a 0x21ec42b88d5088a))) (q (q (w 0x1f043f8888910e2 0x6e40b1451f8f1e 0x1a5c435838111aa 0x8cc2888367091e) (w 0x235422282dc82c7 0x21ec4b78977161a 0x1f043f8888910e2 0x7e432781630f1e)) (q (w 0x58e01d80270b96 0x21ac46a81b90a1d 0x147c119848f0a22 0xec01385cb02c6) (w 0x21444d9882e8077 0xee2b4803a82c7 0x266c479818710c5 0x76630b81d8830f))))) (q (q (q (q (w 0x21bc4ab8763004d 0xec43c80270b96 0x1f3422289c08467 0x185c24e42dd96c6) (w 0x8cc16e88328a1f 0x21bc3f687bd0f16 0x21e444780270b96 0x61c42a42338076)) (q (w 0x9c0e982af00d2 0x127401d8233111e 0x223c1198bbb0a1e 0x221a0c3c5690076) (w 0xec4478187091e 0xf3c11288b88077 0x76435286a90c56 0x10620c3c03b004e))) (q (q (w 0x8961a683b70d7e 0xd3435f8adb0831 0x21641e782338566 0x212c2b58a5f0d52) (w 0x61c01d80270b96 0x896157822485bb 0x1e8c3e986611091 0x2d8c1b645118ede)) (q (w 0x297c3d387d70ee6 0x19041e782250a22 0x8fc48986a50d52 0x183c5258510844b) (w 0x2d8c0938af30066 0x144622288d50042 0x213428fca5f10b5 0x19041e782330a22)))) (q (q (q (w 0x50448986a50d52 0x172c2b5822500de 0xb740c3803b004e 0x270c2b582328283) (w 0x61c0a086a9079e 0x21620a0c03b004e 0x1ddc3e6866111f2 0x20a41e787db0f56)) (q (w 0x89616c8524830f 0x70436b8a6b0cf6 0x8dc50442dd9442 0x2e041bc841d0a02) (w 0x209c1598ab90d7e 0x9342f8866105ba 0x111446a812715e6 0x9361e788e116c6))) (q (q (w 0x18ac12680b91279 0x1a9435481870066 0x172c2b587591226 0x23540e48040830f) (w 0x106438887b106a 0x172c0fc864f030e 0x288424841878bae 0x212c4148b631562)) (q (w 0x7263bb87ab0fb6 0x183c16e836d1049 0x49c57980330d52 0x111446a802116c6) (w 0x26cc41540219226 0x1040e48021109a 0x193c0a081870bae 0xec01385cb03f2))))))) (q (q (q (q (q (q (w 0x1b2422e842e8043 0x29ac24a867b0582 0x70436b86db096e 0x23545b187cd1442) (w 0xfac47c4041888a 0x862b480208283 0x254047846308ed 0x5ae0b589e8830f)) (q (w 0x1a520e4ca691049 0x92e30785b90496 0x2dc2126c98110d5 0x2104188801b067a) (w 0x2b3446381dd079e 0x61c4bb85c30d52 0x118c4f480e111c2 0x19ea00dc24d1226))) (q (q (w 0x6c5f7424d8a2e 0x9c2e5803b0042 0x9c44a8401b8ada 0x2bca010c70b0e32) (w 0x74c10a4027888a 0x4c06e403b869a 0x2ae41f6841c85bb 0x1c6c32285ea86db)) (q (w 0x1176142837a885f 0x2f5223bc6151161 0x12744ba878d03a6 0x6c2e889f50ad6) (w 0x21945f188568923 0x18fc3af4495911a 0x21845758ab10df2 0x2d8c3ac87e910a6)))) (q (q (q (w 0x23840198495122a 0x1246248801b13ea 0x1fda25bc91513a5 0xafc3964511865a) (w 0x12dc33d87f1106a 0x111c21f89750066 0x8fc28589890046 0x124400d89f5093a)) (q (w 0x92c3af44478ad2 0x1ee43c387e90c7e 0x92c4b04491922a 0x2d8c3ac84910d4e) (w 0x6c4fa89150fd2 0x1e1c3f48aa68923 0x244c4fa89150f72 0x12441fe87590d52))) (q (q (w 0x111e2b484470036 0x22ea248c94703d5 0x1a9c33d8275035a 0x142c2cb84650922) (w 0x7e4488890b09aa 0x1fc43e0878f0ba2 0x27d4223888d0c62 0x111c56185690036)) (q (w 0x2f1c037401b8036 0xb6616c85ba888f 0xd4c06a819b0855 0x15b400d44918a9a) (w 0x212449088368037 0x96c10a44b793da 0x15e4239452984be 0x15dc1da86a08af3))))) (q (q (q (q (w 0x17ae11a89348ba3 0x198641283330ff5 0x16da396ca3910a9 0x24e20e2c5b9038a) (w 0x20a23a3c84b16ea 0x205a3afc8671472 0x2a822d0c82b0b42 0x1d8e3cf82ef03a2)) (q (w 0x1f6a3bbc43d0a61 0x30944aa4779830e 0x1e9e15684168f17 0x210a3d5c49b168d) (w 0x2e7a3decb7b12be 0x3bc49d47c1869a 0x22164ec867a8fe7 0x22c60bb817f023d))) (q (q (w 0x95626782550791 0x20a1e4c4a10f51 0x10d627584e7086a 0x1c32459ca39104d) (w 0xffc200826902be 0x9a618b883282bf 0x21d2386cbe510b5 0x18dc43548bb8c6e)) (q (w 0x206c4b38840918f 0x231e463863708c6 0x20544358a511075 0x231c4a3c91d127b) (w 0x1e863d0884c918f 0x17242e3867d118d 0x2dcc41548c78036 0x1efa4aac875102e)))) (q (q (q (w 0x22ec37c47bf888a 0x1c324abc85b109a 0x259c41e49618a16 0x25b6231892b102e) (w 0x47c483817f0835 0x28424e0c19f0a9e 0x205441d80eb03ca 0x19f44e0896d0ffe)) (q (w 0x1ae4025835115b6 0x3cc2b780de93a7 0x67c2a7811f0242 0xd142e385c90096) (w 0x20041c5858693db 0x161e40b882b1816 0x2032504c9d70fed 0x142c50482e91296))) (q (q (w 0x27b42e48587088a 0x241c0bf8bdc9297 0x67c2a7811f0b66 0x171c2e4804b06ba) (w 0x2fec40049ed8d72 0x205c41e8c251056 0x27b42e4897b1413 0x274c3af894b13b2)) (q (w 0x6c2e3856b0b92 0xd4456d892a8ebf 0x252c02088249297 0x21343d1884b153e) (w 0x15543af876f0fa6 0x6c2e3856b0bae 0x25b42b782548083 0x1e5c3fc475f86ae)))))) (q (q (q (q (q (w 0x1fd2174c2e90ffa 0x1d7c174880f12b2 0x1c344b0891d0c56 0x19f40208bdb08c6) (w 0x6c2e488c70b8e 0x1d7e381884a8e1b 0x19f438688371022 0x2e8400d85c70b92)) (q (w 0x1062b488c70082 0x3641ab854902e9 0x6c33e897c82eb 0x1ef2020c5690082) (w 0x2dfc33e870d922a 0x2fa23cbc01b0082 0x1734020801b0cfa 0x6c318891d10e2))) (q (q (w 0x1063cb8041111a 0x1023cbc00f1129 0x260c43840418ad2 0x18c444647bd911a) (w 0x231e14481f6912b 0x1fe618b832f0ff1 0x116a3bbc6ad0eed 0x1ddc358894b86a2)) (q (w 0x1062b680408eef 0x258641581271051 0x25ea101c3b90405 0x2314176496d93b2) (w 0x52c06e48c58cf2 0x18ac5124a0f8162 0x111448e8ad50b6e 0xb0c18f88c09423)))) (q (q (q (w 0x216c40083d1107a 0x23cc0468858863f 0xc7c35c868f0a96 0x10435c868f0a9e) (w 0x23a461243d18cfa 0xb0c075830703ba 0x114400883d0f42 0x19d42d7841e860f)) (q (w 0x6c40fb828b0512 0x16be159821d043e 0x25ec4ec856b13a5 0x152c02285af060e) (w 0x10435c868f0a9e 0x10841308a1a860f 0x87c0d88a9d03b6 0xc1a3d0c2b3043a))) (q (q (w 0x20da183c3d10cfa 0x212c59083d18cfa 0x153c18387fb16ea 0x1ae4020868f0a96) (w 0xd5c1af85a0860f 0x19f4426831f109a 0xd744ec8a08863f 0xc7c1a2835106b6)) (q (w 0x20ec174880e863f 0x25ec4ec82c306aa 0xc7c2a5854f05d3 0x185c32645a1860e) (w 0xf0c460c6770cea 0x12740d08087010a 0x1ae428385b302aa 0xba602082e90787))))) (q (q (q (q (w 0x23a624484311781 0x141c4968115163e 0xd5c44249d38d72 0x168418f850b05d2) (w 0x152c1e142e9860e 0x1043fd8b211096 0x276456888108b43 0x16841ab835f104a)) (q (w 0xba45ba8849106e 0xba633e83070626 0xba41a2835112d9 0x1c34174c307063e) (w 0x23a424543078cfa 0xc1c5bf431f8b56 0x153c52642e985d2 0x274c1e143078d7a))) (q (q (w 0xf0e35c854b0d1e 0x1ae41e18a1110e1 0xba443d8041092a 0x1a3c1a2897c892b) (w 0x1ef21a2c6bd0a96 0x1af41a288711422 0xba443d8041092a 0xd1606682ec85d3)) (q (w 0x1a3a24ac35f0d1d 0x12522d0c54f06ae 0x154450b45ab8a9e 0x23a650888588e1b) (w 0xabc4b6c9c90cdd 0x88e45d822292fb 0x1be642986f910c1 0x1012174c56d05d1)))) (q (q (q (w 0x26ea45dc0910126 0x98c02f49bb86b2 0x274e2558b5880bf 0x22420bcc08902f1) (w 0x12ac1d14891859e 0x24c619889308747 0x12f2240c5070901 0x4d409944bd8c3e)) (q (w 0xee156803a8267 0x2922217c069085d 0x1b44fe4a118d7e 0x13de04184f693fb) (w 0x2a6250bc3ed1825 0x178c2f04a1b80da 0x18f634f863c8bc3 0xc1a0d7c011035d))) (q (q (w 0x169c18f469f93da 0x9be049826e863f 0x2d522d3c6bf0f41 0x3b618080ef01da) (w 0x3be359843d0e51 0x2a3221ec50d0abd 0x18f449943b98772 0x1ace3038b288c7b)) (q (w 0x21e23d0c0c50a45 0x282a396c2e90e5a 0x19ba499c54d0a0e 0x19f44ec49ed8b92) (w 0x1e42505c2cf171e 0x3c3a74a25801e 0x28923a7c00d0022 0x235a512c00d0022)))))))) (q (q (q (q (q (q (q (w 0x215a524c35d0aa2 0xaa44f64a4b96fe 0x171c283892693db 0x28e428f49278d72) (w 0x2432289548a3f 0xaac2e3854b1192 0xd6c2d3800892ab 0x1142c385c90b4f)) (q (w 0x12c1f889068b0f 0xd742a785c9083e 0x25542c38307033e 0x21ec4fa82ab0d7a) (w 0xfc40a84587944a 0x3cc1e280df0556 0x12c4838121023e 0xd742a78a490b92))) (q (q (w 0x54635e8307033e 0x161a4aac0491179 0x162c167851f12f6 0xaf439685990b36) (w 0x1a3c33e83608a3f 0x147e2b6851e86c3 0x282a2c3c9931095 0x172424a451f8a3e)) (q (w 0xd6c2e6868e892b 0x19ec4cd88c48e5b 0x8f611e8776918b 0x87c10d827d03ed) (w 0xba42c58ace8eef 0x293648a88469417 0x141c347877d1179 0x1df62e386b90a96)))) (q (q (q (w 0x15b442b8b7f0b0e 0xba442685990b16 0x290a2c3ca0b104a 0x282e415850b12be) (w 0x241a521c9c51079 0x162c5214a698a9e 0x264c41d4a438cfa 0x16643be858b138a)) (q (w 0xba433e8a4305d2 0x29e65e288469487 0x290c11e8a7f938a 0x290e174867d0b16) (w 0x20d2071c4a301c5 0x4d41bf4a8393f6 0x2a3623285be9513 0x2cfa3d5c7ab00dd))) (q (q (w 0x1e3254bc645046e 0x3c09c837d08ee 0x8e454b8b3f0c86 0x219460d888c88ef) (w 0x2a9e1e786aa9533 0x1742558c96906f1 0x98c1e645798af2 0x204c528885e879b)) (q (w 0x254e18a89528ba3 0x2ad618a831d1019 0x20ba55ec8d510e1 0x11145b44acd8bf2) (w 0xad2567c87b10e2 0xa0633b866d0502 0x87222ec45d06f9 0x2a741bc4ad183e2))))) (q (q (q (q (w 0x26ec10e804d0362 0x1f9c45b4a9d808e 0x38a3c1c7830f6a 0x1fa071c085010e) (w 0x38c09c8b3517ea 0x8d402f837c916f 0x1ef45cd8ad5977e 0x4e42b5849d0f0a)) (q (w 0x10d42364aeb8ada 0x15ac20587a90f3a 0x2512205cba30946 0x10d6251849d00be) (w 0x1e1402f85650bd9 0x17843d446eb8dd6 0x5741fd8bbf15aa 0x15ac24e82350dd6))) (q (q (w 0x251660a8baa8bc3 0x2bac33e87bd0bc2 0x245440345e18ada 0x17ac4fc840a95d7) (w 0x27241e4440b893a 0xfbc1f681af079e 0x15b42b58ab90816 0x15b43de8b650bc2)) (q (w 0x102e35785788793 0x15e635e835d1381 0x17861ae819f14d1 0x292a3deca0b1049) (w 0x161c3de8a43047a 0xf2634083c90a3e 0x1d144e0c7d90255 0x1d12505c9970ed2)))) (q (q (q (w 0x1d3c512876916b6 0x2bce13f867494d3 0x3ec0c28191157d 0x16ac33e876d166a) (w 0x61609c86b90b92 0x1ae42e4897d0939 0x6161e48185079e 0x211c41c848d1045)) (q (w 0xf2428781848323 0x95c1e6837c830b 0x15bc24e82af0cde 0x4e42e4876d0d72) (w 0xf2404381850c9a 0x95c1e68378830b 0x15bc24e82af1432 0x1db40c283fb1416))) (q (q (w 0x1ae42e485ab0cfa 0xabc46041858792 0x25f6043849d0b4a 0x1b4c505c1d30939) (w 0x1a3c4be83fb166a 0x16ac33e818506aa 0x6161e486b90b92 0xde410c81350279)) (q (w 0x22414389ad06fe 0xf3460046d3810a 0x13043c2813500de 0xaa42e486d313da) (w 0x16ac022876d0da7 0xf240c286b90b92 0x26b6130849c92fb 0x57459e89ed0432)))))) (q (q (q (q (q (w 0x16ac022867d12fa 0xaa404286b90b92 0x87a4bec3c9030a 0xaa44be83551416) (w 0x17242d58045030a 0x28920c2c3c90d72 0x1b4a4bec74f1326 0x1fda369c76d0d72)) (q (w 0x2e2c4748b2f091a 0x229441548e98322 0x17c4474885b10f6 0x1b4c1e7815d13da) (w 0x16642cd897d008a 0x17242d581850b16 0xf243b686b90cfa 0x168c14586748da7))) (q (q (w 0x1b4c1aa868f043a 0x16642cd897d0552 0x16ac02281850b16 0x6161e486b90b92) (w 0x1da438d8a510ea1 0x4d40f98011001e 0x19bc28087850272 0x1932154cb010982)) (q (w 0x7ca2d1c087116e 0x17c57046d393ba 0x168c3698a19093a 0xaa659a82a90c56) (w 0xad4128825b06f1 0x25b2154c2a911d3 0x129c2f5871b04b6 0x15ac2b7849d01be)))) (q (q (q (w 0x21c0ca817f0232 0x19f415483cf07f6 0x12c1e486b90a9e 0x2bdc095496d830a) (w 0x27760f9874f144a 0x19342f2825b06f9 0x12742d28b011182 0xfec04381390ace)) (q (w 0x25b41b0867d0552 0xaa60c283c90d72 0x189c592826117cd 0x1304337878d1172) (w 0x127406e89fc8bcb 0x29a450c8643164a 0x2cd447485e50b46 0x168433e81850eda))) (q (q (w 0x3761e486b90552 0xdf44fb82570939 0x179658085050f1a 0x15ac24e878d0bd5) (w 0x1934071847700fe 0xfec04381390bca 0x1ae4154867d01ba 0x25f206ec1850792)) (q (w 0x38e2c585990b36 0x308a154c1391529 0x12ec00b800f08d6 0xf341bc846b9446) (w 0x1ae4339850f164a 0x1d3c4e88a248977 0x23a425d84f10a02 0xf243b681850552))))) (q (q (q (q (w 0x24f43df82228977 0x19f456786d30c86 0x38c25d862b0b46 0x12ee1e4876d030a) (w 0x143c49e81270445 0x49e35c86730be2 0x199424e864902e5 0x38c06e84bb079e)) (q (w 0xdf20b9c3c90eda 0x49c24e825b04a2 0x19f41fd813902e6 0x49e25d83c9030a) (w 0xfec0bb86850b65 0x12ec093865f0cfa 0xf2407180dd0d72 0xad42f5807e824f))) (q (q (w 0x22e4339847907f6 0x11dc2b5850f0f1a 0x30a40e88c1882e7 0x12742a7868d094e) (w 0x5dc2d9856b0ade 0xaa635c80870552 0x127415ac2611851 0x23a4339856b0ade)) (q (w 0x5cc15483fb166a 0x129c5f341738d72 0x15bc24e8969046a 0xaa63c6813906fa) (w 0x22e41ec8b0d0ea1 0x265c008800f0ed2 0x140415483fb001a 0x38c06e81730a0a)))) (q (q (q (w 0xf240c281270cfa 0x1fc2f5849c82e7 0x11dc2b5879d0f1a 0x2cc043846d0c9a) (w 0x2ac461442a98cb2 0x2cd42b5856f0f1a 0x5cc15483fb08ef 0x38c06e81270cfa)) (q (w 0xf3206ec1850792 0xa9424e40e3826a 0x202093c6b90cea 0xd820b9c7330f3a) (w 0x16b42d280df0232 0x1ae459a80fd0ade 0x37e093867d010a 0x49e4528a7d0d4d))) (q (q (w 0x64428782a98ba2 0xf3c13f866f0be2 0x1ae433e8acf01be 0x61402583c90eda) (w 0x17c1bc40df81ba 0x127411682a50ce6 0x294441c422d8d72 0x2b3a152c81310be)) (q (w 0x8b423d81731842 0x6141e4876d166a 0x37c06e808908da 0x143c09382a482e7) (w 0xfd41e78b190be2 0xd862fc8b6e824f 0x6442f482a9054a 0xa1456781270cca))))))) (q (q (q (q (q (q (w 0x37c0b983cf07ea 0x6141e4876d0d72 0x2a2438d40df81ba 0x532093c2370bd2) (w 0x19f44a34173846e 0xf2406f862b0c8a 0x2f9a06fc0dd030a 0xde409a813b12d2)) (q (w 0x1414116419186f6 0xad20c8c1910f1a 0x1e340e6893500d2 0x2f9a116c4c10cde) (w 0xa1402f8935135a 0x64454b8b19164a 0x37406f81850d72 0x88a152c3c90eda))) (q (q (w 0x198c0dc893d11aa 0x1414332878d039a 0xa141168a97054a 0x19f406e819104fe) (w 0xf2435c818501be 0xde42b5878c830b 0x37c0c28287051a 0x16bc00440dd81ba)) (q (w 0x11206fc6b906b6 0x1ae42e485a70b56 0x16642cd89dc830b 0x7362b588f88323) (w 0x88e34f859b0bc1 0x8b62808b9d0939 0x2c94235856b181d 0x3ec47e89dd045a)))) (q (q (q (w 0x7341118191166a 0x3740c2804b0cfa 0x282207dc3c90eda 0xa1e41e882b0576) (w 0x30441bc82210ea5 0x2774321856b1572 0x61456781910b46 0x1db406e80fb0c56)) (q (w 0x1efc49e40fb8792 0xa1c56781270323 0x2140a8876d0cfa 0x37407d81850112) (w 0x19140c841278792 0x2b3c33e8287024e 0x2240428151030a 0xf243b680dd01f6))) (q (q (w 0x190c287822c81f7 0x88c4ee82870322 0xfb40c2804b159e 0x1db407d83ef07d6) (w 0x283a07dc0dd0792 0xe94455841b033e 0x15e42e4804a824f 0x172406f4151860e)) (q (w 0x114507837d12d2 0xbb409383eb02a2 0x3ec46583a506a2 0x3761e486b901ba) (w 0x1ef42c58a430e8d 0x37428f82e90b0e 0x2a2409e40dd8d02 0x166c45b40df83aa))))) (q (q (q (q (w 0x49e604883881f7 0x1734023831f0b55 0x11a44e48a00827b 0x54627e85991746) (w 0x27e411c80df036d 0x3ec0d78b3502a2 0x7d45f48c151756 0x19f406e856d027a)) (q (w 0x18621a806081bf 0x27e45fa80e30f49 0x128459a80611746 0x1862b680fb035e) (w 0x13f4234837509dd 0x21941ec8b8a81c7 0x3ec60a86a681f7 0x19f40308a790866))) (q (q (w 0x241a030c0df0ada 0x16ac1af88bd0b62 0x37e2a585cd008e 0x2eac11b856b0dd5) (w 0x15b406f8be9182a 0x214044867d01ba 0x154c4fd406180c2 0x29e407d8aeb182a)) (q (w 0x18407dc56d0cfa 0xfec04480de80c3 0x152c023835f1162 0x208455a8b5e81bf) (w 0x4f64328847106a 0x127411a86230d25 0x5461fd80870c96 0x2b020c8c5f11705)))) (q (q (q (w 0x6443538a9b114a 0xf3c205813d02a2 0x18433e80fb01be 0x1841e78bab01ba) (w 0x37e2b588b880c3 0x29e443283d91756 0x17341aa868f0d5e 0x37c4a240fb8a96)) (q (w 0x18406e867d01f6 0x3ee5df849c81bf 0xfec09c8ad50939 0x74c24d8628827b) (w 0xa2414282170bde 0x3ec09e828d04fe 0x1abc06f83cf1756 0x173433e83550d1e))) (q (q (w 0x37e03080dd0a96 0x37e06f847700c1 0x18a403485eb0569 0x102c07d856b0f1a) (w 0x18406f83cf1756 0xf0c2b5856280c3 0x37e06e80610b8e 0x166c0ae8af307f5)) (q (w 0x19f428380df0786 0x37403085c70d72 0x2fdc4a08aea80c3 0x73403040df93ea) (w 0x4f6575880a81f7 0xa8c5d180e3035d 0x4d4026806f13fe 0x2ae43c283790272)))))) (q (q (q (q (q (w 0x18843238b350ad6 0x18406e863d01f6 0x1cb41838954809b 0x2a0a071c6bd0a96) (w 0x2efc5c240df81be 0x12740cf80df0be2 0x6bc2cc84fd0b66 0x1cb402683ef07da)) (q (w 0x1af42b680dd0a96 0x283c1be404d80c2 0x10841768969033e 0xe941a88a1715de) (w 0x152c396804d1196 0x277c03086bd01ba 0x292a026c0dd00c2 0x166411e877d1486))) (q (q (w 0x147c17485870f7a 0x13634080dd009a 0x18635c85c90b55 0xdf206ecab90835) (w 0x185c2f440df8462 0x25043ff40fb846a 0xf644234151888a 0x49c42d419190ca)) (q (w 0x6be57d879e824f 0xdf20dbc0cf0a59 0x7365c983ad04a6 0x75644385f9111d) (w 0x19c20fac45f0165 0x88e157821f04c2 0x7ca0f5c3d703d5 0x8c6231822d92ce)))) (q (q (q (w 0x2234418838b10a5 0x94e1ac8a2e847b 0xa165e58a670fed 0xa1e44888931065) (w 0xa263e58aff0f91 0x19e419081eb01d9 0x275c41340ed8a2e 0x54c1e541eb9092)) (q (w 0x107c55c8adb04c6 0xc44ea41538832 0x19445a680968063 0x25e58288f70ca6) (w 0xa5e14b85f70ca5 0xa8e421831b1061 0x1d42152cbaf17cd 0xaa6008800d001e))) (q (q (w 0x1e5a157c4b31311 0x98c20e42b58022 0x1eb4337426384ba 0xf9c3f942e98c2e) (w 0x138427685b2863f 0x45c187867e86b7 0x67c1ac80470e1a 0xd7e07a867e861f)) (q (w 0x3cc01c84690969 0x45c1af83c50cfe 0xa9c209841109ea 0x1f040e7830f043a) (w 0xd6402382ed05de 0x73c0f7821a8073 0x1ba1afc0fd061f 0x105a1bacadb166e))))) (q (q (q (q (w 0x214153821d1212 0xc2c0fb43c38112 0xc2e1e1821d082e 0xf0e56d87a700dd) (w 0x2b6c03782ad0615 0x2b42185c0af0896 0x11a41e280fd054e 0xd7c057830b090e)) (q (w 0x11c06680d50222 0xe601c854d06b2 0x1ddc0e984bf00dd 0x3d40238087117a) (w 0xe40c9842b01aa 0x11ba07ec54d06b2 0x64c3ee80fd002e 0x15340238039010e))) (q (q (w 0x3f600b85088073 0x3f4153c4bf0905 0xa9a07ec17f0786 0xf0c07e80af0896) (w 0x135c4fa40af82fe 0x2bc22c872901fb 0x10ac06a83c300da 0xd64023817f0326)) (q (w 0xe42e5854d01c2 0x2bc0cf8906815f 0x2be2a68359008e 0x36429684c30f81) (w 0x2be2a680af054f 0x10aa153c54d054d 0xc2e2a68359033e 0x105a1afc4690905)))) (q (q (q (w 0xeec5d9820f061a 0x120c22c80fc841f 0x44410785cb01c2 0x3cc153830b01aa) (w 0xd642a68039015e 0xfc41e1430d808e 0xf0e27e8503078a 0xc3421b88f513e9)) (q (w 0x354088820f0786 0x3cc153830b016e 0x172c1ac80af01ea 0x245443f40398072) (w 0xe4023892e815f 0x3ce4ba887a8073 0x115a088c54d0071 0xab40ed420f87e6))) (q (q (w 0x1ca2153c21d0436 0x72a185c6a10766 0x194c3c9824503f6 0x186c39441cb8b72) (w 0x4063028100848b 0x2ab20dbc549036d 0x1a4c34b84ad028a 0xf0e28589f0861b)) (q (w 0xf2641f83d910b9 0x21f21e5c44510e1 0x211a1e6c8830bf2 0x23645cc43d7940a) (w 0xde40bd815c8817 0x60408f415d86fa 0x10d626884928827 0x4050843d0f5e))))))))) (q (q (q (q (q (q (q (q (w 0x115e051867a887b 0x115c06382d70cf5 0x52425986cd0de6 0x1a5c3498521049e) (w 0x152c39642d78a1a 0x146452044578d7a 0x19ec49d82ff0a36 0x5540d042ff8576)) (q (w 0x22f40438a0d0b66 0x178404384c88343 0x19f4183819f0d3e 0x11a6060852288bf) (w 0x1e12235c15b0b11 0x1eac1e7806b026a 0x11b61e7814d046a 0x170454680211141))) (q (q (w 0xf6c3528595052e 0x4438f802d07ba 0x1ce2010c00d001e 0x141c24142978eda) (w 0x35c0cd811888df 0x152c2e38afc8233 0x19f4381876888ef 0x121c21b899888f3)) (q (w 0x11e43a785c70a8a 0x44006803d006e 0x1d1223dc1f3001e 0x343c88a4914da) (w 0x1343f2800f0022 0x16344be448788f6 0x11ec02687e5090e 0x121e2e488ea88f7)))) (q (q (q (w 0xdc243847903e5 0x1d34008800f001a 0x29242a281ae88f3 0x4ac1a886bb0d1e) (w 0x3401b848708f6 0x11ee3a68011001e 0x11e623d84790e9d 0x11e42e387030e9d)) (q (w 0x121c0f9867d0ed2 0x44007800d006e 0x2743f244798e9a 0x8b2253c04d08f7) (w 0x19f43b48463092a 0x8b635c84a70a92 0x150434783551381 0x265c33e87690d72))) (q (q (w 0x8c42e484a708f2 0x19f43b4822d0e8a 0x8b423b874e845b 0x44006803d006e) (w 0x16344d2422d801e 0x6402687e50463 0x3c0068011045a 0x1cd42b98ba288f3)) (q (w 0x8b400c84790462 0x8b6007800d0022 0x1d144f3868b0aa5 0xd041ac812b0ed2) (w 0xad4159821d069a 0xdc3a6801b1306 0x8b4008800f001a 0x1d3c23d874f08c6))))) (q (q (q (q (w 0x23041a681da88f3 0x141c2e5821d0432 0xdc5d182b30d7e 0x44006874d0d22) (w 0xd920edc479001e 0xb5400c89a50b1a 0x76c3aa802b0c9a 0x44007800d08f2)) (q (w 0x141c2e5848883b7 0x11e6246812a86cb 0x15b423dc7610fc9 0xa5e1e982968913) (w 0x44007800d0912 0xaa224ac1db132e 0x163439a802108da 0x1ce432586310d4a))) (q (q (w 0x125400c848907a6 0x265c008800f001a 0x62c3e3402183b6 0x180437186d70e22) (w 0x229450e8a9f0bfe 0xcf43a2812b072a 0x1d741888313068e 0xf3c1ee83db07b2)) (q (w 0x22c01683c50e9a 0x44007800d0e3e 0x26fc0ed899703f2 0x11e2236cb0d0042) (w 0x1d3423cc311067a 0x26fc0ed8997078a 0x8b433f44898042 0x76424e44898912)))) (q (q (q (w 0x11ec23682a90256 0x26fc246848907f2 0xfe60ed89970042 0x1a9c1fc86310031) (w 0xfe60078011001a 0x156429a84290925 0x1d72236c5130b1a 0xfe41e783d908f2)) (q (w 0xf143a68021137e 0x265c008800f001a 0x914185402183b6 0x2604297897683b7) (w 0xfe629f8afc848b 0x165c54f852f17c1 0x3c006871f0116 0x11e601081f30022))) (q (q (w 0x1cd439c85710281 0x13dc0958513070e 0xff4008800f001a 0x840f982450552) (w 0x1aa433f83cf045a 0x145c28a822d08f2 0x9162b487348283 0x3c23285350b1a)) (q (w 0x11e60a08011001a 0x3c39c89b30255 0x912244c011001a 0x3427b83cf0ec2) (w 0x12241fe8011001e 0x44006800f0eba 0xf5453186e6848b 0x125615f82c10d92)))))) (q (q (q (q (q (w 0x4ac30584a78cf6 0xfac23e84f70e8a 0x1d7423c8a9f048a 0x22c01683c50e9a) (w 0x44007800d0e3e 0x50401081f307fa 0x18fc26a85c4848b 0x50433d44799226)) (q (w 0x79423285c28283 0x12b6122802103e6 0x1b9c1f380e70609 0x2fcc3a284ad0d92) (w 0x268c09587390c82 0xaec16182c7058a 0xc940f284790282 0x1c7c045802d048a))) (q (q (w 0x7cc008800f001a 0x39e116889f0042 0x5060108b9703e5 0xfa4393859500f1) (w 0x3c006871f005a 0x5bc1b383fd0022 0x1a8c0a089a3048b 0x25ea0a0c02103e6)) (q (w 0x39c3c8899105f6 0x5040078011001a 0xbc5f58ac485f7 0x30c49889910a16) (w 0x11f40958745095e 0x190417d875d09ee 0x1d341e781410d4a 0xff438f808b078a)))) (q (q (q (w 0x8b444f802103e6 0x4400680e70f22 0x127423d402f801e 0x18c415482b501f6) (w 0xbc3538b0d0c56 0xba433481ae805f 0x1cd435f801b0ad6 0x18c41548761056a)) (q (w 0xf3c3538b0d0c56 0xf7c3ae84f70676 0x39c01787390912 0x227c008800f001a) (w 0xff401081f3045a 0x161458d8790805f 0xe1c58640e78d6e 0xcc415e80e70552))) (q (q (w 0xbc3aa81a70256 0x7cc0068011001e 0x39e116889f0042 0x18e435282451619) (w 0x7cc1548a510c6e 0x3c07387390042 0x1d52073c011001a 0x44006802f0056)) (q (w 0x247a017c0e7001e 0x7941ec8305037e 0x7cc0178997066a 0x39e116889f0042) (w 0x141c24284371311 0x1cd43a7801b0283 0xf401b876108c6 0x3400788e5056a))))) (q (q (q (q (w 0x69e11685c30022 0x1cd43a7801b07f1 0x69c3c8876108c6 0xad401e80370b86) (w 0x44006800f11ca 0xfc23a41a7845a 0x3c41fc874f035f 0x1b74054801b0dee)) (q (w 0x1d842cb85390e6a 0xf438f8037005a 0x1aa447282b51206 0x3400780e70c82) (w 0x69c2de86790022 0x8b401081f30d4e 0x6bc0a0874e837f 0x2a400d86f701e2))) (q (q (w 0x165c26b87350dba 0x1c7c01b802d0ec2 0xad448186a9007a 0x16f4073864111ca) (w 0x840f986a7034e 0x340df8791045a 0x100a073c00f0022 0x2b740c686d7052a)) (q (w 0x1e42078c3351696 0x22c0d780f10ad2 0x1c043b087350dc6 0x1aa447285970dba) (w 0x3c006802d0e3e 0x1a9c32089030022 0x840f9802f132e 0x1e42078c22d113e)))) (q (q (q (w 0x5063a783f912f6 0xad401e803701e2 0x39c3b087350036 0x34007801111ca) (w 0x118c0a040f1845a 0x1d8439a801b01e2 0xdc47282b501ce 0x34007822d007a)) (q (w 0x4cc3c240378022 0x3ec0a68b4300d6 0xaa43158631056a 0x265c1e987390c6e) (w 0x3c01b83cf005e 0x26fa01ec011001a 0x1f9414b846d16c6 0x228415a8719007a))) (q (q (w 0xb431f86370c62 0x265c1ed83dd0e3e 0x340078037005e 0x39e352803d8022) (w 0x15ac45c84a70255 0x1b1428b84410e6a 0x1c7c07385951142 0x2b6454683db07ba)) (q (w 0xb401081f3007a 0x265c1e987390116 0x3c01b83cf005e 0x2caa045c011001a) (w 0xaa44a882270486 0x11045468ad90116 0x1c2c01081f3007a 0x39c2ca88a10e32))))))) (q (q (q (q (q (q (w 0x3438f802d07a6 0xf6c1ee8011001e 0x22e0178997006e 0x2634258891d0085) (w 0x1d5414b8019149e 0x1654367873f0116 0xf741ed803d01ce 0xb40178997006e)) (q (w 0x44007800d0e3e 0x1c82006c02103e6 0xb8c16f8149049e 0xec455d87b2801f) (w 0x5640d982908023 0x95c395806f054a 0xec435084c70736 0x8603482b88033))) (q (q (w 0x1bc53b80b11435 0x131c00980210eb6 0x132010c3b10d42 0x8400c802d8ae6) (w 0x863b088028033 0xfea00cc6af0031 0x160c3ad402f8112 0x201c27a881c806f)) (q (w 0x1a1c3ab403d90da 0x1a3a045c5a101b2 0x23ea073c3510d7a 0x9e435440f186b2) (w 0x11c1b2412b8d4a 0x94415b41338a9a 0x22845b188b48283 0x208c4b3880c829b)))) (q (q (q (w 0x67c2a6825282b3 0x2ae41f7841c834f 0x1854282866c835f 0x20c040800c8367) (w 0x281c56d84468103 0x3ac07c4083869a 0x1fe03f8080837f 0x20603782ad0f31)) (q (w 0xde20f9c3ef0019 0x9840eb422d87de 0x114c44d807e83af 0x19041f086a68487) (w 0x94e11c837c848b 0xdec5c6814f00dd 0x9e61e1899c829f 0xdf41bc817b07f5))) (q (q (w 0x21b448a887082f7 0x1acc30381ca8523 0xa5e15d88308397 0x14b20b6c3f502d9) (w 0x139c2f642a58986 0x21c01742a98bd2 0x190c322800c805f 0x43c04f80ca856b)) (q (w 0xd4410140cb821a 0x108413f82b68407 0x34403f42b98836 0xeec101875a81a3) (w 0x6b42e142038d62 0xaac59d42e38cf6 0xc161de8a5285f7 0x20421b2c99b1041))))) (q (q (q (q (w 0xd9420d83eb1366 0x1fd40cf880d1042 0xc16182872886cb 0xd963fa819f06ca) (w 0xe1e1f582411021 0x5cc31885f51035 0x90440883ab1042 0xadc5a88387103a)) (q (w 0x107c20d828f04b6 0x67c4068365070e 0x301415b41738fea 0x2072120c4171806) (w 0x1afc12dc821122a 0x28c418981730d6e 0x5ce40683331466 0x53e263805f029d))) (q (q (w 0x206a1b2c48f1035 0x38407c43878bf2 0xf1612e87288737 0xf860cf86bf0841) (w 0x1c7403c85930745 0x89e26882270e1e 0xdf4058814b0021 0x19ba008c3b10dfe)) (q (w 0x19ea058c28b04fa 0x15f42b6814b8786 0x1a8400383b513b2 0x1e2c0867d0d5a) (w 0x9f630f86130d85 0x23444014007800e 0x2d605a807e8747 0xf9e42e83d3109d)))) (q (q (q (w 0x21a440c8703107d 0x16041df43e98a26 0x105e2d4830487f3 0x209a223c58d1031) (w 0xd5444c4453933a 0x11ee2b4804c88f3 0x21fa16bc2d712e9 0x19f4547876108f6)) (q (w 0x12163b0887e88fb 0x4fa244ca3f1791 0xd141d2837d045a 0xee42aa848912d2) (w 0x22344e28b7f074a 0x20740f28b670406 0x19f442188310072 0x11f41ae85510b1a))) (q (q (w 0x285c57784208073 0x116a1a2c3a50dda 0x273c01c42038406 0xbb201cc67d1086) (w 0xd7455080d9076e 0xaec18b8a5a8773 0xab425486da8913 0x6e40e089bb0d92)) (q (w 0x8f41068a9c894f 0xb941538777118e 0x1bc436480c90346 0x20c407f87b90f0e) (w 0x2d8c36d41a3808e 0x145c3e684a70346 0x1ac44468a210a2a 0x122440e803d0b9a)))))) (q (q (q (q (q (w 0x1e1c17a82bb0cf6 0x11c407f87e90f72 0xee4418851d0aa2 0x21fc026857506ba) (w 0xe6563847d0072 0x6da01ecb9b1119 0x37a0d1c01503ea 0x1042b2807f1572)) (q (w 0x2a842b087a9045e 0x144c43f81a30ae2 0xf448e899d0c56 0x20c4563803910da) (w 0x3641528374807b 0x174c1ae8549007a 0xa5c4e6403d8072 0x15cc22d884310fe))) (q (q (w 0xd7435885850cfa 0x84c34184208083 0x35c0cc812102b6 0x10418385d3007a) (w 0xf62a4803906ba 0x5d2020c0d9174d 0x130c12140d78096 0x15240098015036e)) (q (w 0x113c0ad806e8027 0x2c9c23c81d300fe 0x4c06c8357131e 0x14b401c867d01ae) (w 0x272a009c54901b2 0xf60098831007a 0x37e2b989cf10fd 0x20c406f803d1119)))) (q (q (q (w 0x4e33e88430026 0x67c2f0841308bd 0x234c436403d86ba 0x13443f88770072) (w 0x97403740138026 0x131c20d841902aa 0x37e28588dc8073 0x1ffa090c8950d4d)) (q (w 0x8ec29b893901d6 0x56e009880682ab 0x4fa0bac0471139 0x4ec03f4015802a) (w 0x336066807e8277 0x1fa067c0cf00fd 0x4c403f4137826e 0x1fe069807e8263))) (q (q (w 0x3b2069c0070405 0x16c0e540ed8a2a 0x4fe18d82fe80b7 0x1a9a0ccc67914c9) (w 0x6de31a81a387b6 0x2fb20e5c3dd13c5 0x15a442741f596c6 0x172c13e86768407)) (q (w 0x124a106c2b30a0e 0x156421e812900ee 0x107a03bc50d0ab6 0x29d2109c19f0686) (w 0x212a117c1c10332 0x8ee1a8800b11a6 0x221211ec02b1295 0x12da121c2f50a1a))))) (q (q (q (q (w 0x18c442b86af047a 0x8f617a885316fe 0x1eec25b859311d9 0x2cb430688b511ce) (w 0x215c424869302ca 0x90c11e80070476 0xbd43b787d30f46 0xf44026884f109a)) (q (w 0x2dfc42b857d0477 0x2eb41818824847b 0x20dc0f28a4901ce 0x1ae42e3868f0626) (w 0x102c3b082028487 0x8ec2a0867d0486 0x1d7c41b4203847a 0x80e40882030cfa))) (q (q (w 0x1fec1aa87d91049 0x24030868f1092 0x150435c82030b92 0x19f441b823d0476) (w 0x2924025803c8407 0x25ca11dc5410012 0x624201423d8a92 0x14845428b328313)) (q (w 0x1afc078424392ea 0x164c1494297833e 0xa961a183e08527 0x1ba153c63f11c5) (w 0x106c20c819d0562 0xf5a172c6bf15b6 0xc0e0ea82ff8cfa 0x208440583390646)))) (q (q (q (w 0xf462fc88048773 0x2814209c67d03a9 0xe1c1e883230672 0xc7418143b98772) (w 0x17e442f843d866a 0x10f4432444f870e 0x235221ec44f1042 0x7f6438890f03fa)) (q (w 0x3643b18a1f0799 0x208423181fd10f6 0x113e18983b910e2 0xc4222dc4ed0e85) (w 0x16344b781dd154e 0x19b45c4801b079a 0xc4c33e88890be2 0xf3222fcb8509fe))) (q (q (w 0x116c336801b01f2 0x10f433e85f101c2 0x2e1422784ff0772 0x2e1422d845e88f3) (w 0x113c1dc843d08f2 0xfc41f9800c889f 0xc440ee896e87e3 0x67c17d445b87e2)) (q (w 0x113c22d80f5137e 0xc4c1dc843d1112 0x10f45c286bf170a 0x35c0fe887a889f) (w 0xf5c19281d51492 0x10f41dc8b85089e 0xcc418140d79042 0x35c41a81fd862e)))))))) (q (q (q (q (q (q (w 0x17e443540d79042 0xc962fc88748607 0x35c1c381fd1599 0x26e2cb809a83fb) (w 0x17e430787e703e9 0xc9428588c4887b 0x113c4cd8b26889f 0x7f406b83b90626)) (q (w 0x17e4307878281af 0xee6158875683fb 0x1932227c7030605 0xf3222dc66f1432) (w 0x1ed4549445f8b1a 0x10b426985d90926 0x1a5c0a2855d0ab6 0xa74201442d809e))) (q (q (w 0xd44005844e88f3 0x234c1e6447d959a 0x1274253c3030d22 0x84c45483d68953) (w 0xdb4315828d181a 0x1b4158845b0cde 0x1d0c253801b0952 0x1afc34085f10d22)) (q (w 0x19ba1b6c19f0f6e 0x166400682ab124a 0x1a042f8801b0b36 0x129e2c587b70d7e) (w 0x59c269842d03f9 0x1aa409587af0ab2 0x59e286860d0d4a 0x162c34884a7079a)))) (q (q (q (w 0x2614078436d86da 0x1edc35f819f0b16 0x340c0811881e3 0x19bc15882ab00de) (w 0x141c28085d50096 0x4662a186bf0a0a 0x18ac08c8b110ead 0xc9434080f10d4a)) (q (w 0x1edc35f858b06da 0xa3420e40f18be2 0x1a5c337845b0702 0x1a043db85f10baa) (w 0x4644cd87988233 0x3c43a187570562 0x1afc0cf836d064a 0x23bc56640f18f6e))) (q (q (w 0xf5c34b813f0702 0x14043f383cd07e2 0x1f445c085f90036 0x17c435389030c56) (w 0xf4435f86811246 0x1edc159869101e2 0xacc35f89b7079e 0x11041e641198f6e)) (q (w 0x2e0433b862b0036 0x1a4435f86810be2 0xf5a09fc7b70566 0x8740dc834104e6) (w 0xacc2f880b10432 0x6c04e83cc8163 0x1a4434087b70162 0xd0418f83d68163))))) (q (q (q (q (w 0xe041ce8419087a 0x2b340198a9f0162 0x8cc1818045001a 0x4fc28285070a02) (w 0x1a4407886bf1246 0x4640cb87b70566 0xfb401d81628163 0x1404037800d1212)) (q (w 0x2c343158b810a0a 0x17c423880450d4e 0xf3c3db82b301e2 0x4fe2838a568077) (w 0x2c409f803b0605 0xacc08c8197033a 0xee3db86bf0be2 0x2884566833b05c9))) (q (q (w 0x268c0b783d703fa 0x99c14686a50d4e 0x19bc22d85050c56 0x1afc30685f10cee) (w 0x2c63488a9f0f6e 0x46627885b514f5 0x280c08c86e50cd9 0x11c42ea80b1051e)) (q (w 0x1edc35f86810be2 0x2c61c380f107a2 0x1d5c192850b08d1 0xcc491843c8233) (w 0x18ac00d866c82c7 0x164c3538181879a 0x86634085f102de 0x86435281670301)))) (q (q (q (w 0x1d5c192811902c6 0xf4435f86810be2 0x141c3488a9f01e2 0x1edc01d80b10606) (w 0x13c56f872481e3 0x268c10c81e302c6 0x18ac35286a70b82 0xc0c28380f11622)) (q (w 0xe1c0198a9f0162 0xff42f886910076 0x4fa01dc7b70d7e 0x472058c6bf0566) (w 0x5ac35440cf819e 0xe1c244847c81e3 0x19f42a083d70012 0x1a443db803b03aa))) (q (q (w 0x464026845e8233 0x466348803b03aa 0x1edc57b89df0605 0x1a4401d81d5064a) (w 0x115c0c2413f870e 0xec0ea87b7027e 0x231209fcacd0d22 0xc9402683cd0a1a)) (q (w 0xec0ea813f06a2 0xec209413f8d22 0x279c1eb41678d22 0x1a44231811902ce) (w 0x1524059889682cf 0x144c1e883cd047a 0x4642f8893902ce 0x1a4401d81d5027e)))))) (q (q (q (q (q (w 0x151446b40b38f6e 0x1edc1a880b30606 0x4fc348803b03aa 0x3ae07581ba8167) (w 0x241eb838701ae 0x29242a2867d07a2 0xec0ea813f0f6e 0x59e0598acd0d22)) (q (w 0xf5c0048387089e 0xec0ea87b70cfa 0x774243416b8d22 0x1edc3818a15070e) (w 0x1141e880b3159a 0x75409f816b0a92 0x59c18186910076 0x1a4401d81d505fe))) (q (q (w 0x2ce19f8b268077 0x72c307816503e9 0x248c0c38033054e 0x16fa09fc03b17e2) (w 0x4720b3c5c304ee 0x122c21880cd17ae 0xc3c283854d1266 0xf5c56680cd808e)) (q (w 0x1a441898321065a 0xc0c01d8bf10f6e 0x5940fe416b827e 0x2a7c4b8860d07ba) (w 0x11e20c0c03b17e2 0x22d40fe871302c2 0x193c3cd8165126e 0x25c4491860d0f6e)))) (q (q (q (w 0x2a7c0c0803b17e2 0x5ac1e8418183f2 0xec5f88181066e 0xec0b28bf082d7) (w 0x100c31580668303 0x58c1ee81610d4e 0x5ac06b8181153e 0xec5f885f10d22)) (q (w 0x4fc18187b70a0e 0xa4c0b2816280cf 0x6c06bca9f079a 0x2fc4340869100ce) (w 0x3a429b40678076 0x6820b1c5130b1e 0x19dc347816b8422 0x6062e385070a96))) (q (q (w 0xc0c07f803b0be2 0x19c0ea87b7027e 0x7543db86b90d22 0x35a09fc69100ce) (w 0x1a4403381d5009a 0x167a06bc03b17e2 0x4fc1e880d906ae 0x1a4403381d501ae)) (q (w 0xee01d8bf106c2 0x35e35c85410d1d 0x21ca09fc03b0d25 0x208a0fec8030186) (w 0x8463fc87f70646 0x22e210cc28d1779 0x118c42c423d8ae2 0x1b8c31d8a6e84cf))))) (q (q (q (w 0x7c429442738526 0x7c61f8800d0f4e 0x16ea05ac0d10169 0x26e443f40d1887e) (w 0x18bc43e427790da 0x394451428d90fe 0x1b43ab40e981d2 0x23a433b42ab8106)) (q (w 0xbfe28386b9124e 0x171c2a580490341 0x2c020d0c5070d72 0xc0e57c808909d6) (w 0x193432d82510bd9 0x2c041ad84a51182 0x224042859c861f 0x1d5c2d9830f063f))) (q (w 0xc0c23b81150ad2 0x1a3c283844d08a2 0x1ae42e381a10a96 0x14b40898b1e8607) (w 0x1ae434785070606 0x44e0d0854b0b8e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980582641),(4,1121528812863496361),(5,1121528811856863416),(6,13825851550),(7,168798166265849651090648259019180498616324),(8,9335034388832285180068),(9,136905305038960),(10,981891931754954907),(12,139104932552885),(13,16644907227),(14,145140366901257),(16,119856968482840),(18,30789882634260),(19,109956867629073),(20,188186834760201105790816354310),(21,16980467905),(22,16980582619),(23,113812339941558),(24,193134968324319696343904960528),(25,7),(26,20770769650274928057660222369867808772),(27,140754468823228),(28,9445800424966601539768),(29,15704498285),(30,75263602165276549213003912),(32,959367338091905177),(33,1513254010252525640),(34,13423018121),(36,11275534473),(37,13423149193),(38,16711901396),(45,34156212890492915874398212),(46,15089778950057228369924),(47,1941693),(48,136905372278937),(49,6693457639697236299200673411006531),(50,4899495972),(51,128651250049133),(55,13691617436),(59,449219581772658368276835742474102397698069),(60,14942214005766452543494),(61,6107578441),(62,9445818464105330507901),(63,959373385405841557),(64,77378779596216434196447385),(65,959378883769442473),(69,1153058408100176025),(70,696393),(75,2292184664665414968970542619787270),(76,87052841849187312695705621),(77,671775),(78,745545),(83,1270064574820999191),(85,270246767524896803),(86,10404224894390134603803),(87,131956026089562),(88,1085497266058829993),(89,959370087005331609),(90,7158151941202839290006),(92,954869236425367636),(95,292764765661798420),(99,10182836931263069331474),(100,10182981046451145187346),(101,683368291194011359987143745544),(102,596757224049510821573648785561),(103,534854479429344209761427701896),(104,5704802340),(105,9445872513347166339253),(107,1121528813937402040),(110,77378779596217534916264096),(111,696399),(113,9187523498183942021313),(115,1121523865061171381),(116,1582191371073917380032056185110532),(117,252231819259617305),(118,299606577595803869794619490308),(119,16980517045),(120,6308831263),(121,138552693194772),(123,122608164495519),(124,745494),(125,1085498367852109997),(126,1135039061720350742),(128,14315182367881767813124),(129,4611938249145994944537),(136,905329640121639065),(137,9187564033329031807144),(140,1053948424066277471),(144,138554572243006),(145,6936817996528263774271),(146,145656473317014449963139841713502645436420),(147,7822284278447064465472),(149,770095),(150,101167217483883),(152,873801142919995547),(153,1085478024403820697),(155,873801142920011931),(157,986394983572717723),(158,138554572472344),(159,1917053),(160,1080961229026320552),(165,14631469106),(166,2535494333006857696486395681488900),(167,130305081458875),(168,900803494062628917),(169,633901471185425953764293410992),(170,900819991233544274),(172,819754099502792756),(173,136905304703000),(174,8818408461728264667306),(175,1182062007975449688065839053446145451065827346),(176,270367),(177,6107160601),(178,8389140509),(179,573487),(181,5192871328002725055031778764791960),(182,1058448729051619482),(184,7449755727),(185,810740300024061992),(186,65289410674559257953902742),(188,932356736383549611),(189,7084396503850965909674),(192,77380440019382240596721816),(194,9187564026181669257385),(195,598033),(196,2398355983548685738009),(198,1297054836638056472),(200,1135012671428460607),(204,382851601817575460),(208,9187564026731357864088),(209,7382507567),(211,905329639316201622),(215,77378779596215884910428319),(217,9445818464107142906061),(218,102266125508775),(219,7583834159),(221,252231819259617302),(223,6107357209),(226,32644133314793692962357254),(228,864793395116884020),(229,532511),(230,7527113854721228750996),(234,1135043461243666541),(235,130303403532450),(236,8892389092256921264297),(237,140754468823227),(239,35737819226147),(244,7382507551),(245,864793395116785728),(246,10846928735012546469922),(248,4178654278824748253938819565600904),(249,927847638929727662),(250,309508585498276155863186063364),(251,100067236438178),(254,8043735262827290992661),(256,14462675240287337824262),(257,16711630906),(262,9445872508949656772777),(263,1076469725302087863),(264,819754098428944425),(265,9445602264933259935897),(268,131405465510039),(273,596759038582046463027678879880),(274,3136315825087020687397),(275,15786103801519406409080031750452805638),(276,737844302235972945069583220773),(277,68727060471853),(278,869298094726267039),(279,46733002711075),(280,925787),(281,8892249483967611707561),(285,9187564033328494854297),(286,8670956120072623972533),(288,594269556538388465365521072288),(289,210474591613369795520520830980),(290,483375),(291,11216124833512066236456),(292,490928097269751840),(293,1024045),(294,409619),(297,1058449279075770522),(298,76171108344352201986490524),(301,138554572603432),(305,9445800424966601416864),(306,8892199941622327484576),(307,109964048261184),(308,9150395774467387613225),(311,1765445142078300166),(312,1342104577746755623),(313,117571983970617764389978118),(315,1080983770759037022),(316,119860994957365),(318,16980517101),(320,633898146602654634422681567400),(321,14462675234789779685392),(322,819754098429468729),(323,1116998272919437369),(324,98967321247761),(326,1080992568060010586),(328,138554572865608),(329,6107439135),(331,1085473625820438681),(333,11215908654132681343016),(334,11216124826914795126824),(335,11216124835161333678124),(336,11216124835161333661736),(337,8855256909476933795897),(338,8892199941622461759641),(339,647241),(340,129758144356522),(341,117110941851817),(343,7315562573),(346,132507192090782),(347,1080961229026328744),(348,633897842784581568847280406688),(358,120894722026998438381764626),(362,1085498365570457769),(363,4612095892724333543428),(364,37386952531989),(366,954852741670437013),(369,5503500323),(370,8892249483967611732149),(372,9445818464107142906029),(379,62129789411383),(380,45084205047847),(381,77380144655275690619691168),(382,119860995285076),(383,5050916749743385040697780457660584),(386,9445872508949119828128),(387,136904768495769),(389,140754468831419),(390,309507679541907321824131284996),(399,14967062703),(404,292763116193030185),(418,5192913425217062210271895998496928),(429,1153052910743576736),(431,65289669037080275546824840),(433,292768064398008357),(434,128654135762984),(442,61662338072320388378099860),(443,1121502422705283220),(454,37783101236977822825758724),(461,1237083),(463,1541621604640814286542195166150660),(464,696397),(465,981868287355142168),(474,139101912670395),(476,132505446916273),(479,139101912703165),(481,14631469139),(482,16980484273),(483,116560313409685),(484,981890284097585215),(485,1135017065582338117),(490,193138594917351635189179219972),(495,66524413354025),(496,8892199941622528868505),(497,132507057873109),(499,981890284366020671),(500,981894682144735315),(504,113262651236535),(508,16980123837),(517,105565600006207),(523,9445872508950730514616),(533,65289410679062857581273236),(535,1085496716369977517),(537,16108044399),(538,12175328522440708546626),(540,8670888555083097137327),(544,901211),(547,119858042495016),(548,11953868503918762827842),(553,864790090005086263),(554,116561924366530),(555,136902688121001),(558,103366643802266),(560,85232627959588627222331413),(564,46734747344921),(565,1135026967093543101),(566,1486246157256081484),(567,8892303531561723658376),(569,139104127639708),(570,2271823016320594566124354790293510),(571,1121528811856904328),(573,2040027),(576,1121528811856904388),(578,131956025983038),(579,9187564022331767832712),(580,972894621191807017),(582,8389140533),(583,1024107),(584,905323042246467737),(586,1582191373190164825717605694226436),(590,1794220),(599,810731503931039785),(606,9335137999663073337517),(608,9445818464106941358256),(613,12396716462477425541128),(614,62129655504975),(615,1071985916615409820),(619,5704826902),(620,68727060938797),(622,8560262141533687939208),(623,9445818463006825767088),(648,6641512480203614920728),(664,16980336812),(669,28412339489775434634149892),(670,5503500319),(743,213307940339721),(752,9187347843501601792136),(766,1058458075168858268),(772,959372836119945369),(773,5503180825),(780,8670888555082895777973),(786,139104395894977),(790,1080992567658086484),(793,1139539911093215405),(797,14352066847730554765318),(814,1062978717293699247),(816,6862999526923884249145),(836,139104396091548),(846,5704851476),(857,7583735853),(864,14351864145614343290884),(865,15906717868),(866,14499438098204019703812),(867,1541621601013594069809542570573828),(868,14647012050793696116740),(869,14794586003383372529668),(870,14794631044877875544068),(871,15089787958356128956422),(874,3252489),(875,14315015698961427202052),(876,129758144053359),(877,14610163604140780027908),(878,14794640053176776130566),(879,14942204997467551956996),(880,119988027662287466500734994),(881,14351918195407746891782),(882,1957961),(883,14610172612439680614406),(884,117570176023058208151322642),(887,2367765),(888,3252501),(890,3252503),(892,1080969476168351854),(897,4899397673),(898,3252519),(900,30790016974879),(901,3219755),(908,3219787),(909,132507057873052),(913,8389304349),(914,1582186424452580546205703156662278),(916,2072748),(918,9445854480807251943593),(919,1085498367852232860),(928,8892402629444485013660),(929,9445818455308767862937),(932,1085489569477435545),(939,1745068),(940,47),(944,745534),(946,8043739782374401204373),(950,16980517051),(952,5503410211),(954,7583752239),(956,1638417),(960,7379517383580169338937),(961,579387977797812130688010534940),(962,112162938249370),(964,7583703087),(965,64079783811106482455773234),(966,112162871140533),(969,7248076835),(970,7248125993),(972,9445602263833278488729),(973,35738289111057),(975,828761848514101396),(976,46734747541533),(980,9298240007917838893258),(984,981884784526180375),(993,1058468521871622306),(998,8389042221),(1002,9445602257235134496829),(1008,292766415130648598),(1013,1071986469458370723),(1015,21460130551753330342887428),(1020,819738698890780713),(1098,138554572243055),(1104,14462598659850004201478),(1107,68727060570165),(1109,869299194237984922),(1110,869298094457921684),(1111,116560312819764),(1112,7969853728537095381128),(1113,864790090206412859),(1114,14499483139698522718212),(1117,35738154893329),(1118,8560262142083779338376),(1119,279253966913945641),(1121,7248453699),(1122,828761845627789394),(1123,105015575634082),(1124,8892402627796157341872),(1125,1121502422638174372),(1126,68726859587658),(1127,62129789820970),(1128,6107602994),(1129,6107603017),(1130,5704851492),(1133,1153060608667033781),(1134,671823),(1135,98959805005829),(1136,5),(1138,925758),(1139,745551),(1140,7084405511049885106344),(1143,77380144655277889508679840),(1144,1826878),(1145,8389140539),(1151,8389533732),(1152,3219739),(1153,647230),(1154,1004408282839171246),(1155,65288783480752204265234568),(1157,925734),(1158,1736709),(1160,925766),(1162,1024113),(1163,58337681405931764070031520),(1164,77380144655278989020307616),(1165,8389533756),(1166,901193),(1167,6308765751),(1168,7382507575),(1172,76473450290568017609162921),(1173,846777897162809417),(1174,9445818455308767592601),(1175,7969862727489610236040),(1179,490928097672495149),(1180,6308905033),(1181,544969643463712790),(1183,46734747541529),(1184,5704687641),(1185,544971292999589924),(1188,79791760677940109869613080),(1190,265743167897444377),(1191,7181180983),(1192,99740438883837766401540138),(1193,292768064330965014),(1195,1053958873923666004),(1196,45084674809881),(1197,1135006073419169829),(1198,119860189978695),(1199,5503410231),(1200,954873084245803060),(1201,7248453709),(1202,7181344845),(1203,4698071081),(1204,11476992165),(1205,507951),(1207,876582),(1208,532527),(1210,696340),(1211,876614),(1212,7584178270),(1213,696370),(1215,8389484580),(1216,876638),(1217,925769),(1219,7584178212),(1220,696388),(1221,5704925257),(1223,959366237774971033),(1225,6308929609),(1226,252230719546662932),(1229,1548413),(1230,5503377461),(1231,292768064599400474),(1232,7382425635),(1233,7382425641),(1235,7248191529),(1236,7181082669),(1237,614082641869839596455638401188),(1239,1058450378654703789),(1240,72845197051658138817970329),(1241,8389091381),(1242,1941629),(1246,10134208582),(1249,1135012671696896063),(1250,6308716599),(1251,9445818463005818880111),(1253,1080969472074711093),(1254,745522),(1255,6107357237),(1257,1486237360290619461),(1259,5503410229),(1260,102266796671027),(1261,1135017065582411858),(1264,876617),(1266,450591),(1268,6308831254),(1269,1004412131129745566),(1271,32989308706842),(1273,1080980467190964308),(1274,138554572963924),(1276,1058450378654703779),(1281,4464440855001540362265),(1283,959372835851509917),(1287,116558635663509),(1288,9335137999664952705217),(1289,9445602264933595480221),(1292,9445818463007429746864),(1295,745542),(1296,8389042205),(1299,9445818460807802511536),(1300,9445602263833815416989),(1301,279255616248537126),(1302,7584178238),(1304,819754099503210553),(1305,864790095776915513),(1306,3136198723250170437657),(1307,119860994990133),(1308,5704736821),(1309,50033483800629),(1310,5704925261),(1314,7181017129),(1315,18279075707227369154342205017261391876),(1316,1121528811856863385),(1318,138550679838774),(1319,508967236401635369),(1320,7181099049),(1322,544967994061987881),(1324,6107455538),(1326,6308716575),(1327,6308765755),(1328,2515296122368746694291070814126084),(1333,14351949740946371952644),(1336,7181156399),(1337,1927017100693637863179502787624964),(1338,5503361059),(1339,8744810636617775857818),(1340,138554572718134),(1342,128654940954676),(1343,1135039059707281467),(1344,382838407678042141),(1345,138554572701748),(1346,5704687635),(1347,1827007),(1349,30789077336081),(1350,901187),(1351,1080969475899916351),(1352,14499523693536048365572),(1356,76171181937660514345533548),(1357,131953475838004),(1359,79),(1361,544968544220520489),(1362,16710549521),(1363,12818694238),(1364,10256813081834014621720),(1365,210474894767211445208911839236),(1366,2210970833029067331860461986643972),(1367,14499546182396724600850),(1369,8388976681),(1371,3136212235698521317401),(1372,112163139592379),(1374,1135017065582338084),(1376,131954281144384),(1377,138554572243038),(1378,6308929606),(1380,103366643761309),(1381,68727060521013),(1385,14647093138680357363778),(1387,563016477834649641),(1388,7382310947),(1389,112163139592373),(1391,8389091357),(1393,465521072037501322492722258073),(1394,14295203930),(1395,1116998264529788969),(1396,46734747738185),(1398,116561117970482),(1400,752701396169895883961522225160),(1402,4464440851153048338457),(1407,30789882683409),(1408,633898146676441610717519790248),(1409,7583785007),(1411,7584178256),(1412,382851052867067929),(1413,62129588052009),(1414,876606),(1415,131945355190313),(1417,925713),(1418,68727060693040),(1419,8389533713),(1422,1135011022429913265),(1423,75264524574546076341141640),(1424,45084876136473),(1425,869298094726373530),(1426,138554371817629),(1427,959370087072440473),(1429,68726725025837),(1430,8389140525),(1431,51682751209497),(1432,1724175665335251888982071854546948),(1435,6936804533563641110676),(1436,6107439159),(1440,138551887888455),(1442,292764765661839405),(1444,5704753181),(1445,382841706615603229),(1447,6107602964),(1449,869299194237984938),(1451,15905824828),(1456,9187347844600777834632),(1457,1024077),(1461,136355146301551),(1466,116560715472954),(1467,869298094457921700),(1468,918840439138066596),(1469,131955623329875),(1470,64382827035356422594650261),(1472,8892402629995650359472),(1474,138554573144173),(1475,584364524697841972512619298978),(1476,138554169589871),(1480,1135035761173004412),(1481,918837140468826260),(1483,385065),(1488,105565599989885),(1490,131954281259072),(1491,824258248618221716),(1492,846777347407642777),(1498,138552693194835),(1499,131954281726046),(1505,138554572800064),(1511,1116992771199557683),(1513,846777347407683748),(1515,873798943896707223),(1519,864793395117015092),(1529,959372836052836505),(1531,1135006073419169900),(1532,954868686601961556),(1539,4563836963),(1547,1121502422705283236),(1550,1826926),(1551,128654941069364),(1555,9445674324177035165872),(1557,9150449850652828827709),(1560,869298094726373546),(1563,15052921508301967499330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e12181c40b0d55 0x193418182ff0c2a 0x60c0be8b010c56 0xd2c026859d010a) (w 0x16cc274858b0226 0x1a3c0d08b1f022a 0x1ae4283854b0b8e 0x18ac18141158902)) (q (w 0x167404280f71602 0xbc47440f78b16 0x5c3e18089144e 0xa0422a8b2501ee) (w 0x16240cd85b300d2 0x141c003804d08d6 0x1ae434781a10696 0x454089854b0b8e))) (q (q (w 0x1b4262828081ef 0x1ae4283811501ee 0x152c45e40f78b8e 0xfdc1fa800c8227) (w 0x163442e411586f2 0x17b427384a482fb 0x2c7420d41a18bd2 0xa061ae819f083e)) (q (w 0x67c50785690ec9 0x25a41bb837d045a 0xd4446583a5068a 0x6be0cb81ae85ff) (w 0xf22181ca8f0909 0x250443b430f8b1a 0x152c073432582b6 0x16340578882868b)))) (q (q (q (w 0xbfc1018a7f0697 0x1af433e804d01a6 0x245444140d386a2 0xd86026858d06af) (w 0x16445b18b970069 0x21fc4468ab30b26 0x1ee43c387e9103a 0x34c5e1804d06c2)) (q (w 0x13433e8302806b 0x1a9448a88948607 0xd606980350606 0x682093c17d024d) (w 0x10942304017802e 0x1b3436d86fb0d92 0xafc598852082fb 0xe7434c43038cf2))) (q (q (w 0x664181867a86c3 0xcc454281c70f9a 0x1b403485888607 0xe1e213867a86db) (w 0x1fd21cec04d146d 0xb3c108880f0632 0xacc35f82128423 0xf8402f8a18879b)) (q (w 0x46c2a6804a87a3 0xd3c1f04117822e 0xf5e15a8b808237 0x16fa1fac1970b5a) (w 0x1e2414d44139712 0xeec58a87f08537 0x24c04a88bb0fae 0x9c3ed44278702))))) (q (q (q (q (w 0x10b632a87e8804f 0x1f5a218c10f0f89 0xe041dd843d9176 0x24419c810e889f) (w 0xeec60b4455811e 0x19f41ec87ce88b7 0xc74552445f8f36 0x171c1a2431d88be)) (q (w 0xd1618e87d70ef2 0x1f143fc80eb0f9d 0x1f2c3bc8a490cfa 0x3ae18e87d7068a) (w 0x1fa218ec3951175 0x3ae0758345922a 0x1c22fcb130fd1 0x3ae07587f108d7))) (q (q (w 0xa2223cc4b90bcd 0xeec5bb428983f2 0xcfc05b84308777 0x6e404882eb05e2) (w 0x8240f287cf1516 0x1f2c2278093011e 0x14cc2df443195fe 0x1a940478091021a)) (q (w 0xe045d487ca821b 0x1de2227c8bb063a 0x11f63eb86bf0e86 0x162c08687c5089e) (w 0x1f3c54581b90d4a 0x10c43f8820903ca 0x436049808f08be 0x1f5c1a189bd0621)))) (q (q (q (w 0x6e41e786a3089e 0x7943e781dd1516 0x1fc4104810d0b7a 0x113e049808f0862) (w 0x244049840308f9 0x117c22786a90b16 0xa2419d82ee889f 0x2a2c0dc8455016e)) (q (w 0x1fb410481e50f9e 0x1f14049808f01d6 0x8f43f14289889e 0x16f45628a1f0fbe) (w 0x18dc3f3808f0412 0x24c20186a3079e 0xc743e5810d0122 0x1fc445d83850fa6))) (q (q (w 0x43614487d70862 0x1de4354858b0e85 0x1f1419a87d70d7e 0x3ac3f6810d0672) (w 0x266c20d420988be 0x1afc1898209079e 0x1fc40cf8b130fd2 0x1f1419a87d70056)) (q (w 0x3ac3f6810d0672 0x1fa42c587488413 0xcd43eb8b131302 0x1fb408683390f8a) (w 0x1e0c4f087db01d6 0x1d402780530412 0x13e038807300a2 0x1464c781d30ead)))))) (q (q (q (q (q (w 0x112c241845909ad 0x1bc0708bd70a06 0x15340238491023a 0x1f7a029c1d3039e) (w 0x14c5d34027804e 0x1f7c02787c9004e 0x2dc4ba87de804f 0x13c3e48051004e)) (q (w 0xdcc2ab86a8804f 0xaf400d87e313ae 0xfc41c087d307a2 0xa5c1f083cf07d6) (w 0x13c3e482b30d7e 0x1f2c19687d70d02 0x6e22f8313004e 0x14e1dd81d30e51))) (q (q (w 0x1fa431582d50ef1 0x1c602787c90c62 0x14141c08b570ce5 0x1a9c1e782e50832) (w 0x14c3f882b300e2 0x1ce35f804f0f92 0xe0415a81190d29 0xf3c48c8419032e)) (q (w 0x1afc15986a70d4a 0x14c3f8807300eb 0x14e038804f0f92 0x1f2c3eb8071085a) (w 0x6c3e28333066e 0x6e1898093012a 0x1fc42f9802b0fcd 0x24c04a8b170cae)))) (q (q (q (w 0x271c35340718fd2 0xf3c56d8505098e 0xacc35f82970236 0x1f143eb807100e7) (w 0xc6c19383210f96 0x13c3e4801b0f9e 0x1fa4029843c8037 0x1f2419e8381084e)) (q (w 0x2dc176801b009e 0x6c0478091021e 0x1f1402787c9067a 0x13c3e4833d004e) (w 0x17c41eb8066804f 0x2ae40cb86950a0a 0xacc20c841f0702 0x2c5c4d987e90fa6))) (q (q (w 0x1f7a029c04f0f92 0x1f1408780c30c4a 0x1f240478091079a 0x1f2c00d845f009e) (w 0x1afc3f44067804e 0x19c3f88b1700a6 0x1f241a080270f96 0x2c43bc4053809e)) (q (w 0x28a2033c04f0f92 0x19c30e8689077e 0xd0447287e90566 0x1adc1e7804f0f92) (w 0xfac3e989b30fe2 0x14e02980270f96 0x1f4c18e876d0fe1 0x1f2c00d88bb0706))))) (q (q (q (q (w 0x117c02987d7004e 0x1adc0a7830a8037 0x14e098806e804f 0x19fa033c3591361) (w 0x6e00d80718d02 0x1a52033c2b300cd 0x11ac3f6408f8faa 0xc5445d40918036)) (q (w 0x1f2c04887f1072a 0x1841a240938f9e 0x1fb402787c90f8a 0x25604887f10036) (w 0x1f2c1ec80e70fad 0x6c3f689410ec2 0x1ae41a24095812a 0x2543e783490d1e))) (q (q (w 0x2443f8804f0f92 0x117a04ac01b0fda 0x1fb402787c90b92 0xd5404940c38036) (w 0x2406b87d70cfa 0x1f7c58987e90127 0x30c02787c9012a 0x1f2204ac01b0fda)) (q (w 0x6c3f6804f0126 0x264c3ed4093868a 0x2542a0854b0fbe 0x25600d87ed0b1a) (w 0x61c3ed85cd0125 0x2543f1804d0a82 0x6c3f680910fe2 0x5ea00dc04f0f92)))) (q (q (q (w 0x13e0428087022a 0x4dc097849900dd 0x124a042c239046a 0x21e21287190bf2) (w 0x246347816b0ce9 0x24e267823904a9 0x256210825d0571 0x1824061c3b70ead)) (q (w 0x43604d872481d7 0x502087c2c30295 0x2b8c037411984f6 0x4c65e78854825f) (w 0x4de4bf8abd10f5 0x20a4438848d10b1 0xf0c1a888c48283 0x52e33e804d107a))) (q (q (w 0x11945b184930ab1 0x1b3c39d8ac50b1a 0x16344c0812b0526 0x53e00d8033153e) (w 0x13441e883f0786 0x52e33e814b1072 0x5ae0308a4901ed 0x1aa4095814f0219)) (q (w 0x52c4118a9f1366 0x20fc2c6883d0786 0x6c019867d009a 0x1a4433e8a4c809b) (w 0x20ec04e883e821b 0x210c02685c70ad2 0x1ba0a5c67d021a 0x15fc37281b305d2))))))) (q (q (q (q (q (q (w 0x210c35c804d027e 0x19f441d814b021a 0x19b432180e2829f 0x141c0b58181027e) (w 0x210c35c814b029e 0x4fa0a5c67d021a 0x434421804d07c6 0x20fa026c14b0cfa)) (q (w 0x1c421802d0462 0xb633e804d108e 0x1b5a026c01b07a9 0x6c45a410d8036) (w 0x53e00d86da8297 0x1b7a02ec01b00b9 0x6c36641818036 0xcc00d8078830f))) (q (q (w 0xcc00d86dc80f3 0xcc00d86ce8367 0x6c01986e2839f 0xcc00d86e68413) (w 0xcc00d88a0847b 0x9ee01986c084ab 0x492144c0330d91 0x1b12092c01b0066)) (q (w 0xcc36542b98066 0x1601980048587 0x2a42174c03314d5 0x6c53942ef8066) (w 0xc5600d87ee8617 0x802141c01b0505 0x6c01442018066 0xcc13740298066)))) (q (q (q (w 0x6c019853a84df 0xcc00d8a46863b 0xcf600d8aaa8643 0xe321a2c01b1559) (w 0x18ea1a4c01b0066 0x11d21acc0330036 0xe7a1b9c01b0066 0xcc0e2438d8036)) (q (w 0x6c53041c58036 0xf3600d86c6873f 0x25a018c01b0061 0x6c07640978066) (w 0x3e00d800e81db 0x2cc2186c01b0619 0x12521e8c0330036 0x5321eac01b0066))) (q (q (w 0x4020a6c0330036 0x6c02d41018036 0xcc00d822680b7 0xb5e00d82d6844f) (w 0x7d600d803303e9 0xf5e019801b0e49 0x90e00d80330485 0x9ce019801b04e5)) (q (w 0x3a6019801b01d1 0x5f6019801b02f9 0x6e019801b0605 0x11ec352863104ed) (w 0xd2c2a086bd0e5a 0x15f412d847b0afa 0x25744ac88028067 0x2ae420c425b8b1a))))) (q (q (q (q (w 0x122417f8a8284ef 0x150401689c50406 0x15f41a581f90d7a 0x2eda019c03308f6) (w 0x19f4019857d0696 0x254c41a403388f6 0x1ec40dd881885ff 0x20b411d80090422)) (q (w 0x11ec016867d10ba 0xbfa0ddc0330a82 0x1ec2108c3d9091a 0x8461ec82110ec2) (w 0xf6410887611059 0x273c4134211800e 0x11ec01682110376 0x44a108c67d0066))) (q (q (w 0x141c23b88c909d6 0x2c843fb41138b8e 0x44c4ce82ff9052 0xac40dd80490a26) (w 0xb410883fd0012 0x6ee3ab80330a82 0x8464098447123d 0x118c23d802d12ce)) (q (w 0x18411d816b0282 0xcc003867d0376 0x216459c88688283 0xcc07b847b0e06) (w 0x11ec0168211005a 0x17241aa80d68377 0x20541f4893881af 0x171c23d867d088e)))) (q (q (q (w 0x150406b81bb01ce 0x200a108c0330282 0x19f41f48b2100f6 0x1ae4045802d08f6) (w 0x6ec2a080e70b8e 0x1ee019814101ae 0x28ac3b2837d0405 0x106421083cf02ee)) (q (w 0x1ffc1918205051e 0xbac0dc896900f6 0x8440f280c306ee 0x6ec07383510b8e) (w 0x22c23d8541005a 0xcc0a080d70d72 0x1ee3b088188067 0x1ec3b0870310d1))) (q (q (w 0x216a03dc02d08f6 0xf6418788591326 0x11ec016867d00f6 0x260c009407b8066) (w 0x21a2045c07b00c2 0x18c423d808b0882 0x4e03d80610026 0xf0c59c8b2110d1)) (q (w 0x84019802d08f6 0x49c01683d908f6 0x4c23d80330cfa 0x200459088668027) (w 0x18613d810c8043 0x171c283816b0121 0x18ac31884850d72 0x4c2a5847b0d4e)))))) (q (q (q (q (q (w 0x3dc1aa868e80f7 0x2f0c2a586b90b8e 0x5ac5e1408b8026 0x22c41389410ffa) (w 0xf0c00c84528117 0xf64205808b07b2 0x11ec016867d00f6 0x247a009c0130066)) (q (w 0x4c016885b05fa 0xd2009c03308f6 0x661a884570016 0x8401ac54f0079) (w 0xf0c016867d0096 0x86019801308f6 0x8405c895f0405 0x6423d83c3005a))) (q (q (w 0x130201ec0330026 0x231c0fb82330516 0xacc243821f0362 0x55203dc3510d7a) (w 0x153c022807b0696 0x11ec1e1867d0d0a 0x1ee01980130032 0x257c10183a51255)) (q (w 0xb403d80090522 0x641a8847b0786 0x2601e80330026 0x156c2ac89c50619) (w 0x4c33e8034807b 0xf0c12d802c806b 0x24025803508f6 0x55401980130032)))) (q (q (q (w 0x64004804b006a 0x11ec01983c30cfa 0xcc13c40098026 0x20a200cc02d08f6) (w 0x1ee004801911a6 0x2924045c9150649 0x203441089410fea 0x4c019807b08ae)) (q (w 0x614045407b8012 0x220c40c8457105a 0x4c23d803300f6 0xe74101407b8012) (w 0x1ec41588170172 0x1ee00480130066 0xc5c3c58a4913e9 0x19f441580210576))) (q (q (w 0x240098033005a 0x16ca010c07b03f2 0x44c07184e9082a 0x171c283800b08ee) (w 0x4f2005c54b0d7a 0x124005834b165e 0x1ec0fc801308f6 0xdfa005c021005a)) (q (w 0xf1c140841f0232 0x19f42f08b611162 0x7e400486bd0066 0x67c1ae854b00f6) (w 0x86009800b1492 0xc7c15b8aa7083d 0x8423f85b306da 0x29240ad834b0c62))))) (q (q (q (q (w 0x3fc1ae8307033e 0x1af4019854b0016 0x1ec0fc847b0026 0xd400c82fe8017) (w 0x1ec0fc800b0096 0xcc1e1802d0012 0x1e6404a400988f6 0x2e35e835d033e)) (q (w 0x2c1d181511611 0x116c4b082bb0c5a 0x1a842f8826104ba 0xf0c0168729077a) (w 0x1c35e847b0066 0x2e00980090056 0x9c00cc58d154d 0x19f415d89d9105a))) (q (q (w 0xac219847b005a 0x4c005845701a6 0x19ec00480070066 0x1e23d80330786) (w 0x432004c2890479 0x9a4422400b82ca 0x19ea009ca31103e 0xfc448b40218262)) (q (w 0x952016c0890682 0xd4c59b40338e32 0xce0198492806b 0x27aa03dc9690bdd) (w 0x1c140f6408b8306 0x5c5c34091847a 0x5e03682b1046a 0x140428281af0019)))) (q (q (q (w 0xda41eb40959702 0x19ec354812b0d2e 0xf0c2c580df0136 0x21740cf8873125a) (w 0x35e046886881a7 0x1c443982f501a6 0x34e44180071102 0x10aa066c5cb0199)) (q (w 0x13e424540e3868e 0x96410e40e788a2 0x2f5c06740f78436 0x137422680f703de) (w 0x11c1a380e700de 0x39e07a8174819f 0x1c5a07bc6f50479 0xcc44ca41138302))) (q (q (w 0x16ec0028c368233 0x182002c2bf0582 0x1cfa030c0bd018a 0x4ac12a40bd80ba) (w 0x240412a40c58526 0x31c16186f2824f 0x156c4808128818f 0x4a62c688dd018a)) (q (w 0x47e0ca80f5023d 0xca04fc09f0601 0x2a7c305855908ca 0xce2c6831d172e) (w 0xf520a0c2890e6d 0x239c104406580ca 0x4ac1eb41518526 0x24dc1b185b88257)))))))) (q (q (q (q (q (q (q (w 0x56e159879882ab 0xb920b5c4bd0e51 0xcec282850107e2 0x60e03c871682ef) (w 0x61656583491059 0xfac20d86bf0481 0x6560cf833f074a 0x141c434869d10e5)) (q (w 0x59c04841af83fa 0x4141b941b18b86 0x6ee46e814c820b 0x8220f7cb491235) (w 0x4340db81cb01be 0x142c51e877f1656 0xbca0f7c60303de 0x213a0fbc411082a))) (q (q (w 0x28455741fd94be 0x10044cf814704de 0xff41f3859707fe 0x213c15e838305c2) (w 0x2860038881065a 0x7f61b3814783fa 0xf82102c1490719 0x26cc42742118566)) (q (w 0x16e416d86948437 0xa5c43f8603043b 0x200c4d9884f07d6 0x20fc19888190666) (w 0x2204196885d0636 0x64c073421f800e 0x64e10f882c81cf 0x35a10fca9f03e9)))) (q (q (q (w 0x200c0f7887f019a 0x217419a83371032 0x64c18980071102 0xff435f80d281af) (w 0x1a4428e8803015e 0x18ac03a40af81ae 0x64c189807d00eb 0x5dc40c82b30d7e)) (q (w 0x2bc19c891510fe 0x35c0c980071102 0x1f6003888100e2 0xcdc40180511031) (w 0x2be0038881066a 0x4b4339861510f9 0x5dc159808300ea 0xc9c19c883f1032))) (q (q (w 0x220435f80eb1006 0x2bc42e8313000e 0x1f60c9807d10e6 0x1a4c03e860310fd) (w 0xfc424f85ec80fb 0x2be08580e10622 0x21f401f8af503ba 0x1f429f897f10d2)) (q (w 0x34e00388810676 0x25fc0ee80af10f9 0xcec03e803f15ea 0xb92057c0071102) (w 0x5dc5c0846f041e 0x21a4226891510fe 0x25a412c80d3015e 0x2df4037807f03ae))))) (q (q (q (q (w 0x12405b81b90af6 0x2c9c45682eb1006 0xcec50388190186 0x148c05b88ac815f) (w 0xf0c4cd80af10e6 0x98436140af815e 0x220c35b802b11b6 0x213c087883e8187)) (q (w 0x236c39482570022 0x1adc06183bb0afa 0x30e48a80119106 0x1c44082f500e1) (w 0x35e306814a81a7 0x1a5428285f11701 0x2e02085c38115b6 0xd3403a410f936a))) (q (q (w 0xacc1a6841880eb 0x34c057883e825b 0x1c6c43e40af8022 0x9941e7819d161a) (w 0x1d45c0810b025a 0x20fc0bb80af0566 0x21fc35f801101a6 0x288400d40118186)) (q (w 0x105c3ab888310e6 0x44416877f0b66 0x102420780071102 0xacc40c82b1081a) (w 0x53200dc3cf11e2 0x1dd41158a210e12 0x21f203ac2bb0efe 0x2be5168037806e)))) (q (q (q (w 0x21fc1ab83c50d41 0x6e203840f0036 0x220c2f482510e51 0x19542f88603051a) (w 0x30e147887f0cae 0xfbc4418ad7109d 0x199c40c800d1422 0x30c15985010cd6)) (q (w 0x1c4408011105a 0x6e00d84f104fe 0x13ec43f83bf015d 0xda061c6b70a02) (w 0xde2788b070d6e 0x6ba069c3ed03e5 0x1adc45f881902b6 0x1894008882d0576))) (q (q (w 0x29a01bc03710fe 0x240c49d8143024e 0xb844f787091606 0xe041df850510fe) (w 0xaec069884f006e 0x20b406183f1107e 0xf3c00388810022 0xfe435b80ae806f)) (q (w 0x5ac43f40a7879e 0x43a01bc037014e 0x6e01b88830036 0x240c1f58075107d) (w 0x20b43bf8185109e 0x21fc44183cf0022 0x1ea200dc0370036 0x34c14684db09f6)))))) (q (q (q (q (q (w 0x193c0c2884f0d4e 0x220c1e780110efe 0x86a03ac01b006e 0x1d443f850101a6) (w 0x20b401b88830036 0xef4040401b8022 0x1adc2c187290b02 0x220c40c8803006f)) (q (w 0x6c0c983310666 0x1c4408011105a 0x125c0bc80528037 0x8dc11a8085001a) (w 0x1d62be887280a7 0xaf448a888312f6 0x9c008882d109e 0x9e00d89151106))) (q (q (w 0x1afc508866b184d 0x1a243338a128103 0xfe435f816b0102 0x9e00d802710fe) (w 0xe0401386971105 0x9c4da88828103 0x179c029837a810b 0x204042837913f2)) (q (w 0x220c00d89b3109e 0x4fc008882d004e 0x1b9400dc0271106 0x200c152883e804f) (w 0x18ac0cc893f1346 0x1c44083310036 0xac4008882d038e 0x15f43948873077a)))) (q (q (q (w 0x9c43480b11032 0x24fc33c8a3480a7 0x220440c83311006 0x1d22040c873000e) (w 0x21a400d862b183a 0x5c01d4085804e 0x2043ab83a70d26 0x20b44d9884f010a)) (q (w 0x9c43480b10022 0x26d400bc0531106 0x5e00b827d1106 0x98c43e83cf1459) (w 0x21fc2c1872908e6 0x1a4c44186b7002e 0x60c14d40278be2 0x194c266816f04da))) (q (q (w 0x2c2c4bc8a2d1352 0x9c0ce847310fa 0x18ac008882d07fa 0x220c00b887f0036) (w 0x1a82008c5f10d26 0x1adc0088729077a 0x6e2fe81a08023 0x5c43f801106ad)) (q (w 0x5e0a3882c8023 0x6a013c0ef1059 0x62200dc44d08a2 0x2a7c0fd814d07ba) (w 0x11bc22c85c302ce 0x206402480db0036 0x1dfc0dc8bd305e2 0x4403e853f10ba))))) (q (q (q (q (w 0x2cc401857d1106 0xc37483868037 0x6c2dd84490002 0x1834086805d0e62) (w 0x213c41686930be2 0xe141cc8397072a 0x11c442e877f0702 0x15f4441813f05ea)) (q (w 0x220c34b801110e6 0x2b92000c8730afa 0x443f801b922a 0x15f41ab400190e6) (w 0x23cc07d884e80a7 0x1a9c43e862b0eae 0x15f444183c9129e 0x441f805310fe))) (q (q (w 0x6439801110ba 0x4442e88f3109d 0x3ec11a815c80a7 0x14c34b8381027e) (w 0x21fc3ab801105ea 0x7f4013405390e6 0x14c441876d109e 0x6c008885d10fe)) (q (w 0x1d4441401b90e6 0xa7401f80ca804f 0x1c5c05984031006 0x20b41ee81610de2) (w 0xe540fa814f0302 0x2cb4439877f0732 0x1f43ac82a716c6 0x6c41f8697122a)))) (q (q (q (w 0x4434801110ba 0x6013899b004e 0x6e10485cf06e5 0x1aa4416876d0141) (w 0x3bc008885d10fe 0x1db41f3402790fe 0x220c43f8011004e 0x14e16c8524804f)) (q (w 0x2cb406f81cb03e9 0x442e877f02ca 0x9e01380758022 0x88443e828d119d) (w 0x441f383790c66 0x1ca41e780270c9e 0x5a03ec0751106 0x1f439483b30782))) (q (q (w 0x4442e80751106 0x9c3028962802f 0x29d4121407d8002 0x9c285877f0d66) (w 0x2dc01a40818002 0x21639489750782 0xcd419b88191006 0x1d44418081105a)) (q (w 0x2204000801110ba 0x1f8442740a1800e 0x2f4c5c9883f0f62 0x4442e808503a6) (w 0x20b439483c10b02 0x2dc03a88830102 0x82a042c00112ea 0x26405d81070052))))))) (q (q (q (q (q (q (w 0x21440c82990806 0x52c0a786fd0de2 0x26244ba823f087e 0x5c3bf8b4b0e52) (w 0x9c04080751106 0x284000801110ba 0x3b433d400180fa 0x5e56f81f48023)) (q (w 0xa22013c3e512d5 0x28c04f40298582 0x6ac001895080eb 0x12cc1cf407d83da) (w 0xc54160824c8103 0xb7c0a48100810b 0x2660e389a70232 0x45204fc32d1689))) (q (q (w 0x17b42f4817b09ce 0x80c42a40a18cba 0x148c06083d0814f 0x269c41740af8a42) (w 0x20ca061c5dd1036 0x82065c007139e 0x153445e4021800e 0x2b206dc5cb008e)) (q (w 0x2b62ac855f02d2 0x2022076c0070cfd 0x1c419410b800e 0x4660038878821f) (w 0x223a093c00710dd 0x1c4454147800e 0x5760038844829b 0x218a0b4c007110d)))) (q (q (q (w 0x1c40f416b800e 0x60e0038ae682f3 0x30aa0c2c0071355 0x1c0ea4189800e) (w 0x4c600381308327 0xa1a009c0070025 0x1c5b54199800e 0x51c1968864800f)) (q (w 0x127400041a1906a 0x18fc32080f68357 0x3de23185bf1552 0x20d7c5670001) (w 0x5cc0bc41d38a62 0x7563c0812682e7 0xdd20ebc661014d 0x1adc10641ef869a))) (q (q (w 0xe602f803883e7 0xf420e6c06d0399 0x1adc18241fb8046 0x33619f80cc83fb) (w 0x13a074c8e101d1 0x12cc043404f845a 0x18600f8060810f 0x33a0f8c34103e1)) (q (w 0x15402d40cf8a8e 0x7e00f817c80ab 0x202dc49b0001 0x1284000417d8946) (w 0x8362b480008407 0x2107c56b0001 0x15bc000421b8ada 0x8ae2cc80008443))))) (q (q (q (q (w 0x2116c59b0001 0x4e400042338aee 0x4d609a80008273 0x211dc5750001) (w 0x4ec00042418ae2 0x4ee2aa84a48003 0x162200ac5550029 0x19e405642438aaa)) (q (w 0x15602b8054815b 0x2f0a126c29b0541 0x8dc08a42518afa 0x68442f83b5001a) (w 0x23fc4c3850309fa 0x212429284370906 0x47c15e82d105a6 0x142c2a68313008e))) (q (q (w 0xccc3fe845910b6 0x2bb40cc8a33104e 0x218208ac25110c2 0x45608a811f9222) (w 0x45442c8463023d 0x11640998266822b 0x9460b3801a823f 0x6c078c59701e1)) (q (w 0x60c3278a9f02ce 0xccc3fe8115023e 0x1cba0b3ca33104e 0x217c07081750336) (w 0x153408f89770a72 0x83442d850b0ffa 0x4cc27184eb0b1a 0x2b1442d41758ffa)))) (q (q (q (w 0x13ac11181750eae 0x4cc2a68507117a 0x59c42c85cb008e 0x1ff408a811f0626) (w 0x66451988270666 0x75c4d9880a822b 0x273208fc2cf0666 0xa5c009416793b2)) (q (w 0x17cc0a64175850a 0x1194562419b82d2 0x1a8411983be8447 0x95e528815c8467) (w 0x177c4a8842912ed 0x1f212cc2550e32 0x25bc4d08a9f03ce 0x96e2be819283cf))) (q (q (w 0x9760c980ef0335 0x29c12e89d7021d 0x86c12d81190a1a 0xc6408541938326) (w 0xec3b6814684b7 0x90a0c9c19b0326 0x29a034c06d00d2 0x2d3c10d406d8eda)) (q (w 0x976069837a8337 0x986167833102e5 0x1d24099808b00cd 0xa14009819902ea) (w 0x24bc0bf890682eb 0x4c0238199033e 0x29e2131c54d0626 0x29e2133c41f0d6e)))))) (q (q (q (q (q (w 0x67c13382ad0e52 0x98c00981990626 0x5d60ae828502ea 0x211a131c91b108d) (w 0x6641c083f90d2e 0x9a651081f484cf 0x99c0cc82110025 0x9b60ae82850626)) (q (w 0x195c27983610295 0x1c4412a8603049a 0x1a9c31a89030412 0x4c0fc819907fa) (w 0x75442387cd0ed6 0x9b4151882302ea 0x5d6354859702ba 0x1adc3cc82ad0e51))) (q (q (w 0x664133801302ea 0x16e20bac15d050a 0x211c301826305b6 0x5d41e7841b0d6e) (w 0x99c13682a3033e 0x208c14281990626 0x5044e9417582ba 0x32e06581748283)) (q (w 0x5d4142825b021d 0x9364d980a683ab 0xc6c34b87291069 0xab4210425b82ea) (w 0x67c35b825b077a 0x75400981990626 0x5d418d8697106a 0x3ec02d806e84b7)))) (q (q (q (w 0x8440cc40fb8bce 0x96c1c0831303aa 0x2a6c17b425b8026 0x5d418d825b0546) (w 0x1a9410086a682eb 0x87408742018eea 0x5d40a3814d0c06 0x4c01b81d484b7)) (q (w 0x179a01bc25b0332 0x5d4065425b82fa 0x83c55c824c8197 0x32c1fc8147021e) (w 0xc4c00981d50422 0x4e0ba8199006e 0x4d412d87410001 0x16e02d85ec806f))) (q (q (w 0x85410b85cb0089 0x185c1fa8420808b 0x83c0d58adb0562 0x8e41d48ac88197) (w 0x275c05341758e82 0x19e41b7855a8333 0x84e1dc821283ab 0x110210ac0071239)) (q (w 0x163409142178866 0x452091c5130ec2 0xcdc288425b865a 0x16340e44263822a) (w 0x99e04e88288393 0xde01b81390569 0x156209cca750109 0x11640d8426d8852))))) (q (q (q (q (w 0x9e61c9810084df 0x29da014c2bf0051 0x21da13ec2dd141e 0x2362be886d011a) (w 0x25a116c22d0019 0x110410d40978202 0x236046863104ff 0x89633d822511a9)) (q (w 0xec439482350141 0x85e10b821a8143 0x22140c2bf0121 0xe842364009887e) (w 0x190412a87190436 0x85c0b885d70396 0x9fc2be8b7b10ee 0x76c34d80a082e3))) (q (q (w 0x18c40b840a1842e 0x4e6297813883b7 0x2aa142c6a5036e 0x264048879304f2) (w 0xa142df40918412 0x1dec050882b03d2 0x2660ed81710afa 0x242c050c1ad03d9)) (q (w 0x1640218a4f0cf6 0x824383873d012e 0x1a9c0db83d900f2 0x10e0f4850b01be) (w 0x234238857d121a 0x25e04c81db02e2 0x6dc11e80290cf5 0x2a340f4850b01be)))) (q (q (q (w 0x25c560827e8133 0x52c0808962812f 0x2b02055c2550412 0x10c5fc410183b6) (w 0x1be4238857d121a 0xc541658aec8087 0x1dc4581809b0b7e 0x216c43088490a16)) (q (w 0x15f408080430ee6 0x1002021c097011a 0x10a046c403048e 0x1db4021409781de) (w 0x4c6098897a8203 0x219a05ec0c10179 0x10fc0304171813a 0x1ca40cd8521047e))) (q (q (w 0x66e28687a080c3 0x66c1d089a90219 0x68a0edc273035b 0xa4c0d681db06b2) (w 0x21420d1c63717be 0x23840d1882f057a 0x25c4ab850d0cf6 0x25e080821b0afa)) (q (w 0x216c28680ef03d5 0x15f410d8101012e 0x66c0fd40978086 0xafc16089a90b76) (w 0x66e0e3850d0cf6 0x14e16081fb00a5 0x2942ab814302bd 0x267c1b882e10382))))))))) (q (q (q (q (q (q (q (q (w 0x250c52f89d702aa 0x21341e982bd0706 0x96c42d85d70eda 0x2962be80ef1056) (w 0x209453a83a100c1 0x250a030c50d01de 0x72415e83830452 0x954385806107a6)) (q (w 0x86c149897111ce 0x1db405280ef0bae 0x2122030c043012e 0x3bc3b680611166) (w 0x1860218097014a 0x29a04bc0d107a9 0x404077810f1472 0x15f402180610232))) (q (q (w 0xf741ed80aa8087 0x9c4522807c80c3 0x96438587190e0e 0xbe2052c28300f2) (w 0x14c33d40d1867a 0xac10b410185d2 0x12bc0b941438086 0x57e0b183d682ab)) (q (w 0x74a0b9c62b0881 0x107a0d1c2330c3e 0x10a0d6c19707e6 0x42a0e4c1430c4a) (w 0xfac49441d3965e 0x76e02183410756 0x68e02186b50345 0x3bc0b88a3b04cd)))) (q (q (q (w 0x5c40ed88d31096 0x50c02181f30346 0x3bc10d81670392 0x5c60a1876d0286) (w 0x60401f871715e1 0x76e28680208303 0xa7c00780290e29 0x280c221843b04d6)) (q (w 0x16ec43385b915ea 0xff4348819b038e 0x1fda014ca450086 0x6020f4c8010336) (w 0x16ec433894d0886 0xff40e3819b0052 0x1492014ca450086 0x111401f84cb017a))) (q (q (w 0x20ac414850d12ca 0x55452288e10052 0x2b4c0a7402982e2 0x17ec15e894d14b2) (w 0x66c2dd85b9109a 0x2ba01fca45038e 0x143433d87710596 0x238401f882b104a)) (q (w 0x193c0148471148a 0x7a43b6817102aa 0x214455b88048053 0x1db40148875105e) (w 0x1fd2014c17102aa 0x205c2868171127e 0xa60b88029101a 0x208c01fc34303f9))))) (q (q (q (q (w 0x20f2057c043033e 0x67c057819b007e 0x2102057c0290086 0xa40cf80af007e) (w 0xfc40740af8086 0x10c014819f015e 0xbd40b3402982e2 0x106a014c76d0052)) (q (w 0xfe069800d032e 0x1b2014c0290345 0x464087850d13ae 0x1072014c0290346) (w 0xac014406d87ea 0xa60e481430086 0xa601480ef0285 0x7d2015c09b0375))) (q (q (w 0x2a7c391809b0496 0xa441a8767115e 0xad40c7808e8087 0xb542f8871b0c56) (w 0x23e35f80b10566 0x2be01489411015 0x28845b181010219 0x3be11780bd8f9a)) (q (w 0x142c54f809b03e9 0x40651088e10f9a 0x25a057c043015e 0xa43c7882112b6) (w 0x7e41378132812f 0x2a7c04d82bb012e 0x2bc021822f0cf6 0x2c204bc029176a)))) (q (q (q (w 0x684130821100be 0x2bc02180970626 0x238405e40978052 0x22c14b40bd845e) (w 0x9843a4813300ce 0x2f404b406784b6 0x19e02180af00ce 0x2ed443883cb0449)) (q (w 0x19c045c1010052 0x1c6c01b40438086 0x243416b4037826a 0x71c198810280cf) (w 0x7d429c81b10062 0x26c15d82c1062a 0x2a7c3e6867b14ea 0x112460340318eb2))) (q (q (w 0x174086873104f6 0x21ec3bd8030812f 0x145c04b40af8052 0x2bc51080978a2a) (w 0x11c43bd8b630f9a 0x14f2057c02910f6 0x7d42ac827b0852 0x2d8c2c68a21021a)) (q (w 0x20aa05eca750f9a 0x9a2057c043015e 0x40654f87cd01e2 0x1dec415887b10ce) (w 0x10e02180af0052 0x19ec3e68a2100a5 0x9d418a4053845e 0x2be4bb896f161a)))))) (q (q (q (q (q (w 0xa42858053028d 0x40e0218119021e 0x4360148a21028d 0x4340fd860f0389) (w 0xafc08c81470b76 0x25ec01482d10582 0x10c08c810f0206 0x14e33c80528087)) (q (w 0x14e02988df01dd 0x3be05c89b31099 0x40e01480431505 0x2ac0688a8107ad) (w 0x1acc3ac816f09aa 0x170435385bf0d4a 0xa44708895111a 0x14e1fe80530157))) (q (q (w 0x7c403781570059 0x120c27e8503001a 0x3f42928459086e 0x38c07080b70a16) (w 0x67c07381a7008e 0x984199813d0a9a 0xa402181030026 0xb6021810300a6)) (q (w 0xb6016808b0205 0x225444680990155 0xa4541825b11c2 0x272c4538bc2808f) (w 0xb40148a83008e 0x3bc40b402d8086 0x229c301885b134e 0xb4415887b10ee)))) (q (q (q (w 0x2a0a016c0290086 0x24540a340478052 0xb4029c14d0052 0x1bbc064402d8086) (w 0xb9c20282c1031a 0x15c0e182950652 0x15e1ed8a708087 0x212045c3891545)) (q (w 0x1a943538ad902de 0x1d643c78b890826 0x29541cf40998052 0x22e014878f0116) (w 0x108c055ca1f0419 0x1e3c28e8471000a 0x14f403240058052 0x1e3c0028b4110e2))) (q (q (w 0x19e454f88210b76 0x1e3c1fe800f0052 0x12cc2eb864f0116 0x20d4410895b0b76) (w 0x41c10540058052 0xa5412480bf0086 0x73c3a586110722 0x193c00288650396)) (q (w 0x2a7c3ac88350a3a 0x20844ad85bb0966 0xf5a002c0290bae 0x108c0b783d50122) (w 0x239448589a30d4a 0x223458788950b7e 0x1d6454f8099000a 0x1e3c0168bf70b76))))) (q (q (q (q (w 0xa44ad8821106a 0x185c15884de800b 0x1d24109875707e2 0x1a9c1b58226801f) (w 0x16dc3ca8695119a 0x1a9406181e303c2 0x20bc4068a7d0b82 0x269c1b240438076)) (q (w 0x10e00280430076 0x287c39d80630571 0x26c18a81cf04aa 0x832031c6790596) (w 0x2a1c10940658a26 0x1a52045c6bf0e92 0x18c0fa85b5071e 0x19ec04587f70c16))) (q (q (w 0x1d645b1876700ca 0x3c40ff837280cb 0x19441484630b86 0x1d64559864f037a) (w 0x1961ef8823153e 0x12423784590155 0xf7c411853f0116 0x274106408b901a)) (q (w 0x16ec21b808b1052 0xb45d0880d00ca 0x1454180430bae 0x1d82021c02906ce) (w 0x58c3fb406582be 0xff417a821307ae 0xc52045c3cf0d7e 0x5644f282c7058a)))) (q (q (q (w 0x144c33d808b1046 0x2a7c3b3820d0ec2 0x72c0b281f48117 0x2acc3b3808b104e) (w 0x22e54f8759101a 0x22a005c1510015 0x140168a830086 0xb0405e40438052)) (q (w 0x834045c5130cf6 0xc204cca9f11c2 0x14745108101012e 0xc65b187cd11c2) (w 0x1601680050086 0x1c1422081e70109 0xa0c38c8a9f047a 0x104c35286a702de))) (q (q (w 0xa43c78b891112 0x18ac16a89da8087 0xa42c684410a26 0x5bc09c4097841a) (w 0x225448888e50d4a 0x1d643c78097111a 0xaec00840978052 0x4604285c30362)) (q (w 0x16e42dd81490101 0x704012809f05be 0x96014878f057e 0x2a7c3ac81cb0021) (w 0x20d43c7864f004a 0x4601488650bae 0x5bc1ec82810121 0x2254472890b0d4a))))))) (q (q (q (q (q (q (w 0x25c4328011111a 0xb43ac8a9f0086 0x20d43c7800503f2 0x9609f80118052) (w 0x10e2021c08f04cd 0x2065c080950a0a 0x83454f808b0085 0x14008802d11c2)) (q (w 0x22c4134005804a 0x1d645b1824b0016 0x59410f400b953e 0x594089808c804b) (w 0x92c012816107ba 0x832021c75916c6 0xb400288e10016 0xc454140058022))) (q (q (w 0xa40168011000a 0x2e10181ae800b 0x2c2008c6bf0101 0x183c06b403187c6) (w 0x21601488568103 0x21c2045c0291041 0xa4446408d8052 0x246014887a811f)) (q (w 0x20d204bc0291015 0xa4432409d8052 0x2ae0148146813f 0x222205ec029108d) (w 0xa43c740bf8052 0x32601489c28187 0x2e4206bc0291709 0xa44ed40e18052)))) (q (q (q (w 0x39e0148b8881c7 0x2252077c02913e9 0xa453c40fd8052 0x40e0148a988203) (w 0x2ed2083c02902a5 0xa4148410d8052 0x4d60148bc28227 0x48209cc0290321)) (q (w 0xa409e41218052 0x4de0148136827b 0x104a079c02901e5 0xa404941438052) (w 0x51e0148ac28127 0x90a08fc029023d 0xa4034414f8052 0x1a624781688053))) (q (q (w 0x43a0a8c20d0059 0x49a0a9c5130332 0xe9c03641579272 0xfac35f87570562) (w 0x54c33d82bb02ba 0xb42f881510a26 0x2ac3498005021e 0x1a40028053000a)) (q (w 0x252029c0050156 0x372034c0890c86 0xfac0cf857b0686 0x185c11a86d880db) (w 0x8342c687570d4a 0x2ac0c486968113 0x41a002c00500a6 0xacc1a083eb0af6))))) (q (q (q (q (w 0x1ba029c6bf0162 0x80c12e40958476 0x36a06ec037035e 0x3243b040db8a0e) (w 0x41e09c87608193 0x2e0207bc0f101ed 0xb42a1835b00be 0x56c0cf83f10a02)) (q (w 0xacc0028013052e 0xad400841518d7e 0x8741f588050be2 0xacc0d6811f091e) (w 0x25c18986bf04c2 0x96c0a880130666 0x9da08fc00504c2 0x1afc007415187d6))) (q (q (w 0xbd407b8829183e 0x1407f809d0026 0x832007c11f005a 0xb4007809d8b1a) (w 0x172c2bf80ce801f 0x165412840cf81b6 0x20a423180f101ee 0xbd4327802d019e)) (q (w 0x28cc07f811f0026 0x140078115066a 0x3c408289e8801f 0x20bc018882908c6) (w 0x274002864f1302 0x1fdc0168759153e 0x3c1318155023e 0x1b4126400f800a)))) (q (q (q (w 0x2ac0028013005a 0x1b635f800f021e 0x2ac4d98089014d 0x854007810f005a) (w 0x4c01680cf024e 0x14036818302f2 0x492036c00f021e 0xe4289858d079e)) (q (w 0x75c15e838b041a 0xc4058805302d2 0x238405580130626 0x5ac35f832f02f2) (w 0x43c002810b0656 0x18540084031805a 0x26cc05383eb02a2 0x6b408780ab056a))) (q (q (w 0xc4c35f80130566 0xc40938215000a 0xcac0b5832f02f2 0x43c002806d0216) (w 0x80432a4005801e 0x2972007c14b079a 0x26401640118b2e 0x18c43ba800e8027)) (q (w 0xc611a81aa801f 0x4e0028013008d 0x23c01682310419 0x232002c013000a) (w 0x10d403b4013923a 0xae391802a805b 0x58c0df88dd0255 0x201c3b085130b1a)))))) (q (q (q (q (q (w 0x14e1d389ae808f 0x19ca036c2cf0009 0x6b42f8803b056a 0x140bb86bf0676) (w 0x1a5c1028b4e8113 0x194106409980da 0xbd41fe80eb0ff6 0xac42640cf800a)) (q (w 0x1d6454f80cf16ea 0x5a015c76f0496 0x92c008ca9f0022 0x5e076802b11c2) (w 0x16343b081d50cf5 0x5c042820d0a26 0x2bc00480628057 0xb2c04d8a3d048a))) (q (q (w 0x43433d8771153e 0x30c01580098122 0x9200bc017010a 0x92c47088490396) (w 0x92c4708011002e 0x32410680088023 0x5c00880c3010a 0x4631884d88013)) (q (w 0x104059825f0ead 0xb5c4004017800a 0x10646880908057 0x18e3c382d710ed) (w 0x7ba042c2ab0009 0x90404140af941e 0x8ac1164083800a 0x2b6c158811a8193)))) (q (q (q (w 0x33e002820f0356 0x354154896905e5 0x2b6c172814f07e2 0x137a06dc00501d6) (w 0x6b41f0800d00be 0x67c35f892d05f6 0x14ac1af807e81e3 0x2de445683f103a2)) (q (w 0x1d5c2bd83b705ca 0x1fe00281770a7e 0x176c16582c90281 0x119407bc67b0b6e) (w 0x3da082c53508ce 0x3de08285951186 0x41604f83350115 0x12087c0510009))) (q (q (w 0x35408b40b5816a 0x67c172806f0432 0x3f40094115800a 0x83c05781ae8027) (w 0x2be00282030442 0x45e09a83370279 0xf3c354858b01b9 0x241d280371156)) (q (w 0x1cc00240dd800a 0x240ca807080e7 0x1ce039800500e3 0x46e002820f0c31) (w 0x9c00d8011001d 0x2ba4231811b0202 0x142c46e87230136 0xff407f811311c2))))) (q (q (q (q (w 0x245f980b903f2 0x4fc002811100e6 0x3c48a8062801f 0x1cc0048bf301fe) (w 0x444009400f800a 0x1c40078073000a 0x162c005400f800a 0xf3c1fb86a9001a)) (q (w 0x2e004803706f6 0x94c3c6861500b5 0x2d407d400d8472 0x2a008c17d0bc6) (w 0x2401b816d1336 0x42009c13f0017 0x1a9c0d7817f0c56 0xdec1e7890507f6))) (q (q (w 0xdc4cd837d08ba 0xdc00640118012 0x24008800d800a 0x3c009801b827e) (w 0x140ec81aa8027 0x4cc22c897680b7 0x1c6086898a80c7 0x24405f8063011a)) (q (w 0x24009805100b6 0x2cb4012405b800a 0x238416b885b0526 0x144012c00f01fe) (w 0x41a031c05b000a 0x18c02d800f019a 0x16340714073800a 0x1402880910a1a)))) (q (q (q (w 0x14602d806300e6 0x2e4c0e880010399 0x8ec120844d00de 0x1406c85470a5a) (w 0x16e1cc821e8003 0xc601b803106f9 0x9600980170049 0xbc21780150275)) (q (w 0xde40bd804f06fa 0x15ec09f83ad046a 0x1400487570afe 0x5600780250026) (w 0x149c2af808704a9 0xf40a481450b26 0xe34286802711ce 0x241b3885b1072))) (q (q (w 0x16a013c06d049e 0x93c30680270526 0x1a4c470800f0d2e 0x4e0098025002a) (w 0x240008017020d 0x472000c00f0026 0x41c002833f0736 0x40258543041a)) (q (w 0x3c009805101b2 0x6a41034001800a 0x28c21f804d0dc2 0x24406180f31312) (w 0x19ec368801d00da 0x237404d8209047a 0xd9c17a810d12e2 0x3c04f80ff0012)))))))) (q (q (q (q (q (q (w 0x10fc063401588e2 0x2d2c079898900ea 0x77c04880c301fe 0x22c04f8015017a) (w 0x4e4036800f020a 0x144082808b002a 0x560098001001e 0x5404680710121)) (q (w 0x12000c0130002 0xcfc0024013869e 0x5e1a68004802b 0x1200ec3a50009) (w 0xeb40024025875e 0xbe1768004804f 0x1201ec2f30009 0x354002404b85d6))) (q (q (w 0x13e06c8004809b 0x12028c33b0009 0x1e7c002405b91de 0x1be03682cc80c7) (w 0xd12038c78d0009 0x614002406d80da 0x1d6132800480e7 0x12043c1d90009)) (q (w 0x2cc002408d83de 0x28e5bb80048137 0x12059c12f0009 0xd400240b596a6) (w 0x31e0758004806b 0x12066c1950009 0x7dc00240d5825a 0x16065800481b3)))) (q (q (q (w 0x25d403880b70069 0xd6004820f0356 0x44f980ff00cd 0x43c4f9803500cf) (w 0x183c0fa40358002 0x37c0b281cb016f 0x834077890d174a 0x18a065c00f0002)) (q (w 0x18ac3f58bb7002a 0x19c2c6804f0d4a 0x35c2f8800f0012 0x1a4c06580350002) (w 0x18c0b98092806b 0x26c012820d021e 0x2400a800f009e 0x3f405085c0802b))) (q (q (w 0x6dc11e87050cf6 0x7e408680df0396 0xbd4047800f013e 0x406b80150122) (w 0x16d44a44025806a 0x8f436a8521088a 0x6dc08680df0396 0x94082808b0532)) (q (w 0x23c007809f01fe 0x406b80150122 0x16340a34015806a 0x16e40d281ec804b) (w 0xd400080fd0b82 0x13e0fc801505ea 0x1c1402780fd0205 0x23740db81cb047a))))) (q (q (q (q (w 0x3c04f820d021a 0xd400a8001011e 0x5601a8001004a 0x54047813911c9) (w 0x60078001006a 0x2404382410129 0x1e1c0218860801f 0x40078083022e)) (q (w 0x19200ac03b03f2 0xd9c3fe88e70eb2 0x1ff40df80010012 0x21c3ab40258002) (w 0xee01d80358012 0x11c021c3370085 0x5401d88070f0e 0x7e4000800906ce))) (q (q (w 0x26200ac6930c06 0x148412780230966 0x143400483670d2e 0xfb411b80b48077) (w 0x67438d8068808f 0x13e02d82b3007e 0x14a01dc03b0d25 0x3240d580af01a6)) (q (w 0x5405c83fd0076 0x4fc00480470002 0x16e24980ac80a7 0x4400804310b5) (w 0x1dc26a805a8087 0xb8c33d873b0df6 0x7c02e81870006 0x148434980bb0966)))) (q (q (q (w 0x1a5c0158165072e 0xd9c0128513169e 0xe00088e10012 0xc006800b0021) (w 0x7e4004864f0086 0x14c00a88e10bae 0x72c46e80b68007 0x1a4c34b82af00da)) (q (w 0x142c470800906ce 0xc006c0ef0e46 0xb2001c13f002a 0x1cec37d8461084a) (w 0x1a4c259805d030e 0xe641cb8023169e 0xd9c01d86970a42 0x28a008c50d0012))) (q (q (w 0x5600e8c3112d2 0xc004801f81da 0x1cc184804a8047 0x1c41be837b12d2) (w 0x48a012c241006e 0x9400486970702 0x8e00480230006 0x2e06e800b0035)) (q (w 0x200440b8b630065 0x2c28980110ef6 0x175c00180010046 0x2c106800c8017) (w 0x540df8100801b 0x2c09e80090006 0x4a2001c00d0002 0x156438c849300b2)))))) (q (q (q (q (q (w 0x237407280c504da 0xd9c07c858d143e 0x4d40b185130012 0x2c09e85d70006) (w 0xe09f800d0002 0x92005ca0f005d 0xf2006c009001e 0x30c40288a0f12d2)) (q (w 0x4600080091646 0x24006800f003d 0x340df8096801b 0x2400a80bd0002) (w 0x16ea007c003010a 0x11b42ac81bd0956 0x3e433d80a900de 0x22c289858d037e))) (q (q (w 0x9540d98719006a 0x27c3ac8a9f0526 0x25c0048367001e 0x3400185d70002) (w 0x3e0df80bc801b 0x542e081e50179 0x39c00480830116 0x29200ac003001a)) (q (w 0x50c54f8b0d02de 0x248435285c10eb2 0xd9c0738015013e 0xc00680bf0012) (w 0xc0738440802b 0x1a92006c00d002a 0xc00680fd013a 0x441f580d4801b)))) (q (q (q (w 0x13a008c009003a 0x1afc023801d002e 0xc4008800e802b 0x3400080970d7e) (w 0x3e0048003003a 0x242c3ac80d107ad 0x4842df816f09aa 0xd9c047814701fa)) (q (w 0x3404880c30012 0x17c4058401b8006 0x1140dc81370b72 0x3840ee80170566) (w 0x39c00680010b82 0xc00d800f017e 0x6c35f801107fa 0xc2007c3fd001a))) (q (q (w 0x11b2008c1ab004e 0x1d6454f81cf0e76 0x441d082930bae 0x244007809f0012) (w 0x422004c003001a 0x1840c580c10a66 0x242c54f812100aa 0x30c0a380fd1222)) (q (w 0xcdc004808f013e 0x34048800f013e 0x260018001012e 0x39c050804100f9) (w 0xa0c38c894f12de 0x5bc03c87070286 0x2fc02b8981161a 0x3c04f8009153e))))) (q (q (q (q (w 0x11a200dc003001a 0x291456c830b05de 0x260458682830036 0x2594061814301ce) (w 0x25c00480bf00ae 0x27c00680910002 0x2ac000c003001e 0x12004c13f0007)) (q (w 0x3da002c0510d7e 0x5a40c980070a16 0x29c1068119000a 0x462002c8e10002) (w 0x4002820d0262 0x2c8c067800a800b 0x232005c01d00a2 0x49c058827d041e))) (q (q (w 0x1d40ad819d123a 0x44003801d0d7e 0x29440bc400d8002 0x5a4005815d001a) (w 0x410680050022 0x14403f8156800b 0x2e00080c70092 0x144c2c680850042)) (q (w 0x76a006c001000a 0xc840b4400f8002 0x6b416a862b056a 0x264c00781270112) (w 0x1afc00b82b30b1a 0x3408c850d014e 0x44708003000a 0x14423c80da801f)))) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,124),(2,16174817370),(3,15704457327),(4,234),(5,72845639814052152716542034),(6,132505446916282),(7,132504104681641),(8,132506923262042),(9,12953526425),(10,1085496715766096041),(11,4888650045274046609455249011974235),(12,12818694235),(14,12953559227),(16,102266796179538),(20,14228496475),(28,1153051809688305848),(30,103366442385556),(31,77378853383192730242842798),(35,129205569806511),(38,10537345173),(40,12953526455),(47,1941693),(61,1071985917487808677),(64,1769983380348436484),(83,12483231802),(89,61662153604874703413199001),(102,869297544702001305),(106,9445818439365111021737),(108,869292045868736660),(116,2877989338365145849879),(118,182),(120,72845197092194934450421913),(124,745494),(133,10201530392),(138,4888652512086037834974060032098457),(140,14228062292),(147,13422755912),(166,16107110512),(174,12214796342),(180,15704457322),(181,12885884992),(186,8892402629444887863459),(188,11275272232),(201,15704457325),(218,102266125508775),(229,532511),(233,684613120366911543),(273,6308929603),(298,215509513912350),(299,100063612067881),(346,132507192090782),(400,272379453587939875637623742468),(504,113262651236535),(544,901211),(909,132507057873052),(919,1085498367852232860),(932,1085489569477435545),(1136,5),(1145,8389140539),(1162,1024113),(1204,11476992165),(1225,6308929609),(1287,116558635663509),(1388,7382310947),(1425,869298094726373530),(1483,385065),(1560,869298094726373546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xfc401e84e500f5 0x1c6c01c805f009a 0x5e02886bf002e 0xc4425c81b50bd9) (w 0x196c07a83f3022a 0x14400b82b50c86 0x64c0038320802f 0x238408c850d02d2)) (q (w 0xa400b401b8002 0x5e02880f10e92 0x19ec16480e901f1 0x88c286863f0c82) (w 0x2b64074401f8b1a 0x14d42338b9701f2 0x14340858223003e 0x7e000858d0232))) (q (q (w 0x6c00f80170041 0x5e42c68993024e 0x3408c850d001e 0x360008005014e) (w 0x5406a80070031 0x1e000801d0d7e 0x144c2c6800b01d9 0x2e002800d000e)) (q (w 0x106c4b48a0f01b1 0x3346188b230832 0x3e00e805107d6 0x5d4397806b0165) (w 0xfc01484ed09ca 0x7435f80130e92 0x3c0ae81d3008e 0x4644c981270d7e)))) (q (q (w 0x95a009c0010b1a 0x2c0098169001e 0x1afc006800702f2 0x29a002c001000a) (w 0xc002816b11e6 0x4400440078002 0x72c12a4007800e 0xe6400188e10102)) (q (w 0x18fc32086930d2e 0x40b584410006 0x532002c007000a 0xa000c0050002) (w 0x1122a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R u1 Z16 1),(R u1 Z16 1)⟩,Z957,(R (R Z1610 u64 64) u160 160),Z2762⟩,⟨⟨(R u71 Z309 71),Z4137,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),Z1846,Z3052⟩,⟨Z529,(R (R Z1345 u59 59) u155 155),(R u112 Z2045 112),Z3472⟩,⟨(R u71 Z730 71),Z1481,(R u112 (R u110 Z2369 110) 112),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4046,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1639,(R Z2800 u114 114)⟩,⟨(R u1 Z373 1),Z1189,Z1892,(R (R Z3206 u122 122) u125 125)⟩,⟨Z579,Z1382,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3602⟩,⟨Z786,Z1505,(R u112 (R u110 Z2464 110) 112),Z3950⟩⟩,⟨⟨⟨Z162,Z4072,Z162,Z162⟩,(R u6 Z1063 6),Z1704,(R u63 (R u51 Z2824 51) 63)⟩,⟨Z434,(R u57 Z1226 57),(R u70 Z1947 70),Z3317⟩,⟨Z633,Z1406,(R u112 Z2261 112),Z3756⟩,⟨(R u50 Z854 50),Z1525,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3975⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4098,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u51 Z1752 51),Z2892⟩,⟨Z474,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),Z3380⟩,⟨(R u7 Z694 7),Z1422,(R u110 Z2304 110),Z3904⟩,⟨(R u51 Z902 51),(R u63 Z1549 63),Z2729,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z976 u52 52) u148 148),Z1618,Z2767⟩,⟨⟨(R u71 Z313 71),Z4160,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1850,(R u123 Z3088 123)⟩,⟨(R (R Z550 u44 44) u140 140),(R u123 Z1355 123),Z2060,Z3517⟩,⟨Z745,Z1487,(R u110 Z2380 110),Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4051,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u1 Z1653 1),(R Z2805 u114 114)⟩,⟨(R u1 Z382 1),Z1196,Z1905,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z601 u5 5),Z1386,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3613⟩,⟨(R u1 Z800 1),Z1510,(R u112 (R u110 Z2474 110) 112),Z3954⟩⟩,⟨⟨⟨Z188,Z4077,Z188,Z188⟩,(R u6 Z1073 6),Z1715,(R (R Z2854 u115 115) u127 127)⟩,⟨Z443,(R u57 Z1234 57),Z1958,Z3321⟩,⟨(R u6 Z650 6),Z1410,Z2265,Z3816⟩,⟨(R u50 Z863 50),Z1531,Z2691,Z3981⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4104,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z1773,Z2903⟩,⟨(R u43 Z481 43),(R Z1316 u89 89),(R u71 Z2002 71),Z3386⟩,⟨(R u7 Z701 7),Z1429,(R u112 (R u110 Z2356 110) 112),Z3908⟩,⟨(R u51 Z913 51),Z1555,(R (R Z2748 u113 113) u125 125),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z994,Z1627,Z2777⟩,⟨(R u7 (R u6 Z317 6) 7),Z1168,(R Z1874 u5 5),Z3158⟩,⟨Z554,(R Z1369 u89 89),(R u57 Z2074 57),Z3545⟩,⟨(R u112 Z769 112),Z1492,(R u63 Z2396 63),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R u65 Z1670 65),(R u63 (R u51 Z2811 51) 63)⟩,⟨(R u65 Z399 65),Z1204,(R u6 Z1921 6),Z3303⟩,⟨Z612,Z1390,(R u43 Z2183 43),Z3641⟩,⟨(R u65 Z821 65),Z1514,(R u112 Z2481 112),Z3958⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4085,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z1730,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z453,Z1271,(R u7 Z1973 7),Z3351⟩,⟨(R u70 Z670 70),Z1414,Z2269,Z3866⟩,⟨Z876,Z1535,(R (R Z2695 u114 114) u115 115),Z3986⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4111,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),Z1799,Z2908⟩,⟨Z495,(R (R Z1320 u89 89) u122 122),Z2011,Z3415⟩,⟨(R Z709 u143 143),(R (R Z1450 u61 61) u157 157),(R u110 Z2360 110),Z3912⟩,⟨Z929,Z1565,Z2753,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,Z1635,Z2787⟩,⟨(R u71 (R u70 Z343 70) 71),Z1181,Z1884,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z575,Z1378,(R u57 Z2081 57),Z3553⟩,⟨Z777,Z1497,(R u112 Z2410 112),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,Z1695,(R u51 Z2819 51)⟩,⟨Z424,Z1213,(R u110 (R u70 Z1940 70) 110),(R u112 Z3307 112)⟩,⟨Z622,Z1395,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3668⟩,⟨Z845,Z1519,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3971⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4090,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),Z1746,Z2886⟩,⟨Z463,Z1277,(R u7 Z1978 7),Z3373⟩,⟨(R u110 (R u70 Z677 70) 110),Z1418,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3900⟩,⟨(R Z895 u114 114),(R u63 Z1541 63),Z2703,Z3990⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4120,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2928 57)⟩,⟨(R Z522 u107 107),Z1333,Z2038,Z3443⟩,⟨(R u71 Z723 71),(R (R Z1476 u89 89) u125 125),(R u110 Z2365 110),Z3916⟩,⟨Z951,(R Z1584 u127 127),(R u50 Z2758 50),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R u1 Z17 1),(R u1 Z17 1)⟩,Z963,(R (R Z1612 u64 64) u160 160),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z310 71),Z4138,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),Z1847,(R u123 Z3083 123)⟩,⟨Z532,(R (R Z1346 u59 59) u155 155),(R u112 Z2048 112),Z3491⟩,⟨(R u71 Z732 71),Z1482,(R u112 (R u110 Z2371 110) 112),Z3929⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4048,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,(R u1 Z1644 1),(R Z2801 u114 114)⟩,⟨(R u1 Z376 1),Z1191,Z1895,(R u63 Z3231 63)⟩,⟨Z580,Z1383,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3603⟩,⟨Z792,Z1506,(R u112 Z2466 112),Z3951⟩⟩,⟨⟨⟨Z163,Z4073,Z163,Z163⟩,(R u6 Z1067 6),(R u50 Z1705 50),Z2835⟩,⟨Z437,(R u57 Z1229 57),(R u110 (R u70 Z1949 70) 110),Z3318⟩,⟨(R u6 Z638 6),Z1407,(R u112 Z2262 112),Z3810⟩,⟨Z856,Z1526,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3976⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4099,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R u51 (R u43 Z1754 43) 51),Z2896⟩,⟨Z477,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),Z3382⟩,⟨(R u7 Z695 7),Z1423,(R u110 Z2306 110),Z3905⟩,⟨(R u51 Z905 51),(R u63 Z1550 63),Z2736,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z977 u52 52) u148 148),Z1620,Z2768⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4162,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),Z1851,Z3096⟩,⟨(R (R Z551 u44 44) u140 140),Z1365,(R u57 (R u43 Z2067 43) 57),Z3519⟩,⟨Z751,Z1488,Z2382,Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1028 u5 5),(R u1 Z1655 1),Z2806⟩,⟨(R u1 Z383 1),Z1198,(R u6 Z1912 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z602 u5 5),Z1387,(R u110 Z2161 110),Z3632⟩,⟨(R u1 Z804 1),Z1511,(R u112 (R u110 Z2475 110) 112),Z3955⟩⟩,⟨⟨⟨Z189,Z4078,Z189,Z189⟩,(R u6 Z1074 6),Z1720,(R (R Z2857 u115 115) u127 127)⟩,⟨Z446,(R u57 Z1235 57),(R u7 Z1965 7),Z3323⟩,⟨(R u70 Z664 70),Z1411,(R u112 Z2266 112),Z3817⟩,⟨Z866,Z1532,Z2692,Z3983⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4108,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R (R Z1796 u107 107) u115 115),Z2904⟩,⟨(R u43 Z484 43),(R (R Z1317 u89 89) u122 122),(R u71 Z2003 71),Z3388⟩,⟨(R u7 Z703 7),Z1430,(R u112 (R u110 Z2357 110) 112),Z3909⟩,⟨(R u51 Z916 51),Z1561,(R Z2750 u125 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,Z1628,Z2781⟩,⟨(R u7 (R u6 Z318 6) 7),Z1172,(R Z1875 u5 5),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z567,Z1375,(R u57 (R u43 Z2076 43) 57),Z3546⟩,⟨Z771,Z1493,(R u63 Z2398 63),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u65 Z1673 65),(R u63 Z2814 63)⟩,⟨(R u65 Z405 65),Z1207,(R u6 Z1924 6),(R u112 Z3304 112)⟩,⟨Z613,Z1391,(R u43 Z2188 43),Z3661⟩,⟨(R u65 Z824 65),Z1516,(R u112 Z2486 112),Z3962⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4086,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),(R Z1742 u114 114),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z457,Z1272,(R u7 Z1974 7),Z3352⟩,⟨(R u70 Z673 70),Z1415,(R Z2273 u107 107),Z3868⟩,⟨Z882,(R u63 Z1538 63),(R (R Z2696 u114 114) u115 115),Z3987⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4114,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2909⟩,⟨Z503,(R Z1321 u122 122),Z2023,Z3417⟩,⟨(R u71 Z714 71),(R (R Z1451 u61 61) u157 157),(R u110 Z2361 110),Z3913⟩,⟨(R Z947 u115 115),Z1566,(R u50 Z2754 50),Z4012⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1001,Z1636,Z2788⟩,⟨(R u71 (R u70 Z344 70) 71),Z1184,Z1886,(R u110 Z3198 110)⟩,⟨Z576,Z1379,(R u57 Z2083 57),Z3555⟩,⟨(R u112 Z778 112),Z1499,(R u112 Z2412 112),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),(R u50 Z1696 50),(R u63 Z2820 63)⟩,⟨Z425,(R u57 Z1220 57),(R u70 Z1941 70),Z3308⟩,⟨Z625,Z1402,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3670⟩,⟨Z847,Z1520,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3972⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4091,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R u43 Z1748 43),Z2889⟩,⟨Z466,Z1280,(R u71 Z1988 71),Z3375⟩,⟨(R u110 (R u70 Z679 70) 110),Z1419,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3901⟩,⟨(R Z896 u114 114),(R u63 Z1543 63),(R (R (R Z2721 u49 49) u61 61) u181 181),Z3991⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4121,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1139 71),Z1837,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z524 u107 107),Z1334,(R u112 Z2039 112),Z3446⟩,⟨(R u71 Z726 71),(R (R Z1477 u89 89) u125 125),(R u112 (R u110 Z2366 110) 112),Z3917⟩,⟨Z952,(R Z1585 u127 127),(R u50 Z2759 50),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u52 52) u148 148),(R (R Z1613 u64 64) u160 160),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z311 71),Z4158,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1848,(R u123 Z3086 123)⟩,⟨Z535,(R (R Z1347 u59 59) u155 155),(R u112 Z2051 112),Z3501⟩,⟨Z735,Z1485,(R u110 Z2372 110),Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4049,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1022,(R u1 Z1647 1),(R Z2802 u114 114)⟩,⟨(R u1 Z377 1),Z1193,(R Z1900 u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z590,Z1384,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3610⟩,⟨(R u1 Z795 1),Z1508,(R u112 (R u110 Z2472 110) 112),Z3952⟩⟩,⟨⟨⟨Z164,Z4074,Z164,Z164⟩,(R u6 Z1069 6),(R u50 Z1707 50),Z2836⟩,⟨Z440,(R u57 Z1231 57),(R u70 Z1950 70),Z3319⟩,⟨(R u6 Z641 6),Z1408,Z2263,Z3811⟩,⟨(R u50 Z858 50),Z1529,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3979⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4100,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,(R u51 (R u43 Z1760 43) 51),Z2897⟩,⟨(R u43 Z478 43),(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),Z3384⟩,⟨(R u7 Z697 7),Z1426,(R u110 Z2311 110),Z3906⟩,⟨(R u51 Z907 51),(R u63 Z1552 63),Z2742,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z978,Z1621,(R u50 Z2770 50)⟩,⟨⟨Z315,Z4163,Z315,Z315⟩,(R u71 Z1156 71),Z1860,Z3098⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 Z1367 123),(R u57 Z2070 57),Z3522⟩,⟨(R Z761 u48 48),Z1490,(R u63 (R u43 Z2394 43) 63),Z3934⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1032,(R u1 Z1658 1),(R u51 Z2807 51)⟩,⟨(R u1 Z385 1),Z1200,(R u6 Z1915 6),Z3301⟩,⟨(R Z605 u5 5),Z1388,(R (R Z2167 u105 105) u122 122),Z3633⟩,⟨(R u1 Z806 1),Z1512,(R u112 (R u110 Z2476 110) 112),Z3956⟩⟩,⟨⟨⟨Z190,Z4079,Z190,Z190⟩,(R u6 Z1076 6),Z1721,(R (R Z2858 u115 115) u127 127)⟩,⟨Z450,Z1237,(R u7 Z1967 7),Z3327⟩,⟨(R u70 Z667 70),Z1412,(R u112 Z2267 112),Z3823⟩,⟨Z872,Z1533,Z2693,Z3984⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4109,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R (R Z1797 u107 107) u115 115),Z2906⟩,⟨(R u43 Z490 43),(R (R Z1318 u89 89) u122 122),(R u71 Z2004 71),Z3390⟩,⟨(R u7 Z704 7),Z1439,(R u112 (R u110 Z2358 110) 112),Z3910⟩,⟨Z919,Z1562,(R (R Z2751 u113 113) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1630,Z2782⟩,⟨(R u7 (R u6 Z319 6) 7),Z1174,(R Z1876 u5 5),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z570,Z1376,(R u57 (R u43 Z2078 43) 57),Z3547⟩,⟨(R u112 Z772 112),Z1494,(R u63 (R u43 Z2399 43) 63),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R (R Z1687 u105 105) u113 113),(R u63 Z2815 63)⟩,⟨(R (R Z417 u89 89) u105 105),Z1210,(R u70 Z1935 70),Z3305⟩,⟨Z616,Z1393,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3663⟩,⟨(R u65 Z830 65),Z1517,(R u50 Z2560 50),Z3969⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4087,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1091 70),(R Z1744 u114 114),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z459,Z1274,(R u7 Z1976 7),Z3353⟩,⟨(R u110 (R u70 Z674 70) 110),Z1416,Z2276,Z3896⟩,⟨Z892,Z1539,(R (R Z2697 u114 114) u115 115),Z3988⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4118,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2910⟩,⟨Z506,Z1322,(R Z2033 u48 48),Z3425⟩,⟨(R u71 Z717 71),Z1457,(R u110 Z2362 110),Z3914⟩,⟨(R Z949 u115 115),Z1571,Z2755,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4044,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1637,Z2793⟩,⟨(R u71 (R u70 Z345 70) 71),Z1186,Z1889,(R u110 Z3200 110)⟩,⟨Z577,Z1380,Z2117,Z3557⟩,⟨(R u112 Z781 112),Z1500,(R (R Z2434 u107 107) u127 127),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1053 u69 69),Z1698,(R u63 Z2821 63)⟩,⟨Z431,(R u57 Z1223 57),(R u70 Z1944 70),(R u112 Z3309 112)⟩,⟨(R Z627 u69 69),Z1403,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3689⟩,⟨(R u50 Z849 50),Z1522,(R u51 Z2613 51),Z3973⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4093,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u51 Z1749 51),Z2890⟩,⟨Z469,Z1286,(R u71 Z1991 71),Z3376⟩,⟨Z686,Z1420,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3902⟩,⟨Z898,(R u63 Z1544 63),(R (R (R Z2722 u49 49) u61 61) u181 181),Z3992⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4135,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),Z1839,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z526 u107 107),Z1339,(R u112 Z2042 112),Z3470⟩,⟨(R u71 Z727 71),(R (R Z1479 u89 89) u125 125),(R u112 (R u110 Z2367 110) 112),Z3918⟩,⟨Z953,Z1587,(R u50 Z2760 50),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z975 u52 52) u148 148),Z1615,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z312 71),Z4159,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1849,(R u123 Z3087 123)⟩,⟨Z538,(R (R Z1348 u59 59) u155 155),(R u112 Z2054 112),Z3505⟩,⟨Z739,Z1486,(R u110 Z2374 110),Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4050,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),(R u1 Z1649 1),(R Z2804 u114 114)⟩,⟨(R u1 Z379 1),Z1194,(R Z1901 u69 69),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z599,Z1385,(R (R (R Z2142 u46 46) u58 58) u170 170),Z3611⟩,⟨(R u1 Z798 1),Z1509,(R u112 (R u110 Z2473 110) 112),Z3953⟩⟩,⟨⟨⟨Z187,Z4075,Z187,Z187⟩,(R u6 Z1071 6),(R u50 Z1710 50),(R (R Z2853 u115 115) u127 127)⟩,⟨Z442,(R u57 Z1232 57),(R u110 (R u70 Z1951 70) 110),Z3320⟩,⟨(R u6 Z644 6),Z1409,Z2264,Z3813⟩,⟨(R u50 Z860 50),Z1530,Z2690,Z3980⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4102,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,(R u51 (R u43 Z1763 43) 51),Z2901⟩,⟨Z480,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),Z3385⟩,⟨(R u7 Z700 7),Z1428,(R (R Z2328 u105 105) u125 125),Z3907⟩,⟨(R u51 Z911 51),(R u63 Z1553 63),(R (R Z2747 u113 113) u125 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,Z1622,(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4165,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,Z1869,(R Z3104 u122 122)⟩,⟨(R (R Z553 u44 44) u140 140),(R u123 Z1368 123),(R u57 Z2072 57),Z3524⟩,⟨Z768,Z1491,(R u43 Z2395 43),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R (R Z1661 u49 49) u161 161),(R u63 Z2808 63)⟩,⟨(R u65 Z396 65),Z1202,(R u6 Z1918 6),(R u112 Z3302 112)⟩,⟨Z609,Z1389,(R u43 Z2181 43),Z3635⟩,⟨(R (R Z814 u49 49) u145 145),Z1513,(R u112 Z2479 112),Z3957⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4081,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),Z1724,Z2859⟩,⟨Z451,Z1269,(R u7 Z1968 7),Z3328⟩,⟨(R u110 (R u70 Z668 70) 110),Z1413,(R u112 Z2268 112),Z3854⟩,⟨Z873,Z1534,(R (R Z2694 u114 114) u115 115),Z3985⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4110,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R (R Z1798 u107 107) u115 115),Z2907⟩,⟨(R u43 Z493 43),(R (R Z1319 u89 89) u122 122),Z2005,Z3413⟩,⟨(R u7 Z706 7),Z1440,(R u112 (R u110 Z2359 110) 112),Z3911⟩,⟨Z926,Z1563,(R (R Z2752 u113 113) u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1634,Z2783⟩,⟨(R u71 (R u70 Z342 70) 71),Z1178,Z1881,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z574,Z1377,(R u57 (R u43 Z2080 43) 57),Z3550⟩,⟨(R u112 Z775 112),Z1496,(R u63 (R u43 Z2401 43) 63),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,Z1693,(R u63 (R u51 Z2817 51) 63)⟩,⟨Z421,Z1212,(R u70 Z1938 70),(R u112 Z3306 112)⟩,⟨Z618,Z1394,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3665⟩,⟨(R (R Z840 u89 89) u113 113),Z1518,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3970⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4088,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R Z1745 u114 114),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z460,Z1275,(R u7 Z1977 7),Z3372⟩,⟨(R u70 Z676 70),Z1417,Z2289,Z3897⟩,⟨(R Z894 u114 114),Z1540,Z2700,Z3989⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4119,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2911⟩,⟨Z512,Z1327,(R Z2035 u48 48),Z3427⟩,⟨(R u71 Z720 71),Z1468,(R u110 Z2363 110),Z3915⟩,⟨(R Z950 u115 115),Z1572,Z2757,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4045,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1638,Z2794⟩,⟨(R u1 Z370 1),Z1187,Z1890,(R u110 Z3204 110)⟩,⟨Z578,Z1381,Z2126,Z3559⟩,⟨(R u112 Z784 112),Z1502,(R u112 (R u110 Z2462 110) 112),Z3948⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,Z1057,(R u50 Z1701 50),(R u63 (R u51 Z2823 51) 63)⟩,⟨Z433,(R u57 Z1225 57),(R u110 (R u70 Z1946 70) 110),(R u112 Z3310 112)⟩,⟨(R Z628 u69 69),Z1404,(R u112 Z2260 112),Z3696⟩,⟨Z850,Z1523,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3974⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4097,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u43 Z1751 43),Z2891⟩,⟨Z472,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z3378⟩,⟨(R u7 Z688 7),Z1421,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3903⟩,⟨Z900,(R u63 Z1547 63),(R (R (R Z2726 u49 49) u61 61) u181 181),Z3993⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4136,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),Z1844,(R (R u123 (R (R Z3050 u107 107) u115 115) 123) u127 127)⟩,⟨Z527,(R (R Z1344 u59 59) u155 155),Z2043,Z3471⟩,⟨(R u71 Z729 71),(R (R Z1480 u89 89) u125 125),(R u112 (R u110 Z2368 110) 112),Z3921⟩,⟨Z954,(R (R Z1609 u64 64) u160 160),Z2761,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
