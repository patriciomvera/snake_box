import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1966192) (lf 286739) (lf 286739)) (lf 62126769446959) (lf 14027440332) (lf 139104127525053)) (node (lf 2214797321) (lf 136901614280857) (lf 51133398294557) (lf 3277077)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 136355549880550) (lf 3359079)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 132507192090855) (lf 126455112319016))) (node (node (node (lf 148439304618014) (lf 138555109113976) (lf 148439304618014) (lf 148439304618014)) (lf 132504104607917) (lf 12544200348022960848916) (lf 140754603065566)) (node (lf 10404368998033204142098) (lf 12685107371) (lf 1135028616763637916) (lf 3195179)) (node (lf 11476967587) (lf 140200686117023) (lf 130857723322538) (lf 3482023)) (node (lf 129205167022243) (lf 120410416439491) (lf 9372026984762366017742) (lf 138550545711156))) (node (node (lf 1269907) (lf 1387141674136010772) (lf 712789) (lf 1157564759124410560)) (node (lf 6241361941) (lf 68723570860061) (lf 1144036915530088606) (lf 3473719)) (node (lf 94569275629730) (lf 7121298999747529801888) (lf 8389501005) (lf 3416479)) (node (lf 12684992683) (lf 14027432139) (lf 141303419347177) (lf 1572928))) (node (node (lf 954862087519248530) (lf 8120705081) (lf 12765570287955625001034) (lf 3547567)) (node (lf 2080595991) (lf 139100906021037) (lf 1892455) (lf 3342667)) (node (lf 126455515504802) (lf 5704818755) (lf 62129856929895) (lf 117657945423896)) (node (lf 7449468967) (lf 7449731147) (lf 17181909224) (lf 119861129461846)))) (node (node (node (node (lf 1597603) (lf 128658296356966) (lf 1597603) (lf 1597603)) (lf 11215908654132681343016) (lf 5704933443) (lf 1153060608667254972)) (node (lf 101715631349909) (lf 136901614182553) (lf 68725718556701) (lf 3244315)) (node (lf 88521357631641) (lf 69823350956079) (lf 1925227) (lf 3539303)) (node (lf 8560118009301034107016) (lf 126457663250626) (lf 140203907735783) (lf 138549740404776))) (node (node (lf 13825851550) (lf 1080969475564880044) (lf 14295793812) (lf 140203706269886)) (node (lf 120409073901723) (lf 12819325083) (lf 69825364451407) (lf 3440943)) (node (lf 1400995) (lf 1144019871287689390) (lf 1941613) (lf 3473779)) (node (lf 1417261) (lf 981897982156300482) (lf 9372026984762097385646) (lf 117660227125306))) (node (node (lf 46732801155093) (lf 1396149973103722518) (lf 712729) (lf 3162371)) (node (lf 12684861595) (lf 68723839311917) (lf 876643) (lf 3440955)) (node (lf 2751782947) (lf 9445602263833815416992) (lf 132507057873101) (lf 3359103)) (node (lf 12684992677) (lf 14027432133) (lf 141303419314385) (lf 136352327729216))) (node (node (lf 5838659603) (lf 35737953542185) (lf 12765570287405265141786) (lf 3244301)) (node (lf 6375596055) (lf 139101174472885) (lf 131407277777095) (lf 3359067)) (node (lf 10920724719606218145828) (lf 117111747289283) (lf 62129856897103) (lf 128653061865496)) (node (lf 11879702695) (lf 14027448523) (lf 140754200363192) (lf 131955757547606)))) (node (node (node (node (lf 1376393) (lf 139653412798566) (lf 1376393) (lf 1376393)) (lf 97318524526761) (lf 5839151123) (lf 210015244632126)) (node (lf 828746454143238280) (lf 34638710399019) (lf 121510733455517) (lf 3522851)) (node (lf 88521290514584) (lf 69823216705567) (lf 13355938164705535475786) (lf 3457387)) (node (lf 10994520702001000833058) (lf 4765294601) (lf 140203907735727) (lf 116560312827956))) (node (node (lf 1812127763) (lf 1482899) (lf 52232641470535) (lf 141304358969585)) (node (lf 981886983952621714) (lf 1548349) (lf 140202699612375) (lf 3375413)) (node (lf 3557072931) (lf 1144019321196232862) (lf 8389501035) (lf 3424633)) (node (lf 3288703013) (lf 5436448843) (lf 1657386792662171696) (lf 128655343566906))) (node (node (lf 117108257235091) (lf 1396149973103722518) (lf 8120868889) (lf 3227907)) (node (lf 12684861589) (lf 95507501207548606221221916) (lf 6913024067) (lf 3277119)) (node (lf 6912532515) (lf 5033746499) (lf 139104396091597) (lf 3473791)) (node (lf 3288719403) (lf 15906480325) (lf 8892402629997261095088) (lf 119860995244116))) (node (node (lf 118208171548823) (lf 66524279119913) (lf 122610245001371) (lf 3162383)) (node (lf 12819112095) (lf 139100905971869) (lf 130857454854342) (lf 3318163)) (node (lf 128104447402149) (lf 14228750533) (lf 69826438324327) (lf 139648178307096)) (node (lf 12819226795) (lf 13893198023) (lf 208915598770268) (lf 1785946)))) (node (node (node (node (lf 1679517) (lf 139653681234026) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 1744981) (lf 141304358887647)) (node (lf 32437673631771) (lf 1414164371814563866) (lf 139103053717661) (lf 3309863)) (node (lf 2886000675) (lf 106115691405487) (lf 131407546245291) (lf 3375473)) (node (lf 129204227498147) (lf 12175256455500821782594) (lf 140203773485263) (lf 126455917625396))) (node (node (lf 10403094675) (lf 1482805) (lf 14899929238) (lf 141304224751809)) (node (lf 6241361947) (lf 33539064504365) (lf 140202699579599) (lf 3522869)) (node (lf 3557138469) (lf 11806208975238779568160) (lf 7584194637) (lf 3187075)) (node (lf 7315234853) (lf 6241787981) (lf 132507192107241) (lf 139650460008506))) (node (node (lf 117110136316053) (lf 3825639449) (lf 52233044189211) (lf 3350935)) (node (lf 2214846491) (lf 139101174472891) (lf 195720318304292) (lf 3440961)) (node (lf 127005338443943) (lf 13624729795) (lf 1080994218401956012) (lf 98966247473176)) (node (lf 3154468903) (lf 5436465223) (lf 811091) (lf 131955623329876))) (node (node (lf 1253401) (lf 106115288703129) (lf 120960977551514) (lf 3293455)) (node (lf 14966579355) (lf 9298023808193998979228) (lf 136905372803303) (lf 3391845)) (node (lf 128104984289445) (lf 6912925767) (lf 69826438291503) (lf 116559507521576)) (node (lf 16040583343) (lf 16040714439) (lf 1711436585126035516) (lf 138553095848026))))) (node (node (node (node (node (lf 141841429446674) (lf 2031736) (lf 141841429446674) (lf 141841429446674)) (lf 35737416605737) (lf 16107839692) (lf 140754468831452)) (node (lf 88520954929301) (lf 106115288604825) (lf 68725718605901) (lf 3227927)) (node (lf 35736342749209) (lf 4362592303) (lf 131957033582760) (lf 3408231)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 140203907735787) (lf 128654135607336))) (node (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 121510330671253) (lf 140754603065534)) (node (lf 120407194837147) (lf 12685107355) (lf 1135028616360984732) (lf 3244331)) (node (lf 1351843) (lf 140200551866543) (lf 1071986469458493610) (lf 3359091)) (node (lf 837765199746654370) (lf 129206509461699) (lf 9372026984762366017710) (lf 139650057355316))) (node (node (lf 1220629) (lf 12416622741) (lf 8120885333) (lf 1157564759124345024)) (node (lf 6241624093) (lf 35738221977645) (lf 1144036915530023070) (lf 3522871)) (node (lf 98967322140834) (lf 9445602264933595545776) (lf 8389500973) (lf 3441021)) (node (lf 15906218155) (lf 13758980293) (lf 132507057856721) (lf 126456722931776))) (node (node (lf 1237015) (lf 3825541145) (lf 12765570287955625000986) (lf 3383707)) (node (lf 4228112411) (lf 139100906021021) (lf 1612349146651181126) (lf 3342675)) (node (lf 1384489) (lf 630853) (lf 69826572574827) (lf 119856968712216)) (node (lf 7449600047) (lf 6375989319) (lf 140754200363192) (lf 1753174)))) (node (node (node (node (lf 13020446866) (lf 131956831289446) (lf 13020446866) (lf 13020446866)) (lf 11216124826914795126824) (lf 5704933395) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 864792845361676440) (lf 12839352759550854397980) (lf 3277083)) (node (lf 106113677910173) (lf 69823350956063) (lf 61030211084363) (lf 3359083)) (node (lf 1400875) (lf 126458200178887) (lf 132507192058063) (lf 139649252048936))) (node (node (lf 1204243) (lf 1080969475564880040) (lf 120960574849172) (lf 141304359002361)) (node (lf 120409073868947) (lf 105015911211163) (lf 69825364451359) (lf 3211569)) (node (lf 1351717) (lf 1144019871287689374) (lf 7584194667) (lf 3252619)) (node (lf 3020251173) (lf 1053955576194228418) (lf 9372022478413690945710) (lf 119859250413626))) (node (node (lf 46732801187861) (lf 170428463513638) (lf 8120885273) (lf 3187075)) (node (lf 14832345243) (lf 68723839311901) (lf 811075) (lf 3522875)) (node (lf 3154452519) (lf 1597507) (lf 132507057873069) (lf 3383707)) (node (lf 15906218149) (lf 14832771277) (lf 141303419314353) (lf 138551351017536))) (node (node (lf 5838725143) (lf 35737953542169) (lf 122610379350219) (lf 3260685)) (node (lf 6375858207) (lf 139101174472877) (lf 131407277777063) (lf 3391835)) (node (lf 10920724715757726105608) (lf 13691822274) (lf 62129856897071) (lf 131951596797976)) (node (lf 12819243183) (lf 14027448519) (lf 140754200363192) (lf 136353804124246)))) (node (node (node (node (lf 630813) (lf 131957099724906) (lf 630813) (lf 630813)) (lf 106114751783085) (lf 6107586627) (lf 210015244501054)) (node (lf 828750302635278472) (lf 1414164371881812010) (lf 139103053766861) (lf 3178789)) (node (lf 105563922088092) (lf 8523341871) (lf 13355938164705535475754) (lf 3342701)) (node (lf 10994736874783114616866) (lf 663623) (lf 140203773485287) (lf 117659824472116))) (node (node (lf 5570224147) (lf 1532067) (lf 52232641470487) (lf 141304358969537)) (node (lf 2214830107) (lf 35738222026805) (lf 122610245099679) (lf 3391797)) (node (lf 29140078370853) (lf 1581121) (lf 7315742797) (lf 3449251)) (node (lf 4094042157) (lf 5167996997) (lf 13577312605488510795824) (lf 131953878499386))) (node (node (lf 117110136283283) (lf 1515577) (lf 991257) (lf 3260675)) (node (lf 14832345237) (lf 95509714830349899919622172) (lf 7181459523) (lf 3350935)) (node (lf 6912598055) (lf 6644392003) (lf 139104396091565) (lf 3506559)) (node (lf 3288719399) (lf 15906611405) (lf 9445818464107209818288) (lf 1736788))) (node (node (lf 86871620378770) (lf 35737953443865) (lf 122060556427466) (lf 3211535)) (node (lf 14966595743) (lf 7084401006900703232156) (lf 130857454854310) (lf 3342687)) (node (lf 101716705222823) (lf 1630279) (lf 69826438324303) (lf 98967321215016)) (node (lf 16040452267) (lf 14966972619) (lf 208915598770236) (lf 126458467762266)))) (node (node (node (node (lf 1679533) (lf 136355548954736) (lf 1679533) (lf 1679533)) (lf 132504104607919) (lf 5704933445) (lf 141304358887615)) (node (lf 50031738724379) (lf 12819341499) (lf 1135028616763703500) (lf 3375401)) (node (lf 6644097059) (lf 106115691405471) (lf 130307900137643) (lf 3408241)) (node (lf 129205167038635) (lf 120410282221763) (lf 140203773485231) (lf 128654940913716))) (node (node (lf 1220755) (lf 1387141674337476644) (lf 14430027926) (lf 141304224686273)) (node (lf 4093911069) (lf 33539064504349) (lf 140202699579551) (lf 3359031)) (node (lf 10773132750418941878306) (lf 11806208975238511067168) (lf 7584194605) (lf 3219847)) (node (lf 7315365933) (lf 6241755205) (lf 141303419363561) (lf 116561118134336))) (node (node (lf 117110136348821) (lf 8120639541) (lf 51133398278219) (lf 3416479)) (node (lf 2214846487) (lf 103916399665325) (lf 195719646969892) (lf 3522881)) (node (lf 127005338427555) (lf 111063963566275) (lf 1135037413930401964) (lf 102264782405656)) (node (lf 4228243499) (lf 6376005711) (lf 24831082578) (lf 136353669906516))) (node (node (lf 18143619768341) (lf 136902151184565) (lf 122060489179290) (lf 3326223)) (node (lf 12819095703) (lf 1564735) (lf 132506789404841) (lf 3424613)) (node (lf 128105521160357) (lf 56630687883331) (lf 110620845065368920025317422) (lf 117659019165736)) (node (lf 8781505959783715651750) (lf 16040845519) (lf 1711436585126035516) (lf 139652607492186))))) (node (node (node (node (node (lf 1335443) (lf 2064508) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 5839167571) (lf 140754468831420)) (node (lf 101715094462613) (lf 136902151184553) (lf 68725718605853) (lf 3162395)) (node (lf 35736342732825) (lf 4362592287) (lf 136355080093864) (lf 3424615)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 132507192090831) (lf 131952670539816))) (node (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 864788446912544936) (lf 14765695172) (lf 140754602934462)) (node (lf 120409073885339) (lf 103916399583387) (lf 1826911) (lf 3309867)) (node (lf 11476983971) (lf 140200551866527) (lf 129758144315562) (lf 3391859)) (node (lf 1053937981860438178) (lf 129207314800843) (lf 8855513644349823500462) (lf 105565599039546))) (node (node (lf 29138736029715) (lf 12148056213) (lf 5839167513) (lf 1157564758855909568)) (node (lf 10805813403) (lf 35738221977629) (lf 1144036915261587614) (lf 3359035)) (node (lf 98967590576290) (lf 9445602264933595545760) (lf 110016824881924623630434348) (lf 3473789)) (node (lf 12685025453) (lf 14832738507) (lf 132507057856689) (lf 128655746220096))) (node (node (lf 2080579607) (lf 8120639529) (lf 12765570287955624935450) (lf 3178765)) (node (lf 6375596059) (lf 106115557138605) (lf 1612349146651181094) (lf 3424597)) (node (lf 26940786663461) (lf 696389) (lf 62129856929839) (lf 1245208)) (node (lf 91277957943850287122169894) (lf 7449731143) (lf 17181909176) (lf 126458199326806)))) (node (node (node (node (lf 2751668233) (lf 136354877866086) (lf 2751668233) (lf 2751668233)) (lf 11216124835161333678124) (lf 6107619411) (lf 2089087)) (node (lf 720660063086346376) (lf 1116994424494424216) (lf 121510733455565) (lf 3178785)) (node (lf 106113677910169) (lf 8523341883) (lf 59930565173291) (lf 3391851)) (node (lf 58827831894059) (lf 5436399685) (lf 132507192058031) (lf 102266661453876))) (node (node (lf 1812111379) (lf 1532085) (lf 120960574849172) (lf 141304359002353)) (node (lf 837756402579759250) (lf 12550758555) (lf 12913148743045081579550) (lf 3244337)) (node (lf 29139809902627) (lf 9371810785588751483038) (lf 68727060930667) (lf 3375481)) (node (lf 4094009387) (lf 1053962173398221003) (lf 1974385) (lf 1523770))) (node (node (lf 10182981046451145187346) (lf 170428463513622) (lf 991317) (lf 3195139)) (node (lf 10805813397) (lf 68723570810925) (lf 811043) (lf 3178813)) (node (lf 56628003282983) (lf 5033730115) (lf 139104127639757) (lf 3408255)) (node (lf 15906349229) (lf 15906513101) (lf 9445818464107210014928) (lf 139650862661696))) (node (node (lf 10256777031044749778962) (lf 66524816023605) (lf 122610379350171) (lf 3293453)) (node (lf 10805829787) (lf 139101174472861) (lf 128108608413863) (lf 3490139)) (node (lf 10920724719606218145800) (lf 14228693186) (lf 69826572574799) (lf 136349643374616)) (node (lf 16040468655) (lf 14966989007) (lf 2072701) (lf 138552827412566)))) (node (node (node (node (lf 147339658756124) (lf 136355146301546) (lf 147339658756124) (lf 147339658756124)) (lf 132503030849709) (lf 6107586579) (lf 1720444884026638398)) (node (lf 828750302635262088) (lf 1414164371881811994) (lf 139103053766813) (lf 3227941)) (node (lf 2617548835) (lf 8523341855) (lf 13355929156955920744490) (lf 3285391)) (node (lf 102816082665643) (lf 663621) (lf 131407411994831) (lf 119858847760436))) (node (node (lf 5570256915) (lf 1532051) (lf 12617996332616565440534) (lf 141304358904001)) (node (lf 1946378261) (lf 35738222026781) (lf 140202699612367) (lf 3424565)) (node (lf 3020234789) (lf 35738356260913) (lf 7315742765) (lf 3473785)) (node (lf 7315267629) (lf 6241755211) (lf 1657386792661942320) (lf 136351925076026))) (node (node (lf 99516339658901) (lf 4362543157) (lf 1794139) (lf 3293443)) (node (lf 14832607389) (lf 106115557187757) (lf 7315677221) (lf 3375425)) (node (lf 10847144907794660253730) (lf 13356277955) (lf 1135039063399416012) (lf 3539327)) (node (lf 4228259887) (lf 8707854109071898132676) (lf 9445818464106941382832) (lf 126458065109076))) (node (node (lf 117657945956498) (lf 66524816023593) (lf 122060556427418) (lf 3244303)) (node (lf 10671579287) (lf 9298023808194401697964) (lf 127558852591782) (lf 3514795)) (node (lf 128104447402121) (lf 6912794691) (lf 69826438324271) (lf 102265856147496)) (node (lf 12819226791) (lf 16040714443) (lf 208915598639164) (lf 128657491050586)))) (node (node (node (node (lf 13691617436) (lf 138554572243056) (lf 13691617436) (lf 13691617436)) (lf 106114751766697) (lf 51132995624981) (lf 141304358756543)) (node (lf 50031738707987) (lf 105016045559979) (lf 995415378645057692) (lf 3457321)) (node (lf 6644129827) (lf 140200686117051) (lf 131407411765419) (lf 3441009)) (node (lf 129204361715875) (lf 129206375243971) (lf 140203773452495) (lf 131953475846196))) (node (node (lf 10403111059) (lf 1387141674337476628) (lf 122060220711062) (lf 141303956250817)) (node (lf 6241394717) (lf 68723570860085) (lf 1144036915530088654) (lf 3408183)) (node (lf 99517145063587) (lf 141300197744829) (lf 68727060930637) (lf 3375485)) (node (lf 11879686315) (lf 7315497029) (lf 132507192074417) (lf 117660629778496))) (node (node (lf 810733705035423890) (lf 4362543145) (lf 51133398278171) (lf 3449251)) (node (lf 4228128799) (lf 103916399665309) (lf 1603340847549022244) (lf 3547567)) (node (lf 95668787273890) (lf 1613893) (lf 1135039063399170220) (lf 105563317338136)) (node (lf 7449468971) (lf 7449747535) (lf 25233924152) (lf 138552693194836))) (node (node (lf 1677910037) (lf 101716973658265) (lf 1810525) (lf 3178773)) (node (lf 14966579351) (lf 4362592315) (lf 136904835915945) (lf 3457381)) (node (lf 128104447385737) (lf 56630687948871) (lf 110621361578709332567638062) (lf 119858042454056)) (node (lf 1450033) (lf 8781650092566125297862) (lf 141304224653533) (lf 1884262))))) (node (node (node (node (node (lf 1597587) (lf 2080894) (lf 1597587) (lf 1597587)) (lf 62126769446953) (lf 6107603027) (lf 140754468700348)) (node (lf 88520954912905) (lf 136902151184537) (lf 68725718556749) (lf 3195163)) (node (lf 1297054836638056472) (lf 8523358271) (lf 136355549880488) (lf 3457383)) (node (lf 8560118009301034123400) (lf 117661570228418) (lf 132507192090799) (lf 136350717116456))) (node (node (lf 1695919) (lf 1080961229026328744) (lf 14765695124) (lf 1153061708313116862)) (node (lf 120407194820755) (lf 12819325099) (lf 69825364451415) (lf 3326251)) (node (lf 1368227) (lf 864796144299262110) (lf 130857655943338) (lf 3424627)) (node (lf 1053944579064422562) (lf 129207314768067) (lf 9372026984762365821102) (lf 116560715481146))) (node (node (lf 46732801122323) (lf 846777897163456660) (lf 991319) (lf 1157563659344281792)) (node (lf 10537361557) (lf 68723839311925) (lf 843875) (lf 3391803)) (node (lf 1368103) (lf 9445602264933595480224) (lf 139104396091627) (lf 3539325)) (node (lf 15906250925) (lf 15906480331) (lf 141303419347153) (lf 131954281152576))) (node (node (lf 5838675991) (lf 8120639513) (lf 12765561280206010400794) (lf 3195149)) (node (lf 4228112407) (lf 106115557138589) (lf 1612345298024710182) (lf 3424599)) (node (lf 31339370061861) (lf 5704884293) (lf 69826572574823) (lf 126454038577176)) (node (lf 11879702699) (lf 7449862223) (lf 16712007864) (lf 128657222615126)))) (node (node (node (node (lf 1245321) (lf 138553901154406) (lf 1245321) (lf 1245321)) (lf 11216124835161333661736) (lf 5839151171) (lf 210015244632158)) (node (lf 828750302635278484) (lf 1531963) (lf 139103053766869) (lf 3277089)) (node (lf 106113677893785) (lf 69823216705583) (lf 61030076801067) (lf 3441003)) (node (lf 58827831861283) (lf 581701) (lf 140203907735759) (lf 105565196386356))) (node (node (lf 5570207763) (lf 1482915) (lf 1761367) (lf 141304359002305)) (node (lf 981871590655615122) (lf 855787295844155546) (lf 122610245099727) (lf 3309873)) (node (lf 2751766563) (lf 1144019871287591070) (lf 62129722712109) (lf 3408249)) (node (lf 7315234859) (lf 1679437) (lf 1657386792662171728) (lf 126456320278586))) (node (node (lf 99516071190675) (lf 170428060712982) (lf 696345) (lf 3219847)) (node (lf 14832378013) (lf 68723570810909) (lf 7181492323) (lf 3277117)) (node (lf 6912548903) (lf 5570601027) (lf 139104127639725) (lf 3441023)) (node (lf 8707709976289488486564) (lf 14832738501) (lf 9445818464107210014896) (lf 117661971955796))) (node (node (lf 118207768879251) (lf 31339638497305) (lf 121510733373595) (lf 3326221)) (node (lf 10805829783) (lf 139100905971885) (lf 131407143297191) (lf 3277149)) (node (lf 97318121824421) (lf 116561924366530) (lf 69826572574767) (lf 138548666662936)) (node (lf 11745452199) (lf 16040730831) (lf 68726792364093) (lf 139652339056726)))) (node (node (node (node (lf 1417373) (lf 138554169589866) (lf 1417373) (lf 1417373)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (lf 1269787) (lf 1414163272302936090) (lf 139103053717709) (lf 3309861)) (node (lf 2885984291) (lf 96114251527134608856825886) (lf 131407546245323) (lf 3309935)) (node (lf 129204361732267) (lf 1663051) (lf 131407411994799) (lf 1474612))) (node (node (lf 10134659219) (lf 102266662305938) (lf 14899929286) (lf 141304224751857)) (node (lf 4093878299) (lf 68723839311931) (lf 140202699612319) (lf 3473717)) (node (lf 3557105701) (lf 11806208975238779568176) (lf 8389533805) (lf 3539321)) (node (lf 4094009381) (lf 7315497035) (lf 1657386792527724592) (lf 138550948364346))) (node (node (lf 117108525703317) (lf 3825639465) (lf 52233044189259) (lf 3326211)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 195720318304324) (lf 3408193)) (node (lf 127004935774371) (lf 13624713411) (lf 1135039063399415980) (lf 92369177608216)) (node (lf 7449485359) (lf 5436465227) (lf 9445818463007429755056) (lf 128657088397396))) (node (node (lf 117658348609682) (lf 106115288703145) (lf 999920078253801626) (lf 3260687)) (node (lf 12819095707) (lf 9298023808194401697948) (lf 130857387475110) (lf 3375461)) (node (lf 97318121808009) (lf 6912860231) (lf 69826438291535) (lf 105564391079976)) (node (lf 16040452263) (lf 14966972615) (lf 1711436585126035516) (lf 131956025983066)))) (node (node (node (node (lf 385055) (lf 139654083887216) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 46734814781461) (lf 140203773386943)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 1135028616763703452) (lf 3522857)) (node (lf 10699552938607316860963) (lf 140200686117039) (lf 130857723322570) (lf 3457393)) (node (lf 129205167055019) (lf 129207314784459) (lf 140203773452463) (lf 136351522422836))) (node (node (lf 1237139) (lf 1387139475112755220) (lf 122060220711062) (lf 1157564759124410608)) (node (lf 4093878293) (lf 68723570860077) (lf 1004422578034032798) (lf 3424567)) (node (lf 99517413531813) (lf 141300197728417) (lf 68727060930605) (lf 3391869)) (node (lf 11611234469) (lf 7315628109) (lf 141303419363505) (lf 119859653066816))) (node (node (lf 954848893111279762) (lf 4362543129) (lf 52232909905995) (lf 3482023)) (node (lf 6375612447) (lf 139100906021045) (lf 195720318058532) (lf 3293515)) (node (lf 126455112851618) (lf 565315) (lf 1957999) (lf 116558433779736)) (node (lf 4228243495) (lf 5302214727) (lf 141303956185273) (lf 139652204838996))) (node (node (lf 3825410069) (lf 136901614280873) (lf 68725718605909) (lf 3227925)) (node (lf 14966841503) (lf 35738356244527) (lf 136905372803241) (lf 3539301)) (node (lf 128104984289417) (lf 118211393151171) (lf 110621361574202983892762670) (lf 1376296)) (node (lf 35737416622121) (lf 7583965261) (lf 141304224522429) (lf 1917034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209e3e984430fc5 0x9843c748299006 0x111c3f1482b84b6 0x20be02c8428905b) (w 0x147a418c15709e9 0x1d2c396483386ae 0x20d62ed85dd0e46 0x17c441bc65d0e85)) (q (w 0x20ee33980209073 0x84326873b0ce5 0x5440a9864d8006 0x20fe1d0835a907b) (w 0x14dc420c2c70be5 0x211618686109087 0xe94423c4b508e5 0x153c2a6801c9093))) (q (q (w 0x21363a586ba9097 0x1992427c24b0e5a 0x214600a86490e72 0xe9c29248538006) (w 0x1926324800290ab 0x199a42bc56109c9 0x199e00a864f8c9e 0x8d400548598ce6)) (q (w 0x212a42ec23310b7 0x124c00e485f85c6 0xc09c885090c3 0x218e1b287d290a3) (w 0x932432c14f0495 0x197c37e486780ce 0x1cd4434c4d70dfb 0x21b6055847490d7)))) (q (q (q (w 0x21be19284bb0c51 0x1b04438c7210e0d 0x21d63a0872e90e7 0x18b431048778df2) (w 0xc8c01448798b1e 0x654157487b864a 0x21fe1e3860290fb 0x1ff2440c74b0d35)) (q (w 0x18c431048838ac2 0x221e0fc8028910b 0x1cf4444c74b0e15 0x14c442085111117) (w 0x14c4288488d8992 0x1604293488f8992 0x224e2c580289123 0x2256264852b0a25))) (q (q (w 0x221a44bc1a10a4d 0xf1443f489987f2 0x226e20385da90ff 0x1492172c2e50039) (w 0x35425083c507a6 0x227e26384d8913b 0x1c02450c36509b5 0xaf411d48a38e96)) (q (w 0x18bc1748604914b 0x21d643a86b2914f 0x22a613d863d0bc5 0x180a455c7330e9d) (w 0x198c36248ad8c5e 0x136a457c2930d8b 0x12c421f48b1898e 0x1cc4399871c9167))))) (q (q (q (q (w 0x22de3a58748916b 0x1bf435b48b98e5a 0x22f613f85e69177 0x7245fc6390bc9) (w 0x164401448c185d6 0x1ae2462c4bb1187 0x157c27946b98cc2 0x23261118348918f)) (q (w 0x1c0a465c4b3087d 0x213435848cd8cb6 0x23463a0873e919f 0x188a469c4970c05) (w 0xa142f148d58b12 0xe9423d48d789fa 0x1c8a46dc4af11b3 0x23762ed86b10e96))) (q (q (w 0x17d232fc65f0d39 0x1c642d8469d856e 0x184a46fc7490cc6 0x238635886630e92) (w 0x1a1a471c537113d 0x8405086730e76 0x184c1f386108ce7 0x197439885dc8d0f)) (q (w 0x239e39685dc91cb 0x23ae3a488e98cc6 0x1cc2342c7390d09 0x1d2c36a48ed8cba) (w 0x22ac30848ef8d76 0x1a6e426869a9157 0x1be2478c5530039 0x23ac30748f38e82)))) (q (q (q (w 0x23de3a086b291eb 0xb4a47cc27b0bc9 0xf7430742d38d9a 0x23ee47b86d68d9b) (w 0xa247ec4f90bc1 0x231431248ff83ea 0x167431048c58c46 0x1392481c4b91203)) (q (w 0x139a482c4c70ace 0x131c2714907898e 0x1ad2485c5671213 0x1544478490d906e) (w 0x243e45b86f691e3 0x1a7a488c5770c1d 0xba4303469f8cc2 0x198c38089069227))) (q (q (w 0x14dc2f848e791ce 0x245e1aa8388922b 0x19ea48cc2bd0529 0x1bcc32cc0210cb2) (w 0x9dc11183408cf7 0x24762a8801c9237 0x1b32464c2771191 0x14dc2f946cd87b6)) (q (w 0x138a490c2b7123f 0x2496267892386f2 0x247617882ef1239 0x1b4633b87150da1) (w 0x1bda493c4ff0c85 0xa042f349299146 0x24b614085e49257 0x184a373c7330dcd)))))) (q (q (q (q (q (w 0x1d0c421492f860e 0x24ce2c188849263 0x17c449ac8b70e79 0x24e612985e4926f) (w 0x196c49dc72f0bb9 0x24fe1838610927b 0x13c2359c93d0d65 0x8740c4493d8b16)) (q (w 0x250e02c808e9283 0x176a449c58d1125 0x1c2c391851108be 0x1c2e2fc873d0cc6) (w 0xbac430c49510c1 0x181a4a2c6030c0a 0x218400e894785da 0x25264a285530aa2))) (q (q (w 0x5724a5c3cf06dd 0xe0c27884f50b1a 0xe1449e494d8012 0x16340ad84f2927b) (w 0x230617688c0929f 0x23c24a8c03f00e5 0x181c30289538932 0x23042a888d292ab)) (q (w 0xbd2469c63b12aa 0xdba17ac2f7002e 0x1c5a17bc3570786 0x842bd86790de2) (w 0x135c41c86fa8af7 0x2566024823c92af 0x17c24adc2c70be9 0x192c324495d8a62)))) (q (q (q (w 0x192e1b284d68c93 0x52398c8390e61 0xacc11d46658cca 0x51c272483984da) (w 0x2586159833892bf 0x824b1c571127d 0x14ac26b485990b2 0x1afa4b3c4c912cb)) (q (w 0xc1c4b4c24b1156 0x25b629885f292d7 0x9324b7c14f09cd 0x25ce033897185fa) (w 0x135a4bac40f0c91 0x15c4272497786c6 0x20de41b86fa92f3 0x1bec26c497b92da))) (q (q (w 0x138a4bec7430cba 0x1bdc26c497f8ae2 0x198633086da9303 0x181236dc62d0c05) (w 0xeac23d49838c5a 0x261e26484d8930b 0x1cbc32d86f909b1 0x1be613f85e28cb7)) (q (w 0x183a4c4c55f0c41 0x81c2d8498b8ac6 0x263e1408094931b 0x176a0b6c20702d9) (w 0xa524c8c6630e46 0x54427249938566 0x22ec4504995898e 0x1c12450c1370476))))) (q (q (q (q (w 0x26663a789978e66 0x1d3c35fc7330d7d 0xc1c497899b8496 0x23364668724933b) (w 0x267e0a785db09ca 0x135a4d0c14f09c9 0x1d3c30749a38a52 0x227a32ec7050cba)) (q (w 0xd7421449a5826e 0xbec2af8622934f 0x1aec380824b09ca 0x269e02189a69353) (w 0x26ae2b084cf09c5 0x1d0a4d6c1370475 0x26be2fa88e591ca 0x183a4d8c7310bb9))) (q (q (w 0x26d62f889b3926a 0x24524dbc9350be9 0x198e3a486630e7a 0x1d244dcc74b0e31) (w 0x1d1c35c823a8e93 0x26f6451873c9377 0x1cc62ee85370e61 0x176c0b588810e45)) (q (w 0x220627f85e08e47 0x14924dfc2bd0be9 0x14dc2fd49c18542 0x2154156847a9387) (w 0x2ac4c249c5874e 0x14b42f84985800e 0x1c8438384e2938f 0x19d633a80209393)))) (q (q (q (w 0x24224e5c52b130d 0xc0430849cd86f2 0x1c7e390871e939f 0x184a4e8c383086d) (w 0x10da4e9c90b1332 0xa0c1a049d586e6 0x131c29b864a93af 0xe0c039843e93b3)) (q (w 0x10405649db800e 0x277e29b85ae93bb 0x932361c6dd0d85 0x1aea4f0c7430d7e) (w 0x9544f046bb91d2 0x18f447c48e992b6 0x279631e88fc93c7 0x1d424f3c6330bc9))) (q (q (w 0x1ccc37d49c99392 0x25f64be85f08df7 0x1b924f4c5930c41 0x81c2db46e58e66) (w 0x27b6315862093d7 0x18a4310831d0c8d 0x27c648e879093df 0x23c44f9c0d1084d)) (q (w 0x1b6e36d860713e2 0x135a4f8c0d111e1 0xeaa494c4e31252 0x22ec11d49f586ae) (w 0x21a6434872893ef 0x138a338c7390ce1 0x1ce61bc85db119a 0x233626384c91011))))))) (q (q (q (q (q (q (w 0x27e60038009046d 0x27de09b89f71349 0x21ec4fdc4bb0c49 0xf2c2e949fd8052) (w 0x280618f802893ff 0x170c20083cb0c05 0xd94434889a9407 0x21a6466877d0ef2)) (q (w 0x95c4fb88a10fa9 0x109c44dc8cd10d2 0x14a4300854713e2 0xac419381eb0ba6) (w 0x12c427c84ff1406 0x188425c84bb1402 0x1002500c6310c46 0x15462e785d50aa2))) (q (q (w 0x28063188a010bc1 0xa2440c6311101 0x3ec21c4a058976 0xa425d8625140f) (w 0x18c4500858f0b22 0x28261ac83aa9403 0x226c3d682b30f81 0x12ec4aa8029063e)) (q (w 0x188431184b10972 0x23f42f084ff0b72 0x28044c185470a52 0x12e443c489b8c62) (w 0x282e19186229403 0x283e4fe8a0d8b22 0x226e50086311136 0x2822508c63111f9)))) (q (q (q (w 0x11d423d843f0926 0x164401480f701f6 0x12c431286211266 0x281a504ca010c62) (w 0x284e50080290976 0x91c14089510875 0x1e441c784df0256 0xdcc303895501a6)) (q (w 0x1b6c29488f101aa 0x1bdc38384e70c96 0x26a4360874b0e42 0x8c17d889b0496) (w 0x174c2a388cd0a52 0x18c450085511406 0x284450981eb0b22 0x192e3188939029e))) (q (q (w 0x23c44aa80d513e5 0x1b6e2a3852910d2 0x1b6a383c7250bb5 0x154450185d30c96) (w 0x2824509859103d6 0x1ff43188a011422 0x7ac2a884ff1422 0x28043188a130b22)) (q (w 0x15465008631118a 0x1782325c4ff0df1 0xbf412546db8c62 0x1002434c25d0e4b) (w 0xadc3e243cd879a 0x6c179489b8f62 0x125c00e48c58032 0xfe42e849a98932))))) (q (q (q (q (w 0xcda500c38707d6 0x201c3d682070602 0x1c12501c77f1002 0x8c19447059156) (w 0x3fc21c43298656 0x21fc00e432b81f6 0x11d423981cd0192 0x1562455c48f0c0e)) (q (w 0xa52504c019002e 0x6c2ab4a13861a 0x234438d45558aaa 0x13922abc5b10be6) (w 0x10343e84a15898e 0x28661d1835a942f 0x155a380c9b90e01 0x112c3af49b98a6e))) (q (q (w 0x3140884a1b8f9e 0x12c431440c581da 0x287e0878094943b 0xaba510c4a5086d) (w 0x15c43074a238336 0x843688316944b 0x17ca18bc5690ad6 0x17ca368c7410e7e)) (q (w 0xf742db473f926a 0x289e16c860487bb 0x28a60ea81d30495 0x82400a864f0d55) (w 0x1aae27e85e88c9f 0x17a2515c063049d 0x14b42f94a2d89fe 0x54378866c945f)))) (q (q (q (w 0x28c6060823c8cdb 0x28ce0f181e10495 0x8251ac2cf0be9 0x152c00e46718ce2) (w 0x1d043864a378a92 0x1ad639986b48e1b 0x1c843884a398476 0x1c8627e85e68e23)) (q (w 0x28ee1d285950a3d 0x175a51ec38d0b5d 0x184251fc5cf07de 0x6c17c47498e92) (w 0x8a2520c0d50946 0xf0c4fa4229837a 0x289e31c8a2693eb 0x2522521c5611249))) (q (q (w 0x131c49449498c76 0x25f629b897c9253 0xa18bc567062d 0x194c00146518ca2) (w 0x195632a80028ca7 0x52001c6570005 0x19a400a46578cd6 0x5633780148cd3)) (q (w 0x82335c6770041 0x1a4408f40218cf2 0x79635481e4823f 0x176a20bc6e3082d) (w 0x1c9c2ed466f8e52 0x19de37a86ec8bb7 0x47a33cc6dd0d95 0x1d2c374411f8dba)))))) (q (q (q (q (q (w 0x1aa63a086c68d23 0x1c1a363c7410dd5 0x1ccc2ed46cb8e82 0x1a8639d86a08bb7) (w 0x1a0a33fc72b0cfd 0x1cac34a46838e56 0x194639586508d2b 0x195a329c7150ca5)) (q (w 0x1c5433546578e2a 0x1b7637886de8cd7 0x8232ac6f10ca9 0x1b4c35340218de2) (w 0xe36980028d4f 0x8a200ac6d30029 0x4d444f422983ce 0x1b4e4778336826b))) (q (q (w 0xbf412e814f0496 0x147c0e185268dbf 0x1ba61d3835a8dc7 0x1bae17e825d066d) (w 0x1092376c2691359 0xe9c1cf846b06d6 0x1244371801c8de3 0x4dc45246f588d6)) (q (w 0x147c371855c8e0f 0x1c9e00c80ac8e2b 0x1c1c394c90d0be5 0x1c52395c2bd0a6e) (w 0x1bd2399c35706d2 0x34c21246f5891a 0x1284212473b8852 0x1d923a5c73b0e83)))) (q (q (q (w 0x1d5a225c7e30896 0x502477c25d04be 0x1ffa4d6c247045e 0x3f403b48839106) (w 0x112e2258802948b 0x114e40184530ec9 0x291e2dd85c10a3d 0x12f626080250979)) (q (w 0x16a4260c0230989 0x13a421d4a4987f6 0x130c01180fd0b52 0x184a525c4bd07f6) (w 0x14c44094a4d861a 0x132426b4a4f8a6e 0x294e49787a494a3 0x233452ac53109ad))) (q (q (w 0x2966528881894af 0x144252dc0f90159 0x14c440c4a5d8ac2 0x294a52cca5914bf) (w 0x133c4bc4a53949a 0xfdc1f9835a92f3 0x149c37181a294c3 0x299601383f314c7)) (q (w 0x13da533ca370a3d 0x3cc088415b82b6 0x1f1417e829494d3 0xadc19b4a6b8f62) (w 0x12e45024a6d85fa 0x10a41aa843a94df 0x29ce0cb852294e3 0x201c3f884a70fc5))))) (q (q (q (q (w 0x1bb615986ec94eb 0x1774132825b0ee5 0x1ddc138878e94ef 0x9d4136877294f3) (w 0x23843764a7994f2 0x131c36548e18602 0x29f6365874c94f7 0xa1c2f24a7f949a)) (q (w 0x1a0e34186749503 0x181c176c2ed1095 0x81c36f4a838c06 0x2a1e22087e2950b) (w 0x23043024a898fa6 0x126424b8a8b9096 0x13e43fe4a8d9506 0x27604e8852951f))) (q (q (w 0x2a4632886a30325 0x15c440088fd0ff9 0x1b2c3a6860f1316 0x1f0454687ff0992) (w 0x1034403877f11c2 0x178a549c8050f2e 0x194c3404a9589f2 0x19c15d8653809a)) (q (w 0x93411d823f0292 0x104418682570496 0x1ad435f85db081e 0x1fd42648a4d0e9e) (w 0x238409b87bf151a 0x1fec3be87950ff2 0x1323fac4191526 0xaec324867d00fa)))) (q (q (q (w 0x93411d823f0292 0x104c18682570496 0x1ad435f85db082a 0x1f9c2648a4d0e9e) (w 0x238409b87bd151a 0x1fb43bd87e10f26 0x106453a87f50fde 0x1ffc26486ca80fb)) (q (w 0x1f042ee8a8d0e5e 0x200c470840d04e2 0x29d4403877f0fe2 0x2a4e13885dc8feb) (w 0x2a5e188830f10b1 0x199a3fac7f50f2d 0x15cc26c883b0a66 0xae4188830f0992))) (q (q (w 0x184c30787e70576 0x23dc45b8a8d0476 0x1cbc39687bd11e6 0x9c4549813711c2) (w 0x1fac3f7877b0f26 0x1f44028a750fea 0xfac200407d9512 0x1fd61fc83868a67)) (q (w 0x1a2254cc30d0499 0x19fe050804d0cfe 0xcda2f5c2870bd5 0x1f4a54dc20704d2) (w 0xacc5014a9d8882 0x53c4bc4a9f8f82 0xae4099823a9543 0xae610383368267)))))))) (q (q (q (q (q (q (q (w 0x134c551c4130d95 0x136c4d3823e89a7 0x1772552c8f311ee 0x543894a7994f2) (w 0x105432845458a8a 0x2a9e03184388e27 0xc341268aa9894a 0x2a9435e874d149a)) (q (w 0x1dfc09b88070992 0x151c2904aab84a6 0x1844501818b0abe 0x1b1445b86d70526) (w 0x1bb415986b111ee 0x1ffc54687c10602 0xa3c2f282531556 0x2a92555c77f100e))) (q (q (w 0x1f0454687ff0992 0x177439788f70dda 0x4dc555880304e2 0x1f4402877f0f2e) (w 0x1024205864880fb 0x102e45d823e8813 0x136a555c8cf0dd9 0x2ab611f85d9083e)) (q (w 0x2abe3fe85671001 0x2ac63e08a810ec9 0x24e411f86ed0092 0xa1c54f4ab3826e) (w 0x113c3b285e511fa 0x264436b84c70ffa 0xa3c55986b111ee 0x1fc4203877f1272)))) (q (q (q (w 0x13c249cc07d0fa6 0x11344014a9f8b02 0x1e5c03e87d31272 0x24e6247842680fb) (w 0x21fc23c803914b5 0x22ac49c80d1003a 0x123c3038603039a 0x22ae1f989f490ff)) (q (w 0x2a2a55ac84b0c09 0x2a0e5418493092a 0x8ea545c13709bd 0x2ae609b8ab78d66) (w 0xaec55dc04b0479 0x2afe0cc8520957b 0x1f1a4a3c495128d 0x1b2560c7c50ac6))) (q (q (w 0x1b61268a330d06 0x7860eb81e102d1 0xa2341c09708e9 0x12bc0144ac3870a) (w 0x26064c88980958b 0x1fba563c2fd0f99 0x2aa43094ac9880a 0x2b2e35e874d049a)) (q (w 0x1ffa566c1250345 0x2a0c567c8010ac6 0x22dc18686111292 0x200c13885dd0e5a) (w 0x1bfc35c8ab29293 0x14a43ff84c909b2 0x4dc4a489451506 0x41c22284ac9293))))) (q (q (q (q (w 0x19c432c868d0de6 0x3940ee83e70166 0xa4c30886130672 0x1b1445b86d7052a) (w 0xacc18086b111ee 0x15c43ff40b384d2 0x1bce44188008d1b 0x1f04059c0b30dd9)) (q (w 0x201c3bf84551292 0x252443f87d29293 0x1f603e828f100a 0x25263ce85670f31) (w 0x1e5a559c4c90f35 0x1ad4383407d80fa 0x2b4e438866e95a3 0x2af411e80470141))) (q (q (w 0x143e287819295ab 0x200c55cc2711571 0xa5256bc77f057a 0x1cf435a86c515aa) (w 0x22bc3584ad98e86 0x1994457c133035e 0x26fc2f984870912 0x19ac338868b15b2)) (q (w 0x1a143324ad9857a 0x26fc14a848715aa 0x23443548abd0266 0x1a163a7874d0d6a) (w 0x2b5615e8ad90d0e 0x2b6e134826f1561 0x2b5c3bf845515aa 0x2b7656886c895ab)))) (q (q (q (w 0x2b7e15e81dd0526 0xaf456f86850c21 0x1dfc22a8ad515b6 0x2b7414a468595ae) (w 0x1d3a56ac2bd01ca 0x2b6c56a861315a2 0xc343bf8ad70d0a 0x282342c80700fa)) (q (w 0x8f432b802d0d16 0x14340c94ad18266 0x122c32b86ee8a1b 0x8f435a86c88917) (w 0x2e406082950d93 0x17cc1df88af0916 0x19ca377c2bd137e 0x2d40168adf01ca))) (q (q (w 0xa5430886130d0e 0x1ad436288b7047a 0xaf437787430e7a 0x9bc55888028ce7) (w 0x19cc377c27104d2 0x115403e877f061a 0x26fa342c8070d0a 0x1d1c14a861308b2)) (q (w 0x1ac435c86c5116e 0xaf43f8830d0e0e 0x1bbc3bf868500fa 0x100203ec8070efe) (w 0x213c2ee46858782 0x150c2f946ef829e 0xa4a457c2bf109f 0x2ac615f85f3035e)))))) (q (q (q (q (q (w 0x16ca03ec07d0f2d 0x1a840c945b38412 0x2b5e1df866695ab 0x1f4a15dc2bb1461) (w 0x2b764018a31889a 0xeac570c84b0c15 0xf0c11e80250562 0x31c01c80ad06ae)) (q (w 0x109c23a84730086 0x1ace359848f084a 0x1aca571c0c70855 0xe402e46b3851e) (w 0x19ac3474ae5818e 0x2b9e07c84788cd7 0x2002574c3a70015 0x1acc4024aeb8ac6))) (q (q (w 0x1ace252877f04e2 0x10e403186bb0499 0x1acc53a830d0d77 0x200c1388a4d094a) (w 0x200a359cadd0efe 0x1d3c476877f1526 0x2ae43bf46b38d66 0x1ace40186b3057a)) (q (w 0xdaa549cae708e5 0x296c23c4ae786aa 0x2bbe180861295db 0x2a6a578c4c70bb5) (w 0x3340894a9b8566 0x247a579c0910126 0x2344565491f857a 0xddc4e4891095eb)))) (q (q (q (w 0x243411e43778aee 0x27261378958921b 0x77441d856315a9 0x1a1c308812d01ca) (w 0x8ec14a82930c26 0x1ad435488b70266 0x280c36c86d70daa 0x200418082b304d2)) (q (w 0xa3c31c86370f82 0x1ad411e412d8efe 0xa5402186c88267 0x77623e8459084e) (w 0x143222cc2570e55 0x11fc56c411d823a 0x1d1c14a89bf01ca 0x272435886b90d8a))) (q (q (w 0x2002286c2bd04de 0x4b4402877f08b2 0x1bb2364c07d0d66 0x7744df87430d6a) (w 0xaf420c88e10ce6 0x2b420eec2690602 0xce423f848701b2 0x198455e89bf052a)) (q (w 0x1d5435a88d10d52 0x9a415e874f0e9a 0x26fc23f80b281b3 0x121e33581068167) (w 0x2af414a833901ca 0x1d1c35a86c50cc2 0x143405987430e7a 0x184c343861115be))))) (q (q (q (q (w 0x9a40ee87d301b2 0x1b2431e87c10602 0x1dfc0968805057a 0x201c03ec07d0d66) (w 0x366572842a8167 0xd5c096c3c306d5 0x17ca286c42503bb 0x19ce15f866b8a7e)) (q (w 0x1e5a359c4f90bcd 0xacc15c40b38166 0x1b2626786ca8573 0x259a470c5630c21) (w 0x15bc30849c986ca 0x16ba187c30f1407 0x1bf43374abd8e3e 0x2b56487898a95a3))) (q (q (w 0x4dc4e54ad992ce 0xd641f883869397 0x12b633d84ac95bf 0x19ee35b86fd1395) (w 0x1d1a35bc26b12b1 0x121454b46798cf2 0x2af43a249598906 0x45c0d58192957b)) (q (w 0x21d643a823c8357 0x183a57bc2210ba5 0xfdc48b4af98952 0x16042794afb8876) (w 0x215e267885695fb 0x2bfe1f180eb1075 0x2a02580c0f500e5 0x1c042d84b038c66)))) (q (q (q (w 0x14dc0ef81d5120a 0x11f42124b058ace 0x2bfe3338afe960f 0x6dc1b180c3160a) (w 0x135c2f885f30c22 0x1bec46888b7113e 0x14dc38e871b0e32 0x16ba1b1c567098e)) (q (w 0x159c29b83630726 0x1c7c51e84d686c7 0x183c3a787510df6 0x159c263853706c6) (w 0x1c741ca85ae86c7 0xd8c2718929132e 0xd8e29b84c70ace 0x213a1c9c4cd0d95))) (q (q (w 0x4c44284719859a 0x132456889ca909f 0x2634479871a90a3 0x13242b184d7147b) (w 0x2c1609b8a3895a3 0x642584c2c704d2 0x177208cc1d90232 0x2a120ecc5af116a)) (q (w 0x39c18b48b5856e 0x2134272824f0496 0x53c37b82c71146 0xc5e26389a513ee) (w 0x176a585c6cb0d79 0x1bec26b4b0d881a 0x11e2588c743161f 0xf4400e4b13814a))))))) (q (q (q (q (q (q (w 0x180c17082e3162b 0x2c5e43f848f0c0e 0x26a400e83d10c05 0x7258cc2e105c6) (w 0x193258dc2ef05e2 0x156a1bdc37b06fa 0x261a2adc019002e 0x3cc089464d8272)) (q (w 0x2c7e1f98478963b 0x11d2590c59514c5 0x2c8e08980ed163a 0x1892592c9910e79) (w 0x44a593c31d0c66 0x2ca604a809101de 0x1aa423a80971425 0x1bae10386ea9657))) (q (q (w 0x1792394c7290479 0x13343244b2d8512 0x1c40894b2f8996 0x1024349813a9663) (w 0x1a4e07d808a8813 0x2cce07f80f9055d 0x4dc32dc65b0bb9 0x2cde183824a966b)) (q (w 0x184259cc19f0a41 0x24ba59dc3131466 0xcda59ec72d116e 0x1cb205dc33b0176) (w 0x1b3c1684b3f9322 0x1b0c12742d18cae 0x2d061a683988d9f 0x19618a80650499)))) (q (q (q (w 0x27a335c2cd0cd5 0xeec2f84b43805a 0x2d1e2a08a8b168b 0xc5412680e90c25) (w 0x11a61f0846881d3 0x13da2b9c5730ce1 0x4dc4be4b4982ba 0x2d2e27f828a92fb)) (q (w 0x254077c0ef00ed 0x95417e8960969b 0x2aee1628aba92c3 0x954182806b0499) (w 0xc16163833680d7 0x198411d824b02ca 0x1d3c3aa86b50d7e 0x596163830704aa))) (q (q (w 0x149a5a7c1f9065d 0xf8c2714b51833e 0x2d4e27d84f287c7 0xb0c11d81b1066d) (w 0x23f631b88fc8587 0xcda5aac47f0be9 0x45411d4b5783a6 0x2d5e0ef8b5696b3)) (q (w 0x1b5a5adc47d0be1 0x2d7619b85f311a2 0x2d7e31485bb0c49 0x37606e80df0c25) (w 0x37e2cc84b50c51 0x11cc5b0c3fb0a3d 0x2d962b8861096c7 0x10e25b3c4ab0c25))))) (q (q (q (q (w 0xb242f94b698966 0x164c3114b6b8a86 0x2dbe2cb8b3896db 0x1392097c12f10a5) (w 0x4ba5b8c14d03c2 0x213a097c89f026a 0x17ea09ac36706c2 0x96c55b4361858e)) (q (w 0x213e067811086cf 0x68a55bc0cd068d 0x3240564b73837e 0x2dde253860e96eb) (w 0xc5a5bcc3d106d5 0x32c157431784ae 0x81442c4b7b81aa 0x2dfe43287e496fb))) (q (q (w 0x1e743c78a850f19 0x1d9a5c0c7730f32 0x92c126814f00ce 0x34402e4b8396fe) (w 0x2e1e12a824a970b 0x259a58fcb1f08e9 0x8ea43bc5dd10ee 0x13ec2ae496789aa)) (q (w 0x13c427b815d1713 0x8b453183c706b2 0x2e2e118822f0016 0x1a1c06e81d71075) (w 0x8c400540dd8c22 0x18cc46b41d7845e 0x2e3e18f8622971b 0x2e4e3178b918b3e)))) (q (q (q (w 0x25da5cac3210c49 0x56427949778a82 0x212c1788606972f 0x180c17188f085e3) (w 0x104c3894b998c0e 0xf4c06a801c8e27 0xcc401285a69737 0x19dc3a94b9d83f2)) (q (w 0x14f416086648cef 0x22f23a9c5f10bea 0x7545014b9f89fa 0xb6c16e801c9407) (w 0x252c003805e85b7 0x2a843d8494b81a6 0x20cc0964ba18f72 0x2e8e2958510825b))) (q (q (w 0x1da5d2c059084d 0x2e9e04a8093006e 0x219a5d4c12702b9 0x27da5d5c6cb0d7a) (w 0x1d144214bad84ae 0x265c2714baf8dfa 0x2ece23f85f09763 0x8f25dac53712ad)) (q (w 0x142c3074bb7858e 0x14c426c450b88c2 0x2eee0da83369773 0x219a5dec3a708e5) (w 0xf9c2d74867860e 0xadc2f943db87b6 0x2ece29b8bb2977f 0x14fc2f981b30b61)))))) (q (q (q (q (q (w 0x15bc18986108a7f 0x2df61008b7c8627 0x17d25e0c165125d 0x120c33344898912) (w 0x13fc45e4bc3890a 0x2f1e2a38602978b 0x26325e4c3590711 0x13923a4c5630e92)) (q (w 0xc1c263814f0e0a 0x2f3629d86649797 0x184a13ac2750bb9 0x266430a430b8616) (w 0x2f465408072979f 0x1725e9c00700b9 0x28525eaca8111f2 0x2f5e2bc861103be))) (q (q (w 0x456266811509b1 0x2f66358884d0495 0x17925edc62f1225 0xc743114bdd84fe) (w 0xc5e29b831697bf 0x5020d0c1a10a41 0x18f42f54be18242 0x2f8e31985e08bd7)) (q (w 0x2e1a367c6cf0e11 0xaf42f94be5860e 0x20c61c3883097cf 0x8f2375c2b70dd5) (w 0x1ca25f4c04904b2 0x95411d4beb857a 0x92a5f7c2c717db 0xb643034bf1861a)))) (q (q (q (w 0x2c0601e8b0097e7 0x2f22090c12116e5 0x7bc5664b7387e2 0x4760d7811c959b) (w 0x25fa0d7c59309ed 0xfec532497f899e 0x2e8e2648ba294cb 0x1f259ac2711669)) (q (w 0x1834059407d8c1a 0x126c00c849e9793 0x168401385a28937 0x1686063801c893f) (w 0x295a29ac5350c99 0x97c43345a38a12 0x1f611c807c8c9b 0xa2433c52b15a1))) (q (q (w 0x3ec44c4a5783ee 0x2fd62cd862295a3 0x12e45fbc5990c41 0x1bb447d82b897f3) (w 0x2b4e56989aa8573 0x11cc06583cf0945 0x1fc25fdc2f708f6 0x135a5fec7d308fe)) (q (w 0x2b443104bff898e 0xf40564ad18c4a 0x300e0248bea9803 0x2b2602c0170945) (w 0x301e23d84730196 0x2e02604c0fb064d 0x2e063c7878d056e 0x1ecc3ba83170f5d))))) (q (q (q (q (w 0x302e59285f0862f 0xeaa4b8c25512e1 0xde44944c0d878a 0x29562648a54981f) (w 0x11840f183e10af5 0x22dc34886130c1e 0xf862b88bca83c7 0x2efc577c93515dd)) (q (w 0x304e2b889289823 0x257260ac397111d 0x1d3430b4c179366 0x113c3ac4c198d96) (w 0x30761b289289837 0x307e4e78935177d 0x24ba610c3630f39 0x1e32611c5f1126a))) (q (q (w 0xfa43424c258166 0x309e2c7862087d3 0x119c23080e51685 0x4ec32a86969687) (w 0x17742648b3e9853 0x30ae2b8879a967f 0x18a2600c0f51801 0x8cc0054c2d8b3e)) (q (w 0x30c627e84f2985f 0x30ce1f883590751 0x28b6142863d1459 0x180a541c6391505) (w 0x7c40d142f185e2 0x30de2c18a66986b 0x149428f81f30345 0x30e618386148347)))) (q (q (q (w 0x241261dc48d08f1 0x2852482c567179e 0x57261ec6151332 0x30fe27a84f103ee) (w 0xcd405f867105a5 0x8fc1f280e70366 0x93c5b881690476 0x1ae450a84e70496)) (q (w 0x1bfc451884d0d3e 0x131c09b84db0dee 0x1ca05fc257029e 0x32c60040e7806e) (w 0xb4e42585208367 0xcd602a82791359 0x139e0e681cb048d 0x1a7e4d588730499))) (q (q (w 0x93a35cc14f0ff9 0xc1c3e346ff909a 0xf4c21548a3903e 0x12dc0144b7187a2) (w 0x2ee2621c4b51883 0x9b441a4bb98992 0x31160678426906b 0x123400e4c4780b2)) (q (w 0x161c0144c498922 0xaac61a4c4b8b0a 0x2eee0dd8bba986b 0x15ee30886870af5) (w 0x26a2626c62d1731 0x18b4626895505c2 0x313e170801c989b 0xb5400e4c5185c6))))))))) (q (q (q (q (q (q (q (q (w 0x167c31142d785ae 0x6760ce802898a7 0x19c441d8bc30ea5 0x19cc30986870956) (w 0x22dc187872f11a2 0x19c43a94bc38e5a 0x19ce188867312b2 0x2f0c339856d15f1)) (q (w 0x1cb446888b7061e 0x1fd427a430f8e5e 0x131c46e467389e6 0x18e454647538dda) (w 0x15c432e89788feb 0x272c45d87068cbb 0x180c24b8b1a9177 0x255448e88dd8c0a))) (q (q (w 0x99c130875c923b 0xcdc47d823a92b3 0x37405e8ad692f3 0xce4420895b036a) (w 0x1b643a1874f060a 0xe7c00e40bd858e 0x37623a8473014a 0x109c21280d11629)) (q (w 0xb9617382e4836b 0x2b5e2e585c1039d 0x722b9c5750ae5 0xd0c1a2821d019e) (w 0x151c0d24575850a 0x2dec0f38233044e 0x79e1e981c7003a 0x740e180c5055d)))) (q (q (q (w 0xd1c1a180cf050e 0x79e1e9863903ce 0x60a58ac22f0015 0x17a0c1c1270246) (w 0x11f43414bc381a6 0x155a62ac69d052a 0x1a543344557840e 0x165c2ca80288d2b)) (q (w 0xfec07f888698af 0x31661cb8460910f 0x1ee262dc1eb0ba5 0x29a41a34c5d8566) (w 0xe0c27b4c5f8442 0x318e1c1800a98c3 0x1725a9c58916a5 0xa52632c4290e76))) (q (q (w 0xaf45f38c678cf2 0x28f62958a3c98d3 0x18b448e4c6b9396 0x31be0fa815c98db) (w 0xa204ec09b0139 0x10e41c28c7180e2 0x4fc1234c73886e 0xf3c4d48b1b18eb)) (q (w 0x31de4178059084e 0x31e6118822f18c5 0x18a2583c35d160d 0x23944214c7b8b26) (w 0x27d423c4c7d84da 0x133c5694c7f963e 0x3206386870295a7 0x320e09b826902d5))))) (q (q (q (q (w 0x321600e839f14cd 0x21da643c3b90915 0x1e7c3ce879b1056 0x322e42087c09913) (w 0x1f8c3e984450ec9 0x1f5c56c87d8991b 0x2b6440b4c8f8fbe 0x20a2648c81d104a)) (q (w 0xd8c3fe4829895e 0x180c16c86449927 0x243c26b4c958c16 0x137a64cc613192f) (w 0x326e309874f0df6 0x209440b865d101d 0x327e2248770993b 0x1fba650c3791015))) (q (q (w 0x2fc3d04c9f993e 0x304a651c80f0f12 0x202c40987e91942 0x1972609ca4f103e) (w 0x1bec26d4ca1829e 0x2d9448785a2994b 0x329e40a880d1042 0x32a640a8a551041)) (q (w 0x168c3cd81370f05 0x32ae37d88cd09b6 0x32b6655874f0c25 0x19c13186ff0ded) (w 0x20443b885a3029e 0x1e2c40c88250fde 0xcc425a84768dff 0xdbc17b8019015a)))) (q (q (q (w 0x9c0128009000a 0x1ae43bf4caf8466 0x139626784e48d73 0x1ebc3e18a9b0f31) (w 0x49c27b4a9b8f02 0x1e4c521879a9963 0x31c2134cb38f32 0x1458f8cb5815a)) (q (w 0x32be6578233004a 0x1eda65bc82d1005 0x31c0564cb98166 0x1405684789977) (w 0x3fc07b8476997b 0x208a65eccbd08ef 0x22dc39a86130bba 0x208a65fc6f70dfa))) (q (q (w 0x6465e4cc1994e 0xdbe004836f05ee 0x32f60fc81f10a41 0x21da661caaf0c21) (w 0x20643e6881f04c2 0x11143b64cc59046 0x14ac40e47eb8fd6 0xdba663ca4f102e)) (q (w 0xc94014436f8466 0x1465a8c7e9993 0xdbe65e802306de 0x21da65ac4470fdd) (w 0x332e40c881f04b6 0x333607f80f708e9 0x333e3f684490edd 0x32bc666836f0051)))))) (q (q (q (q (q (w 0x184c4878bb886df 0x23aa657c823102a 0xb1c4fb48eb84c2 0x20443e68a5f04ae) (w 0x32b44fbc7a30f16 0x2ebc52c4cad9946 0x2ebe3d1881f0f9a 0x325a64cca4f1932)) (q (w 0x205c40e86130a56 0x32b427f8c99104a 0x8cc1b74c99919a 0x32b61e485d286df) (w 0xdb41b880070e4d 0x296652c88248e4f 0x1eb2668c44d0fad 0x293c2f94cd38166))) (q (q (w 0x205c4b2881c949f 0x2014649880092cb 0x1c9e011872699ab 0x1e8a65dc0391975) (w 0x11e2665c8231996 0x1e9a393c2f70e4e 0x211c0144cd78166 0xbdc23b833105ee)) (q (w 0x177465447278e4e 0x2964309874f11da 0x9543e44ca9997e 0xaa423c4cd99056) (w 0x215a393c72705ee 0x13f45a44857829e 0x3376055800a99b7 0x32ec2134cdf88f2)))) (q (q (q (w 0x1c9c63f80f719c3 0x338e1e484008e4f 0x205c672c571101d 0x33a61aa838699cf) (w 0x33ae3d98beb0f39 0x1e8a676c0530015 0x30ac3cc4cef84b6 0x33c6631843a9857)) (q (w 0x31fa679c3570015 0xc9a393c7270552 0x290c3e34cf5804e 0x1dfa67bc7bd0f86) (w 0x20043fe87ff10ae 0x2dfe5bf877a90af 0x1dd2201c40307f9 0x1e225d0c7af1742))) (q (q (w 0x33e640b880f1542 0x33ee4368cf308e5 0x147a67ec99916c9 0x29942394cff83f2) (w 0xbdc23b8cff0052 0x33bc65f84da85ef 0x11de652874f0c26 0x33fa43ac8750bb9)) (q (w 0x4b639381f9025a 0x2c7a65fcce108e9 0xbdc666802919c2 0x4b6096836f0e4e) (w 0xbde29182ab08f1 0x1772666c3fb0051 0x2ef40054ce184c2 0x1c9c0968cef90da))))) (q (q (q (q (w 0x12d4014436f86de 0x77444382f69a03 0x4b6096836f0e4e 0xbde06580f70159) (w 0x23cc46885f112c9 0xbde17b847a86df 0x255a393ccc712ad 0x20146638957919a)) (q (w 0x340e1e7837092cb 0x2c6c11b4d05825a 0x342631c8a809a0f 0x1314685c0270661) (w 0x27d44ee847a9a1b 0x341424880270046 0x27d423d49dd825a 0xdba687c02501ee))) (q (q (w 0x17c4402436f998e 0x135c688c6fd0e8a 0xf3c1b54d13998e 0xbda68bc12d1a2b) (w 0x4b468b800706ae 0x346627b88cc9a2f 0x310c0f585d31a25 0x1e22621c61f0c3a)) (q (w 0x1f2c407881d150a 0x34646214d138f6e 0x12d467488ff19c6 0x345c07f861f0962) (w 0x3414247847d06ba 0x18f457b4c43825a 0x255e4ab88049a33 0x310c4ee8d0f0661)))) (q (q (q (w 0x316e0fc8c5a93bb 0x13da196c32d0c82 0x11da68dcae71126 0xcf456b812b027e) (w 0xa40fc81f115ee 0x338c1968c490a0a 0x23fc68d8cc1119a 0x12941e780ff095e)) (q (w 0x4b4682848f13ba 0xcb61ae82fb1886 0x1bec45b861314b1 0x32442f887430e7a) (w 0xcb4686433d998e 0x11f417d835d067a 0x310c0968d05091e 0xcb64ee80ff094a))) (q (q (w 0x310c6248d190651 0xcb401481f919c6 0x12bc07f812d1a0a 0xb94123447793ba) (w 0x140c11b8285027e 0xdac27b80070012 0x7e423b832915ce 0xf3c25788ff0052)) (q (w 0x310c6828c490846 0xcb44ee80ff025a 0x310c4ee80ff1a1a 0xcb657384368653) (w 0x203c41086ef0f11 0xaf415b878e88ef 0x27761598d128ddf 0x340256bc1d70515))))))) (q (q (q (q (q (q (w 0x33fc07f833101fe 0xca40968d1708d6 0x1fae3f587da8653 0x110e22884430ec1) (w 0x2072228c1f90c41 0x205c3f6880f1486 0x32ce659879c9887 0x1e6a67fc0251a15)) (q (w 0x1ef2685c79d138e 0x7e427b4d0d8d3a 0x3fc25788ff0052 0x345e05987b89a27) (w 0xbde00383a705ed 0x3476123823100bd 0x1e8268fc63311f1 0xa6c0e74b819702))) (q (q (w 0x12c421b4d21854e 0x21ae43585dc9a47 0x1882692c2330285 0x349e2588d231132) (w 0x10da694c9bd1485 0x3fc21e4d2b958a 0x338c62d443d81f6 0x21741944d2d804e)) (q (w 0x343e07f8d0e9a5f 0xa425a858f07f9 0x1492698c323064a 0x348c65b4d338336) (w 0x1904696832e9a6b 0xc640ae8d1a9a5b 0x241e784fb1a5a 0x34bc1aa8d0f1a6a)))) (q (q (q (w 0x4b4682848f0652 0x343c69a8d2c9a37 0x34146978355091e 0x96c2ee4d2d825a) (w 0x30ac26d86fd0e6a 0x201c652874f0c22 0x11ec15581cf0256 0x3304466822d158a)) (q (w 0xb5418c82fb091e 0xaa423d4ca59892 0x34b46528cb69983 0x34d468d8505043e) (w 0xd5c194835d1a1e 0x34140968c4906aa 0x34146248d331a5e 0x34bc1ab8329025a))) (q (q (w 0x34061918d00994b 0x16c440e895d1025 0x1bf447987450e36 0x344c21b4d1b89ae) (w 0x11ec07f8ccc9a5b 0x149465e88330556 0x34b465b4ccd86ae 0x34bc1aa8ca50a02)) (q (w 0x7c40f581ce994b 0x34961168d249a5b 0xa269acd011981 0x34c4680888507de) (w 0x349469043ef8646 0x3482698c4ff03d6 0xfbc698832f0442 0x3334687835706aa))))) (q (q (q (q (w 0x31241948ca51a5e 0x13fc692812d1a0a 0x11ea1f7c329194a 0x34b464c829f094a) (w 0xc6414782fb045a 0x34b60bd85e4853f 0x13dc3218503053e 0xa7e0fc81f50632)) (q (w 0x255c66d83fb1981 0x331c69a829f0052 0x34142478c4907de 0x3294096847d06ba) (w 0x343c1aa83570012 0x4b61948d2f199a 0xa7e65989bd1a15 0xca640585711025))) (q (q (w 0xca42b385631011 0x17d44ae889a8653 0x255e2588cb687df 0x11cc65f802513e9) (w 0x99417e8476994b 0x1edc41087890f96 0x32ce062834688ef 0x1e82660c21b0ba5)) (q (w 0xc043e24ccd826e 0x2e942254d058f62 0x1edc18087ca9a5f 0xdac1e784729a63) (w 0x29543d84d3583ba 0x205c2b8884494ab 0x1e5a69bc7b7101e 0x20dc4ae4d2f9a5e)))) (q (q (q (w 0x296640c882514b2 0x25411880ef0121 0x29561868a5481df 0x296a69cc30d0f6d) (w 0x6461d8d3b8082 0x34d40ee836b06da 0x1cbc4798a5486db 0x34f665485dd1a72)) (q (w 0x14c4526890f14a1 0x34fe3da88151042 0x24e46a0c0f91975 0xec0054d4398fe) (w 0x2afe55f800a9a8b 0x34ee2398d3b08f1 0x351e2398d4108f1 0x28c0538abf0039))) (q (q (w 0x2afe6a384268147 0x14826a4c1990a49 0xdc005419d833a 0x353615e82969a97) (w 0xd1c1a18279109d 0x354618387a49a9f 0x329463f8d41084d 0xca464b860e994b)) (q (w 0x35065f38796992f 0x1f1a644ccd91911 0x7bc0144d5386c6 0x12dc30c81af0a42) (w 0x355663d8a3b16da 0x16a26abc0a70015 0x166c5394d598046 0x2c560298b149ab7)))))) (q (q (q (q (q (w 0x1eca6aeca4d0f5d 0x35766ae8567149a 0x357e28f81f30a49 0x31234ac6950275) (w 0x3161a183470506 0x1d9255bc0d1156d 0xbf45bf4d6180ce 0x1e926b1c7a90f7a)) (q (w 0x76c0c94d65858e 0x286a0c9c297052a 0x1ff2221c7eb0886 0x12d44fa47eb9246) (w 0x2d8250dc47508f2 0x84c0e74b61874a 0x2d8a6b4c1971acf 0x15c2134b63874a))) (q (q (w 0x35b64e787ac9ad7 0x262c3d94d6f8f82 0x35766ae860e9ae3 0x10fa564cac90fbd) (w 0xc043e1443f81ea 0x2b1c3dc4d738f5e 0xf601e800a958f 0x35d63d8807d0f35)) (q (w 0x35de3d9807d0f39 0x35c65268d710f61 0x35ca6bcc3f70711 0x34163098d050ae2) (w 0x266667c89991a6d 0x14b43d9869d0f8d 0x33e62fa85f11136 0x348c50e83f90711)))) (q (q (q (w 0x1e344ad87a49a6f 0x21a26b9c5f50dde 0x24d44e74869829e 0x2bbc34e4d7b8d3a) (w 0x27764ee87ca95df 0x1d6a6bec2fd0f85 0xa26bfc7a90892 0x11243b24d818b36)) (q (w 0x230a6c2c7e31b07 0x230e31184b7096a 0x1e043e186ed0f31 0x362618b878c9b0f) (w 0x31fc4fa80251975 0x266c4224d8b9a8e 0x53c2b38263061a 0x1e743cc87730eb2))) (q (q (w 0x3354403407d80fa 0x335637d8a509337 0x1d3c37d85a30ffd 0x159c5e549999332) (w 0x20146498c129b1b 0x20c1a04c13900e 0x363e2b887fc9927 0x26664cc8d6f0ffe)) (q (w 0x31aa260c0270981 0x1dd43c687a50ac6 0x35d60598d751aee 0x35de28f8d5f0b51) (w 0x329e3e48307194d 0x168a6c8cbd710b1 0xb1c517497b92f6 0x364e18387c2945f))))) (q (q (q (q (w 0x7ea666cccd0f11 0x2fc3d14d9582e2 0xfec27b4d978f16 0x158c46f4d9987ee) (w 0x14c466648df9316 0x36762578cb69b37 0x182a6cfc85b06d9 0x8cc6cf4da185c2)) (q (w 0xc1c3e24d9f86da 0x33ec4558cde9b47 0x20544bd882099bf 0x369e194860e9b4b) (w 0x36a640c897b1049 0x36ae3c085710f05 0x19726d6c2ad0a49 0x19763ff88070d72))) (q (q (w 0x36be3f384450ed1 0x11e26d8c6311419 0x357c0144db38546 0x23d25b1ca9316c6) (w 0x157c653cca71056 0x5c40bd81fb0686 0x7cc656801c82e3 0x24bc3e2417b832a)) (q (w 0x364c2b888b7195b 0x177465488f50e5a 0x32a66d48da51056 0xfb61f683fb0ba5) (w 0xa40ca8171039d 0x5c6252821f07da 0x174c2af80c5194d 0xf246ce80290432)))) (q (q (q (w 0x12940968171003a 0xd744038505014a 0xd7416b8ca882e3 0x25ec66843ed8562) (w 0x36941f68369100a 0x12941ae81710562 0xd5c23c8a9316c6 0x36620b8c22d1b3e)) (q (w 0x73a1f6c0291752 0x5ee1f6821502f6 0xa41f6c15d1b31 0x13da6dac009194f) (w 0x16342e98db783d2 0x741e48db51b73 0x240a1835502f6 0x71467185d282f7))) (q (q (w 0x3674014858d003a 0x11e405284fb02f6 0x5c46cf83571526 0xf2466082f89b6b) (w 0xa42c68db50036 0x2a4c052817b1b3a 0x13ec6cf835708f2 0x9943bb417182e2)) (q (w 0x8b40b8417b84c2 0x6546ca81ce82e3 0x1e844bd879a9983 0x339c2d18cd09b2b) (w 0x177447a872f11e6 0x36d612d879699cf 0x339e252880319ce 0x1f0a672c97b19c9)))))))) (q (q (q (q (q (q (q (w 0x30ac2b8880f058e 0xda467388069857 0x36740148cc1003a 0x16ec096835d0a0a) (w 0x339a6ddc22d0b96 0x36a432082d706d2 0x3272673c35d0562 0x33440fd814712f6)) (q (w 0xb6c1b48d9d0052 0xac41528da519ce 0x1294096835d1b76 0xa962e585bb014a) (w 0x73c0ca8d9d0051 0x32760048143003a 0x13245288d9b09b5 0x29dc39788f319a2))) (q (q (w 0x19942b9860e94ef 0xc5416682cf116e 0x2ee465788a10dee 0x1e1c09b84c904ae) (w 0x1e7c41088150fb6 0xebc1b4880714ee 0xb36252835d193a 0xb3218ac3070f91)) (q (w 0x13ec2e580a5045a 0xd5c6d942a5854a 0x2a4c23c8171054a 0x5c66cf835716c6) (w 0x2c3c3a78da71995 0xd7411688cd198e 0x367c1ab8b63094a 0x6546b342a582e2)))) (q (q (q (w 0x32b44c588a2859b 0xb5416645cb8c26 0x31631f80c4859b 0x8b464448a1843a) (w 0x8440fd855f11ea 0x36740148159032a 0x2b545284a77894a 0x29dc587c8151036)) (q (w 0x4b44508cc5094a 0x74283835d198e 0x172a450c0a506d2 0x17cc5d7873d116e) (w 0x228415882db05ae 0xd742528c91198e 0x85c06242db86d2 0x20a4014812d0a0e))) (q (q (w 0x2c3a062c2a305b6 0x323c0628cc5089a 0x5c41528cc705b6 0x11e454984a506ba) (w 0x255c6cf835716c6 0x182c1b48c4e818b 0x1e4409b877882e3 0x314151860a854b)) (q (w 0x3166cf835708f2 0xb6e0f781f309ed 0x3414307444d834a 0x36a415b87cc9053) (w 0xdc2450c7b9104a 0x1c52d8019194a 0x296e1ab8b6308f2 0xa2062cd9f018a))))) (q (q (q (q (w 0x12bc2598ce31b72 0x3142394a7786aa 0x32b2062cd9f06ae 0x2492587c60f0ae2) (w 0x1fb46988571179e 0x2f52492c817101e 0x30ac6724baf8c7a 0x32ac3a7860f195a)) (q (w 0x12941168bcf9946 0x2f5614784f909fe 0x6541518d25039d 0x27da10acd2b042a) (w 0x1bfe41286ff174a 0x27de25a8db10051 0x8545d78bd50dfd 0xd54003835d084e))) (q (q (w 0x27dc5b184f909fe 0xda400e80c51526 0x367c1ab8479014a 0x2a245e8843a842b) (w 0x2a4c1aa80070c7a 0x3146cf8357042a 0x326432e8d92842b 0x201c10a828f045a)) (q (w 0x13e427f84a506ba 0xd5c54989f716c6 0x180a10ac0c51b3e 0x85606282150c6e) (w 0x2bb232ec97b0f61 0x20a237fc3710032 0x22844928cab0e9e 0x2d8c10a8ca4924b)))) (q (q (q (w 0x22824fbcd9f06ae 0x27dc37f48a19332 0x367c1ab8215000e 0x29445458782842b) (w 0x73c0f68db68dff 0x65428182a31a4a 0x27de1b188a29333 0x1bfe37f8a510f35)) (q (w 0x331c3a78aed8df6 0x2bb65768742975f 0x1bdc45b898b0ffd 0x8b440388010dfe) (w 0x325a5eaccc706ba 0x2f5427e8807119a 0x2d8c062835d198e 0x367c1ab8215094a))) (q (q (w 0x30ae5d785ca97ab 0x34b2627ccf70f89 0x84466081cf0c32 0x7415182ad1332) (w 0xa4544835506d2 0x4b45ea84b50962 0x2945498215018a 0x3166cf835708f2)) (q (w 0x34aa10ac3fb0b4d 0x12cc0144bd58966 0x296c6cf4c89895e 0xa8c5ba40c5818a) (w 0x296e30584791526 0x11ca647ccdb0a05 0x1c1ab8a5b018a 0x322465b40c59b3e)))))) (q (q (q (q (q (w 0x325e062846b1abe 0xb5c654864114ed 0x32240ca82af0562 0x12941ae8cb71a46) (w 0x123c6cf8c9706aa 0x11b4624822d079e 0x1f0253bc12d018a 0x65461182af05ae)) (q (w 0x348c64488071922 0xd7453b8cc7196e 0x12941e7847d025a 0x312464b835508da) (w 0x29de062848f1b3e 0x324646883ef1009 0x91c17288290e9a 0x1dfa414c505027e))) (q (q (w 0x20a427d826584ca 0x201c69f8d3d04a6 0xd7465b8d23046e 0x1c25283cf08fa) (w 0x367c64b83550012 0x3142478c490846 0xc343d6482994ee 0x32dc6918807067a)) (q (w 0xd742478a771052 0xd5406284a508fa 0xf3c1b88c971b3e 0xb8443e433d818a) (w 0x12dc62980289053 0x2bbc3e0487d896a 0x201c53bc8050f5a 0x13140798347192f)))) (q (q (q (w 0x291c2de819b0382 0x4b4419885516c2 0xdac23584a508fa 0xf3c1b8848f1892) (w 0x2a0462f4a47818a 0x29645e7863d05ae 0x129423e828f045a 0x32e4158865c979f)) (q (w 0x50c0598221039e 0x278c4504221924a 0x291c5e781a70442 0x1294096835d0982) (w 0xdac00484ff09f2 0xdc42478c490922 0x886062833d079e 0x2c1232ec6311185))) (q (q (w 0x36543a1878304ae 0xabc15885f512f6 0xa3c0ca822d1946 0x1cc58e898e9187) (w 0x357c461823713c6 0x8842598d2b14e2 0x108c624848f0cba 0x4400380090922)) (q (w 0x13e41b58ae706e2 0x11f4096835d09fe 0x314236846b079e 0xdbc3a64221867a) (w 0x66c1b6465d9b4e 0x31423588330a46 0x1ffc1948c169187 0x29244618805100e))))) (q (q (q (q (w 0x312411084a508fa 0x177c1a048c3818a 0x3cc64b8925868e 0x66c0e081bd098a) (w 0x11f4096885516c2 0x31246cf833d094a 0x85466d498f818a 0x367c00488c3131e)) (q (w 0xf3c5738221067a 0xf3c1b884c1018a 0x18e44a248c3818a 0x263e6ba8d16928b) (w 0xf3c461848f06e1 0x2c442fd48c3818a 0x291e66388cd199e 0x2c745238289011d))) (q (q (w 0x65415782b105ae 0x29141ae85030052 0x291a0cacd33046a 0x291458e82b11286) (w 0x9fc09f89e7048e 0xa42818d5b046e 0x6541b680070012 0x11ac1e7847d06ba)) (q (w 0x12dc25a812d08da 0x31242118491067a 0x65611088c3018a 0x1bf43a285fb1009) (w 0x8b415782b10dfe 0x198437545fb998e 0x1e0c40987b10f8a 0x344467c8a510e8e)))) (q (q (q (w 0x13dc0f785fb100a 0xa443e859f0c66 0x65427e8d55198e 0x314236847d06ba) (w 0x12dc096833d0442 0xdc446184b519d2 0x341a0cac0c5079e 0xb841b680070012)) (q (w 0x654430862b0c0a 0xcf406283cf1186 0x2334252865c832b 0x30ac52c45fb900e) (w 0x17945e880730502 0x1bfe16b82ae8cbb 0x34e42f8883714a9 0x12940e7812b1936))) (q (q (w 0xb9411b48c3998e 0x84c16d8a591186 0x197432186ff0c86 0x357c2fd84fd05b6) (w 0x2f5421d80070012 0x4b41ae8ae706d6 0x11ac25283cf08fa 0x12cc258822108da)) (q (w 0x123c624833d032a 0x340c0624195818a 0x1ee20cac1950443 0xcb465b433d856e) (w 0xcb60628195079e 0x345c6b989351add 0xa5c3dc45fb9972 0x1cf445b86c51ade))))))) (q (q (q (q (q (q (w 0xcf43e0465d8bea 0x364c5c1433d9ade 0x358c4e687811022 0xcf43a786bf132e) (w 0x91c12988050cba 0x3b4492808d0bf6 0x7040df80291802 0x157c2c285bd0316)) (q (w 0x20cc42a8d5f1a66 0x108c248847d025a 0x441b5848f1892 0xf3c573843709fe) (w 0x65423d8097018a 0x1ffa2dec32d03ba 0x32ac3a185fb92ba 0x230e147822d1946))) (q (q (w 0x338c2d58d191141 0x230c05680250046 0x11f41ae847b0b7a 0x7742478c490922) (w 0xf3c1b5800709fe 0x16f61968195018a 0x312442e819b10a9 0x16f4247835d1826)) (q (w 0x3141e78ae7086e 0x35dc4b248a1832a 0xd5c23d80ad004a 0xd74450836d000e) (w 0x16f4247849108fa 0x346a2dec195018a 0x2fba450ccc7119a 0x1c0c3a18c4f0d6a)))) (q (q (q (w 0x331c466836f0be2 0x303c407429f853e 0x73c095829f0fda 0xab466388a103fa) (w 0x77423d8dad0546 0x312423e822d06ba 0x18943198b5f091e 0x16f409686290abe)) (q (w 0x3141e78ae7086e 0x353214fc32d032a 0x23446b9436f8cf2 0x228650a87030cf3) (w 0x1ebc163836f1385 0x228440587c30f32 0x91c0c08147100a 0x62c0e081bd037e))) (q (q (w 0x16940478855001e 0x2b4012802301da 0x11ec28180971802 0xa7c1b6800706ae) (w 0x18a42ef86330abe 0xcb42de862516be 0x12442118c49091e 0x654062847d025a)) (q (w 0x1e6c4ad87c4853f 0xdbe0a7877886db 0x1f943f3814f09c9 0xc3456345bd8ef6) (w 0x88614f82209143 0xa7e01480a908f5 0x205c461c4c91a35 0x157c0fe8aed0be2))))) (q (q (q (q (w 0xab46638cdb039e 0x26641168d250546 0x13e423e835d1b5a 0x123c6248ae709fa) (w 0x65423d836b0012 0x3141e7837103ba 0x323a4a1c221065a 0x13e44b2c4fd0b4e)) (q (w 0x1974331833c9333 0x6f44928801100a 0x21542af818b0382 0x11f409689991066) (w 0x2b9c2478c4909f2 0x8c01280970012 0xdac00380ad01da 0x7740ca847b1286))) (q (q (w 0x3141e783710922 0x29aa19ec221065a 0x4ac0e782b10992 0x1cf437d86c509be) (w 0x331c67c87270e86 0x1f2c10388c28cbb 0x197440b8789103a 0x18cc2af822b198e)) (q (w 0x31ec3128629034e 0x250c0568023067a 0x4b41ae847b012e 0x13f40ee84f908fa) (w 0xdc42478c490922 0xdac0048007032a 0x3141e78221065a 0x4b657b801c818b)))) (q (q (q (w 0xa20cac01b1809 0x161428f41a78742 0x161c59c432d874a 0x19761c48436867b) (w 0x198e23e839708e5 0x1842393cc490855 0x21cc59b48c3926e 0x218249bc14f1542)) (q (w 0xe8423d494385c2 0x270e01489998552 0x11d2522c4b5184d 0xc544114a479892) (w 0x228c2b38d92862b 0x2172524c6130c1e 0x295623c8a51874e 0xa4a082c10510b1))) (q (q (w 0x16c3934859857a 0x29ae065847a94b3 0x155a001c003082d 0x1c443a84417856e) (w 0x2bb642287b28aaf 0x25c407080311079 0x3054239483d9326 0x1c34468895d08fa)) (q (w 0x2c1609b8bb895ef 0x25fc30783731441 0x122a510c7030e9a 0x15c45104b118186) (w 0x2d8606284249443 0x30c57f4b838b82 0x2f5c5b281b70776 0x168c4ae896d12fe)))))) (q (q (q (q (q (w 0x234443888b71772 0x1cbc39a872d11e6 0x2f3e0df8be095ff 0x268e1ae89a30441) (w 0xf52244c2cf0911 0x2d145ff43d5873e 0x2d1646888f30a82 0x28525e8c3bf09ad)) (q (w 0x5a20a6c14d0af2 0x78430881d503be 0x77e11687ac83ab 0x182a096ca370259) (w 0x66c29041e19636 0x2f5e34e87ac97ab 0x1eb25f0c9c510b9 0x16c2134bef949a))) (q (q (w 0x304e62480dc980b 0x305618c831b0051 0x11ea615c48f0849 0xcf414f4c5f814a) (w 0x216c19ec3a7065a 0x28c2647c233094a 0x1294647854b1826 0x325e1d386e2991f)) (q (w 0x31464cc82f08a5 0x32766da85dc9937 0x23443d689bf0f2d 0x11f464d8c9d0e5e) (w 0x3142128c8f1462 0x672647c8051462 0x32a600580290b0e 0x1992655c3650f75)))) (q (q (q (w 0x7742154caf8e32 0x31245238473018e 0x28dc2a584a51462 0x2bfc3ff4c8f991e) (w 0x326464e4aff8ffa 0x17c423e84729997 0x77429486fd0e8a 0x129466582211346)) (q (w 0x28c46478aff119a 0x3262110c803100a 0x304a57fc6fb1346 0x149c371819f1912) (w 0x32dc11a800b074e 0x884307855f0466 0x23b464e4c8f95ba 0x323e1168c8f0e9e))) (q (q (w 0x2fbe647822117dd 0x1ff42638aff1939 0x2b745f7874f11da 0x1a343074aff9006) (w 0x168c1c7897e8d1b 0x1d3c37d89970ffe 0x1ff41108aff0d1a 0x30ac5184221900a)) (q (w 0x200c1108547018a 0x21842358d32871f 0x143628684728b47 0x1a362478b831731) (w 0x88456e848f0a19 0x2bfe6a184248a1b 0x2b74247850d0d1a 0x602110c221071e))))) (q (q (q (q (w 0x1b2a1c7c277027e 0x143647988f7155a 0x1a3616b8319068d 0x29ce51b858714e5) (w 0x27c40648c7f0855 0x25545e3860311e2 0x143438149f1891e 0x131c09b82571542)) (q (w 0x88611088068a1b 0x18241a4810f11e1 0x1a1429146098c76 0xbc02646858ba6) (w 0x1fa41b187ec955b 0x1d7434e876e95bb 0xd8c400469d8eb6 0x2fbe2738c488edf))) (q (q (w 0x287a647c6e31825 0x4fc68e4a1f80aa 0xba42478861092a 0x8842804c9984ee) (w 0x1a5e36e86968443 0xb4c29283f50b51 0x8a62a782290422 0x7260e481c50301)) (q (w 0x21842fe821d0685 0x334642f86069997 0x1aba671c84b092a 0x351c21546dd8dba) (w 0xb7c58d83d1078e 0x339624786070c06 0x4d206dc0db020d 0x74c2d84107808e)))) (q (q (q (w 0x21c438f856b142a 0x74e2478b60826b 0x30da673cbd70f81 0x2c745d34c37873e) (w 0x33de0be8094963b 0x91a67cc06f0015 0x12dc3134d0599ee 0x12c43104d198642)) (q (w 0x34760be82469a37 0x242682c27d1a09 0x296268ec27d1a3a 0x326c5184a59802e) (w 0x28dc2488c049937 0x2f52602ca311936 0x2d8a5eac2210b06 0x160c3104b63874e))) (q (q (w 0x30de00c8c369937 0x326e64d84b50801 0x2d8c42484b71951 0x2f5462480dd046a) (w 0x10aa06eca310442 0x28e0518bd59976 0x11f464e86790e5d 0x18b44028c0501ba)) (q (w 0xf5405146798442 0x160c33c8bbd08ea 0x172451880c50442 0x28e110895701ba) (w 0x160c06ecd1b196d 0x4b2051c2210146 0x30dc2c184911936 0x2e3a096c2210c6a)))))))))) (q (q (q (q (q (w 0x4b442480290c6a 0x28c31a8d191462 0x17ca051c2210b06 0x170406e412d8dde) (w 0x28e05182210b06 0x4b406ec5310ffd 0x1cbc46888050f5a 0x88431680a3193a)) (q (w 0x1774417895887ab 0x1cba2e4c5c1018a 0x11f41ea85c91922 0x28c405182210c5a) (w 0x2efc3e040a39706 0x1eb43ff853107ab 0x28e0518a308b93 0x2d7c69384b1140d))) (q (q (w 0x2d7e65b86798962 0x1aea051c2210146 0x287417d822d1056 0x16ec0518cb70442) (w 0x11cc5b984368147 0x2e0e64587968d77 0x28a602c0730871 0x8845af822112ae)) (q (w 0x30de13887068147 0x884051863516bd 0x8862c88b8e8147 0x188a051c0a31005) (w 0x28dc1964b5f8b22 0x2e3e15e8bac865b 0x21225d6c3a5191d 0x29ae1d2832d14d6)))) (q (q (q (w 0x11d25d8cbb10e85 0x3dc65d4bd597aa 0x323e23a8c8b8856 0x25ba648c3c508f5) (w 0xde464dc86910e6 0x164418f8626993b 0x1ecc5df87c68c4f 0x17cc44d85110ac2)) (q (w 0x2ffa44dc8d10e1a 0xd02654c7430df6 0xc840144cbb843a 0x18a2692c31f1a33) (w 0x4f41234d2781ee 0x31c421c413d84ee 0x1b7636e820898e3 0x34b607880fb0125))) (q (q (w 0x1c52051c0a30a01 0xe943714501874a 0x29762678a5c9a63 0x1692223c4470f51) (w 0x2a69cc0250046 0x34f61fc83f506b6 0x2f4269fc4c70f31 0xe7c28f43bb8776)) (q (w 0xe84056847a97a3 0x33d2056c025000e 0x9843e24cf5804a 0x35362478bd49a87) (w 0x1ecc3d88a430f51 0x21a43c14d558f5e 0x1e126b1c8090f8a 0xeaa6b3c7c710d2))))) (q (q (q (q (w 0x15ac4dc4d6f87ea 0xbf46334d758402 0x41a633c2b7177e 0x6cc23d404b8096) (w 0x19e4544410788e6 0x358a0d9c0a30c62 0x1c2438686c3111e 0x32743e54d638e06)) (q (w 0x248a64ec7b70f12 0x1d0c1f74d95932e 0x36564668c9d1b2a 0x14c4447888b177d) (w 0x1ebc404880f0f86 0x1fb46b185bc911f 0xe5c4478d950f52 0xa419080f708f6))) (q (q (w 0x3140d98c8f08fa 0x18842af85910b72 0x18c43128679148a 0x1f7a0d9c0a309fe) (w 0x41a2dcc7d70ae2 0x1e9a447c43716e6 0x1c0394d63861a 0x1e0c64d87c49b2b)) (q (w 0x11043f34d9b8f62 0x15c460787e28883 0xd9440384410a62 0x1c0c55044418fa6) (w 0x1de43ef85b915ee 0x6cc40345b98fae 0x15c44ea8c1c981f 0x16e460787ff0a62)))) (w 0x28c27f81b30882 0x220c7fd100a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27204004159657837334904850),(10,224855228514332),(16,222656339492894),(30,106663500800151),(37,382843905034723349),(50,1396185707231567897),(53,1396163717603172383),(54,6287821825815522278888666686488594),(62,72544035489891958981124155),(78,27505866598602031528951835),(81,136355080093915),(86,8191340770857976283292),(89,139650057699387),(93,11806208975238511067165),(94,126941897095516477280682037),(95,4575256438428876054569),(98,129758010237125),(108,8117526766917053014168),(109,1297054836503805975),(110,15704498285),(111,1148547112294277310),(115,86871620378773),(116,1720545490481119263),(119,7896035225395195445384),(130,193141618117375920195154198553),(131,999919527357005975),(138,195720317820963),(140,1342104577746755623),(142,1342132618984276011),(143,15975321743688248623139),(144,102266259726501),(150,14020390286112150356027),(151,881445952768691939758376714258),(153,1896048432230342676),(154,1914091971288031279),(158,7121289988698977624212),(166,1612358492499599401),(173,1071983718196175011),(178,14130777986338031837225),(182,89464679908407982143356936),(184,626468994619286449688080244892),(189,105564391546937),(193,1044931881915932808),(201,777516413555760094552778883098),(202,138553297895597),(206,8781713157804248031390),(208,1071986469458370723),(209,8707921659766498492578),(211,986399931912011934),(213,1342130966160039973),(215,1148547113099509926),(217,5172638443557390547238173997228218),(218,1067474072261599404),(228,6973698017312745242760),(233,1139540463734972629),(234,115463336817676664395079716),(235,1589429),(236,4464621033075992297528),(238,1663173),(239,1482810),(240,1139540462862434485),(241,68623971425746554798507030023783464990),(242,126941269622481847776002086),(243,5132066195500445878982106867523752),(266,9372026984762365960366),(272,1153061708514205871),(276,42208120910083054572565086587309072540),(306,11275280441),(314,206716306726953),(335,8191340770308690239662),(338,954862088324022309),(348,34154552760098472675680297),(349,11363613216609780801565),(353,96725429056287803458363437),(358,8707732500335073534116),(360,22971952030670855738851356),(361,1139541563380416668),(363,112163139592379),(365,127006881996971),(370,112163139592373),(374,1139541013624791229),(376,1153060608600146101),(378,1135012671898730676),(379,71032583252144118314819770),(386,96718677547956825762471984),(389,1720444882952658975),(391,13909417057456738754619),(393,210015244656687),(394,1144050657679835199),(395,72544035516913554932842549),(404,1080992568865448047),(405,14429970591),(406,1085496717511090332),(410,58337607587423674300604569),(414,72846488553452171605598395),(432,14020088505352482988085),(433,69827377897575),(435,66524480446500),(438,114856586804406360558354524),(439,954855486892179495),(443,572013784102322255),(445,31133049908326391303356434),(455,58337349310489194053025928),(457,27985068067),(477,195719647174733),(486,15906513102),(490,1711473419906547771),(493,1657386792527847503),(494,13577312606038266601520),(496,572015983460884521),(497,13208364209366475989071),(500,1712331),(502,8523400178581848260770),(503,14020579443897663463516),(513,72544330826969766650527942),(516,25692736060538478311809058),(517,1607815856853909524),(523,37783101322573157069447209),(542,118210789105823),(543,999917328065093787),(544,5111763977949914166271338857791674),(545,136353804877976),(547,117660227412026),(549,16644751512),(550,8634116666873188016290),(552,1153061707239121071),(553,2031768),(556,563012079788138537),(564,104576178997238185388007450),(571,76171477256715677839196284),(579,2877899259225504448536),(580,1711436583582212125),(581,3431499767861028945948),(589,138553297944788),(591,1144046262788374758),(598,3505286745255513014302),(606,139652943790294),(608,139652943757487),(617,229255355785283),(626,1612349146919657510),(627,1067454278904684692),(640,76171182144862937220243660),(645,7748737161489540230007468514304082),(646,4685954936512908271657),(647,90069069184355891866329122),(665,14027423943),(666,195720250826797),(671,14021182889409192509485),(674,37480832969676653955743772),(680,1148557009912471767),(682,138554573168874),(683,3137899),(685,138554371817629),(697,1751970081485447198),(698,633900563900765432433706762409),(701,945824577541351404649922805790),(720,112161730027669),(721,76473266012296609019945147),(729,61150653938433338584776392245705539624),(734,108207494967681380520935510),(740,1711496514147663997),(741,115461787800179096951971934),(749,28253634642),(757,1121528813937238169),(765,208922913775708),(772,626470505776470891033460605081),(787,9445881516150320799919),(804,213859441066002),(805,1153058409979224233),(806,1396185709312221209),(807,22971951976621062603735068),(808,218257487577106),(809,25389877335262724433813522),(810,222655534088210),(811,220457182003228),(812,224855362748446),(813,544994935116857380),(814,1035949974515990722),(815,3481897),(816,3547457),(817,122060488286283),(818,213310356422684),(819,216059135492124),(820,217708402933788),(821,1711436585461260333),(822,222656205258780),(823,28454961234),(824,213860246470686),(825,1044962121505849510),(826,217708537167902),(827,3137883),(828,9445881516151059210455),(829,1391674414445535273),(831,222854595620511116751668420626),(833,122060556427291),(834,633898146676459639960375787690),(835,210015244378174),(838,77378779596215884910551200),(840,3383643),(841,57732997009081030029770888),(842,22971509232241996432949276),(843,2711845),(845,2548009),(846,114857250887196314448920600),(847,34156102471254296716836886),(848,3219755),(851,3350827),(852,3416379),(853,1153058409308160169),(857,136905372786872),(858,3449141),(859,11363577191111565156377),(860,15436415015),(861,1035949974851641559),(863,3449143),(865,3547447),(866,3383611),(867,3416411),(868,229255355883602),(869,27985199186),(870,210015244394575),(871,197366095593494),(872,229256563884092),(873,11474167581912007639088),(877,140204444623080),(878,12212032834112997130280),(879,3800322046149255364649),(881,130857655943341),(882,3449173),(883,3449175),(884,1058466322244468931),(885,11806479219254303875113),(886,1387144423317872681),(887,864790092890742843),(888,1058468522677149899),(889,131957100691567),(890,8781708647608557986005),(892,1153058409375244457),(893,3449189),(894,3481957),(895,7527140881267734954138),(896,3023207),(898,197370860912702),(899,11363757331797856657449),(901,2535573579910046760885642238582844),(902,3416427),(904,3481963),(905,218259165700130),(906,9298240007917838893258),(908,208915598319661),(911,3481969),(912,136904701313193),(913,29621708098810624818315272),(914,1396151622572638246),(915,986405429537243284),(916,4612172440176251281428),(917,4612194957624632320041),(920,563016481458847800),(921,76171182144862936817508547),(924,495452590436966482),(925,14295793821),(927,210564866211900),(928,9298140914980060954780),(932,38387564223372722646269993),(933,1135026967160651972),(937,3800398610091699773481),(951,131949919182951),(1013,1612415117818609751),(1018,1139547610694721729),(1043,14363033721),(1044,9334908288042316177562),(1045,105565196853305),(1046,1753209),(1047,117111143178393),(1048,70126220897294128921256099),(1049,1071986469458452675),(1050,544989436485050421),(1051,3121509),(1052,11363739320698083385380),(1053,215509513912350),(1054,52178486636574304610839658456288763943),(1055,986402131136774339),(1056,1711436585125814325),(1057,1711436585461358645),(1058,210015244632123),(1059,1148538865957069002),(1060,1148547112361484495),(1061,139104127639708),(1062,3383607),(1063,121506840690840),(1064,508965587268313129),(1065,2804202360970796040210),(1066,1062978719374139562),(1067,1612420623699329192),(1068,11585118262331840045098),(1069,13020651682),(1070,1589435),(1071,1139541013624758459),(1072,139103053766828),(1073,1736773),(1074,1396172513494892585),(1075,4685981960308554997801),(1076,1396172513696243753),(1077,544994935116955704),(1078,999920078253678739),(1079,1148548761293119647),(1080,3481959),(1081,2941239),(1082,544968544019193876),(1083,544997684500004920),(1084,1148557009375445199),(1085,140201558532283),(1086,9445881510652829982910),(1087,1153060607526346938),(1088,140204444623017),(1089,128658296414319),(1090,1148554810352320734),(1091,16040845503),(1092,3383659),(1093,3121515),(1094,4612181473215237333045),(1095,8486502193434623164567),(1096,1085496718316355754),(1097,132507192058014),(1098,1630365194897940522),(1099,1071985917487964323),(1100,131404995747998),(1101,69290877638007589963663965964513067082),(1102,9298217480572712231082),(1103,195720318345252),(1104,1144019870951137339),(1105,1144046259633258559),(1106,11363757331797856657444),(1107,1148557009039663285),(1108,1121528813937238197),(1109,128657827389637),(1110,1148557009039884481),(1111,208915598368813),(1112,195719982514212),(1113,1148538315932745878),(1114,4612194981814492160041),(1115,3383679),(1116,3137913),(1117,37783101309035419548426281),(1118,136904768397481),(1119,139104932602040),(1120,139101912703165),(1121,4686036005156035461182),(1122,923343489412317364),(1123,127558852329583),(1124,77380144655277889508679840),(1125,986406529182982294),(1126,15705358435),(1127,2548021),(1128,3416445),(1129,139104395894977),(1130,1153061708514517182),(1131,1153058409308233897),(1132,1058467972921286810),(1133,1058466323385409690),(1134,1153060608667197621),(1135,4685981960860928294960),(1136,1720444884228071486),(1137,1603350194404778020),(1138,25569468472),(1139,544992184458739750),(1140,4612100385331395076118),(1141,25703686209),(1142,3449209),(1143,92369177813049),(1144,139104396091548),(1145,3416421),(1146,572023680512278584),(1147,3416373),(1148,140754200043701),(1149,2629941),(1150,139104932995303),(1151,113262516822174),(1152,1153061707843354831),(1153,1153061707843297487),(1154,4685981958111276548134),(1155,196819494158374),(1156,196819964190790),(1157,1612358493171146822),(1158,1715904447135522836),(1159,3137893),(1160,1720444883556876367),(1161,1153060607593291957),(1162,208915598811228),(1163,126457663250629),(1164,11585118262331840045082),(1165,72844901930781155104465056),(1166,1153060609002741941),(1167,1711436585461309493),(1168,1711436585461358651),(1169,1612349146651181143),(1170,75264229323048209081565344),(1171,77682855991273379860054185),(1172,495455339551440964),(1173,136904768397465),(1174,140754199945369),(1175,210015244501057),(1176,1891580570556178485),(1177,1148554810352296158),(1178,3137917),(1179,4685954936511566118953),(1180,139102919499924),(1181,27918278712),(1182,1085495069049020623),(1183,210015244632129),(1184,70124818809618394554597512),(1185,1139532216457994427),(1186,1139547610761879745),(1187,1153060607526183069),(1188,8855473082259450224692),(1189,995412079103115413),(1190,8892375605649576845480),(1191,1085495069048692899),(1192,10604445847),(1193,1139543212782493909),(1194,1153060609002741948),(1195,140204377366747),(1196,105563317805113),(1197,1711436584052072501),(1198,208915598762076),(1199,1612380483202375778),(1200,1441187618846318624),(1201,1720444883825385537),(1202,42208039780444337845284607913331376290),(1203,11363685296194319745077),(1204,572017629976789030),(1205,572017630178115622),(1206,208915598762044),(1207,1612345298024710185),(1208,1396151622572613654),(1209,11437373174605591019545),(1210,1751948089373245458),(1211,195721459155021),(1212,19647332235249631598346276),(1213,1035896640953155644),(1214,4612194979067524980777),(1215,1612358492768493638),(1216,59380205240356),(1217,1148557009375559868),(1218,70730351788226115544768659),(1219,195720318378020),(1220,140754602934383),(1221,1720444884228071518),(1222,13577312605488510672937),(1223,76775645036632211583303848),(1224,27716763730),(1225,11584848046354197815322),(1226,196819964190755),(1227,3449191),(1228,8191340770857976324283),(1229,139654890127590),(1230,572008834085093414),(1231,495452590436925481),(1232,1612349146651181097),(1233,13135131245652913725538),(1234,1603340847884443689),(1235,14294753301),(1236,139103053717676),(1237,1612350796187099206),(1238,6936804533563573993620),(1239,563016480049299512),(1240,563016481123303480),(1241,209465488818270),(1242,4686036005156035477596),(1243,210564866080828),(1244,563012083210747952),(1245,1715904447135522852),(1246,3121511),(1247,1711436584052023349),(1248,1062978718233239739),(1249,67103463540823147228283038),(1250,8707921670763829551291),(1251,1711436585461702748),(1252,195720653922389),(1253,1603343596931948585),(1254,196819964190807),(1255,1720444884026400827),(1256,127008492937411),(1257,4685981958111276613694),(1259,58337681405927365620793497),(1260,1603350194404778069),(1261,8523395679381676605592),(1262,5111761500859396944694038906757173),(1263,1657393389933281360),(1264,209461126299670),(1265,136905372475573),(1266,136905372786881),(1267,140204444229816),(1268,1153061708111864030),(1269,13577312604387119996969),(1270,1148557009912447198),(1271,77078319276470424458477755),(1272,1153060609002791125),(1273,120960574791837),(1274,128656686538949),(1275,76775644847445289011568703),(1276,13087752372),(1277,1153061706769350815),(1278,9445881501855595847854),(1279,77380144857966263704068272),(1280,72846488539936973334790320),(1281,1720444884227596335),(1282,1148540514956066990),(1283,122060220653727),(1284,131957302050973),(1285,1153061708312830127),(1286,1153061708514156719),(1287,9445881516149851144379),(1288,140204444623079),(1289,1414200106009714714),(1290,196819964190758),(1291,981901272838471763),(1292,1058459725174702275),(1293,9408893440865653530778),(1294,1148548761561784510),(1295,7121271974299662753928),(1296,1873615651009814631),(1297,8670825501939333439642),(1298,1720444883825385566),(1299,1139547610761666747),(1300,170428060803119),(1301,170434436202534),(1302,136905372475561),(1303,14020088508102268690485),(1304,1736825),(1305,170431751847983),(1306,1711436584051974173),(1307,132507057873052),(1308,1896048432230342692),(1309,1062978720179642575),(1310,13171484235866833428521),(1311,9445818463007429746864),(1312,9298154425228381888692),(1313,1612350796187099223),(1314,1153061708514418895),(1315,999919528095088794),(1316,115461787800176897928716382),(1317,9372026984762298851546),(1318,210015244501051),(1319,1711499815500619836),(1320,129207314768059),(1321,1720480623255085150),(1322,1058466873409495194),(1323,131405465313438),(1324,986405429537317021),(1325,9335115471770070106258),(1326,13355951675504417628234),(1327,1144042956669296749),(1328,122609439637699),(1329,8781708636061336715426),(1330,1058468521871622306),(1331,1085498367852232860),(1332,122606352302232),(1333,9408924974309583839439),(1334,11806479192865622130736),(1335,140202699579566),(1336,968391030960472212),(1337,8892389100502855819420),(1338,139652608213087),(1339,9298023806541174128732),(1340,1693459025088544889),(1341,27985240146),(1342,25703497810),(1343,572011035054719035),(1344,140754200043673),(1345,1139547610694770881),(1346,4169428067158132744233),(1347,1753173),(1348,1753300),(1349,1603340845535633449),(1350,1153060608600088769),(1351,136905372803174),(1352,32038969397195177791340562),(1353,120960977551519),(1354,1153058409979633848),(1355,38386272807148185243189276),(1356,1396185707433099286),(1357,6490940583621908151627493835325502),(1358,1736791),(1359,1085496718383702214),(1360,1612358492768493609),(1361,229254751805507),(1362,15385543878074224255012),(1363,14899929111),(1364,14429184023),(1365,1400655222199984169),(1366,10182981076687983411221),(1367,131956831412335),(1368,14020939695025891532845),(1369,128654940856372),(1370,1153060608599883932),(1371,9445602264932790018197),(1372,66524480446505),(1373,11363577191111296720925),(1374,1715933587817988176),(1375,990912328840593594),(1376,8855491103255029473344),(1377,1040449724778659998),(1378,1004423127856693406),(1379,1144019870951653439),(1380,1144031967324389459),(1381,1873615651009445944),(1382,102266125508775),(1383,131957099847791),(1384,1153061707239186583),(1385,508965588677836870),(1386,1607854893543809118),(1387,873803893242658968),(1388,572019282264440900),(1389,1153058397630144553),(1390,9298239994716450775126),(1391,14362960071),(1392,1139539913106489500),(1393,990909029164490907),(1394,98966449619093),(1395,13691838661),(1396,1058466322579734674),(1397,131949919068267),(1398,14094393438487771480174),(1399,4686035996358868475963),(1400,28253675602),(1401,7084378473507591471240),(1402,1715989664051478584),(1403,15385584476995955048555),(1404,1720444884026613839),(1405,1035950524271730838),(1406,1085496718383702182),(1407,76473192171275469251584186),(1408,10403119255),(1409,140204444229785),(1410,1603350194001715241),(1411,14294949957),(1412,1896084166962225193),(1413,20871659602),(1414,231453775061079),(1415,14094366420188542066782),(1416,3431499767861029085228),(1417,990912328102273181),(1418,117111008960661),(1419,1153060607526346949),(1420,9445872493556225515707),(1421,139101912670389),(1422,552185942137007458773649006728),(1423,120960977592474),(1424,71032915230477703850606754),(1425,990912327430971548),(1426,25569280082),(1427,1148554809076883643),(1428,7084378472408079827080),(1429,126038708040106141572104251),(1430,140754199847065),(1431,26106159122),(1432,7932964731344718602391),(1433,1004406083547381919),(1434,544994935116832809),(1435,1396185707835752486),(1436,1071986469458370735),(1437,1720545490481119279),(1438,207266465431617),(1439,66527634800696),(1440,12175256455500821782597),(1441,7018411948854286449054533474811925),(1442,229256563843149),(1443,14021128846211247677481),(1444,8781690619462998622370),(1445,75264524651098472839544984),(1446,64684320440335552010666120),(1447,1144045709878091934),(1448,1071985917487964335),(1449,1148550411634155686),(1450,1711436583985127484),(1451,11806208974138999431207),(1452,11363464596172608692259),(1453,208922041360492),(1454,37782916652445147639250992),(1455,1153061708514181295),(1456,1062977619929817301),(1457,1062978719441445059),(1458,1720444883825385534),(1459,1720444882751307807),(1460,120410952949910),(1461,208915598417965),(1462,1153061708111863998),(1463,1062978720179380399),(1464,130306423758996),(1465,15436701895),(1466,851282594758877330),(1467,1720444884026613847),(1468,15906414786),(1469,995399983804268701),(1470,34155032438498081972142108),(1471,93700237486270352439361592),(1472,623994323835375603601152213044),(1473,1711473423597674604),(1474,851279295821291666),(1475,1396151622773940262),(1476,76171071441878296795906217),(1477,623993719630913892841554297004),(1478,1148554809680863401),(1479,4612172463815952605225),(1480,1153061707843117231),(1481,1148557008704118959),(1482,1153061707239137439),(1483,1071984270166581417),(1484,1153060609002799291),(1485,130306960498860),(1486,9372026984762365698234),(1487,136904701288617),(1488,108208232855467524713939002),(1489,1630365194897940554),(1490,120960574726297),(1491,7896035213850658939016),(1492,11678318759),(1493,3615953696698791297049),(1494,71939757236704607479652539),(1495,115763945468106458602471492),(1496,1715931938080702534),(1497,1711436585461571669),(1498,563012082405703748),(1499,11363757335096391540756),(1500,195721459228708),(1501,11806407135271785529389),(1502,1058467972988494019),(1503,1711436585125814331),(1504,4686035996357056438313),(1505,995412076083191954),(1506,136905372377257),(1507,1153060609002922204),(1508,98967321829435),(1509,572017632728326185),(1510,1747458785142210588),(1511,11476992165),(1512,1071986469458632909),(1513,878300893853974677),(1514,67103500542409780936261790),(1515,1711470121371533377),(1516,169878707699750),(1517,1148557007965921461),(1518,140754199945385),(1519,1153061708312879291),(1520,1062978719575662779),(1521,140204444549313),(1522,1396185707835727910),(1523,1711436585125765173),(1524,1387155418501259289),(1525,4612172439626495467540),(1526,1387144423384981540),(1527,71637009259452786955165844),(1528,1396185707433099302),(1529,1153060607593291963),(1530,1153061708111528111),(1531,1153061708111790287),(1532,1153061708111732943),(1533,1135029166586626245),(1534,119860995530845),(1535,195720318345284),(1536,102265051635863),(1537,37782916742515490650759193),(1538,999917325380681874),(1539,8191340768108593004690),(1540,864796144299262103),(1541,563009333626634322),(1542,1053963822665654466),(1544,4686036004055584088123),(1545,8670969634171584471212),(1546,113262651236539),(1547,4686036005155968368732),(1548,4685968444563615531070),(1549,98966247743540),(1550,495455339551563846),(1551,4686036005156035239995),(1552,8855247873140889280564),(1553,4686036004055584309313),(1554,1144016572014460980),(1555,1153061708514443471),(1556,19949194683205423496183826),(1557,139102919499972),(1558,1148544913472209071),(1559,13020651666),(1560,1121527164602491046),(1561,119860459299015),(1562,860282098304696475),(1563,11363757365882918445097),(1564,1720444884026638401),(1565,986405430141468826),(1566,4685968447312394436646),(1567,1044962120431894690),(1568,1148540515224502446),(1569,108208159095515029616377980),(1570,117108794171540),(1571,959366237238042777),(1572,121510733455532),(1573,132507192090782),(1574,1148557009375371451),(1575,108207716346633462725738560),(1576,139101912670395),(1577,1153061707843092655),(1578,7708093142835769205414487828955195),(1579,131407411994782),(1580,12766061181414587195474),(1581,9445818463005819003055),(1582,9371783728248738258997),(1583,999919527357014173),(1584,1071983719337189542),(1585,1040449724778561682),(1586,959374484850278546),(1587,563009331411771418),(1588,4612172441275964235802),(1589,4169459615445604016169),(1590,1148557009375371445),(1591,105014636109986),(1592,999917328602087577),(1593,1040453574143099033),(1594,6936804533563641110676),(1595,9335011869184880877721),(1596,127008023044277),(1597,1148547113099706558),(1598,563016481458626613),(1599,1053963273782206618),(1600,2974055),(1601,10920765254751643549704),(1602,8892402629446632571036),(1603,3431499767861364490268),(1604,122610245099694),(1605,8117526766917791465627),(1606,14363033752),(1607,67103500542409780936302778),(1608,999920628009640090),(1609,477902286077393011810380210325),(1610,76776124715054914449670331),(1611,1071985918628880557),(1612,76472712537900308336287896),(1613,3800470670434919473193),(1614,623979815102118629083529887831),(1615,139652339269758),(1616,572015983461122089),(1617,76170812948735844625711162),(1618,8634067138824910708922),(1619,8523400160439503700126),(1620,209464213692484),(1621,116561118011456),(1622,14094366420188542091358),(1623,14316384837781590286364),(1624,130857387475107),(1625,77378373754336014173954200),(1626,139652339056761),(1627,2031830),(1628,9372080998817211940988),(1629,58337681405931763935813792),(1630,129758144225455),(1631,8191345281055881379998),(1632,39549320100205198233345256197312585897),(1633,1720507014486941758),(1634,76775940211582078846746692),(1635,138554573144173),(1636,1148531167496462510),(1637,5132036480103725964420697751486633),(1638,1135006073419169829),(1639,138552827641980),(1640,9445872506752915439803),(1641,139650460450984),(1642,231454446280772),(1643,9371900854832117121108),(1644,1116998272784212021),(1645,75264413970655471931343010),(1646,986394983572717723),(1647,70730278001244872233148578),(1648,25233924161),(1649,9445872506752915431611),(1650,1153060607526346933),(1651,1711473424000327772),(1652,117661570228421),(1653,594267440548985490276962730004),(1654,959373385405841557),(1655,8670969634721742938274),(1656,1040449722295435410),(1657,111613651992722),(1658,113812339941562),(1659,70426718155570332015206548),(1660,968380583385440407),(1661,8191345281054807646370),(1662,1616862092395864126),(1663,139651869827258),(1664,9408843900718117511326),(1665,14832795845),(1666,70426865783568316243320980),(1667,9334971339537349099666),(1668,139104932602009),(1669,114856808354486429422420020),(1670,114855848934613173391769659),(1671,1053962722549948575),(1672,196279737876572),(1673,8523400185181669736639),(1674,14832672962),(1675,1144016572014461054),(1676,1148531167630713006),(1677,1153061708313092311),(1678,70426865783568315773534356),(1679,140204444229813),(1680,8707723493135885901988),(1681,140202431144134),(1682,140201558548671),(1683,1148548761762652315),(1684,1715933587616620631),(1685,986406529183105182),(1686,860288694569083016),(1687,1117013668229980212),(1688,1071985918628978861),(1689,1062978718233223341),(1690,122060489138370),(1691,9408875425917119774910),(1692,1080995317913796767),(1693,990912328102264988),(1694,1076474123549687954),(1695,126455917600820),(1696,1711466822836781115),(1697,1053947874042003513),(1698,13020446869),(1699,990912328102264981),(1700,1062978718233108643),(1701,106663500767381),(1702,76472749431399451878441118),(1703,633892100386947408757582594206),(1704,864793391559860282),(1705,8855301916336417726528),(1706,108207716346633462725689402),(1707,986394981894971547),(1708,9372026984762097385631),(1709,9408902456310104449197),(1710,14094393462680986837086),(1711,129758144315567),(1712,10201260055),(1713,954865384107442239),(1714,7084387462558729584693),(1715,93700606322072636573409339),(1716,71335294196275858717909156),(1717,120960574529689),(1718,1720477320760639553),(1719,1076488967493869762),(1720,14094393464880010092638),(1721,14020390289414376366172),(1722,4612194981814492168239),(1723,76775645045663053291045066),(1724,126458804101314),(1725,4686036005154961498171),(1726,1035933474257100859),(1727,117660227665978),(1728,1148549312391266462),(1729,1245271),(1730,1753240),(1731,93095774477390448622878779),(1732,72544035516920154888839226),(1733,8634067138823836876949),(1734,572019281995767849),(1735,126452360929387),(1736,7748766872050261587590893558546460),(1737,1035933475935141951),(1738,107212988154007),(1739,628927947817529368457708601402),(1740,127008559980710),(1741,579413973687844929291556765766),(1744,1139540462862295213),(1745,1053947874444656703),(1747,14094393464882962882654),(1749,8634112146777865838632),(1750,1062978718233223323),(1751,1053959970750283861),(1752,1148554810351902895),(1754,12080586809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd744688b5b0849 0x15c44bf89290e06 0x278c6cd45b98a62 0xdcc2dc87b10166) (w 0x27342de45b9886e 0x16e42b88af70e06 0x13fc0d98441119a 0x1c0a220c7ff0146)) (q (w 0x1ec649185b995ee 0x20140d98441100d 0x223c21c41b38ffa 0x1d72447ca890883) (w 0x11243ab49239936 0x27565408d849253 0x1c0a5adc0a30c7a 0x11045ad4aa5954a))) (q (q (w 0x16414080ee96b7 0x131c224892281df 0x3bc3f1877f06f2 0x13fc3d680110166) (w 0x24cc447844116b6 0x6ce3fe81b30146 0x189431085991a49 0x6cc28149238c66)) (q (w 0x303e1b287de96b7 0x1f023b7c76f100d 0x190a64dc77f116a 0x158440c4d9b8682) (w 0x265c42b4d9d8652 0x1ba4056838a9b3f 0x36962208a5903ae 0xda42ae842309cd)))) (q (q (q (w 0x77469a80c508e6 0x9fc0d98da51b53 0x36743d84db38146 0x2b726cec81f0fde) (w 0x20146ce83290f62 0x36cc22088cd0ffe 0x1ec65ad888f0366 0xa4c01a81171851)) (q (w 0x227c15b82fd18ce 0x1bec3628d55189e 0x226c3a1873d0e06 0x226e46685f11816) (w 0x297234fc25f0d3d 0x207440b8c431902 0xe2c1ad83971136 0x8bc005834b015a))) (q (q (w 0x11f462481a913ce 0x296422081630472 0x36a46d28cc70462 0x2d6c3d880a304fe) (w 0x36a421281b3111e 0x28c0d98b5b04fe 0x14dc5c740ad911e 0xe2e1e9855c8353)) (q (w 0x1dda3d8c0251ab1 0x1bec35f89a512e2 0x200429b812d0e86 0x1eda44dcb811b12) (w 0x6cc3b749dd93ba 0x6cc400476f900a 0x265c4af81c894b3 0x245410e87430692))))) (q (q (q (q (w 0x32fc427847d1892 0x188400783210abe 0x18cc58182850c4a 0x4c409c8a908393) (w 0x18a417d879710b2 0x1cf4362855f0ac2 0x24563a186fb11c6 0x273241ec2fd1079)) (q (w 0x4d42078411122a 0x1d0c3a289970bb6 0x14dc26381c9025a 0x4c400149158f5a) (w 0x238c26b834f006a 0x1ef437d85db18ce 0xaf42f981c90e86 0x14dc48a87a90f26))) (q (q (w 0x10640568455098e 0x223c3b781b30a06 0xe4028a590146 0xa056cb091261) (w 0x1b4c5c340038882 0x16f44398b7e8367 0x17e01d805e8393 0x1f02001c0030ff9)) (q (w 0x1b4e403877f1b1a 0x14ac3a4476f9002 0x139a439c7ff0e93 0x2184496805f80be) (w 0x18e413d89471226 0x26343c74915928a 0x31ac3f349318ee6 0x257e3c987bd0ef6)))) (q (q (q (w 0x1e743e38aab1acd 0x202e3c287b31016 0x23ee54d88fb1b0d 0x31c062884b1b15) (w 0x123c2138475084a 0x17a2001c003111e 0x223e00180c784f6 0x17a252cc0030bc1)) (q (w 0x14343ff4a5d8006 0x1f4c40387970efe 0x1f041f087fe8a1b 0x179a1f0c8070efe) (w 0xa242f34a918006 0x39420284ac9537 0x15e436282950bb6 0x35ec1f387430e7a))) (q (q (w 0x339c26382b70602 0x1eb440387c114ee 0x11543fe88050fa6 0x39652c863d08fa) (w 0x2972447c63d111d 0xc345ec4a5d8c7a 0x1e5c3bf86b90e0e 0xa1440287ad100e)) (q (w 0x1c1e4478a5d04a6 0x124099c1330179 0x2cac35e488f84d6 0x1f0413f877f10d2) (w 0xa243b24a5d900e 0x29743cb80b3111e 0x201c3e08301056e 0x1ff440287d30f5a)))))) (q (q (q (q (q (w 0x266c07287071522 0x39400186da81cb 0x101459288428e0f 0x1f043f18797098e) (w 0x226a52ec7d31002 0x1ff4144843900c6 0x300a44dc7071522 0x20043cb87650a6e)) (q (w 0x226c3e982530f5a 0x1c1c54887fd14ba 0x297664d88009137 0x2a4413f87070f5a) (w 0x1c1e40287fd1136 0x1e443ec872b0ef1 0x3945f187069137 0x9643ae40e58006))) (q (q (w 0x97c4b9470784aa 0x29de67a862892e7 0x1d62548c2890bc5 0x25d2555c70704be) (w 0x278409649758822 0x53c10381b293c3 0x1e943d98775058e 0x18ac2f041b393c2)) (q (w 0x39607280030f67 0x1002584c6370bc1 0x1ff22ebc5d7147e 0x7142eb450d8a1a) (w 0x125443088f10c0a 0xf1c2ac45d78926 0x2cae46686ca947f 0xc6468a9b19a5)))) (q (q (q (w 0x24ac64640e581ca 0x396220800301ca 0x2e6a5adc02d0325 0x108c4a54b87839a) (w 0x2d061d98b409297 0x189a5cdc23919b1 0xccc55546278c6a 0x228614788a09557)) (q (w 0x34020dac1cd0369 0xbdc5de4bd981fe 0xe3e10e838e85ef 0x35aa539c01714e5) (w 0x2461f4be38922 0x302e2118d8a9807 0xcd2535c4b514d5 0x18040f34335802e))) (q (q (w 0x1806134893683cf 0x172a49bcb871995 0x314468345cb8c1a 0x310e65284249853) (w 0x149c65e83c71865 0x23fc27b802903e2 0x2db448186210976 0x6d2652c5931a36)) (q (w 0x9f463b41b5970e 0x332e1c18d1298ef 0xcd266cc54f1a65 0x79c51342e785ce) (w 0xcd62478afe83cf 0x227a447c2c7111d 0x1f8a09cc53b0272 0x227e2ed87d3080a))))) (q (q (q (q (w 0x2a4257fc6b70ec9 0x13fc5844a9189fe 0x8f409886529a03 0x8f2329c25517da) (w 0x233c4344bed883a 0x18c45af4d078dda 0x2dd2689c31f16bf 0x2fd25bac4790082)) (q (w 0xf342e74bf5863e 0x2fd401443cd8baa 0x175626387fc8b9f 0xf5264ecc9d0fd9) (w 0x33243124d558a6e 0x1d32664c6311b62 0x317c1964d5995ee 0x31046644c5f874a))) (q (q (w 0x33266d88631148a 0x1812329c6b50ca5 0x124c24a8c5111e2 0x19d26b3c6371732) (w 0xdec32884e30ad2 0x1ac2ed840f0822 0xe2a1bdc9970d7e 0x4c41bd440f832a)) (q (w 0xe2c155852286f7 0x1664423847b032a 0x104625a80df074a 0x30bc2b4c3a70a4d) (w 0xa7a33ac59b033e 0x12dc42d8847874e 0x36361198d8b8046 0x181233ac2350ce9)))) (q (q (q (w 0x18924a1c6031286 0x21ec6cec029096e 0x12dc19286249b4b 0x36ce2eb8b989b53) (w 0x37c6dbcd8d0051 0x11bc1574db98cea 0x1c06380898c88df 0x1ff230ac3290c29)) (q (w 0x1d243bc476f8ede 0x1eec3ec87df0fae 0x36f6318864a9b77 0x266a6dfc3a508f1) (w 0x15d40f34dc19506 0xb645f984930aeb 0x17d26e1c31d0c66 0xc6c4274dc5921a))) (q (q (w 0x11bc6994dc78692 0x2d8c2d189c488df 0x212c2fe8b128b47 0x8d400583a70b46) (w 0x338c4a145a38466 0x168e4cd85a31627 0x11ea671c3d106e1 0x10e41ac8dc99602)) (q (w 0xe6c6284dcb886e 0x1f1252dca5b0c16 0x32863e187771942 0x364c30a8a251b45) (w 0xaa466046158c2a 0x30a42fe847b0422 0x1c4014849310c2 0x10e435d835906fe))))))) (q (q (q (q (q (q (w 0x2896119800b086e 0x1d3438685110ffd 0x3482614c3290c2a 0x44c414821119ee) (w 0x1254430846d00c2 0x7ea108c28914b6 0x62c0bf81750552 0xe5c289809508f2)) (q (w 0x30a43ff80611646 0x8442948a090bfa 0x322430a874d0e1a 0x2c51284a50966) (w 0x179c59688cd0466 0x1861948a890512 0x182108c2550499 0x8b42d18807093e))) (q (q (w 0x95412e877280c3 0x20245e58782893f 0x186030876e944b 0x30324bfccfd12fd) (w 0x1cc23d8475004a 0x2c0621c8dcb1602 0x2002591c4e30ff9 0x1d3c4cb87fd1216)) (q (w 0x10ec1b988070c2a 0x2c0425284b300e6 0x8d42d18a8900c2 0x2074635878880c3) (w 0x168e40b87a10f96 0x11d2030c0611335 0xaba606c47b181a 0x28bc3cb4c29834a)))) (q (q (q (w 0x1f0440088050ffe 0x203c30087889983 0x1e9267bc8170f42 0x1aa441e4cfd8166) (w 0x1d341bb83750d7e 0x131c48289d30e9e 0x20043cb8a4d0602 0x201c3d687fd0f82)) (q (w 0x135c29d840886ef 0x29fc0a886fb09b6 0x131c48283650e9e 0x1f044008a4d0602) (w 0x201c3d687fd0fa6 0xdde0b183770472 0x1f4c40089c90ffd 0xdda29dc6fb0813))) (q (q (w 0x18603080e5094a 0x1d943cb82b30d6d 0xdde3d687d30f82 0x1ade1268a991aa1) (w 0xdde3a786b506ed 0x20f63d28bcb0ee9 0x223a030c0610edd 0x20143b28797060e)) (q (w 0x37223b7c7d30f82 0x223e21b843916e6 0x24165878d930c25 0x2a6c3b786371b65) (w 0x2fb42fa49d389fe 0x2b2c46888f70d96 0x2c3e163830704aa 0x17ca4e9c9d300c1))))) (q (q (q (q (w 0x22f44e94bed81ba 0x274e403806109fe 0x328a589c6371625 0x3212651c7dd06ca) (w 0x1c4625847b014a 0x10dc21c819516e6 0x1e5a642ca890d76 0x12943e0877f1782)) (q (w 0x274c1478ca3190a 0x1dba5e0c0611626 0x2c4e0308bc11626 0x2c3a5e0ccf70f95) (w 0x1ff43cb87ff099e 0x359c5898a891782 0x10e25e0c9d300c2 0x1c2425286c31456))) (q (q (w 0x95c0a789a11942 0x1f143c78571099e 0x1e42515c7c30eee 0x1f543eb87790c02) (w 0x274c5448a2b1782 0x113c3b246019626 0x8b4300880693a7 0x28ae4e987d28c03)) (q (w 0xe9c644858716a1 0x2c4e49a8bec8b0f 0x21842358a730051 0x12bc0308637178e) (w 0x2a2430080e50966 0x1dbe3b7880694e7 0x294a5a8c4ff1535 0x309467e877502ca)))) (q (q (q (w 0x2d4465c8d170166 0x27e41d541658ede 0x231447880c908f2 0x1eba3b7c6070c06) (w 0x157c68b80b3107a 0x13fc30281c50ba6 0x21842eb840111e2 0x29cc3b78493092a)) (q (w 0x129403081650c6e 0x2a2430080e5095e 0x1dfa030c061178a 0x5963d687c110d2) (w 0x1ff4529874f0d7e 0x3942528061100e 0x79c5f940618c02 0x18f44cd41c58c72))) (q (q (w 0x24dc10e8dc683cf 0xb645f98a8110c2 0x174e1428639128a 0x175e0528ae908f5) (w 0xf1437f46018946 0x8c054829f034a 0x174c4cd476f804a 0x2c022e9c061145a)) (q (w 0x8d418d8319158a 0x18e454181c51502 0x20f62e980611512 0x180654486010d75) (w 0x2a49bc83d1335 0xcf63008549067a 0xcf40048c5f0cb9 0x217219eca89046a)))))) (q (q (q (q (q (w 0x2a2449b833d0b0e 0x1dbc602433d907a 0xc6c18c89c28b0f 0x18f4540800b0b0e) (w 0x65419e82350466 0x24dc41e8a890d76 0x367c3a7458780c2 0x183a300c8071b4e)) (q (w 0xaba32ec8071626 0x7cc32e82b11966 0x10ea32ec3190abe 0x24de156847916e6) (w 0x213c34683d313fd 0x86c32e81fb126e 0x8cc0af8c890632 0x8d4039828f1946))) (q (q (w 0x180431e8a810966 0x20f419e8587094a 0x8b454480610ba6 0x1e8c61087a082bf) (w 0x3704030433d8f32 0x28b44f18cd28b0f 0x1840af85870ba7 0xbac51f8b748b0f)) (q (w 0xa1428642eb8c0e 0x21845c381c70692 0x251c5408a6905d6 0x266c31c8945122a) (w 0x57c07284b300c2 0x1842e985871512 0xdfc67c406182be 0x12c4691888f0872)))) (q (q (q (w 0x36a444c843682bf 0x12c431589ed0c4a 0x21bc6c68d3885d7 0x2344660450d804a) (w 0xdcc2718703045a 0x23342af87fd086e 0xa41918675143a 0x12c407282eb0a1a)) (q (w 0x30722c3ca8900c2 0x23a43c845d38de6 0x203a32ec7bb0fba 0x174c3e1879911d2) (w 0x18c69b82fb0cba 0x348c21c837306fe 0x11f40af822f0962 0x161c2088cc70d76))) (q (q (w 0x18425880e505d6 0xc74312415f9512 0x104633c85e085d7 0x394593815f0c62) (w 0x18654480610962 0x3960118025108d 0x9546e2415f90ba 0x174e6a987c28b0f)) (q (w 0x1f9232ec9f71b25 0x3204288467995ba 0x1f7600781888d1b 0x1fb241ec5030bc1) (w 0x1f9c3de8793111a 0x1cfe39f8612908f 0x230a0fdc18b03f5 0x53c4b449158abe))))) (q (q (q (q (w 0x1e243a48816926f 0x251e412881d0f96 0x1e0a4e1c4cf0a25 0x1c743a1898d138e) (w 0x13cc1fc84f493ef 0xfd41f884f093ff 0x13d452b84f094d3 0x271642589c494e7)) (q (w 0x1254425819b08dd 0x11be2498c5110c2 0x201a562caeb100d 0x56427a4acf959e) (w 0x7dc2d34add89fa 0xa20fbc4f509e2 0x20020afc15f16de 0x190c2f04aeb8a56))) (q (q (w 0x2c4e53484729603 0x2dd61198c63086d 0xe1421b4bc190da 0x11bc4c28b7497db) (w 0x2a245e08bed0926 0x11345bd446f80c2 0x318c1ad83c50946 0x57c11981950016)) (q (w 0x8d45fd8bc1081e 0x2fb40308a8908de 0x2fca226c0611512 0xa14390446f8c72) (w 0x301631c88d69783 0xe0441f4c1d838a 0x8b452082ae907f 0x163452b81a50152)))) (q (q (q (w 0x18427c84f509e2 0x28da610cd67032a 0x57e11a815f0bae 0x2a453983590015) (w 0x17422ebc47308ea 0x128c0f483d30796 0x11ec2c680a509e6 0x175c6108359053e)) (q (w 0x18427c815f0016 0x7a61198d67046a 0xa410d858d0799 0x57c2eb81950ede) (w 0x359c11a806109f2 0x24f40f482330c7a 0x18422684f91512 0x27141ac81f682bf))) (q (q (w 0x175c154849508f6 0x271400541e98016 0xf2e0fa84f68437 0x2c1ac896503f2) (w 0x11d423d84950436 0x7a611a81e90552 0x86e28885570c21 0x7a2226c1f90b4d)) (q (w 0x7a60af80610466 0x11ec24ac3a710b5 0x23fc44c84f28947 0x2a4251455794e6) (w 0x11ec1ac885c8baf 0x155c2eb81f70152 0x21523b7c15f00c2 0xaac0058bbd081e)))))))) (q (q (q (q (q (q (q (w 0x7a40af84a30156 0xd641e5896483d3 0x11ec23a83c50756 0x57c3b781e9089a) (w 0x318c54442ab80c2 0x2a405588ff09ee 0x7a40af844d0556 0x26120f4c23300c2)) (q (w 0x266400542ab9922 0x8cc0af81e9046a 0xf2e2ca889683d3 0x113626485630435) (w 0x1e121e5c3a50795 0x175c2ab44a38a56 0x18427c8c5f00c2 0x157c54e88468baf))) (q (q (w 0x2c1ac84f11196 0x8b423d8235072e 0xc6c07d80a90bae 0x57c03084f90aae) (w 0x33720afc1e91ace 0x29a4278847b0702 0x7a427c815f0b16 0x290423a415f80c2)) (q (w 0x57e119815e83d3 0x2ae05582ab10d9 0x20943e58307128d 0x1f64227876a8557) (w 0x1dae1b28bae8baf 0x2ea23b7c95f0fd1 0xfdc1fd84f109fa 0x57c03080271b32)))) (q (q (q (w 0x7bc0f984f28fb3 0x207c4e4881883e7 0x1bec45b85cb0fbe 0x149a423c7430e7a) (w 0x12562cb819f092a 0x22662628c6314e5 0x1eec3e6876b0b95 0xaac4238cc71082)) (q (w 0x1dcc18387488557 0x1e743d1879b0f1e 0x294429342ab8556 0x211e2cb819f0ed7) (w 0x8b40af84a50555 0xaae0308b0109fa 0x147c06284e90dd1 0x2c1d38a93081e))) (q (q (w 0xaac4238029046a 0x8cc03087d91602 0x232e1cd84788557 0x296c4a3cce306b5) (w 0x257e11a846d08e2 0xabc43088cb18a1 0x332c16d895f1052 0x2c01484c518c6)) (q (w 0x20a6030815f046a 0x20a4465c4b31511 0x8cc155815f0fb2 0xfdc1fd84f08557) (w 0x1f6400388988fb3 0x1f2a414c85b09f2 0x1ffa42dc7a117ca 0x216c3e08797111a))))) (q (q (q (q (w 0x201c307874f0d7e 0x157c0a38479072e 0x129427884f51842 0x359c27c822d0fb2) (w 0xaac41480a901fe 0x2cca42dc06102be 0x2a4c0ca8a41034a 0x8d4005885b06b2)) (q (w 0x359c0af88290046 0x20a603082ab045a 0x1f2a24ac4950051 0x232c24a485b860e) (w 0xaac27c87d91052 0xaae119806102be 0x57c3ec82351131 0x1bfa24ac23300c2))) (q (q (w 0xb6c1ad84710736 0x318c26244718632 0x1c41f802908e2 0x314155815f10ba) (w 0x8cc03084950aaa 0xfdc66d87d888e3 0xc6401482150466 0x57c0308471183a)) (q (w 0x211c01444718556 0x13f41f644958fb2 0x12544238029108e 0xfb6030815f08e2) (w 0x211c1f683cb0051 0x183a1e5c47100c2 0x232c1e543ed936e 0x253c014415f82be)))) (q (q (q (w 0xaac4f2815e8797 0x1afc108415f80c2 0x16741c084f08557 0x12561918c2c88e3) (w 0x2c41f89ed17f5 0xa40af80610b3a 0x8d4030815f092a 0x12c454448298466)) (q (w 0x20a60af8829107f 0xa41c3859f02b5 0x654614415b8012 0x8c116847503d2) (w 0x8cc0548325096e 0x36a45938c7b0c56 0x57c41484b7064a 0x165c29341e980c2))) (q (q (w 0x211e67180c49053 0x2236534835914e5 0x2e5244cc597172d 0x25ba465c633096e) (w 0x53c13180670d9e 0x344c01446cf86f2 0x257e4658633148a 0x1e5c38188f31349)) (q (w 0x331c3bf87fd1342 0x31c11b8dc3119a 0xc7c311855f0a06 0x257c46586330052) (w 0x259414289e692cb 0x173e46586330b9e 0x2c1d08b27180d 0xe8646585cf096a)))))) (q (q (q (q (q (w 0x2fd401484b511b1 0x23662aa80c48b9f 0x26162f089658852 0x8d443f803b12be) (w 0x232c1d080410b9e 0x12d45fb43a18c66 0x1722e7cbf50052 0x188c0f68985156e)) (q (w 0x144af8b03063e 0x173c119887f045e 0x173e31988cb0742 0x12d431083f5180d) (w 0x1411985cf0052 0xe8646586330742 0xe845c888cb0051 0x12d448045cf8c66))) (q (q (w 0x18cc1d085cf12bf 0x333c52e87fc8743 0x286c21545cf9afe 0x23a403d8764930b) (w 0x313c4b0858705fa 0x1d0c3a389970cc2 0x333c37787971ae6 0x261423e88e99afe)) (q (w 0x106118803b0082 0x12c41d0823510fe 0x2e1421549998c4a 0x123c6728607162e) (w 0x25c02189849343 0x313c12a8c6717d6 0x23a43a1847d132e 0x333c1d08797025a)))) (q (q (q (w 0x1c9a474c4b11afe 0x604062813f048a 0x1554474827f0df2 0x1c9e4d0800f198e) (w 0x31463282430851 0x26842f085e50aaa 0x2592474c1f91332 0x140a4b2c5e11272)) (q (w 0x23a647485e1165a 0x10643f83a10081 0xe8443f87270b9d 0x90c14540418082) (w 0x7ac19180408b9f 0x37143778d648083 0x302c4ee842508fa 0x25941298b810086))) (q (q (w 0x10459685e5125a 0x346c19188ff10fe 0xe8447486210c46 0x361c3d740418046) (w 0x1c9e64e880e8ddf 0x1fae3a189970fd5 0x1afc0b2c1650ff9 0x23a623e83ef0e86)) (q (w 0x1d743de86cf0eed 0x23a439349658f86 0x13fc62189f1119a 0x346c5af81eb079a) (w 0xe840208a0d0b22 0x188c25b83268083 0x1fac1f748e9910a 0x323c129847d0392))))) (q (q (q (q (w 0xc17d8d0f0bc6 0x1c9c01484b70c4a 0x23a42af89f1119a 0x30320e4c3a10082) (w 0xc9c30f80f713f2 0x23a40e48dbd1b3a 0x104466480410742 0x169462086208393)) (q (w 0x2962020c0410392 0x11ec1548041096a 0x12d4312862107ea 0x77429340418082) (w 0x4b41b0878c8393 0xfbe0e48424825b 0x7ac342854b1892 0x29141d088e903e2))) (q (q (w 0x332402085830c46 0x109c3998cec8823 0xc30f86f5084a 0x8bc43f84110bc2) (w 0x12dc6c045a58082 0x37e312862301be 0x19fa2d2c0410b4a 0x6cc05a802d01c2)) (q (w 0x1e429b8c6917d6 0x202c129828b11f6 0x115417d85e5062e 0x21fc5c089dd0832) (w 0x37c1d085a50822 0x166443d40df8082 0x6cc5ec86208367 0x10406f83179b72)))) (q (q (q (w 0x2edc3cb40df97ba 0x4b609687430d6a 0x4b43d28beb0f1d 0x10a423e8043100a) (w 0x148c29481c9084a 0x21fc2f286f104a6 0x12dc19381f101be 0x37e020861f0742)) (q (w 0x12dc06f8d810c45 0x37e52c8041096a 0x10606f83170081 0x37e15b86d10d79) (w 0x1f8c3d6876512e6 0xc5e1bd8a38825b 0x4b41bdc5371001 0x18ac1d087c1100a))) (q (q (w 0x10425884118c62 0x20bc06285e68b4b 0x1641408bef0502 0x2d432945e3974a) (w 0x2f9c3948c670e86 0x10a230fc255056e 0x268c214465380a2 0x2fac3a180430df6)) (q (w 0x179c26385371086 0x1e5c64d82550512 0x178c3fe88010f5a 0x187c1a784d68cff) (w 0x1d0c01886fb0bb6 0x14dc4218c6713c2 0x362417e88fb098e 0x1f021a7c2551016))))))) (q (q (q (q (q (q (w 0xe842d288050cfe 0x169602086310c56 0x169422084110081 0x1f0c0d487768823) (w 0x10646c4880b069e 0x178c5c089dd00f2 0x1041d086310c56 0x169400185e70512)) (q (w 0x11243f241a98822 0x34a4660434f8ece 0xc5a208c7e30ffe 0x131c16387431aea) (w 0x1f8c3cb88431556 0x18c411688010ffa 0x1ca218bc1a90082 0x169612a897b134e))) (q (q (w 0xd8230fc2c71026 0x104430f467f921a 0x104666385e30f2e 0xb1c20885a51011) (w 0x10462f18cc70f2e 0x131c4b781371549 0x187e0128d8a8b4b 0x44e08980cd1889)) (q (w 0x1b4625a85991759 0x187c378c6750052 0x18c4208861f8466 0x18ac0d483170742) (w 0xc5e1d087c10082 0x2432208c3551a69 0x1e5c163836104aa 0x161e16385868e4f)))) (q (q (q (w 0x331c393c7270f81 0x10dc20884290086 0x20262c3879c8fd7 0x1aec2f1847d0fd5) (w 0x143437883a1111e 0x12c4020862b0c62 0x18ac40281a9062e 0xae43d040418082)) (q (w 0x6a63e587890f6e 0x24c418bc9cb0efd 0x44c5d346f18ffe 0x23441b08d0a8f43) (w 0x27dc37d86f10e36 0x1ddc264897c86c3 0xd84378c7c50f1e 0x1c6c40487c68e37))) (q (q (w 0x34b4314855f0b46 0x4423e80430f42 0x30ac2128429198e 0xe842f186b30e42) (w 0xb1c33f45a38082 0x8d4632467f8f2e 0x36923d0c22d0e37 0x1fae020849512be)) (q (w 0x1cec25b80111639 0x1041d085a30e42 0x202e2c488848b47 0x1f023d0c5a30f41) (w 0x4b66638805025a 0xe842d187a11856 0x1e863188a948b47 0x168a43fc59d14ed))))) (q (q (q (q (w 0x13c22d1c0410f42 0x303423d888f86b2 0x2362474c62901ee 0x1e842f285e70c56) (w 0xa22d1c5a30082 0x9fc38d47a19416 0x10a41d085cf0e37 0x1ad411e879691b3)) (q (w 0xabc1588cc10e86 0x177c30e802903e6 0x12d42d182530082 0x7ce23683a1096e) (w 0x178c0f98bd910f9 0x1094214804311b2 0x7ce02085a31856 0x168c38d822d0515))) (q (q (w 0x231c1b0471b8742 0x1bc43e343619012 0x5742ef880506c2 0x1c6c2f182890fd6) (w 0x10a4663847d0086 0x7cc24a8c2b084a 0x10411985a30742 0x16246d487a083e7)) (q (w 0x1040f98631148a 0x7cc1d0812c83e7 0x8c0ad412d9856 0x48c0e7822b004e) (w 0x14417a82370252 0x312409685e30512 0x30ac21284290aaa 0x7cc2d180410742)))) (q (q (q (w 0x1552096c0411422 0x73e2ef80c5162e 0x12d425b8ce914e5 0x168c09681cf0082) (w 0x34d4238829e83e7 0x1040e781f3092a 0x284409681dd0b46 0x9fc11b422b8082)) (q (w 0x34d400380091806 0x1040e781f30822 0x2844115812d0b46 0xec574412d8082) (w 0x1bd40ad842b1a8e 0x1042c984b5096e 0x336a0adc12d0c3e 0x6bc2788cb103ea))) (q (q (w 0x31ec43f82f7070e 0xb6c0e441cf8b26 0x12dc0ad802919d2 0x164c30f81cf096a) (w 0x4b602083a1025a 0x8cc30f80ab0015 0x12c421b8383070a 0x64600415b8082)) (q (w 0x41e08383ab181a 0x1e3a0e7c49f0cfd 0x73c3d2877708b2 0x1f1c24f8cea839f) (w 0x127c0d441cf839e 0x10c0e7881d0f96 0x14a4008809508fa 0x1cc61885df197e)))))) (q (q (q (q (q (w 0x23fc2ab819d0226 0xfc00582fb0656 0x41c2c98c7b03ae 0x2b44315863102b6) (w 0x10e421b83850706 0x1041d0812d0962 0x4b663f84248083 0x32da0adc67b0dd9)) (q (w 0x4344eb419d8082 0x73e6a087ac8353 0x32fa0f9c7250f81 0xc7c323422b8046) (w 0xbd62cf8c2d0c42 0x11ec00483591691 0xd8601280f7181a 0x9c01189f517a9))) (q (q (w 0x20c400543a188e6 0x116601288e88823 0x11d411580f70051 0x191a115cc7b1092) (w 0x123c69882f51a32 0x188463d80411892 0x30ba115c22b0b26 0x125443680a9034e)) (q (w 0x69e258847508e6 0x12c423a8c8b1439 0x13a421f8cbe896b 0x11d40ee81a7096a) (w 0x69e0ce84b108e6 0xa221fc4e9086d 0x191c19084b597da 0x12c417a8a1d1a36)))) (q (q (q (w 0x10fc2478041033a 0x69e0ce84b1034e 0x27bc014848f1625 0x12c424a804110de) (w 0x16740558b74887f 0x6740d384b1087e 0xbd424783a08157 0x12c422c80410052)) (q (w 0x6740d384b117da 0x41c21c41a78156 0x167421b81078706 0x2ac0ce81a70962) (w 0x29e0538c0c8157 0x12c424a886f0969 0x69e055819d0b12 0x23fc258810709ed))) (q (q (w 0x12c443f4107943a 0x346c31a810705eb 0x6740d380ab0b12 0x116427d8360820f) (w 0x162450e81070046 0x2ae0ce84b10156 0x12545d6886f0051 0x8ac083c5930962)) (q (w 0x69e055819d0962 0xa2115cc8f18f5 0x28dc65e8361940e 0xbdc69a822b0922) (w 0x29ac2588c7b020e 0x2ae0ce80ab034e 0x255a083cb190c0d 0x16412341a78082))))) (q (q (q (q (w 0x69c35d819c8457 0x18d431242f78156 0x4fc0c443a1863a 0x123c4024189843e) (w 0x23944ae421f85ee 0x11f410f882b0ffe 0x214649421f85ee 0xd5401482130852)) (q (w 0x10dc21c8d3707f2 0xe8450e850d08a6 0x69c055831d05aa 0x10417b819d1892) (w 0x69c0558441043e 0x674220822d033a 0x10440181a70156 0x87e69c8d268427))) (q (q (w 0x1584296868d1485 0x18bc54642f7899e 0x35345de8d348743 0x287418f8647091e) (w 0x166c01180411a36 0x32dc0d382130cea 0x153c6d0443f8082 0x304c4f78459891e)) (q (w 0x1060208213034e 0x10fc02085991b6d 0x25d436540418426 0x12c64e687e2887f) (w 0x67206cc0d908e9 0x69c05580410882 0x69c05584408083 0x1b4443d86288157)))) (q (q (q (w 0x69e10981a70b06 0x1040d380ab0339 0x14444458a4e8083 0xfc41ac8c0c8157) (w 0x2e6c415879e833b 0x131c5d885f0834f 0x67423d42138a6e 0x12d65ca80288883)) (q (w 0xc5e3ff83170f2d 0x1eb225bc1fd03f5 0x10441f44e983e6 0x16761598ab88a1b) (w 0x301a2d1c4fd1131 0x187e00384f706b2 0x1f02323c0411461 0x319a33ac7ad05fa))) (q (q (w 0x20143ff87c10a62 0x19fe15b8c548cf7 0x10da346cce10f81 0x200a0cec47b033a) (w 0x19ec3d646478c8e 0xc7c60680970cf7 0x8c0f4861f13da 0x167c2868c2d03ea)) (q (w 0x9c020864700c2 0x1aec1c381ae8d77 0x30b40fa861f004e 0x191c030859f03d2) (w 0x7d628680230082 0x10e423a80171801 0x149c20783c70aba 0x27b40fa86bb197a))))))))) (q (q (q (q (q (q (q (q (w 0x30b42cf81f1110a 0x104323806103d2 0x55c4ff41f58a1a 0x187e0a98a14881f) (w 0x14be102852f0b61 0x187a35dc12502b9 0x19d4126456b8ad6 0x3dc22088b2849b)) (q (w 0x128c3c1461f81f6 0xfe61fc84368947 0x1d944b984c91615 0x1b463f187ff0f82) (w 0x18ac48081f50051 0x10432380610a1a 0x1bd60208a888de3 0x18942c986f10c3e))) (q (q (w 0x184286862b13da 0xa230fc0410c8e 0x1840fa850d1202 0xa2378c6470082) (w 0x1bc431986f505ea 0x191c0f4806103ea 0xd641c342f58082 0x1be627e86f88de3)) (q (w 0x7a433d80970339 0xbd437a861f1196 0xbd602086470a1a 0x1bd230fc89b0f4d) (w 0x7a40fa8c090872 0x164c310863318f6 0x1434020806105ea 0x12c43a40418c8e)))) (q (q (q (w 0xbd612f876c83eb 0x30aa286c7070495 0x1914083c48f020e 0x23ac4c546478082) (w 0x209441088170f96 0x129402086470cf7 0x191c083881c8c8f 0x3382083c0410c8a)) (q (w 0x2b042b18815167a 0x22e461c4647998a 0x2b6440a87c519c2 0x2072323ccc50c8e) (w 0x10408383350cf6 0x332c2604107894a 0x2ccc157885d065e 0x11b44308b870386))) (q (q (w 0x12c11e432f8082 0x22dc4c587df0f46 0x196c397872d11ee 0x12e264882b0bba) (w 0x1b2c35a841f0479 0x262c5cd874f0e9a 0x12c3ed88230f3e 0x7d41b3404b8992)) (q (w 0x1f5c40a8d430f36 0xac4323804b8096 0x181c16f86450c0e 0x12944a18529065e) (w 0x1e8a0fac0410c8a 0x22dc6b887cd18ba 0x177443b872d0096 0x12a16fc52b1056))))) (q (q (q (q (w 0x1e7c3da8ad90566 0x14ac16f88230f92 0x104403404b8ffe 0x4ec34b839885bf) (w 0xecc1a6818f07ae 0x16bc0d881670f5a 0x1c7c26c85110a26 0x1d4447a86fb0e1a)) (q (w 0x2b6446f874f0e9a 0x115416f8d710ac6 0x4ee29584c9094a 0x1ed456c841b14fd) (w 0x132409d87db1046 0x129402582390ffe 0x19ec08381f50082 0x12e40084a50082))) (q (q (w 0x18543a788ed0d19 0x41e02584a505be 0x46404c82b51425 0x1b843538659002a) (w 0x22542d783b10732 0xd44354870d0e3e 0x1d440a9820507be 0x30f446f844d0e9a)) (q (w 0x1584295861512fe 0x206c18a87c9101a 0x115408388151046 0x5602584a50082) (w 0xf5c5a081d10db9 0x22542d781670362 0x1c3438f84d91746 0x1d343a888df0df6)))) (q (q (q (w 0x132429588f50e9e 0x1ffc2b1898b15b2 0xb7c19984a508aa 0x5640180151002) (w 0x402025c5631745 0x2f204cc6190c36 0x9ac183864d0d7e 0x4665688436820f)) (q (w 0x4ee52989351ae5 0x59e17486390c09 0x2520d8c4070ff5 0x74602d8281188e) (w 0x1b2c33487130915 0x25744b683bb059e 0x4c429a88d10992 0x1da0fac8f31772))) (q (q (w 0x19e43f74077800e 0xb9463a801c840b 0xb9465d801c84d7 0x101c20287e0856b) (w 0x15404182b4862b 0xf4c24e42b58506 0x131219ac605065f 0x4121a6c4bf0082)) (q (w 0x41619b833903fe 0x36ea0ffca690755 0x4ca1a8c7df1ac6 0x2ff44024133858e) (w 0xec629c8bcc8733 0x10ea1d9c63d1501 0xdc00384391af2 0xdaa1ebc42918ca)))))) (q (q (q (q (q (w 0x109c00383df892e 0x10da202c0e700e6 0x106e01280fd122e 0x2bec21c441f880a) (w 0xf5c20fc41f089b 0x2cb427e827f097f 0x107a260c5e10bca 0x2b1c34f441f89fa)) (q (w 0x207c3e688111032 0x1d3c4cb8b22898b 0x211229cca530a23 0x131419487ad0a22) (w 0x16be450897e898b 0x1dc43b3875b0ed2 0xdcc11488cd098a 0x3f40b084370302))) (q (q (w 0x340403189510046 0x8b439d86390c56 0x177c09f800f045e 0x26a427e83d70982) (w 0x14e20b0c41f084a 0x147c46688070652 0x1294525837316e6 0x8b40b084390876)) (q (w 0x10941eb8c2b0bfa 0x18e43158d01083e 0x2a0b0c4fd0982 0x1e620c0c9f91a92) (w 0x265c2718d930422 0x8a66b6874f0d7e 0x1e943e285af0f85 0x107c4668228883f)))) (q (q (q (w 0xe241fb843900c6 0x60419482370012 0xdcc3158639100e 0x2b9c21285fd16e6) (w 0xc1c3e042298036 0x233419485110c22 0x17f41148d33100e 0x2dcc5738653084a)) (q (w 0x6c315863906e6 0xfcc66c81808453 0x74c00b884b0986 0x8420c0c0171096) (w 0x74e3cb87c1060e 0x8de3a782118d7e 0x12940c088070c2a 0x10dc031806f00e2))) (q (q (w 0x18ac31c82290876 0x8cc462860a8303 0x741e883690016 0x1094213805700a2) (w 0x31dc31c81811352 0x130468084fd02c2 0x2a6c45e84be82c3 0xec632418182c2)) (q (w 0x106c07342298852 0x10dc07e84048653 0xec02e43898876 0xe241aa836b0032) (w 0x2a6c45e8425084e 0x2aa435b403b82c2 0x22dc36c86bf14a6 0xdac63244058daa))))) (q (q (q (q (w 0x10dc21c8383007e 0xe0c1b58228883f 0x1f6426180fd0876 0xec24b848f083e) (w 0x58454d88bd0302 0x1e9201dc4c10c56 0x1e5c11e82c7057a 0x1d3c35a880502c3)) (q (w 0xb1c402418194a6 0x94c0218797047a 0xa143e0803b0bce 0x24bc3e042298bce) (w 0x201c2f38285083f 0x8a611486b1116e 0x1741aa801906d5 0x10dc21c803718ca))) (q (q (w 0x10da01bc229094a 0x29c4039805d81fa 0xf3c1b5800706aa 0xdc039c4270852) (w 0x109c23e813a806f 0x1d0a09dc1810086 0x233c0b041818422 0x11f4213804303a6)) (q (w 0x10e403181811ae6 0x1d3a09dc13b094a 0x58649783070556 0x6065f58d650e51) (w 0x1ffc3a7853119a9 0x8462af85810c22 0x3612114c4490fc5 0x17da155c5e70502)))) (q (q (q (w 0x228412544c1856e 0x138e18a8a16898b 0x2092288c3070f7d 0x22846a8453994be) (w 0xc543e745af958e 0x2b24020831589c6 0x13cc35d852089c7 0x14a43ff858116de)) (q (w 0x17de67385f112ba 0x185627c892b1455 0x1afc0328a330959 0x2bbc6bd874307ce) (w 0x1963e0825f0bee 0xf2411282110ba1 0x253c5bc836b0036 0x1094029835d0016))) (q (q (w 0xaac183894d084e 0x23f43e08807100a 0x11f430a84f91152 0x13e445e84f90db6) (w 0x1d944b987ac8423 0x8a434e42ab8f82 0x29d4529874d11a2 0x339a1e4c60d0bda)) (q (w 0x94c10883c915ea 0x13e445485af0502 0xaaa1e4c60d0d66 0x1d943a180650d7e) (w 0xf2422a8ce70f5a 0xa0410884f91152 0x19611686b304fe 0x201a108c0170941))))))) (q (q (q (q (q (q (w 0x19627c80650db6 0xf262f888371515 0x20bc5d283cf0941 0x10da256c1d10bc6) (w 0x18e459845f78966 0x1642568091012a 0x172048c28103a2 0x176117895118c6)) (q (w 0x59c197ca09065d 0xf2c005416797b6 0x109a037c07100de 0x179a1e5c429079e) (w 0x24449644ad924e 0x12b625685e48123 0xd6a2b4cc570ad1 0x186e212846b88d6))) (q (q (w 0x4ca322c40d10a1 0x2f42099c30704aa 0x9b405e46478a9a 0x4c438986ca84db) (w 0x194e17786048c9b 0x2fe4014832113f5 0x196e319865997ea 0x19e63ae844f0f75)) (q (w 0x109421383d10b41 0x19ee02d884a8b43 0x1892346c27b117d 0x1a5e67a862307f6) (w 0x1a763df86ed0ef9 0x319234fc40d0e71 0x10cc54c46a7800e 0x10ce45b884d149a)))) (q (q (q (w 0x22dc39786c70a15 0xf440d1450b8e5a 0x57235bc0090036 0x212c1c546d589f6) (w 0x165451d86e3065a 0xe9425784730196 0x10cc4c8432d91b6 0xc6c1a344338f1a)) (q (w 0x37c26246dd85ae 0x17441e08a6681bf 0xf062c080190a92 0xe2c216c3d10859) (w 0x139c085884b04d6 0x10b42ae46e184ee 0x9dc273842d8716 0xe8c53146e389f6))) (q (q (w 0x4f411682310016 0xa42ca86e305da 0x10aa370c4fb0dc2 0x15344d484f715ce) (w 0x165c0ac842d09ce 0x10b627d827709ce 0x5e41a080f70661 0x26a412380d7045a)) (q (w 0x1b8c1d0884b05da 0x9dc273842d0dc2 0x35c07b8340885b 0x16540b78a570216) (w 0x10ac1aa81c909ea 0x8b4118800b0242 0xbb44d48247027a 0x10b413b84e71096))))) (q (q (q (q (w 0x15742c08b8a8217 0x42c5b8827709ce 0x612085c42d1132 0x2e2c1ad84ef001e) (w 0x48644c801b078e 0x74176c00f1281 0x13c2277c3d1085b 0x484216455d8a2e)) (q (w 0x14c13b800b09de 0x8bc02d884b00b2 0x1d02029c10b048a 0xe3c276800b0dd2) (w 0x164425801d001e 0x8c4117810b00b6 0xeb453086208243 0xd02216c0410c5e))) (q (q (w 0x4460128cff0222 0x4441d68c990849 0x13b4275835b085a 0x87402c800f071e) (w 0x28242ac800b04d6 0x9dc17281210aaa 0x13ec118822d045e 0x4861e984248223)) (q (w 0x3c1c741118222 0x1ccc08584eb00b2 0xdac27d85551712 0x19ec08543ad87a2) (w 0x252c1c48d2e8217 0x42c504826b00b2 0x4441e88ae7075a 0x9dc11c84fb09fa)))) (q (q (q (w 0x72c02c84ee8217 0xf44504855904d6 0xbb42ac411184ee 0x156413581cb00b2) (w 0x234c0888a090242 0x446085805304ee 0x1640c4c00f0311 0x156c13b826b003a)) (q (w 0x44408580530aaa 0x16412287dc85db 0x88c17683d30856 0x42c02982770aaa) (w 0x91427742ed8222 0xf442ad826b00b2 0x42c029811105da 0xf44090405384ee))) (q (q (w 0x13f431c80c68217 0xa44468b20818f 0x1741178cf08223 0x14c221805d8462) (w 0x27fc2d340c7818e 0x23fc1c7412189e6 0xd0c043810d19fe 0x9ac00e821d0692)) (q (w 0x2824116891307a6 0x21e06382e904ee 0x21c020832f17b5 0x10f447f408780a6) (w 0x33fc5448c6309ee 0x876027822d173a 0x10ea176c0531511 0x318c1ad83c7056a)))))) (q (q (q (q (q (w 0x21c317821d05da 0x338c027822f0016 0x7da027c053018e 0x2a2463184f11a7a) (w 0x5f45a68d1c83ef 0x75c1ad81f718c6 0x4f451f8ce30462 0x18bc02784e7048e)) (q (w 0x31c1748053010e 0x33c304404f84ee 0x88c31d88f11192 0x442043c2e904ee) (w 0x85c0bc81770d26 0x22a0bec349068a 0x5e40bb811101ea 0xe9c414408b842e))) (q (q (w 0x30d407b83310162 0x17f406b808b0682 0x8c4005817d0c5e 0x154123813d045a) (w 0x13c425854f021e 0x9dc17480c7010e 0xf1c619855c809f 0x21e576881e80ab)) (q (w 0x502045c7d914e5 0x134455140b18396 0x1e2c43487b8818f 0x174a07bc8110f9a) (w 0x18e42ba4111858e 0x2a044e9414185ae 0x126c0bec63902f3 0x274a0e5c1e90fa6)))) (q (q (q (w 0x166c53741f7965a 0x18946298a04843b 0x240c43d82b59206 0x7de0fb87d285db) (w 0x1c82197c56716ed 0x1d3c49f43318512 0x159c1c7c4c70bb6 0x1f0414487210ffa)) (q (w 0x101c4e988071002 0x7dc31b862b0fe2 0x1f4c0f4849b0396 0x18dc24b8b988397) (w 0x29f449743ad98a2 0x149c1e383a887a3 0x2c2c125442d8a42 0xd240f58226887b))) (q (q (w 0xfec1a64227868a 0x89611285d08887 0x2f7a19ac3350c0d 0x129c3f9449b8c66) (w 0x6c43ef44d18fca 0x13ae07f86228363 0xa41a685911109 0x188c07f862089db)) (q (w 0x9401185aa89df 0x1d9c2b887388ab7 0x1e422aec7610ed2 0x1f422bac795080e) (w 0x25522c8c763089e 0x1821d6c637075a 0x2c2427c863713e2 0x1dec3a987e48b37))))) (q (q (q (q (w 0x16ae3d487930f7a 0x1f343c587531021 0x19ba2e9c7a30f72 0x1eaa304c871098e) (w 0x182420687950d3a 0x1dfa304c70311ee 0x18241bc84c712de 0x13fc2cd8a89075a)) (q (w 0x11f462c46099612 0x62c5e385470a4a 0x1a444c88293119a 0x103415986b10d8a) (w 0x1fcc3e186ef1afa 0x18dc30487990f5e 0x2c2427c859b09fe 0x1f92304ca89075a))) (q (q (w 0x1e4c3de877b1a0e 0x13e427f86090f52 0x182654483ad1612 0x320c1c8c3911161) (w 0x131c0a7896f026e 0x21c432f86bd11e6 0x13fc3bf863b8d82 0xe440b546919612)) (q (w 0x53c4b7813704ae 0x1af447984c70eee 0x5ae36088710cbe 0x1e5c58484ff0d22) (w 0x101c1d687788723 0x1df405983d10eea 0x21942cd8b0909fe 0x365a348c551060e)))) (q (q (q (w 0x3dc43483ad181e 0x15442f686910f16 0x13fc12a84f90c12 0xe443cb84c71612) (w 0x2fc1d68caa81ef 0x53c12b84c50f4a 0xe443cb80f70eee 0x13fc30485510bda)) (q (w 0x2a3c58440f79612 0x2a2207bc0f70723 0x18262a880f711a6 0x2dfa348cd630fbd) (w 0x2a642ae830d00ce 0x233445f8253193e 0x1c0c5d08a810d7a 0x18dc54684f91656))) (q (q (w 0x2a2458484ff075a 0x1fca2aec60901ee 0x10343be87630d9e 0x24743c946098bb2) (w 0x1f943d488690c76 0x10a2349c7bd0ef6 0x10ec1c480fd01ce 0x247425f4389886e)) (q (w 0x234c2cd86090d26 0x2c2427c84ff075a 0x125c573469d8c6e 0x10dc04284270852) (w 0x179407b84a50872 0x1692370c637125a 0x1e543f9843104ae 0x3bc20680f70efa)))))))) (q (q (q (q (q (q (q (w 0x234c34e86e10d26 0x13fc00884f90c6e 0x10c61d6859b1612 0x16963be84070ef1) (w 0x1a763f984070fa9 0x1642371c4310fa5 0x1b8c203859b0862 0x97431d8b368b23)) (q (w 0x24b43df85750dd3 0x101c0a785911a12 0x6c42d2869d0dc6 0x18dc21883150aa2) (w 0x166c58484f909fe 0x1e540a786e88363 0x1df43f987fb0f7e 0x21a459b8d968863))) (q (q (w 0x1dfc24f814f0c76 0x2c2427f83650bda 0x131405f45758f2e 0xd940a7825702d6) (w 0x17b42ba87770f1e 0x2fe1c88b0909fe 0x274c05f86371259 0x5ae17e843c817f)) (q (w 0x2fe05f8551150d 0x16ac35887390ddd 0x24cc2af88cd1322 0x13fc07b84a5110a) (w 0x15440d88b0909f2 0x2fc31b8178898b 0x15d60068722817f 0x234c4b24591829e)))) (q (q (q (w 0x95c2c8875b0ea6 0x131c0d884ff026e 0x164658484f9097e 0x16443ac86cf0f25) (w 0x2c2427c84bf098e 0x1644494877a8b23 0x2c2427c84bf09fe 0x15d613785748b23)) (q (w 0x1d7c3c882a506de 0x13fc26385910ef2 0x164605f81b11612 0x134440888d30989) (w 0x16443ea84bf0aba 0x6c42cd8b0909f2 0x131c2ba44bf817e 0x1d7c3c882a506de))) (q (q (w 0x12fc1d687790faa 0x6c458484f909fe 0x154434842a5817e 0x98c367843d0f9e) (w 0x1de43af836f098e 0x2fc0d88b0909fe 0x18dc48e82a5045a 0x1b84152c391054a)) (q (w 0x12fe68482a4887b 0x59205fc0bf0fa5 0x2c2427f84f9075a 0x1c2436184bf017e) (w 0x174c2538430898b 0x13144e6855f13da 0x6c42cd86370d26 0x129427c83ad0722))))) (q (q (q (q (w 0xa9421e80ef01ee 0x2fc58484ff0022 0x2cc3ba40bf897e 0x3fc34b834c81ef) (w 0x30fa0d8cb6d13d2 0x852152c23118c6 0x944ed421594de 0xbb210ac2150b4e)) (q (w 0x1c1c3c742ed8c56 0x2bac3ff43919556 0x10c62cc8d80875b 0x179221ec4b9184d) (w 0x1f4a25fc5e11696 0x14dc1e4444f889e 0x13163158ca48793 0x24da1b2c3650791))) (q (q (w 0x1e8c4a483c9860e 0x1546270878f0ee6 0x5022aec56712d5 0x2fcc513831d07a6) (w 0xa2435541418c56 0x11cc2528ad88aeb 0x123c212835d03ba 0x1ffc05f880105be)) (q (w 0x35bc011888c8b23 0x13c22cdc3f50b4e 0x223c0ff45a58706 0x57c4c741ff8b36) (w 0x166e05f85910082 0x181c2ef805f0c72 0x13f42ac8a09039a 0x18402083c703fe)))) (q (q (q (w 0x75a02fc0bf0b22 0x25142cd81e10736 0x17c2c8806109fa 0x25140eb88c4878f) (w 0xe6c02f860b02be 0x164403083c703fe 0x34ea02fc0bf0082 0x17c2c8804102be)) (q (w 0x182c064847883ff 0x2fc02f81ff1412 0x3264e9835080bf 0x201a0ffc8e10ffd) (w 0x16bc37b88b711c2 0xd444e487d286a3 0x342405f87ff1002 0x1042c8815f00be))) (q (q (w 0x57c1988cd280bf 0xd462c880610082 0x10da1e3c5911511 0x340c1e38c6308d6) (w 0x184117823103ae 0xd4602f83510b22 0xd241a180f1109d 0x1040af8cd2878f)) (q (w 0x18e42c8806111ae 0x23040e383c704f6 0x124c43089450c72 0x1f02235c35100be) (w 0xddc0ff44938602 0x16440af88010926 0x11ac1a88041017e 0x1042c8815f0f5a)))))) (q (q (q (q (q (w 0x57c064437785be 0x1644020846b06a2 0x8bc15240c9817e 0x91c1188bc2854b) (w 0xbbc064813f04fe 0x17c430835106ee 0x2e7c030405f8b22 0x7b400781828193)) (q (w 0x103c0ab84f30b4e 0x2c020806109fa 0x169456e8214827f 0x323400484fd18c6) (w 0x4fe0208061027e 0x21041638aab1375 0x1c01280a68307 0x1820f6c4b3014f))) (q (q (w 0x12bc21b421597da 0x32340f680291586 0x7b609f8061042e 0x34ea10ac4af0429) (w 0x6c00b81950756 0x1040af805f028a 0x1f7400380050192 0xa140f68c8d042a)) (q (w 0x4fe09f806109fa 0x20142e4853b0e85 0x4fc02f804102be 0x1ffc264889e827f) (w 0x57c40285c90e86 0x17a20a2c05f0082 0x13f40b78c310b7e 0x1e5a0b7c13f00c2)))) (q (q (q (w 0x17243a186bf0a1a 0x6140cac147100a 0x16bc27e805f02de 0x1040af80610192) (w 0x16bc02f819482df 0x616020815f0192 0x201c4028af50b91 0x1040af85af00be)) (q (w 0x51427e818704a6 0x516007818500c2 0x19843cb83050cf1 0x94c40285c90e8e) (w 0x3c0a281fd02de 0x57c06485af00be 0x3e09f8a2d0082 0x3e007833100c1))) (q (q (w 0x1042064c07116d1 0x4fe01280a713f2 0x1e8c55984330f25 0x10c6b981810e7a) (w 0x2de4239842908fa 0x2c50082350a52 0xa43ec8a690702 0x33a435341458082)) (q (w 0x514012838702bf 0x13cc278815702e6 0x104402864304a6 0xa1402f8b9f0662) (w 0x3c27e85e10e42 0x13f40208036828b 0x30c201bcb9f0662 0x3c01b814502b2))))) (q (q (q (q (w 0x4fe054813e828b 0x29c23d8cf318c9 0x4fe0ab813f014f 0x17c41b68c170a71) (w 0x22dc307880682df 0x11f409641738e7a 0x129407c817302de 0x19ca096c041027e)) (q (w 0xdc09684f502be 0x2014321858b1126 0x2e7c198805f0082 0x13f42f08721050a) (w 0xde0a2855f001e 0x190a096c2590ec9 0x4fe2f085e7050a 0x44632e81110e7d))) (q (q (w 0xdc020805f1335 0x57e01b8d8e828b 0xa20b7c03b027d 0x3240a2832d0b46) (w 0x3fc2ab418180c2 0x2f41638a3881ff 0x3142b48554830b 0x2744695861b05b6)) (q (w 0x8d4119885d18c6 0xa1c2f388bf0192 0x61e09b89808193 0x61a0cac1370309) (w 0x2ad20c3c40d0992 0x180a0f6c6070932 0x7b4170885f1352 0x65612e819483fb)))) (q (q (q (w 0x7743998b790a3d 0x85e14385e6842b 0x246008809101dd 0x26a2077c62b1079) (w 0x2f6c13c88dd09ce 0xf4c302423180b2 0x71c00e423597b6 0xf4c1a28343019e)) (q (w 0xb6e1ea87ac84b3 0xc1625383070f79 0x1ea43bd88b50f79 0x1dda196c7ed0fca) (w 0xd16477875d04c6 0x1d2046c0570119 0x29bc21b403f807e 0x1efc20387ba86a3))) (q (q (w 0xdde42d882486db 0x1d2002c005015d 0x1c0574075800e 0xae015800a800f) (w 0x2a01cc0390015 0x2a0c02f400b80a2 0x2be2c9851e80a3 0x25ea10fc0f9043d)) (q (w 0x183452443ab89c2 0x2ae28480aa87ab 0x4120c1c2390305 0x18ac311410584e6) (w 0x104607e8c56881f 0x18420aac69902a9 0x2d146c844338612 0xf2613483c888d7))))))) (q (w 0x2f1451683910275 0xf2209dc0bf16a2 0xd5c21243c98ace 0x139e19880908927) (w 0x9b2185c4ab0615 0x96c074426d860e 0xa1b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1049465171914481850),(2,981874339568910491),(3,981891931754954907),(5,959373384130699413),(7,1121524964774281385),(10,9150666053128334041212),(16,222656339492894),(21,13020446739),(27,1121524965579645097),(28,106663500800149),(29,1139547609352544425),(30,106663500800151),(31,14362542231),(32,2089179),(37,1630372891680661578),(39,9335119981415266427049),(40,139104932815041),(41,8744797139563191902377),(42,8744815164409612288203),(46,127008022896792),(47,139104932937947),(48,136904634491092),(50,1121528813870030973),(53,1396163717603172383),(54,6287821825815522278888666686488594),(55,596757225156455090229926371479),(57,118211795419284),(58,117660831645847),(59,117660831694999),(62,72544035489891958981124155),(67,14094456518573328040046),(69,1044962122109862046),(70,7859033637662579933320),(72,1121513417351692441),(76,77682892826165798889537686),(78,27505866598602031528951835),(81,136355080093915),(83,4746633558828481335659063636344984),(85,594249001847615632919595925564),(86,563012080190791721),(87,1148547663124029642),(88,130303403532450),(89,139650057699387),(93,11806208975238511067165),(94,126941897095516477280682037),(95,16980582641),(98,129758010237125),(99,229255087349827),(100,5050914272351669643134967599292569),(108,67103500542409780936212632),(109,1297054836503805975),(110,15704498285),(111,628931573008487124774372704294),(114,8670969634170376511647),(115,86871620378773),(116,1720545490481119263),(119,9408979025202901729448),(123,1144016572014460968),(127,1044962122109927615),(130,53170702047532253050058395115204100121),(131,4686035992508765741081),(133,15906545869),(136,5152326320066700019805914821017653),(137,117110874579102),(138,195720317820963),(140,1153061707239317655),(142,1342132618984276011),(143,15975321743688248623139),(144,76775645036654204835709094),(150,10201014325),(151,881445952768691939758376714258),(153,572025876515299348),(154,1914091971288031279),(156,1603343596663513133),(157,616566985277810478989200842877),(158,7121289988698977624212),(159,9372081033455855272105),(160,1148557009912078523),(162,1121528264315855017),(166,1612358492499599401),(170,14905428604010761609250),(173,4169446081556575068201),(175,75264266333618397846036587),(176,572008834085068822),(178,1396242341208473768),(179,5172640921855542122653868545810613),(181,3615931169354604281894),(182,89464679908407982143356936),(183,76775977105069128298438825),(184,626468994619286449688080244892),(185,209474011643998),(188,140754200043605),(189,105564391546937),(190,139104932601941),(192,75264487694572576832823449),(193,5608373207739115413540),(194,38388006751550968082898980),(195,3984978655115009761321),(196,72846340749793457857699992),(201,777516413555760094552778883098),(202,4686035980413936508969),(206,1053964373293981850),(208,1071986469458370723),(209,8707921659766498492578),(211,136352328220729),(212,58337681405927365620785305),(213,1342130966160039973),(215,1148547113099509926),(216,77380661353286779440464058),(217,1148549312391143611),(218,15906545853),(226,9335174003719872667816),(228,130857655902378),(229,1121517817478733993),(231,1711470125062791276),(232,9187437914944326279304),(233,1396221449681756182),(234,115463336817676664395079716),(235,1589429),(236,4464621033075992297528),(238,1663173),(239,1482810),(240,1139540462862434485),(241,68623971425746554798507030023783464990),(242,126941269622481847776002086),(243,9482770506747238727873),(244,136903896236219),(246,1153060608600088764),(249,1396221441561002022),(250,1878069771271569461),(251,140754200199337),(253,8781505959783715618859),(254,1153060608600088763),(255,1720503709039730750),(258,9372081028507381710934),(264,1135028616763637933),(265,4612194985665333264454),(266,9298240007917838966981),(267,136904768495769),(269,38387453542908282603651134),(270,1148549312391405783),(271,9408920470160737034395),(272,1153061708514205871),(274,4888650045273935996549749370355880),(275,633897842784581568847280406688),(276,1753113),(277,7859159753297432445081),(280,77380661434341675719106713),(282,77380661434337277672652981),(283,1724984222479802390),(294,1396221450083827734),(300,77379997207428838781845688),(306,11275280441),(309,61662338072320388378099860),(310,15495837047796296851509),(314,206716306726953),(335,8191340770308690239662),(338,1044962121572851880),(341,1396221450084614231),(346,1153061707843297470),(348,34154552760098472675680297),(349,11363613216609780801565),(353,96725429056287803458363437),(358,8707732500335073534116),(360,22971952030670855738851356),(361,1139541563380416668),(363,112163139592379),(365,1711473424000327788),(367,1794174),(370,112163139592373),(371,869294245160394905),(373,1153061707239137467),(374,9408979025202297626811),(376,1153060608600146101),(378,1116976278525190201),(379,4612194984016065781834),(386,7896071224501507678271),(389,1720444882751332383),(391,13909417057456738754619),(393,210015244656687),(394,119861130461267),(395,1603410122285318257),(404,8486470656138375520405),(405,14429970591),(406,623991300930530756668704038998),(407,14093884491596093415511),(408,136904701190297),(410,9445872496306011209884),(414,9372081028507381432372),(418,105564391800889),(422,122609909481630),(423,126458199736422),(424,140202162569390),(432,999917328602226862),(433,69827377897575),(434,4612194975768520335401),(435,66524480446500),(438,981901279884894272),(439,954855486892179495),(443,1144052856703123519),(445,16107151469),(452,1139528917520531608),(453,1135039063399309484),(455,572017632728465473),(456,105565197107257),(457,27985068067),(460,138553096568925),(464,1148557008972718273),(469,563008784206168124),(470,16108044397),(472,213312839983132),(473,136905372475545),(477,195719647174733),(480,8892389116999288594608),(483,77379406785514941327999128),(484,4685981958109330317353),(485,14295867540),(486,9445818464106941366448),(488,572011035054719041),(490,14094393462681389490270),(491,8486470664937421570200),(493,1657386792527847503),(494,13577312606038266601520),(495,1139532216055406786),(496,1144042961098834023),(497,13208364209366475989071),(500,1712331),(502,4686036005155095937084),(503,1071985918696136874),(508,131406539448527),(513,72544330826969766650527942),(514,11843778074807016349752),(516,195729177788628),(517,1607815856853909524),(519,1148557009912447166),(520,1076489519061786775),(523,37783101322573157069447209),(525,1035946125016948887),(527,210019606847582),(534,8781708644858772078762),(536,140203773485214),(537,1720444884026400815),(542,1153061708514386127),(543,1878214906202480674),(544,1053964373293850778),(545,131406606549150),(547,117660227412026),(549,16644751512),(550,126458267213974),(551,1736729),(552,1153061707239121071),(553,2031768),(556,9335110967620284145837),(564,104576178997238185388007450),(565,69293758047160790948467864244087668764),(567,1139547609687924923),(568,1148545463832142019),(571,76171477256715677839196284),(579,2877899259225504448536),(580,1711436583582212125),(581,3431499767861028945948),(585,120960574906563),(586,1148544913472184495),(589,1148554810150625467),(591,98967321321529),(593,1080992564704550952),(598,9372081033452633653417),(600,196826943570023),(602,9445881505703886594222),(603,8781505959233354866731),(606,139652943790294),(607,9445854494550543204504),(608,14020088505352482988091),(610,9408979025202566193367),(616,8486484176281428344927),(617,229255355785283),(625,117661972283475),(626,1612349146919657510),(627,1121523315103932569),(628,1396221450083827750),(629,1153061708313125023),(630,9408961006404600709278),(631,140754603065503),(640,76171182144862937220243660),(645,933445177037821636662268747858),(646,14094708658025691258911),(647,90069069184355891866329122),(648,981890280406597695),(663,13577312605488443564077),(665,14027423943),(666,195720250826797),(669,231463305691348),(671,14021182889409192509485),(674,37480832969676653955743772),(680,628946082590510522002521391156),(682,138554573168874),(683,1044962120968954014),(685,1144045712696983711),(686,4685981958109330341926),(693,196820165517359),(697,1751970081485447198),(698,1153058409308037273),(701,945824577541351404649922805790),(707,563000535318700052),(718,544971292999589929),(720,1067474072261460123),(721,1121525515335098537),(722,1071984270166909123),(729,61150653938433338584776392245705539624),(732,13245762164445647061099),(734,108207494967681380520935510),(740,1711496514147663997),(741,14094393464880412745822),(743,864792844556238997),(746,1884259),(747,131955623657584),(749,28253634642),(753,1121516718034165913),(757,1121528813937238169),(763,120410953269407),(765,208922913775708),(768,9372026982013318004830),(772,8486484150994338504787),(778,1121528813870284981),(783,594275298788421643018084974648),(787,1148550411030372527),(802,4169446095852105277481),(803,1139541563380818125),(804,213859441066002),(805,1153058409979224233),(806,15386372540408009236517),(807,22971951976621062603735068),(808,218257487577106),(809,1153060608666935469),(810,222655534088210),(811,220457182003228),(812,1153061708111732929),(813,1148554809949479105),(815,3481897),(816,3547457),(817,122060488286283),(818,213310356422684),(819,216059135492124),(820,217708402933788),(821,1711436585461260333),(822,222656205258780),(823,28454961234),(824,213860246470686),(826,12886425663),(827,3137883),(829,9335119983615631859861),(831,940929338725069483082823221307),(833,122060556427291),(834,633898146676459639960375787690),(835,210015244378174),(838,139104932602037),(842,22971509232241996432949276),(843,1153061706232496314),(845,2548009),(846,1035947775290556499),(847,495452590436999255),(848,3219755),(852,3416379),(857,136905372786872),(858,3449141),(859,8670893063630996660410),(860,15436415015),(861,95668988608679),(863,3449143),(865,3547447),(866,3383611),(867,3416411),(868,229255355883602),(869,27985199186),(870,210015244394575),(871,463924643527729177),(872,8634040102379644928059),(873,1144019869743587431),(874,8892380109246452523170),(877,140204444623080),(878,77378779596215884910428319),(879,3800322046149255364649),(882,3449173),(883,3449175),(885,11806479219254303875113),(886,1387144423317872681),(888,117661570261191),(889,131957100691567),(892,1153058409308135593),(893,3449189),(894,3481957),(895,7527140881267734954138),(896,13245271212161738743849),(898,197370860912702),(901,2535573579910046760885642238582844),(902,3416427),(904,3481963),(905,218259165700130),(906,9298240007917838893258),(908,208915598319661),(911,3481969),(912,136904701313193),(914,1396151622572638246),(915,7084360440964119756820),(916,4612172440176251281428),(917,4612194957624632320041),(920,563016481458847800),(921,76171182144862936817508547),(924,495452590436966482),(925,14295793821),(932,4685981960308353646633),(933,1135026967160651972),(937,3800398610091699773481),(949,1071985918628815018),(951,594281948913501241401764855894),(984,1144046262788341919),(985,140204713124072),(1018,1139547610694721729),(1029,1148554810352263390),(1043,14363033721),(1044,1058472919582498986),(1045,105565196853305),(1046,1753209),(1047,117111143178393),(1049,1071986469458452675),(1050,544989436485050421),(1052,11363739320698083385380),(1053,215509513912350),(1054,1153058409912516776),(1056,1711436585125814325),(1057,1711436585461358645),(1058,210015244632123),(1059,128107803214021),(1061,139104127639708),(1062,3383607),(1064,508965587268313129),(1065,2804202360970796040210),(1066,1062978719374139562),(1067,1612420623699329192),(1068,11585118262331840045098),(1070,1589435),(1071,1139541013624758459),(1073,1736773),(1075,4685981960308554997801),(1076,1396172513696243753),(1077,544994935116955704),(1079,1148548761293119647),(1080,3481959),(1081,8633648245775515762729),(1082,544968544019193876),(1083,544997684500004920),(1084,1148557009375445199),(1085,140201558532283),(1088,140204444623017),(1089,128658296414319),(1091,16040845503),(1092,3383659),(1096,1085496718316355754),(1098,1630365194897940522),(1099,1071985917487964323),(1102,9298217480572712231082),(1105,1144046259633258559),(1106,11363757331797856657444),(1107,1148557009039663285),(1108,1121528813937238197),(1109,128657827389637),(1110,1148557009039884481),(1111,208915598368813),(1115,3383679),(1117,37783101309035419548426281),(1118,136904768397481),(1119,139104932602040),(1120,139101912703165),(1121,4686036005156035461182),(1122,923343489412317364),(1123,127558852329583),(1126,15705358435),(1128,3416445),(1129,139104395894977),(1130,1153061708514517182),(1136,1720444884228071486),(1137,1603350194404778020),(1138,25569468472),(1139,544992184458739750),(1142,3449209),(1145,3416421),(1146,572023680512278584),(1147,3416373),(1148,140754200043701),(1151,113262516822174),(1152,1153061707843354831),(1153,1153061707843297487),(1154,14094366441083625267294),(1155,196819494158374),(1156,196819964190790),(1157,1612358493171146822),(1159,3137893),(1160,1720444883556876367),(1162,8818115693112566972478),(1164,11585118262331840045082),(1165,72844901930781155104465056),(1167,1711436585461309493),(1168,1711436585461358651),(1169,1148554809949536449),(1170,75264229323048209081565344),(1174,140754199945369),(1175,210015244501057),(1177,1148554810352296158),(1180,139102919499924),(1181,27918278712),(1182,1085495069049020623),(1187,1067469673476964547),(1192,10604445847),(1193,1139543212782493909),(1194,1153060609002741948),(1196,105563317805113),(1197,1711436584052072501),(1200,1441187618846318624),(1201,1720444883825385537),(1203,11363685296194319745077),(1204,572017629976789030),(1206,208915598762044),(1207,1612345298024710185),(1208,1396151622572613654),(1211,195721459155021),(1212,19647332235249631598346276),(1215,572015983460925502),(1217,1148557009375559868),(1219,195720318378020),(1220,140754602934383),(1221,1720444884228071518),(1222,13577312605488510672937),(1224,27716763730),(1225,11584848046354197815322),(1226,196819964190755),(1227,3449191),(1229,139654890127590),(1230,572008834085093414),(1231,495452590436925481),(1236,139103053717676),(1237,1612350796187099206),(1238,6936804533563573993620),(1239,563016480049299512),(1240,563016481123303480),(1241,209465488818270),(1242,4686036005156035477596),(1244,563012083210747952),(1246,3121511),(1247,1711436584052023349),(1248,1062978718233239739),(1249,13355938164705535516714),(1251,1711436585461702748),(1253,1603343596931948585),(1254,196819964190807),(1255,1720444884026400827),(1257,1245269),(1258,140754200215745),(1260,1603350194404778069),(1263,1657393389933281360),(1265,136905372475573),(1266,136905372786881),(1267,140204444229816),(1269,13577312604387119996969),(1270,1148557009912447198),(1273,120960574791837),(1274,128656686538949),(1276,13087752372),(1278,9445881501855595847854),(1279,127558852665510),(1281,1720444884227596335),(1284,131957302050973),(1287,9445881516149851144379),(1288,140204444623079),(1289,1414200106009714714),(1292,1058459725174702275),(1295,7121271974299662753928),(1296,1873615651009814631),(1297,8670825501939333439642),(1298,70730646706404276883505217),(1299,1139547610761666747),(1300,170428060803119),(1301,1736856),(1302,136905372475561),(1303,14020088508102268690485),(1304,1736825),(1305,170431751847983),(1306,1711436584051974173),(1307,132507057873052),(1310,13171484235866833428521),(1315,999919528095088794),(1318,210015244501051),(1322,1058466873409495194),(1328,122609439637699),(1330,1058468521871622306),(1331,1085498367852232860),(1334,11806479192865622130736),(1335,140202699579566),(1338,139652608213087),(1340,1693459025088544889),(1341,27985240146),(1342,25703497810),(1344,140754200043673),(1346,4169428067158132744233),(1347,1753173),(1348,1753300),(1350,1153060608600088769),(1352,1153058409979125913),(1353,120960977551519),(1354,1153058409979633848),(1355,38386272807148185243189276),(1356,1396185707433099286),(1357,136904768299161),(1358,1736791),(1359,1085496718383702214),(1360,1612358492768493609),(1363,14899929111),(1364,14429184023),(1366,10182981076687983411221),(1367,131956831412335),(1368,14020939695025891532845),(1371,9445602264932790018197),(1373,11363577191111296720925),(1374,1715933587817988176),(1375,990912328840593594),(1377,1040449724778659998),(1378,139654083764331),(1381,1873615651009445944),(1382,102266125508775),(1383,139654084771951),(1385,508965588677836870),(1386,1607854893543809118),(1387,873803893242658968),(1389,1153058397630144553),(1391,14362960071),(1392,1139539913106489500),(1393,990909029164490907),(1394,98966449619093),(1395,13691838661),(1400,28253675602),(1401,7084378473507591471240),(1402,1715989664051478584),(1403,15385584476995955048555),(1404,1720444884026613839),(1406,1085496718383702182),(1407,11363878943282050859061),(1409,140204444229785),(1410,1603350194001715241),(1411,14294949957),(1414,231453775061079),(1415,64984448840284875562426421),(1416,3431499767861029085228),(1418,117111008960661),(1421,139101912670389),(1423,120960977592474),(1426,25569280082),(1428,7084378472408079827080),(1429,229263879749714),(1430,140754199847065),(1431,26106159122),(1433,1004406083547381919),(1434,544994935116832809),(1436,1071986469458370735),(1437,1720545490481119279),(1439,66527634800696),(1441,7018411948854286449054533474811925),(1442,229256563843149),(1443,14021128846211247677481),(1447,1144045709878091934),(1448,136905372278937),(1449,1148550411634155686),(1450,1711436583985127484),(1451,11806208974138999431207),(1452,11363464596172608692259),(1453,6369414459848786694576364610297875),(1454,37782916652445147639250992),(1456,1062977619929817301),(1457,1062978719441445059),(1458,1720444883825385534),(1459,1720444882751307807),(1461,208915598417965),(1462,1153061708111863998),(1463,1062978720179380399),(1465,15436701895),(1468,15906414786),(1469,995399983804268701),(1470,34155032438498081972142108),(1473,1711473423597674604),(1475,15906611389),(1478,1148554809680863401),(1479,4612172463815952605225),(1481,1148557008704118959),(1482,1153061707239137439),(1487,136904701288617),(1489,1630365194897940554),(1490,120960574726297),(1492,11678318759),(1493,3615953696698791297049),(1497,1711436585461571669),(1498,563012082405703748),(1499,11363757335096391540756),(1501,11806407135271785529389),(1502,1058467972988494019),(1503,1711436585125814331),(1504,136904701386921),(1507,1153060609002922204),(1508,98967321829435),(1509,572017632728326185),(1511,11476992165),(1513,878300893853974677),(1514,67103500542409780936261790),(1515,1711470121371533377),(1517,1148557007965921461),(1519,1153061708312879291),(1520,1062978719575662779),(1521,120410818715801),(1522,1396185707835727910),(1523,1711436585125765173),(1524,1387155418501259289),(1525,4612172439626495467540),(1528,1396185707433099302),(1529,1153060607593291963),(1532,1153061708111732943),(1534,119860995530845),(1535,195720318345284),(1537,1044962120432115880),(1538,1139547610426122409),(1544,4686036004055584088123),(1545,8670969634171584471212),(1546,113262651236539),(1548,4685968444563615531070),(1549,98966247743540),(1551,4686036005156035239995),(1553,4686036004055584309313),(1561,119860459299015),(1563,11363757365882918445097),(1565,986405430141468826),(1571,959366237238042777),(1572,121510733455532),(1573,132507192090782),(1574,1148557009375371451),(1576,139101912670395),(1577,1153061707843092655),(1581,9445818463005819003055),(1584,1071983719337189542),(1587,563009331411771418),(1589,4169459615445604016169),(1590,1148557009375371445),(1591,105014636109986),(1592,999917328602087577),(1593,1040453574143099033),(1594,6936804533563641110676),(1595,1139527815861182617),(1596,127008023044277),(1598,563016481458626613),(1603,3431499767861364490268),(1604,122610245099694),(1606,14363033752),(1609,477902286077393011810380210325),(1610,76776124715054914449670331),(1611,1071985918628880557),(1618,1153061708111864023),(1619,8523400160439503700126),(1620,209464213692484),(1622,14094366420188542091358),(1623,14316384837781590286364),(1624,130857387475107),(1626,139652339056761),(1627,2031830),(1630,129758144225455),(1633,1720507014486941758),(1635,138554573144173),(1638,1135006073419169829),(1640,9445872506752915439803),(1641,139650460450984),(1643,9371900854832117121108),(1645,75264413970655471931343010),(1647,70730278001244872233148578),(1648,25233924161),(1649,15906537669),(1655,8670969634721742938274),(1660,968380583385440407),(1661,8191345281054807646370),(1663,139651869827258),(1666,70426865783568316243320980),(1668,139104932602009),(1670,114855848934613173391769659),(1672,196279737876572),(1674,14832672962),(1679,140204444229813),(1682,140201558548671),(1688,1071985918628978861),(1689,1062978718233223341),(1690,122060489138370),(1695,126455917600820),(1698,13020446869),(1701,106663500767381),(1703,633892100386947408757582594206),(1706,1711473419906588731),(1707,986394981894971547),(1708,14131205879983705538667),(1709,9408902456310104449197),(1710,14094393462680986837086),(1711,129758144315567),(1712,10201260055),(1716,71335294196275858717909156),(1717,120960574529689),(1723,76775645045663053291045066),(1729,1245271),(1730,1753240),(1737,1035933475935141951),(1738,107212988154007),(1740,127008559980710),(1741,5213208217849618200798406569754784),(1745,1053947874444656703),(1749,8634112146777865838632),(1750,1062978718233223323),(1751,1053959970750283861),(1752,1148554810351902895),(1754,12080586809),(1759,1058466873409659034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8e488857707c5 0xf601e80f5000d 0x1601e80f50009 0xf631a858917bd) (w 0x3d602c81d11651 0x1be1c1838500dd 0x10ec21b80710115 0x7a40078cd283a3)) (q (w 0x3e02080610c2a 0x28d229cc6db0165 0x278c1eb4567890a 0x36c421e89fc8ad3) (w 0x2c1c2f8458b8c62 0x164647988d109ae 0x1d5a2cdcbc90f59 0x21c41bc844912de))) (q (q (w 0x169e26386090cde 0x1dec3f680dd171d 0x10345d545a78b4e 0x16be003885c8b57) (w 0x1e3c3cc849f0aa1 0xc1c57a8840893f 0x16fe2c8874c8aa3 0x39c6ca836b0851)) (q (w 0x127e306849e8ba7 0x1884311832314dd 0x1340008b5a8bbf 0x271c4de89aa8bd3) (w 0x19c42b98af88c13 0x1604290461b8616 0xe0c423835a8c6f 0x18ee0eb82a5074e)))) (q (q (q (w 0x2b3c422465d8166 0x364c0ca4673900e 0xa0407a46798f86 0x135c1ca89ea81eb) (w 0x1d0c3a286fb0e3e 0x24840ef43958992 0x1f0427e877f072a 0xe563798cc7100a)) (q (w 0x1dfc3e080ad0f2d 0x13f44008395100a 0x22ea1cac7ff0de6 0x200468f879704de) (w 0x126e2af849b0f5a 0x126c348cb030ec9 0x13f43bf8395158a 0xe563ff88050de6))) (q (q (w 0x26a45c381c7078d 0x1ffc3228796878f 0x17c24dc7f10efe 0x19161ca84fd0fc6) (w 0x8b404881670d2d 0x13f402f8d850c8a 0x18ac27789ed069a 0x2004567855f072a)) (q (w 0x1ffc0ad87c082cf 0x20043cb87ad0efe 0x2e4c31585df09fa 0x2b3c4f6816714de) (w 0x28aa322c3950abe 0x191463c892d0712 0xe5456781670c56 0x1a6c0b641678de6))))) (q (q (q (q (w 0x19160b385e6872b 0x1dfa349ca2f0ffd 0xa244008797015a 0x1a663e088050502) (w 0x1a6434dc7b3159d 0x59c34d469982ce 0x109c68a84288d37 0x1bcc0b3855f0b4a)) (q (w 0x1b6453688048d4f 0x81c17e82490d7e 0x352c0ab87c10efe 0x200412980630d4e) (w 0x1eb427981470d36 0x59c2af85a510ba 0x56456b41578de6 0x13cc0ab843914de))) (q (q (w 0x1a64379855f0b4a 0x1e5a0abc167159e 0x55c204424997d6 0x55c1cc8cc71a22) (w 0x55e567869b0082 0x10e431480fb0aad 0x191207dc4f1070a 0x18cc567415782ae)) (q (w 0x55e0b381570bc2 0x2b3c3f180410935 0x155e1fb89ec82cf 0x2a24198809102cd) (w 0x200437981571b06 0x103a0abc1570fc6 0x125207fc9ed01fe 0x59e0138023069a)))) (q (q (q (w 0x148429283f50751 0x10ec07e85d2892b 0x27942b445d3886e 0x15c42581708ad3) (w 0x14420b8c427084a 0xd8c3fc4305860a 0x134610284d1094e 0x5342bc83090e09)) (q (w 0x183c1828610829b 0xc260048494860b 0x180a288c00b0851 0x6340f2457999a2) (w 0x8045ab82ff0aca 0x63639b866111da 0x796549834d08e5 0x80667d88ab08f1))) (q (q (w 0x62627f85e30311 0x1b2a17fc485135d 0x210c400445d88ba 0x18dc030447991a2) (w 0xaf420c8b550fe2 0x45c21f456591a2 0x94c45289670cca 0x2ac447b82bd0bce)) (q (w 0x2e442083bf10b2 0x256c35483011232 0x11e427f87e311a2 0x3dc23c828f0276) (w 0x1bb43068239051e 0x11743e840f791ee 0x3dc3ea8061098e 0x11e406e85650c6e)))))) (q (q (q (q (q (w 0x14a442c89190316 0x2344420830112b6 0xe644df40f78d52 0x2821ccc8d10bda) (w 0x247c400443f803e 0x28b43bf445d91a2 0x17ac0964479826e 0x8ec56d877f09fe)) (q (w 0x11743e0863d08f2 0x3de07b88f7057a 0xe661cc812d85be 0xfba07bc0f7100d) (w 0x188c17d88590316 0x11f41bd86310b06 0x1aa41cc82bd0bea 0x3dc4688be701ba))) (q (q (w 0xd9c4b3864c81ef 0x121433488f704b6 0x17d438c83bf1006 0x3dc46882bd17ce) (w 0xdee02087f10317 0x4721f7c1ab10b1 0x38c42c8919087e 0x107402386cb0142)) (q (w 0xaf42fa8be70d52 0x64c23f88d10912 0x1a2c34086a50bd2 0x1c641c986570cda) (w 0x3045f383bf0d52 0x90446882bd0bea 0x37428488f7057a 0x32ba023c8d117ce)))) (q (q (q (w 0x1b2c0238045165e 0x17d40608be7077e 0x23dc15e824111a2 0x1a0438c8656808b) (w 0xaf42fa8be7077e 0x1fc026404791a2 0x11420e802f008e 0x23442fa80c10476)) (q (w 0xbe47b82bd0482 0xfba022c0f71005 0xd4050801f01c6 0x1a2c354896d0326) (w 0xefc33686a50cae 0x2f9c0dc82bd0bea 0x28200fc02f11a2 0x45c14982970622))) (q (q (w 0x1b2c0c5801f0002 0x1aa432b868b09aa 0x17d41df802f0372 0x7e4688be7057a) (w 0x17d400f825b0575 0x11447b88d1057a 0xbe1bd8807003f 0xd630a86430df1)) (q (w 0x19b2022c35d0755 0x17d42f882cb0a82 0x1214241866c808f 0x280c1044047808e) (w 0x10dc208843a809b 0x2a5203fc38309ee 0x15840ec40a18c7a 0x47614288be81c7))))) (q (q (q (q (w 0x11643cb81071009 0xcc4609822d0eca 0x18342528a7503d2 0x2e7c0e94107885e) (w 0x62c1988d608317 0x1f04497874f0d7e 0x41e5e087c1020e 0x16942c0816f1455)) (q (w 0x183408387e30662 0x2a72083c85d09fa 0x14a439480430852 0x1f8c40280af058e) (w 0x3fc12a835506b2 0x11c43e084f10b4a 0x41c4038b8d0b26 0x13f4116885d0f2e))) (q (q (w 0x62e5378c72820f 0x3ee2c98a6f01f5 0x3fe278855701fd 0x93c3d6837b0d79) (w 0x19c5cf8797020e 0x168c07d825f0fc6 0x13f42c984f3028e 0x20145c687c10eca)) (q (w 0xcc427e859301fe 0x1404378871481f7 0x1ae40b640ff89e2 0x41e3e088010efe) (w 0x89a0b6c6270051 0x2b820c9c349038e 0x194a0dcc2e905ce 0x64e17482270326)))) (q (q (q (w 0x284c14c81ad0a1d 0xcc01886a50d96 0x3a41f3806d0042 0x29341868a991676) (w 0x1b2019c6a9108a 0x1421d40018002 0x18d421e816c800b 0x434038808e80db)) (q (w 0x149c1f9842c811f 0x1e0433c880e82db 0x265c4e641ad8f32 0x19ec49c41d98e9e) (w 0x1fda0f0c48f03c2 0x82610284a709a2 0xbe203ec07d0f59 0xe6c62880d105ae))) (q (q (w 0x694549842b1666 0x69600480231892 0x30ec624819b0dfd 0x217405483a71526) (w 0x10042e842278636 0x79c020863f0146 0x28e01280410ab6 0x32dc492863d0241)) (q (w 0x10425980230146 0x6a422540a381e6 0xd040518ba9050a 0x1bfc0e181bd0dba) (w 0x123c624848d05aa 0x3cc18d80a90046 0x1092051c4b3044e 0x2a405181218402))))))) (q (q (q (q (q (q (w 0x28e113885d0012 0x29c0d4c0850851 0x217400481010682 0x9423d89f505aa) (w 0x1bfc52381bd044e 0x2a40518475091a 0x29a120c31b045a 0x89c0518241021a)) (q (w 0x217400480a9045a 0x34cc0e68b328147 0xe9c5498c490336 0x17da053c85d01ca) (w 0x8c65b8c890882 0x672072c0a70152 0x10c393410d9912 0x27d440280dd0852))) (q (q (w 0x9423a847b08fa 0x67605480a70146 0x57c0ae84f9118d 0x32b448285cb0c1e) (w 0x2012113c041100e 0x2344090847d0bf6 0x67425282270e9a 0x24054802301ca)) (q (w 0x8e05380a310ba 0x69462885530c15 0x11d4100839b002a 0x17b4247805f1526) (w 0x217400480a90046 0x35a004c22d014e 0x125c460401580ae 0x1892011c8ad0c0a)))) (q (q (q (w 0x28e1a6802908a2 0x1d943f1806703a5 0x1dfc006839480cf 0x20040f987650f82) (w 0x2ea44ff400d868a 0x35ac42540a7804e 0x165429340d78bfa 0x48613e8c7481cb)) (q (w 0x8920cec01b0421 0x4820d2c0270b1e 0x7ce02c89a90bfe 0x130a08cc1190871) (w 0x2b9c2e942019666 0x106c2264211879e 0x89e194844c844b 0x10437f821f0b5d))) (q (q (w 0x9061ad885c843f 0x9f61ac837f1aed 0x109a14bca290c9d 0x20ea113c425044e) (w 0x81c5ae42998ada 0x282419a42bb8a6e 0x2c7c1a642d58c0a 0xbe643b880085af)) (q (w 0x26a424781990611 0x13c3054199892e 0xe7c460404f85d2 0x123c5f18abf15c2) (w 0xa453284388613 0x27e467c8495032e 0x28620cbc283011e 0x27e4005428386fe))))) (q (q (q (q (w 0x26a424b8199032e 0x4a429241978612 0x23041b483c30016 0x65c3058425084e) (w 0x1fd464a819799a6 0x66654680d70742 0x30cc1d18201086d 0x65c0cd8d33092a)) (q (w 0x26a424b848f0bfe 0x2a341d080d70332 0x234c2298cb7032f 0x12c43fe41998fea) (w 0x35a412284288613 0x1ec41ab83f50052 0x234c0eb85210a4a 0xba430589a90742))) (q (q (w 0x9e411542458332 0x9140df84530457 0xba43fa860b1352 0x31dc0dc41bf8332) (w 0x6640df85fd08a6 0x34920ccc7f5151a 0x6e631286210b1e 0x1294310855f0e71)) (q (w 0x1f8c02087f1081a 0x81c4c489b8837f 0x13e427e88010efe 0x17540df4245894a) (w 0x1eb415b82450ffa 0x97415d41bf8f82 0x13f4400877f048b 0x201c001830109f2)))) (q (q (q (w 0x1eb415b81bf14ea 0x1e5a0dfc7c1094a 0x1dfc056831b845a 0x1c0442b432989fa) (w 0x182219ac8010efe 0x1ffc1bc82f708ae 0x188419280a30b32 0x129402087f10c4a)) (q (w 0x1f8c40083290ffa 0x17b440083291336 0x304c2a58be085ef 0x29d40f483e10653) (w 0x28a1a4c7fd094a 0x189431083250b1e 0xbdc27c84ff0692 0x6fe3e084a5037e))) (q (q (w 0x178217bcabd0981 0x1a0c14a41bf837e 0xd263068a75094a 0xca20aac65502a9) (w 0x35645b2434d894a 0xd343ff84a50ae2 0x6fc2f6864303d2 0x10440387c1060e)) (q (w 0x1dfc183819486f7 0xdc3cb88070f82 0xd341bd87fd00ca 0x17b4020864303d2) (w 0x129433f4195837e 0x1af446886a90602 0x2cc03287fd10d2 0x6fc2f686430efe)))))) (q (q (q (q (q (w 0x1eb402087c1100e 0x57c60f434d832a 0x10440387ff01ba 0x34d46ab8bd486f7) (w 0xdec1178bbd148e 0x129413f81891892 0x1840ca87ad0f82 0x6fc2f680410c86)) (q (w 0x1af40334189869a 0x2a6c0c4879701ee 0x13fc0ca87ad100e 0x17b40208643069a) (w 0x57c3ff4189837e 0x2f94422814715fa 0x1e5c07b86bd0e9a 0xd3427f818900ca))) (q (q (w 0x190c40381950f5a 0x6fc3e085ed0082 0x115c264870a81ef 0x29d431881570fe2) (w 0x2e8c3ff81bf01ee 0xb1c34987450e22 0x1f0440087970a5a 0x3ec3ff863102ae)) (q (w 0x22f40df80f714ea 0x2c942f9415f89fa 0x77a0c4c537098e 0x20040c48195856e) (w 0x18c43e087e3081a 0x3dc3f881bf14ea 0x1f8a0c4c15f0ffa 0x1e5c4218743161a)))) (q (q (q (w 0x1f0426381891002 0x1fc40df8a750c62 0x57e0af87fd01ee 0x1e5c29b841703bd) (w 0x18c440087c1015a 0x57c3bf81bf14ea 0x6543e0418981ee 0x157c31482fb048a)) (q (w 0x2b43cb84a50312 0x29d431888010f82 0x57c3bf80f7037e 0x57e350883a81ef) (w 0x129457b874d1089 0x183453a87ff02ae 0x12c33185f08313 0x1bdc37e88890e8a))) (q (q (w 0x1eb411687971396 0x1ffc01b877f0312 0x14dc3068a75094a 0x62640083630ffa) (w 0xe9c0728829053d 0xca4400419590ba 0x66c0ca87fd06c6 0x29d425281e91826)) (q (w 0x28b405941958c1a 0xc1b188011152 0x29d407b84a50ffa 0xe1a0dfc7ad0c1a) (w 0x13e454f89f9014e 0x3fa122c065145a 0x21141a4855f091a 0x1b142cd84fd061a))))) (q (q (q (q (w 0xaf45f3874d0e7a 0x1eb42f68797003e 0x6fc12288010a6e 0x3dc3068a75032a) (w 0xc3448a8714803f 0xe9c5de847d091a 0x200429b801f03ae 0x17b425281bf048a)) (q (w 0x1eb43068a7501ee 0x248c4038a89032a 0x36200fc0f7094a 0x1d142fd847d19f6) (w 0x18f45408b050dfa 0x2cc3d682330312 0x1ffc07b84a50efe 0x1044038797003e))) (q (q (w 0x3fc516814481ff 0x1ff207fc01f01ee 0x17b44058a2d0b4e 0xbac3d68b03003e) (w 0x3dc2528a750c66 0x1c2a0cac0ff0f2e 0x6544c480ab08ae 0x7c3ff80dd0992)) (q (w 0xbac3d682bd0fe2 0x129407f8a750c66 0x3da055c79701ee 0x62207fc0ab1a3e) (w 0x3fc4038189803e 0x2a842dc8a7481ff 0x656252860d0ae2 0x1ff40ca81b9100d)))) (q (q (q (w 0x18f432580a10efe 0x1294055827b01fe 0x28600f87ff01ee 0x1bec58289e30f2d) (w 0x1dfc5fe85fb0e86 0x3dc00f87ff145a 0x2ae05088070082 0x2ac306800f14e9)) (q (w 0x2642007c0a1003e 0x2ff44e3873d09c6 0x200402084c90142 0x624403801f0ffe) (w 0x29bc638400f801e 0xe2c28f8d5f0b32 0x1d2c212801b078a 0x89421840a18082))) (q (q (w 0x147a050c0a1042a 0xa1428140ab878a 0x1aea07fc5e50bc2 0x13f409f418983de) (w 0x6561088568827f 0x52e2b7814b12d1 0x22244c8845f0095 0x4dc20589ca8097)) (q (w 0x6e63f387e90ef6 0x1dfa0dfcb7d066d 0x274c4cd83650662 0x11fc2d685ed0f2e) (w 0xcfc04a42258c1a 0x23e40958011048e 0x108426f8043173e 0x17b44cd88630a6e)))))))) (q (q (q (q (q (q (q (w 0x11fc20385ad0832 0x1b9437d827b0c1a 0x28ac1128bb30e86 0x24b44e942258832) (w 0x18342d682250c86 0x15d43bf42458bda 0x190c3e0899b015a 0x17b430685ad044a)) (q (w 0x106451582450f2e 0x2ca416e87ac844b 0x10c12e8a6d048e 0x137c21082070256) (w 0x1b94330877f0022 0x1d1c3fe84fd0df6 0x17c426385e70e86 0xa044318537176a))) (q (q (w 0x1f0423f84070832 0x3ec3fe424593a6 0x102405689d90efe 0x2bfa07dc5ad0832) (w 0x3ec321899b0aea 0x1dfc3a186fb0d6a 0x1e5c16380ad1086 0x3ee3e085ad0bda)) (q (w 0x18ec3d6800f1821 0x219c3f887ff03d2 0x20043bf82450a6e 0x17b44038615006a) (w 0xd620c88630f82 0x1fc41228a111001 0x77a01ac0350082 0x1dfc35c825d02d6)))) (q (q (q (w 0x91440089d316a2 0x1ff43f884c7080e 0x1f0420c803500c2 0x61426a8550806b) (w 0x1f041838255161e 0x201c54380350f2e 0x5941cc86bc82d7 0x2844548858b0f5a)) (q (w 0x20040b58a870c62 0x106401a879701f6 0x1eb201ac4191456 0x1fc40f480fb8ce6) (w 0x22dc400860d044a 0x5ae20c84090dee 0xa1c0b589e7100d 0xd41d989d3006a))) (q (q (w 0x60432e416b93a6 0x7a43d6804100c2 0x5ac4e984191512 0x201c32d8a888303) (w 0x20040c087f1044a 0x5ae20c816b006a 0xd40b5863d02f1 0x55c4d985fa806b)) (q (w 0xb405a809e82d7 0x49e0938c6e816b 0x18c434b84eb09d9 0x4cc021842682f3) (w 0x1d3c35f80668267 0x1f0449788068303 0x11f4113806683bf 0x1d3435f88d112b6))))) (q (q (q (q (w 0x1f4c11c81df0e9e 0x77e01a87c1100e 0xf5c11383551a29 0x77c252800f086e) (w 0x77e11c80350fa6 0x1cbc5f881490065 0x896396884d116e 0x92a010c0210d5d)) (q (w 0x283a0a9c1530606 0xa743024245887a 0x151c43c83f30a46 0xc9419180290b1e) (w 0x6560ca8226848f 0x174214ecb6310b9 0x454125429f8b02 0x131c1f1846a822b))) (q (q (w 0xaf632b868e8497 0x29b41498147096d 0x2a16ec2b70e4a 0xbf416e400b82e2) (w 0x1cb4426872f0d52 0x36a16ec7370cc2 0x31e421b40db857a 0xfec3d884c2857b)) (q (w 0x18d45ca806c85d7 0x1b41108a6e80db 0x87a036c82d0c6a 0x26a424b84990386) (w 0x18bc18e8bf30c0a 0x70e46982d90742 0x18bc5c989010969 0x8865c98a6e843f)))) (q (q (q (w 0x160c31682470c45 0x14840cd89a8848f 0x2ffa181c1fd0bfa 0xca194c42506ba) (w 0x8f2000c6870002 0x2c2134033858a 0x8f64cb83088017 0x31ac3bf43098e9e)) (q (w 0x20043e087970ffe 0x201401a87d2867f 0xd3625e83fc8693 0x28821b1cad51609) (w 0x325c42e43658b22 0x1045a78a551892 0x221c698437b8012 0x36fc1d28c4908f6))) (q (q (w 0x2d3a1bdc37b182a 0x16144cd43878862 0xe8c153852701ca 0x217418e87f5182a) (w 0xe4e31581fc81cb 0x1d2a1cac5870f81 0x21741bd839d06ae 0x1d344688b828733)) (q (w 0x14a41928807060a 0x149c292855f070e 0x8b41bd88050732 0x44a192c2a701ca) (w 0x5403340f181e2 0x184c3a786bf15c2 0x1f8a033c393100e 0x14941cb8461081a)))))) (q (q (q (q (q (w 0x3c4033847d0bfa 0x201c309874d0d8e 0xc940fe839314ea 0x8b41bd87f105f6) (w 0x19e153829b01ca 0xe8c21b887b0985 0xcac1c3852706b2 0x39442e82a700ce)) (q (w 0x16544cd406786f6 0x19e154806681cb 0x3c61e983c50a45 0x3c4290884b0941) (w 0x149a078c06716f6 0x1dac078885d0926 0xa41568b1e81e3 0x67c0cd80091892))) (q (q (w 0x2adc2e285e08227 0x1ccc419801d0c7a 0x2aa14dc7f506d2 0xa9e212874b07a6) (w 0x33c2f085c51249 0xa6c00e863d084e 0xa9c1b487331066 0x44c0cd829b8fea)) (q (w 0x3c4150885d00ce 0xc961aa84248553 0x12fc31885c70699 0x299c0698057064a) (w 0x824088833c869b 0x9043148381100e 0x20141a6873314c2 0x217411680670226)))) (q (q (q (w 0x3c428d85290552 0x12f419284028223 0x2fc20783030a9a 0x217403381130222) (w 0x100a088c0f10a36 0x201405f840f097a 0x171c2e185e08413 0x188a192c4bd07fa)) (q (w 0x17b410a83250c62 0x44c1ad83690412 0x3c428d885d00ce 0xc9661187c08413) (w 0x26a44038805003e 0xfdc215862908fa 0x66c033820906aa 0x14a4154885d01e2))) (q (q (w 0x33421341118222 0x12f40b8803f0202 0x19c089840f0606 0x67c0888029055a) (w 0x66c1ad8369003a 0x82642e80f10a36 0x18c406684bd0201 0xd3601f84bf084e)) (q (w 0x561a681090029 0x3f43148325100d 0x2365a88011011a 0x12fc08086310979) (w 0x33c00f808d007e 0x201410a801508fa 0xd6c1b4801d0412 0x8b403381130336))))) (q (q (q (q (w 0xaa415682a110ba 0x444014851b0a52 0xa9a00ac0f1033e 0x541aa80f10226) (w 0xfc080408d90ba 0x12f42158171019a 0x23420783031096 0x444014801506aa)) (q (w 0x21740338113033e 0x7200ac0f1055a 0x147c419839d0e76 0x21740cd8015011b) (w 0x32a40d6401581e2 0x8545a88b83194e 0xa6c4d4835d100a 0x3f44038057084e))) (q (q (w 0x10ec21b83510ba6 0x42c00e873b06aa 0xa8400a808d0a52 0x67c089822d10ba) (w 0x19c11980f10336 0x5c5bd85a0802b 0x8746cd85e4811b 0x10ec21b80850106)) (q (w 0x1094213835515ca 0x10dc236819c8107 0x6a4649408586aa 0xcf42368439072a) (w 0x10c57280a1033a 0x21412084290706 0x71c402808308fa 0x23400e884b146e)))) (q (q (q (w 0x6d4116885d055e 0x19c08585190a2e 0xd640024083802a 0xabc42e8d3310aa) (w 0x215425040058336 0xb840cd801b10ba 0x2160338083000a 0x3c642e83571a65)) (q (w 0x2160418085084a 0xe601c839d1b59 0x24c14389090359 0x2d443a78011132e) (w 0x3cc40382eb0c1e 0x1c421c84a5043a 0x26a41b983830052 0xa0c6af8c3b17a6))) (q (q (w 0xe7411684250482 0xe400a855f06d2 0x20c042801d0796 0x130a01cc85d0466) (w 0x2f8c1a8807107f6 0x174c6af843b086e 0x1cec00c835706aa 0x54041803910ba)) (q (w 0xa1c11b860e8073 0x13f46bb4071900e 0x179c04a85bb0022 0x7c2af80710bca) (w 0x14dc5c14071900a 0x21611e87428107 0x160c041c8010106 0x3f40388923015e))))))) (q (q (q (q (q (q (w 0x18c03b8075004a 0x201401c80150abe 0xa140414025845a 0x2642f285e10a06) (w 0x157c05784310b06 0x3940144071900a 0x1c425e81011896 0x109c4d480cf004a)) (q (w 0x357c00b822d0072 0x5442e85250226 0x2dec215401780ce 0x217400b83570a3a) (w 0x81200bc067002a 0x1654307834f03b2 0x12f40808c4b0052 0x201400f855f100e))) (q (q (w 0xfc0cf851d00e2 0x334157829d0c16 0x5c06880d300ae 0x19c00a822d0072) (w 0x9601c87e2802f 0x5c42ff8a231351 0x44c42a403f83fa 0x149444e849280af)) (q (w 0x2dc4294071855e 0x10d423184cd00d2 0x1b9c2ed86c70376 0x1d3c3a689b507da) (w 0x201c20688050c1e 0x1e62034c3730abe 0x2c0c40083950426 0x11f403485830b26)))) (q (q (q (w 0xda4120842506e6 0x66c28e801d075e 0x201400f802500e2 0x157c0218bd3007e) (w 0x5c116834b0072 0x5442e80570fe2 0x3c400e402580ce 0x5c012842906d2)) (q (w 0x27cc00e401790ba 0x7345c3842506d2 0x217400b8519055e 0x23200bc01500ce) (w 0x9600b82ad00ce 0x3e45c1862502e5 0x33ba01fc805000e 0x7c01f40698886))) (q (q (w 0x16542cb80290012 0x17845408b2d0a06 0xe400a855f00ce 0xfe1168bd3100a) (w 0x190c2c980851705 0xe400a88050abe 0x1a40034071845a 0x1c410b892501da)) (q (w 0x71c2138bd3007e 0x944258a37003a 0xe400a806706d2 0x5c151822d0466) (w 0xb7a003c4250a52 0x11f400f84a1136a 0xe400a855f100a 0x2dec42583d30a52))))) (q (q (q (q (w 0x19c00b82ad000e 0x119433b860e800f 0x12841c9880714ea 0xe400a855f08fa) (w 0x15c04b84250fe2 0x14941ab839d072e 0x5600b82ad000e 0xd5c00a8b7b15c5)) (q (w 0x19c15680070a4a 0x2a22003c85d002e 0x336c2784015886e 0x149c1ac8014802f) (w 0x18ac42f842d0402 0xe3a00ac00703d2 0x1f4c3e087fd080e 0x763f88807155e))) (q (q (w 0x2a2400e8383002d 0x18e431580bf03d2 0x540cf885d002f 0x2a2200ac233000e) (w 0xe0c4a3401f800e 0x145c00f801d004b 0x7a43158639017e 0x5a00ec85d000e)) (q (w 0x217400e8015004e 0x20f200ac233000e 0x542bc81cb017e 0x31bc1574017800e) (w 0x318400b401d8312 0x72c42580cb003a 0x217c00380150af2 0x5e00f885d0466)))) (q (q (q (w 0x217400380250b51 0xfec1fc401d8a2e 0x7e40d9801f003a 0x2fc00b8519055e) (w 0x542bc80cb10be 0x6cc31240159096 0x27a00bc9ed0c56 0x194434480b50066)) (q (w 0x118401880e106a6 0x46c35a86c708c6 0xf444ce874f0e9a 0x7612a892f02c2) (w 0x95416180db0671 0x1e5c0e98be90902 0x1ad435f86610fa6 0x1f04183874f0eaa))) (q (q (w 0x157c15082d2804b 0xc1c0128611004f 0x314431583af100e 0x182c2bc82b105c6) (w 0x7a43f8847d0f82 0x54513822d000e 0x9e1718026804b 0x1ad43308abb037d)) (q (w 0x9c308874f0eaa 0x1f4c1588c51075e 0x12ac25480bf1002 0xc1c116879704aa) (w 0x1c0f487f10f82 0x1fa013c015144e 0x2dbc42e803182ba 0x72c3bf83c90ffa)))))) (q (q (q (q (q (w 0x1e5c3e080270c16 0x8b405f80071002 0x8cc00f8015144e 0x9c00b8806804f) (w 0x8743124017894a 0x9e31585df0366 0x157c42e815d18c1 0xce1ea860f16de)) (q (w 0x2174628839d1381 0xdbc34e4039802a 0x1fc400e8be5080e 0xdb457887c2803b) (w 0x201c147849f003a 0x7a405f822d0d7e 0x745b78030803b 0x72c019874f10ba))) (q (q (w 0x2fc00b80390c16 0x941198015144e 0x1c00f8027100e 0x2dbc02a8828802b) (w 0x541a44017833e 0x18cc15a4007800e 0x12c37b4015863a 0x2a2200ec3630992)) (q (w 0x14ec3a7401f85da 0x2fc0ab83070c22 0x1f4c01a8805000e 0xd44028c050f82) (w 0xc5a012c8070fa6 0x200437d8025000e 0xd440280bf045a 0xc1c308874f0fa6)))) (q (q (q (w 0x2fc403800702ae 0x9e3e98035100a 0x1f143e388510eed 0x101c00380270f1e) (w 0x8b405f81e90fe2 0x943e98035100a 0x18e416c82d4804b 0x2fc0f48007004a)) (q (w 0x963e98035100a 0x92013c49b0fc5 0x1f4c01a8805003e 0x9627e85e0803f) (w 0x55c02f81810609 0x18ac4038007017e 0x7c198803b004a 0xc66b087e2804b))) (q (q (w 0x1d0c1c886bf049e 0x1c40280dd1706 0xdcc01884348067 0x13f43f1840d09ea) (w 0x51c3a186e701ee 0x1fc406e8b830066 0xcc40128805000e 0x1f02018c007006e)) (q (w 0x1e5c0398043176e 0x3745c187430d6a 0x20141988391000e 0x2f0400f8031004a) (w 0x61c3c24025973e 0x9c3ce88130fd2 0xc6456183888063 0x940e28d090656))))) (q (q (q (q (w 0x8b4012833f003e 0xc5a019c00702ae 0x20043cb877f003a 0x201c01988050ffe) (w 0x76003822d004a 0x9400e8015067d 0x560038157045a 0xe0c6248cdf0849)) (q (w 0x39c086843b059a 0x24064807315ca 0x50c003805f0aaa 0x8b4012801f0466) (w 0x9400a87f1067e 0x560038157045a 0x79200ecb61042d 0xce0ee80c5014e))) (q (q (w 0x10ac06c8ae505ad 0x7c004801d0066 0x1fc2004c22d004a 0xcfc004801d8062) (w 0x55c403816b08fa 0x3c0038555045a 0x260128015100a 0x9400480410039)) (q (w 0x261168015000e 0x5411680250039 0x26003800900be 0x4dc0c189e50f81) (w 0x8b43cb80250efe 0x5600480bf100a 0x1f0440383070309 0x95c00a82171422)))) (q (q (q (w 0x943cb877f026e 0x2fc40284f9045a 0x289c19f40098012 0x2fc0ab8025045a) (w 0x2406e88050a52 0x15443e04009800e 0x1f0200ac8070f2e 0x201c365874d12c6)) (q (w 0x1fc42038009119a 0x72c237800703d2 0x7da00ec035100a 0xd4402801d0c56) (w 0x1c3ff80090ffa 0x18740fd401d8fa6 0x5d40bf85130c32 0x2543ff843706a2))) (q (q (w 0x2a6c596828906aa 0x1284067807306d6 0x10c1e58429084e 0x1d1400a87290e22) (w 0x1f045c18255058e 0x8e400480dd119a 0x55c00e803b100a 0x266a00ac007028a)) (q (w 0x54142801f93ce 0x5600e803b0012 0x28b45a8858b03bd 0xec4028009002a) (w 0x3fa00ac31b003a 0x96004801d8c66 0x254421d835507ad 0xc6004822d10ba))))))))) (q (q (q (q (q (q (q (q (w 0xce00480251335 0x71416a832b0061 0x17c68482d90c72 0xc600a80070066) (w 0x54018822d067d 0x652018c00702ae 0xce01880091502 0xde01880bf0691)) (q (w 0xdc018863d0065 0x364c2df86108067 0x242c58807119a 0xcc01b800701ba) (w 0xe601880bf100a 0x137406181170d29 0xd742f98b6b0a26 0x4cc37d88d10e1a))) (q (q (w 0x1d3c3a683b5084a 0x230c308821b08fa 0x23341838bcb144a 0x242c58807002a) (w 0x201401b800701ba 0xfe01c8031017e 0xe401f83650f89 0x162c4038009119a)) (q (w 0xc405f880501ba 0xe60198037000e 0x1d341288aa91959 0x368c2c8825d0d7a) (w 0x23342b8814f0f8a 0xdc05f880501ba 0x2401c8dab0066 0x1c018858b100e)))) (q (q (q (w 0x1644565403f802a 0x201401b80dd119a 0x1f0c12e8d93017e 0xe46d58033007e) (w 0xc42c588070012 0x1ff200ac015000e 0x55c19a40318012 0x128a019c009000e)) (q (w 0x1fc43b7840d133e 0xcc663805f045a 0x244668333002a 0xce00381570062) (w 0x54295869f0fcd 0x55c0188009119a 0x1c01981450fe2 0x57c0c840379002))) (q (q (w 0x14bc03589950073 0x1c0c09a837d1386 0x2b4c387871d0d7a 0x1e5c2ed86cb0cde) (w 0x2334147822d0ffe 0x200401b81570012 0x5143f8840d0062 0x543f180070066)) (q (w 0x1c19983e08067 0x1ae448340378062 0x10343ff86c90e06 0xde401b80410fe2) (w 0xde00380310012 0x201c183897f0ffd 0xc401b83791102 0x543f180070066))))) (q (q (q (q (w 0x1c01286008063 0xce01887c0804b 0x1f041428a2d003d 0x7e01880090bda) (w 0x7c402811d0f81 0x233460c401f8062 0x1d3c4cb85bd081a 0x201c53a82fb0c2e)) (q (w 0x5040e281570fe2 0x5400380bf00be 0xc6019801f0012 0xcc00f80090049) (w 0x540188805001e 0x2a043678764804b 0x1ff43ff877f099e 0x5400480070fc6))) (q (q (w 0xcc012863d003e 0xf5c68f87c0800f 0x1b0c1278063089a 0x260a784e50e12) (w 0x1f04004819502ad 0x2613180790ffe 0x1af446880dd0bf1 0x11f40048869056e)) (q (w 0x1c3d68079044e 0x1e5c01786bc8013 0x1d94581809102ca 0x1c3d687e30012) (w 0x2fc077400982c6 0x26004880502c6 0x56004865b0fc5 0x724342873b146d)))) (q (q (q (w 0x188c53781f103d6 0x18c42c1817917f2 0x1ca00fc0071266 0x1ecc2f380a10b9e) (w 0x7b2012c01f0a06 0x2a1419682b10c56 0x7c01287bd0fd2 0x1c3d68009002a)) (q (w 0x13fc3bf400982c6 0xdd404e40158db6 0x26544d5852f052a 0x1cf44cb871f0d8a) (w 0x13041ff87430e8a 0x14b415b82fd05ee 0x11f402284248063 0xadc3ff88010062))) (q (q (w 0x1c3d688050f82 0x540ab80410fe2 0xc401d80ee8063 0x1f8c00a801d002a) (w 0xec05040098012 0xf1411781a2802b 0x34c21184a107ae 0x89c0ce80730716)) (q (w 0x7c012803b002a 0x1f8c02080070cb6 0x1c5eb40098012 0x11f43e080bf100a) (w 0xc3456588d1044e 0x2ca00ac0070f5a 0x201c00a801d8122 0xd1200ac0070f5a)))))) (q (q (q (q (q (w 0x1c3d68015003a 0x1f4c3fe842f0012 0x5605f8805006a 0x1dfc49686ed0f2d) (w 0x18ac3e080070f5a 0x7631588f7165a 0x7435e8b2d02c9 0x1d9427080070c56)) (q (w 0x1e5c00880f4803b 0x1f4c00387ad005e 0x59200fc765006a 0x1384003801f0d7a) (w 0x2746334025900a 0x1fc43cb81390262 0x131c4bb88e30082 0x1d0c37d8bff06be))) (q (q (w 0x1c3d687c11242 0x20bc29b83310ffa 0x1d0c37d8bff06ba 0x20043fe89210a6e) (w 0xa245a88331095a 0x1f4c3e080070f5a 0xc63b28805006a 0x1bac40084f90a71)) (q (w 0x2443bf80070f5a 0x7c01286d70ffa 0x201401a87d30062 0x6c200fc7650f82) (w 0xae43d64025994a 0x1f043cb8269000e 0x1dfc00f80bf1002 0x24400380318cea)))) (q (q (q (w 0x18ac36940338eca 0x20043fe8765125a 0x24b201bc01f017e 0xfe00f87650c56) (w 0x121a022c0331511 0x2ec19d86870616 0x10e2025c6d90e9e 0x18c0498af301e6)) (q (w 0x1fc402586bf049a 0x52c3a487ff0c76 0x201c180804504ba 0xa0401b8011007e) (w 0x81c3b280070f5a 0x2fc40087c10efe 0x334a008c033003e 0x440184033800e))) (q (q (w 0x29f44e74011800e 0x201c2638407155e 0x1843e9862b0fe2 0xcc401d8b2d0ffa) (w 0x1d943e080070f5a 0xc6008801f017e 0xc0455783091985 0x1eb43fe801d100e)) (q (w 0x7c05f87c1000e 0x1d9400883310062 0x763f184490023 0x1ff43f184c70b55) (w 0x1f04008825f0cea 0x7e00380410fe2 0x25845f5807b12e1 0x443e088010a6e))))) (q (q (q (q (w 0xbc36b86bd04a6 0x1c3d6827f0f2e 0x1b6c09d88068063 0xd43e9803109fe) (w 0x28aa018c01d000e 0xc440280378076 0xc600e801100f2 0x1ff201bc079006d)) (q (w 0xd43e987210012 0xc400e842f100a 0xde00e8011006e 0xc4515803b0959) (w 0x7401b801100f2 0xadc33a82ba8063 0x18c43158801100a 0x9cc00387ad0bca))) (q (q (w 0x443e080310efe 0x1cc03f8b14806f 0x1d240a387ff089e 0x1e43598801001a) (w 0xc04018877f0022 0x1eb43e08037100e 0x1acc400403f800e 0xacc09b8979040e)) (q (w 0x1dfc139803f0f2e 0x201c18080110062 0x1c3d687c1006e 0xf640818670807f) (w 0x16d419d80bb0762 0x1c7c330890b131a 0x1d3c3a88755132e 0x20045578207139e)))) (q (q (q (w 0xfc3fe814d002a 0x44018877f04e6 0x1f0401b88070602 0x4411480070f5a) (w 0x565088014806f 0xa2c05f80651009 0xc401b801100f2 0x40c2a08104807f)) (q (w 0x80c19c80df0aee 0x1ae436f840512d2 0x201c180803f0ffa 0x201415b801d002a) (w 0x9cc00387ad017e 0x443e080310efe 0x21cc03f81d6802b 0x1f043d6800d028e))) (q (q (w 0x4403c80310efe 0x1c33a80151002 0x1ff435c855c801b 0x20040088273001a) (w 0xc43bf87c1002a 0x1ffc51e8408801b 0xd4402862b004a 0x1dfc3e080070fa6)) (q (w 0x3440380151002 0x90c039401d8062 0x55c2628804807f 0x543e9801d006a) (w 0x1e401f800d100e 0xcea006c0370022 0x197c36c81070102 0x340b286c10d7e))))))) (q (q (q (q (q (q (w 0x2004103801104e6 0xc43bf87c1002a 0x1e414580070cea 0x3601b80310022) (w 0x18ac5b687530ff9 0x25e43ff880505f6 0x81c09b815b015a 0x1c3d687970566)) (q (w 0x9cc02087f1081a 0x1f8c00a88010efe 0x1f040188011001a 0xc400387ad0166) (w 0x191c0f08c8c803b 0x21140ff8a750abe 0x1d3c33a8807149a 0x1afc36c86eb100a))) (q (q (w 0x1e400687e30556 0x1f04018877f0022 0x5440080070f5a 0x1034368401d803a) (w 0x18ac01280410fe2 0x1b643758805003e 0x1e43f182ab0d7e 0x1f04018877f0022)) (q (w 0x5440080070f5a 0x1fc2006c01d001a 0x139c05940118082 0x3400387ad1606) (w 0x9ec2f384fd00ba 0x1d8402481b8802b 0x11144288756803b 0x187a00ecdaf003a)))) (q (q (q (w 0x7e0038805006a 0xd4402817d0019 0xc64ea800c804b 0x201c017874d065d) (w 0x1e5c3fe87e31002 0x18e431e8633100a 0xc400680070f5a 0x84411340318fe2)) (q (w 0x79c540403787ae 0xdc306800d1a12 0xdc0048806806f 0xc421787d30ffa) (w 0x5bc03e4009804a 0x12940078003042e 0x1444028061000e 0x240208807001a))) (q (q (w 0x4b43a68d5c8007 0x14440287ad067a 0x1044038003001a 0xca001c009000e) (w 0x240208003145a 0xbc3cb4003801a 0x1c3d68a4d0e9a 0x279409f4009801e)) (q (w 0x1c3d680b3001a 0x1eb2007c5ed0006 0x94c02180070492 0x196c4f3807301ba) (w 0x3e006800f1606 0x2cc012c221043d 0x1eb400788050076 0x3e001800d000e))))) (q (q (q (q (w 0x1eb4402872b0f2d 0x1fd4013402f800e 0x3c006802f00a2 0x1a4401940278efe) (w 0x343cb877f04de 0x32013c801004e 0xc013802f93ca 0x201c0048804804f)) (q (w 0x340138b8d180a 0xa004c00f0006 0x21443eb400f805e 0x32013c7910ef2) (w 0x3664051402f93ce 0x164c5b684ef024e 0x87c0128b8d0c66 0x306a018c00d0006))) (q (q (w 0x175c0188027003a 0xc540178253050e 0x1040078009004a 0x76001800d171a) (w 0x1e443bc8257003d 0x2e3400e8805006a 0x3c0048003001a 0x3c0038cd6801f)) (q (w 0x1e0048805006a 0xc00383311455 0x301401940078012 0x340038003001e) (w 0xc34683488007 0x278c0014007801a 0x347c0064009801a 0x1a34001400f8006)))) (q (q (q (w 0x244cd401d801a 0x279c2708009803a 0x76006800304f6 0x1a004c00f0011) (w 0x1ff40068003002a 0x139c6c1400d803a 0x1c00687e30012 0x1e40180038006)) (q (w 0x1f22004c0dd1705 0x36001895905ea 0x2c6a007c06d0f81 0x160c30282f10156) (w 0xb4a00ac5470c5a 0x160c06a82f30382 0x18b45e38015048e 0x5405588c0802b))) (q (q (w 0x18b42a38bc71306 0x3c40140158b06 0x24f4014400f8006 0x20b40034017802e) (w 0xd5c1538a30803b 0x18a40cf816d0a4e 0x54020887b0052 0x33e200fc58310de)) (q (w 0x114c5b9837f112e 0xc25c84370872 0x9142e08017003e 0x104003801d10de) (w 0x2efc3d6401f8b06 0x234416d8804804f 0x200c1998ce10e5e 0x7c2948015001e)))))) (q (q (q (q (q (w 0x20bc518401f8006 0xbe0018a7908a6 0x1eb43bf8c370f2d 0xbc39788f703ae) (w 0xd644018333100a 0x3c0d78b5303ba 0xc00f80af002a 0x30cc36a8a9e805f)) (q (w 0x2b340f781250036 0x160c2908041005e 0x6ba00dc01f015e 0x21bc56180170daa) (w 0x6c0d08b6f003a 0x5e00f85830082 0x148c2e881bd0349 0x160c1f883eb0a0a))) (q (q (w 0x5c00f800f0666 0x18a41a883610006 0x32f200dc58314de 0x1eb2017c01b003e) (w 0x200c0bd85dd05ba 0xbc001833308ee 0x5400780170036 0x16743c4402f8b06)) (q (w 0xc600188210f6e 0x160c00d8b39005d 0x54402401b803e 0xcdc0a9820a803f) (w 0x11c15b82610d5e 0x9c2a187ad0cea 0x213433087fd003e 0x1cbc396873711a2)))) (q (q (q (w 0xccc02087f119c2 0x5c00d800702c6 0x15f200dc5ad001e 0x5444ca88e707ca) (w 0x21c436581530e26 0x1774396884d0e6a 0x7e02386690e2e 0xb2c1648d3f0a82)) (q (w 0x1fc43068509058e 0x7a013c8d10082 0x120c3cb854312ce 0x142401385f5090a) (w 0x23445c188f70c1a 0x1ff419980410fe2 0x24ec0018333034e 0xccc2d681a7100a))) (q (q (w 0x1c00b8015001e 0x7400d822d0006 0x560018506801f 0xa3200bc0030c81) (w 0xc3e4401b8006 0x9e0018786803f 0x9aa001c00308a5 0xf0c35b402f84ee)) (q (w 0xd631782308067 0x8d201bcb8704b1 0x17f41e3403b85d2 0x10612d8b3a807f) (w 0x1fc2021c3a70fe1 0xe943f84045895e 0x12625987f0808f 0x1fc2025c0a90fe1))))) (q (q (q (q (w 0x12443f84051814a 0x15e24687f080ab 0x1fc202fc4750fe1 0x11541d4406188e6) (w 0x19622a849c80c7 0x1282033c4550985 0x18bc01d406988aa 0x8e31780228077)) (q (w 0x83a035c38304f9 0x974013404d809a 0x1c4c334402784c2 0x4c40a8811e80db) (w 0xa2038c4c9031e 0xe2022c049008a 0xe0c1ad403983b6 0x1ce138877e8093))) (q (q (w 0x10e203acdb5000d 0xa62037c1d100de 0x10c42e40778ade 0x14cc14f407d8a3e) (w 0x147a03fca9f0782 0x11c03040818086 0x1861ae886a808f 0x7a041c2f90ffd)) (q (w 0x48200fc02702f6 0x31dc00f402785de 0x356c1a8400d801a 0x20bc0ee836b06aa) (w 0x2de41aa8388803f 0x745d284250c16 0x26ac1c680e2810b 0x20c3ff88010ffa)))) (q (q (q (w 0x24608a8712811b 0x1dfc3d6822504e9 0x10bc11688070f82 0x1e402c8027003a) (w 0x26a4003800d0006 0xd740414027810a 0x9c6368003105e 0x72006c007001a)) (q (w 0x153c0138003003e 0x2144d48497001a 0x125c5d28002801b 0x2252006c00d1636) (w 0x774292401f8072 0x213455381d2804f 0x7425285dd0e5a 0x107a01cc00d1056))) (q (q (w 0x20ac2ee872d116e 0x201c0038039001a 0x564630885c8073 0x1cbc4798801062e) (w 0x62c2cf8c4d0bba 0x35c5b740838006 0x62c1918c530106 0x20ac00e80390006)) (q (w 0xeb40464083801a 0x21ec1418510810b 0x17fc0cd8005004e 0x35c00589a90932) (w 0xc04281fd0466 0x177439a88710106 0x20ac00e8039189a 0x552002c007001a)))))))) (q (q (q (q (q (w 0x1bb4159818d16b2 0x1eb43ff84e91002 0x23dc396884d0f82 0x2cfc3ff400b8e5e) (w 0x2c2ee401d9056 0x4400e84150826 0x2e270882b0f2e 0x1004212895318b5)) (q (w 0x231447f8c6106d6 0x255448184ef064e 0xe431688d50b12 0x20b40058005001a) (w 0x2e00680050072 0x149c00c83f100c5 0x440948cb105a6 0xf7c21340198b26))) (q (q (w 0x27e400c8d450852 0x2c00680050072 0x19f403d8aac8017 0x192412689610136) (w 0x21343308993082a 0x1cdc35486cb09a6 0x1774098872f0e5a 0x19d4159887506ce)) (q (w 0x106446687ad0ffe 0x20ac01c87970022 0x66002800d0016 0x5440d587130d45) (w 0x54c2638293106a 0x19d427482b31072 0x1aa442687ad0ffa 0x1774397872d11ee)))) (q (q (q (w 0x1e5c00880190a12 0x34005882b0072 0xf32002c7c1000a 0x14003400b8432) (w 0xf6c075801e800b 0x364c588e10ac6 0x28c200ccb3b0af5 0x1f02002c007000a)) (q (w 0x9e40c9401d84c2 0x1ac1ad401f800a 0x12c01440278086 0x28c201cc04700be) (w 0xc4168005032e 0x11401c4047845a 0x261c08b800c8073 0xeb43cb8535112a))) (q (q (w 0x1cb445b87ff159e 0x23cc38687350e3e 0x1d414785dd0e5e 0x36400822d008e) (w 0xc34422842f0001 0x21343d6882d01d2 0x1774397872d116e 0x34001807900ea)) (q (w 0x6640f9804e8003 0x2b7a023c005151a 0x300c2a78525054a 0x75c4d68bcf002a) (w 0x1641158199008e 0x28c4002827905d2 0x261a023c0030002 0x1ffc1d680fb121e))))) (q (q (q (q (w 0xba4006822b0256 0x11c00280030002 0x2c2000c8071462 0x287a006c22b0246) (w 0x94416404784f2 0x16ca012c001000a 0x15ac4d586ad071a 0x1c426b85350e26)) (q (w 0x23cc365871f10e2 0x177439787350e6e 0x58c3cb80110666 0x1ff43d688830a52) (w 0x233401180750ffe 0x141d080250386 0x1964416404b8002 0x28c2027c0050c5e))) (q (q (w 0x13c000404b8096 0x12e0258800809f 0x6c04480610851 0x71c18f8037068e) (w 0x23042ac8a6f0c0e 0x1cc317810b0232 0x13c46687970096 0x9451880230a52)) (q (w 0x6e4168001000a 0x229c5ed8035007d 0x10c43104023800a 0x34c09e8a0914ca) (w 0xc84014831d05d2 0x229c13b8037063e 0x400d8bdb0c5e 0x9dc0118065000a)))) (q (w 0x6c01d8bdb0022 0x353a011c0050002 0x46453784bb063e 0x26a40e382e90c5e) (w 0x1400088a717b6 0x12c82d0036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139654957236345),(1,152),(2,2072768),(3,120),(4,1711496514147614845),(5,77380144857964063673933993),(6,71636713994440273193926809),(7,17114734827),(8,2089050),(10,16108036264),(11,141304291885248),(12,7748648029806822358592914440257566),(13,139104328515705),(14,12885893177),(15,77380587588800991861145753),(16,167680758104094),(17,139104328425593),(18,139104328786041),(19,628946084214071724313232826458),(21,13020446739),(23,7527140876318724554900),(24,9297996775047603691573),(25,1058458625595957434),(28,8670960624771561537626),(29,1148557006959288501),(30,1148550411634352315),(32,14094708658025691258927),(33,129206240960602),(34,122609976328282),(35,869294244422164616),(36,1040449724980166851),(38,115463631965586241928658984),(40,102814874558554),(41,8744797139563191902377),(42,121510330343514),(43,121510330736730),(46,127008022896792),(50,995412079572910171),(51,1144036914724323419),(52,1135028615823720539),(54,3357681261968605069340),(55,8892375605650046771353),(58,1474617),(59,1765480880501809182),(62,1071986469458370650),(63,8892393622248250728624),(64,1071986469458436186),(67,14094456518573328040046),(69,1044962122109862046),(71,7932969247588931018900),(72,983031997028005404759481106488),(89,139650057699387),(94,126941897095516477280682037),(99,229255087349827),(110,15704498285),(116,1720545490481119263),(151,881445952768691939758376714258),(179,1148544912935313583),(196,11476992167),(231,1711470125062791276),(232,1044962121572991129),(234,115463336817676664395079716),(235,1589429),(241,68623971425746554798507030023783464990),(250,1878069771271569461),(266,9298240007917838966981),(277,7859182273494592553113),(293,8458710699116307488826641302667292),(306,11275280441),(310,15495837047796296851509),(331,767545796308943918346719789084),(335,72846488553457669969150128),(338,1044962121572851880),(350,127008492937397),(360,22971952030670855738851356),(365,1711473424000327788),(370,112163139592373),(371,869294245160394905),(383,4612231004014105788445),(389,1720444882751332383),(391,13909417057456738754619),(393,210015244656687),(404,1603402427918024807),(424,140202162569390),(435,66524480446500),(443,1144052856703123519),(477,195719647174733),(480,8892389116999288594608),(494,13577312606038266601520),(497,14094924830806597451855),(500,1712331),(536,140203773485214),(537,1720444884026400815),(547,117660227412026),(564,104576178997238185388007450),(565,69293758047160790948467864244087668764),(581,3431499767861028945948),(645,933445177037821636662268747858),(646,14094708658025691258911),(671,14021182889409192509485),(674,37480832969676653955743772),(691,1711436583984865309),(697,1751970081485447198),(722,1071984270166909123),(740,1711496514147663997),(765,208922913775708),(781,117582129842010983993188398),(807,22971951976621062603735068),(808,218257487577106),(815,3481897),(816,3547457),(818,213310356422684),(819,216059135492124),(820,217708402933788),(821,1711436585461260333),(822,222656205258780),(852,3416379),(867,3416411),(869,27985199186),(870,210015244394575),(895,7527140881267734954138),(902,3416427),(905,218259165700130),(908,208915598319661),(911,3481969),(920,563016481458847800),(1043,14363033721),(1046,1753209),(1047,117111143178393),(1053,215509513912350),(1058,210015244632123),(1062,3383607),(1070,1589435),(1080,3481959),(1082,544968544019193876),(1096,1085496718316355754),(1105,1144046259633258559),(1111,208915598368813),(1115,3383679),(1126,15705358435),(1128,3416445),(1129,139104395894977),(1137,1603350194404778020),(1138,25569468472),(1142,3449209),(1145,3416421),(1146,572023680512278584),(1147,3416373),(1165,72844901930781155104465056),(1182,1085495069049020623),(1229,139654890127590),(1239,563016480049299512),(1240,563016481123303480),(1263,1657393389933281360),(1289,1414200106009714714),(1301,1736856),(1304,1736825),(1305,170431751847983),(1307,132507057873052),(1341,27985240146),(1355,38386272807148185243189276),(1416,3431499767861029085228),(1429,229263879749714),(1431,26106159122),(1434,544994935116832809),(1441,7018411948854286449054533474811925),(1442,229256563843149),(1443,14021128846211247677481),(1459,1720444882751307807),(1473,1711473423597674604),(1490,120960574726297),(1501,11806407135271785529389),(1517,1148557007965921461),(1571,959366237238042777),(1584,1071983719337189542),(1598,563016481458626613),(1603,3431499767861364490268),(1626,139652339056761),(1638,1135006073419169829),(1649,15906537669),(1663,139651869827258),(1666,70426865783568316243320980),(1670,114855848934613173391769659),(1706,1711473419906588731),(1730,1753240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x194067801f1455 0x2f6c01d8011004a 0x8c00280010c5e 0x1bfa000c0070036) (w 0x28c4003401b80a2 0x1400088d3003f 0x1602180488003 0x21d2011c0011009)) (q (w 0x9616789af0182 0x277a014c58100f9 0xc4c41d80770d9a 0x3a400c403581d2) (w 0x12a40f14019861a 0x5242f7883b0e26 0x4dc0b483670a1a 0x213445b87350cbe))) (q (q (w 0x19a433385310e5a 0x150433686af041a 0x177439788d10ace 0x1043bf80378a86) (w 0x1cb445b884d0046 0x1e5c27083330bba 0x15cc219861a8077 0xfe18585450cca)) (q (w 0x23dc01f82c50475 0x177439688b70e5e 0x1a240168650807f 0x13342658b4308ce) (w 0xedc26d823f0bb2 0x4e00983bd077e 0x43e583771775 0x1b1c3308013007e)))) (q (q (q (w 0x1cdc14788f311ee 0x1f2c2ee80310e5e 0x401d8797199a 0x1ddc02080368027) (w 0x1774396884d116e 0x13842ee88ed04da 0x4e3cb803b0026 0xb4254846911e9)) (q (w 0x2cbc286823f1076 0x4dc59a81d50bb2 0x1cd432f86c711ee 0x199c396884d116e) (w 0x120c46887190cca 0x26c424285dd0e5e 0x1e5c00980230efe 0x142c0f14013900e))) (q (q (w 0xb6396840d094e 0xc6294807f01b9 0x1ffc2c085a510b9 0x20b401881cf03ea) (w 0x1cbc468801f0832 0x4c400822309f6 0x2f201bc0230f2e 0x147a01dc7c71146)) (q (w 0x14a42c085cd07d2 0x13ec00b8b830012 0x23b446880370076 0x8c00987970e5e) (w 0x4e40385dd0002 0x1eb201bcb470efd 0xee29480dd0052 0x28dc18c819f0035))))) (q (q (q (q (w 0x6e01480390a92 0x17cc01b82cf0915 0x23cc46887190053 0x10642ee89b10e5e) (w 0x4c3cb80230076 0xde40080b3003e 0x7d40e7801b0ffd 0x26c4397847d11a2)) (q (w 0xc400f84190bba 0x200427d8223105a 0xdc00987970046 0x1142c6800a8037) (w 0xc0e8806f070a 0x4c00b84fb105a 0x200400080370036 0x14f424189b08017))) (q (q (w 0x19ac33380348027 0x234438f88b7109a 0x121439787350e5a 0x8c39885dd0026) (w 0x1cc200bc00b0f2e 0x7c20c85370052 0x234433588f3002e 0x2c01185dd0e5e)) (q (w 0x1434010401b8f2e 0x16dc2b7856d009a 0x31f40b18c8713be 0x17cc167866b0a6e) (w 0x234438f88b7109a 0x177439787350e5a 0x6c20c85370e62 0x1e5c00580170046)))) (q (q (q (w 0xf742bf400b803e 0x19b438b8a330c9e 0x5c14b85b0802f 0x2e0058806802f) (w 0x374004803d039d 0x1cbc4688801001e 0x26011800b0bba 0x13cc2d2816702b9)) (q (w 0x2cd4597802b002a 0x58c00b401b8efe 0x1ffc2c982330036 0x159c0fa8665039e) (w 0x31f429b80130cd6 0x234438f884d0046 0x177439787350e5a 0x7c20c80090b5a))) (q (q (w 0x1e5c008860d09c2 0x2a5c5b340098016 0x131c1f18b4508d6 0xbfa005c8d1115e) (w 0x21c4397800b0582 0x177439688b70e6a 0x17cc0db84d88017 0x1b458840138a86)) (q (w 0x17cc1dd81310186 0x14dc3988a7b11c6 0x1cbc468871911e6 0x1ff200bc4c70bba) (w 0x1434125401b8012 0x2344009884d004a 0x22dc39784c711e6 0x177439a88710e5a)))))) (q (q (q (q (q (w 0x8c00d8797100e 0x20140fa87fe8037 0x7c20c85dd0e5e 0x400d800f0f2e) (w 0x106400b88008037 0x201400d8797003e 0x2600487fd0002 0x85200bc0011335)) (q (w 0x4034401b8002 0x2603a80088003 0x1a00fc31116cd 0x8611c80098012) (w 0x2e9402a8057005d 0x284a012c00900b2 0x17cc1df848b0172 0x234445786a9135e))) (q (q (w 0x92a014c5dd0e5e 0x22dc39a887101d2 0x2344457872d109a 0xb043fe85dd0e5e) (w 0xa640384190052 0xa4403800b0ff9 0xca2005c0230f5a 0xa6398853708fa)) (q (w 0xb42005c00b1461 0x2caa009c0210026 0x19a4015c8f30122 0xd0c17d8013057e) (w 0x234442685f30562 0x1cb4241848511e6 0x442ee89b10e5e 0xccc00788cd01ba)))) (q (q (q (w 0x88c13b800b0c6a 0x4bc3c140318012 0x31c20a845b0a2a 0x1c3447982910d96) (w 0x4c15f86690056 0x23cc468884d0be6 0x1cbc3968483090a 0x4401885dd1362)) (q (w 0x2c00788cd01ba 0x1722009c7fd0666 0x4c2ee872f11a2 0x4e011800b001e) (w 0x11f42fd84310035 0x1645d2882f011e 0x3554400401b8012 0x6c416402b8f5a))) (q (q (w 0x1cbc468802b04f2 0x2400580130bba 0x2002005c0231462 0x1cbc47987fd0052) (w 0x2c51580130bba 0x4e472802a8017 0x22005c00b0045 0x6244484029974a)) (q (w 0x31842d2804309f6 0xc6004858103ae 0x160427d85a503ad 0xc400540358012) (w 0x2404081d68063 0x16c02a8426806f 0x242c08037146e 0xc60058031104e))))) (q (q (q (q (w 0xe6004802500b9 0x44013803306e1 0x2c018803903ae 0x5415240278012) (w 0x2c0188027002b 0x2e9402e40278012 0x75a01cc0090067 0x11f401c8ce3000a)) (q (w 0x234401385290be2 0x2400585dd0e5e 0xb444228806800b 0x14fc2f983b90186) (w 0x21c398853713be 0x1cbc46880370abe 0x1cb445b87350e3e 0xccc00880310bba))) (q (q (w 0x14c41340118042 0x2400880050016 0xac40068d848043 0x14a400280210be6) (w 0x177439788d10022 0xac00288270012 0xc42ee872f11a2 0xa7c1e08400800b)) (q (w 0x3627d8223127a 0x14840eb818918c1 0x342c080118012 0xb9c001400d8016) (w 0x2c0068a3700a6 0x364168a310012 0x201c3d6830f0031 0x14284800b09c2)))) (q (q (q (w 0x1774396884d116e 0x6400d805c8033 0x342ee872f11a2 0x28c4004800b04ee) (w 0x6400680148033 0x3641680090016 0x160416d85290021 0x1cbc468800b006a)) (q (w 0x3612008c00d0bba 0x343200ac47d0052 0x1cbc46889b1005a 0x177439688b7003e) (w 0x2c2708447002a 0x3400280110b5a 0x209c008800f196a 0x1600680130022))) (q (q (w 0x2423e80330015 0x1406e89b1105a 0x19a002c0231462 0x311c21b891b19fe) (w 0xb940eb800106aa 0x164417808f079e 0x94c0018025174a 0x9940048a31000a)) (q (w 0x99c3b24001800a 0x6000882c8017 0x4006c01d0009 0x43c6824001802e) (w 0xb9401783830116 0x23c1e781d7057a 0x2402c8ba5105e 0x400282531462))))))) (q (q (w 0x12000c82d0006 0x34000800384ca 0x5dc18f83408003 0x8ac087804706a2) (w 0x75c172802f06aa 0x94c5d2882f079e 0x2402c8001000a 0x2c0024001905a)) (w 0x340018a310002 0x38009045a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h89 h91 h100 h105 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4069 u48 48) u91 91) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4143 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1172,(R (R (R Z2059 u72 72) u100 100) u112 112),Z3204⟩,⟨(R u44 Z545 44),Z1417,Z2336,Z3417⟩,⟨Z735,Z1538,(R (R Z2694 u100 100) u114 114),Z3784⟩,⟨Z998,Z1784,Z2833,Z4042⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4165,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1204,(R Z2142 u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z602 u5 5),(R u89 Z1459 89),(R Z2379 u112 112),Z3519⟩,⟨(R u65 Z824 65),Z1570,(R (R Z2748 u113 113) u125 125),Z3830⟩,⟨Z1048,Z1889,Z2853,Z4061⟩⟩,⟨⟨(R u89 (R u65 Z411 65) 89),(R (R Z1294 u25 25) u58 58),(R u44 (R u36 Z2225 36) 44),(R Z3313 u112 112)⟩,⟨(R u6 Z651 6),Z1491,(R Z2431 u112 112),Z3577⟩,⟨(R (R Z894 u66 66) u114 114),Z1634,(R u50 Z2770 50),Z3875⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),Z2896,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨(R Z472 u66 66),(R u27 Z1382 27),(R Z2297 u61 61),Z3339⟩,⟨(R u7 Z697 7),Z1516,Z2594,Z3670⟩,⟨(R (R Z950 u67 67) u91 91),(R u50 Z1701 50),Z2807,Z4022⟩,⟨(R u7 Z1129 7),(R u7 Z1974 7),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4153,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1184 u8 8),(R u57 Z2072 57),(R Z3208 u125 125)⟩,⟨Z565,Z1421,Z2348,Z3445⟩,⟨Z766,Z1543,Z2700,Z3792⟩,⟨Z1003,(R (R Z1795 u67 67) u100 100),Z2837,Z4046⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1213 u72 72),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z622,(R u89 Z1466 89),Z2396,Z3539⟩,⟨(R u89 (R u65 Z835 65) 89),(R Z1582 u91 91),Z2753,Z3839⟩,⟨Z1057,(R Z1900 u69 69),Z2857,Z4080⟩⟩,⟨⟨Z437,(R u27 (R Z1343 u25 25) 27),(R u44 (R u36 Z2232 36) 44),Z3317⟩,⟨(R u70 Z667 70),Z1496,(R u57 (R u50 Z2493 50) 57),Z3593⟩,⟨(R u27 Z900 27),Z1639,Z2782,Z3880⟩,⟨(R u70 Z1100 70),(R u70 Z1944 70),Z2902,Z4099⟩⟩,⟨⟨(R u27 Z490 27),Z1386,(R Z2302 u61 61),Z3375⟩,⟨(R u7 Z704 7),Z1520,Z2626,Z3733⟩,⟨(R Z973 u52 52),Z1724,Z2812,Z4027⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),(R (R Z3103 u108 108) u123 123),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4157,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1190,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z577 u108 108),Z1430,Z2362,Z3486⟩,⟨(R (R Z787 u72 72) u112 112),Z1550,(R Z2721 u61 61),Z3806⟩,⟨(R Z1025 u5 5),(R u36 Z1803 36),Z2841,Z4052⟩⟩,⟨⟨(R u1 Z379 1),(R u121 (R u89 Z1252 89) 121),Z2181,Z3295⟩,⟨(R Z632 u69 69),Z1481,Z2420,Z3563⟩,⟨(R u50 Z854 50),(R Z1586 u91 91),(R u50 Z2758 50),Z3860⟩,⟨(R u6 Z1069 6),(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64),Z4085⟩⟩,⟨⟨Z451,(R (R u27 Z1347 27) u59 59),(R u44 Z2239 44),Z3321⟩,⟨(R u70 Z676 70),Z1502,(R u57 Z2502 57),Z3610⟩,⟨(R u27 Z913 27),(R u1 Z1653 1),Z2793,Z3884⟩,⟨(R u7 Z1113 7),(R u70 Z1950 70),Z2908,Z4114⟩⟩,⟨⟨Z507,Z1390,Z2317,Z3382⟩,⟨(R u71 Z720 71),Z1526,(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨Z981,(R (R (R Z1745 u66 66) u100 100) u114 114),Z2817,Z4031⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4132 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4161,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,Z2117,Z3245⟩,⟨Z583,(R (R Z1454 u25 25) u61 61),Z2374,Z3505⟩,⟨(R u1 Z804 1),Z1562,Z2730,Z3826⟩,⟨Z1037,(R Z1874 u5 5),Z2846,Z4057⟩⟩,⟨⟨(R u65 Z399 65),Z1269,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3303⟩,⟨(R u6 Z642 6),Z1486,Z2425,Z3570⟩,⟨(R u50 Z863 50),(R Z1610 u64 64),(R u50 Z2765 50),Z3866⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),Z2886,Z4089⟩⟩,⟨⟨Z463,(R u27 Z1378 27),Z2280,Z3328⟩,⟨(R u7 Z688 7),Z1511,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3616⟩,⟨Z931,(R u65 Z1679 65),(R Z2802 u114 114),Z4016⟩,⟨(R u7 Z1122 7),(R u7 Z1965 7),(R u57 Z2926 57),Z4119⟩⟩,⟨⟨Z527,Z1413,(R (R Z2327 u105 105) u125 125),Z3388⟩,⟨(R u71 Z727 71),Z1533,Z2678,Z3776⟩,⟨Z990,(R u36 Z1754 36),Z2824,Z4037⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),(R (R Z3183 u58 58) u61 61),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4144 u48 48) u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1174,(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z554,Z1418,Z2337,Z3425⟩,⟨Z745,(R u27 Z1539 27),(R (R Z2696 u100 100) u114 114),Z3786⟩,⟨Z1000,Z1786,Z2834,Z4043⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,Z2161,(R (R Z3259 u123 123) u125 125)⟩,⟨Z610,(R u89 Z1460 89),(R Z2381 u112 112),Z3521⟩,⟨(R u89 (R u65 Z826 65) 89),Z1575,(R Z2750 u125 125),Z3833⟩,⟨(R Z1051 u69 69),Z1890,Z2854,Z4062⟩⟩,⟨⟨Z421,(R u89 Z1298 89),(R u44 Z2226 44),(R Z3314 u112 112)⟩,⟨(R u6 Z653 6),Z1492,(R Z2432 u112 112),Z3579⟩,⟨(R (R Z895 u66 66) u114 114),Z1635,(R u50 Z2771 50),Z3876⟩,⟨(R u70 Z1093 70),(R u70 Z1938 70),Z2897,Z4096⟩⟩,⟨⟨Z474,(R u27 Z1383 27),(R Z2299 u61 61),Z3341⟩,⟨(R u7 Z700 7),Z1517,(R (R Z2615 u52 52) u59 59),Z3706⟩,⟨Z951,(R u50 (R u36 Z1705 36) 50),Z2808,Z4023⟩,⟨(R u7 Z1130 7),(R u7 Z1976 7),(R (R Z3100 u122 122) u123 123),(R (R Z4124 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4154,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1186 u8 8),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨Z574,(R Z1422 u91 91),(R Z2351 u48 48),Z3446⟩,⟨Z768,Z1544,Z2703,Z3801⟩,⟨Z1004,(R (R Z1797 u67 67) u100 100),Z2838,Z4047⟩⟩,⟨⟨Z368,(R Z1214 u72 72),(R (R Z2168 u105 105) u122 122),Z3291⟩,⟨Z625,Z1468,Z2398,Z3546⟩,⟨Z845,(R Z1583 u91 91),(R u50 Z2754 50),Z3854⟩,⟨(R u6 Z1063 6),(R Z1901 u69 69),Z2858,Z4081⟩⟩,⟨⟨Z440,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u44 Z2233 44),Z3318⟩,⟨(R u70 Z668 70),Z1497,(R u57 (R u50 Z2496 50) 57),Z3596⟩,⟨(R u27 Z903 27),Z1640,Z2783,Z3881⟩,⟨(R u70 Z1102 70),(R u70 Z1946 70),Z2903,Z4100⟩⟩,⟨⟨(R u27 Z493 27),Z1387,Z2304,Z3376⟩,⟨(R u7 Z706 7),Z1522,Z2627,Z3735⟩,⟨(R Z975 u52 52),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2813,Z4028⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),(R (R Z3104 u108 108) u122 122),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4158,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1191,(R u57 Z2081 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z578 u108 108),(R (R Z1450 u25 25) u61 61),Z2363,Z3488⟩,⟨(R (R Z789 u72 72) u112 112),(R u27 Z1552 27),(R Z2722 u61 61),Z3817⟩,⟨(R Z1027 u5 5),(R u44 (R u36 Z1804 36) 44),Z2843,Z4053⟩⟩,⟨⟨(R u1 Z383 1),(R u121 (R u89 Z1260 89) 121),Z2183,Z3297⟩,⟨(R u6 Z635 6),Z1482,Z2421,Z3564⟩,⟨Z856,Z1587,(R u50 Z2759 50),Z3861⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),(R Z2883 u64 64),Z4086⟩⟩,⟨⟨Z457,Z1375,(R u44 (R u36 Z2243 36) 44),Z3323⟩,⟨(R u70 Z677 70),Z1505,(R u57 Z2505 57),Z3613⟩,⟨(R u27 Z916 27),(R u1 Z1659 1),Z2794,Z3885⟩,⟨(R u7 Z1116 7),(R u70 Z1951 70),Z2909,(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1392,(R (R Z2323 u105 105) u125 125),Z3384⟩,⟨(R u71 Z721 71),Z1528,(R (R Z2642 u113 113) u123 123),Z3757⟩,⟨Z982,Z1746,Z2820,Z4032⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4162,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1198,(R u44 Z2119 44),Z3246⟩,⟨Z590,(R u89 Z1455 89),(R Z2376 u112 112),Z3508⟩,⟨(R u1 Z808 1),Z1563,Z2736,Z3827⟩,⟨Z1039,Z1883,Z2847,Z4058⟩⟩,⟨⟨(R u89 (R u65 Z402 65) 89),(R (R Z1291 u25 25) u58 58),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3305⟩,⟨(R u6 Z647 6),Z1487,Z2427,Z3572⟩,⟨(R Z866 u2 2),(R Z1612 u64 64),(R u50 Z2766 50),Z3868⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2890,Z4091⟩⟩,⟨⟨Z466,(R u27 Z1379 27),Z2281,Z3331⟩,⟨(R u7 Z691 7),Z1512,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3619⟩,⟨Z937,(R (R Z1687 u105 105) u113 113),(R Z2804 u114 114),Z4018⟩,⟨(R u7 Z1124 7),(R u7 Z1967 7),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4120⟩⟩,⟨⟨Z528,Z1414,(R (R Z2328 u105 105) u125 125),Z3390⟩,⟨(R u71 Z729 71),Z1534,Z2680,Z3778⟩,⟨Z992,Z1760,Z2829,Z4038⟩,⟨Z1158,(R u71 Z2004 71),(R (R Z3184 u58 58) u64 64),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4145 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1178,(R u57 Z2067 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z556,Z1419,Z2339,Z3441⟩,⟨Z751,(R u27 Z1540 27),(R (R Z2697 u100 100) u114 114),Z3787⟩,⟨Z1001,Z1789,Z2835,Z4044⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u72 72),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z616,Z1462,Z2382,Z3524⟩,⟨(R u65 Z830 65),Z1576,(R (R Z2751 u113 113) u125 125),Z3835⟩,⟨(R Z1053 u69 69),Z1892,Z2855,Z4077⟩⟩,⟨⟨Z424,(R u89 Z1303 89),(R u44 Z2227 44),(R Z3315 u112 112)⟩,⟨(R u70 Z661 70),Z1493,(R Z2433 u112 112),Z3589⟩,⟨(R (R Z896 u66 66) u114 114),Z1636,Z2777,Z3877⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),Z2898,Z4097⟩⟩,⟨⟨(R u27 Z480 27),(R u27 Z1384 27),(R Z2300 u61 61),Z3372⟩,⟨(R u7 Z701 7),Z1518,(R (R Z2616 u52 52) u59 59),Z3710⟩,⟨Z952,(R u50 (R u36 Z1707 36) 50),Z2810,(R (R Z4024 u48 48) u112 112)⟩,⟨Z1132,(R u7 Z1977 7),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4155,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1187 u8 8),(R u57 Z2076 57),Z3211⟩,⟨(R Z575 u108 108),(R Z1425 u91 91),Z2360,Z3469⟩,⟨Z771,(R u27 Z1547 27),Z2707,Z3803⟩,⟨Z1019,(R u36 Z1800 36),Z2839,Z4049⟩⟩,⟨⟨(R u1 Z373 1),(R u121 (R u89 Z1249 89) 121),(R (R Z2169 u108 108) u122 122),Z3292⟩,⟨(R Z627 u69 69),(R u89 Z1471 89),(R Z2404 u48 48),Z3547⟩,⟨Z847,Z1584,Z2755,Z3858⟩,⟨(R u6 Z1065 6),(R Z1902 u69 69),Z2859,(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R Z443 u2 2),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u44 (R u36 Z2237 36) 44),Z3319⟩,⟨(R u70 Z670 70),Z1499,(R u57 (R u50 Z2497 50) 57),Z3598⟩,⟨Z905,(R u1 Z1647 1),Z2787,Z3882⟩,⟨(R u70 Z1103 70),(R u70 Z1947 70),Z2906,Z4101⟩⟩,⟨⟨(R Z496 u3 3),Z1388,Z2306,Z3378⟩,⟨(R u71 Z714 71),Z1523,Z2630,Z3739⟩,⟨(R Z976 u52 52),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2814,Z4029⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z3158,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4159,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1193,(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z579 u108 108),(R (R Z1451 u25 25) u61 61),Z2365,Z3491⟩,⟨(R u1 Z795 1),(R u27 Z1553 27),(R Z2725 u61 61),Z3823⟩,⟨Z1032,(R u44 (R u36 Z1810 36) 44),Z2844,Z4054⟩⟩,⟨⟨(R u1 Z386 1),(R u121 (R u89 Z1261 89) 121),(R Z2196 u59 59),Z3299⟩,⟨(R u6 Z638 6),Z1484,Z2422,Z3566⟩,⟨(R u50 Z858 50),Z1589,(R u50 Z2760 50),Z3862⟩,⟨(R u6 Z1073 6),(R u6 Z1914 6),(R (R Z2884 u52 52) u64 64),Z4087⟩⟩,⟨⟨Z459,(R u27 Z1376 27),Z2276,Z3325⟩,⟨(R u70 Z679 70),Z1509,(R u50 Z2548 50),Z3614⟩,⟨(R Z921 u3 3),(R u65 Z1670 65),(R Z2800 u114 114),Z3886⟩,⟨(R u7 Z1118 7),Z1952,Z2910,Z4117⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1393,(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨(R u71 Z723 71),Z1529,(R (R Z2644 u113 113) u123 123),Z3763⟩,⟨Z987,(R u36 Z1749 36),Z2821,Z4034⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4163,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1200,Z2124,Z3247⟩,⟨Z599,Z1456,(R Z2377 u112 112),Z3512⟩,⟨(R u1 Z811 1),Z1564,Z2742,Z3828⟩,⟨Z1043,Z1884,Z2849,Z4059⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1292 u25 25) u58 58),(R (R Z2221 u108 108) u123 123),Z3308⟩,⟨(R u6 Z648 6),Z1488,(R Z2429 u112 112),Z3574⟩,⟨Z873,Z1617,Z2767,Z3873⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),Z2892,Z4092⟩⟩,⟨⟨(R Z468 u66 66),(R u27 Z1380 27),Z2283,Z3333⟩,⟨(R u7 Z694 7),Z1513,(R (R u50 Z2566 50) u58 58),Z3620⟩,⟨(R (R Z945 u67 67) u91 91),Z1693,(R Z2805 u114 114),Z4019⟩,⟨(R u7 Z1126 7),(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4121⟩⟩,⟨⟨(R u44 Z531 44),Z1415,Z2329,Z3412⟩,⟨(R u71 Z730 71),(R u27 Z1535 27),Z2682,Z3780⟩,⟨Z993,Z1763,Z2830,Z4039⟩,⟨Z1163,Z2005,Z3198,(R (R Z4141 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1181,(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z564,Z1420,Z2346,Z3443⟩,⟨(R (R Z761 u8 8) u48 48),(R u27 Z1541 27),(R (R Z2699 u100 100) u114 114),Z3789⟩,⟨Z1002,(R (R Z1794 u67 67) u100 100),Z2836,Z4045⟩⟩,⟨⟨(R u71 Z313 71),(R Z1212 u72 72),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z3262 u123 123)⟩,⟨Z619,(R u89 Z1465 89),Z2394,Z3525⟩,⟨(R u89 (R u65 Z832 65) 89),(R Z1581 u91 91),(R (R Z2752 u113 113) u125 125),Z3837⟩,⟨(R Z1056 u69 69),Z1895,Z2856,Z4079⟩⟩,⟨⟨Z431,(R Z1321 u122 122),(R u44 (R u36 Z2231 36) 44),(R Z3316 u112 112)⟩,⟨(R u70 Z664 70),Z1494,(R u57 (R u50 Z2490 50) 57),Z3591⟩,⟨Z898,Z1637,Z2781,Z3879⟩,⟨(R u70 Z1099 70),(R u70 Z1941 70),Z2899,Z4098⟩⟩,⟨⟨(R u27 Z484 27),(R u27 Z1385 27),(R Z2301 u61 61),Z3373⟩,⟨(R u7 Z703 7),Z1519,(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨Z962,(R u50 Z1710 50),Z2811,Z4026⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4156,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1189 u8 8),(R u57 Z2078 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z576 u108 108),Z1428,Z2361,Z3472⟩,⟨Z777,Z1549,Z2713,Z3805⟩,⟨Z1022,(R u44 (R u36 Z1801 36) 44),Z2840,Z4050⟩⟩,⟨⟨(R u1 Z377 1),(R u121 (R u89 Z1251 89) 121),Z2170,Z3294⟩,⟨(R Z628 u69 69),(R Z1478 u125 125),Z2419,Z3550⟩,⟨(R u50 Z849 50),(R Z1585 u91 91),Z2757,Z3859⟩,⟨(R u6 Z1067 6),Z1905,(R (R Z2880 u52 52) u64 64),Z4084⟩⟩,⟨⟨Z450,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u44 (R u36 Z2238 36) 44),Z3320⟩,⟨(R u70 Z674 70),Z1500,(R u57 Z2499 57),Z3602⟩,⟨(R u27 Z907 27),(R u1 Z1649 1),Z2788,Z3883⟩,⟨Z1105,(R u70 Z1949 70),Z2907,Z4113⟩⟩,⟨⟨Z504,Z1389,Z2311,Z3380⟩,⟨(R u71 Z717 71),Z1525,Z2639,Z3746⟩,⟨Z978,(R (R Z1744 u66 66) u114 114),Z2815,Z4030⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z3178,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4160,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1194,Z2086,(R (R Z3237 u59 59) u61 61)⟩,⟨Z580,(R (R Z1453 u25 25) u61 61),Z2372,Z3495⟩,⟨(R u1 Z798 1),Z1558,Z2729,Z3824⟩,⟨Z1034,Z1852,Z2845,(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z396 65),(R (R u89 Z1263 89) u91 91),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3301⟩,⟨(R u6 Z641 6),Z1485,Z2424,Z3568⟩,⟨(R u50 Z860 50),(R Z1609 u64 64),(R u50 Z2764 50),Z3864⟩,⟨(R u6 Z1074 6),(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64),Z4088⟩⟩,⟨⟨Z460,(R u27 Z1377 27),Z2278,Z3327⟩,⟨Z682,Z1510,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3615⟩,⟨Z928,(R u65 Z1673 65),(R Z2801 u114 114),Z4015⟩,⟨(R u7 Z1120 7),(R u7 Z1962 7),Z2911,Z4118⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1412,(R Z2326 u125 125),Z3386⟩,⟨(R u71 Z726 71),Z1530,(R (R Z2646 u113 113) u123 123),Z3775⟩,⟨Z989,(R u36 Z1752 36),Z2823,Z4035⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),(R (R Z3182 u61 61) u64 64),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4164,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,Z2126,Z3257⟩,⟨(R Z601 u5 5),Z1457,(R Z2378 u112 112),Z3515⟩,⟨(R Z814 u25 25),Z1569,(R (R Z2747 u113 113) u125 125),Z3829⟩,⟨Z1045,Z1886,Z2850,Z4060⟩⟩,⟨⟨(R u89 (R u65 Z408 65) 89),(R (R Z1293 u25 25) u58 58),(R (R Z2222 u105 105) u123 123),(R Z3311 u112 112)⟩,⟨(R u6 Z650 6),Z1490,(R Z2430 u112 112),Z3575⟩,⟨Z882,Z1629,Z2768,Z3874⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),Z2894,Z4093⟩⟩,⟨⟨(R Z469 u66 66),(R u27 Z1381 27),Z2287,Z3335⟩,⟨(R u7 Z695 7),Z1514,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3668⟩,⟨(R (R Z948 u67 67) u91 91),(R u50 (R u36 Z1696 36) 50),Z2806,Z4021⟩,⟨(R u7 Z1127 7),(R u7 Z1971 7),Z3096,Z4122⟩⟩,⟨⟨(R u44 Z543 44),Z1416,Z2335,Z3415⟩,⟨(R u71 Z732 71),Z1536,Z2691,Z3783⟩,⟨Z996,Z1783,Z2832,(R (R Z4040 u48 48) u112 112)⟩,⟨Z1168,(R u36 Z2023 36),Z3200,(R (R Z4142 u48 48) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
