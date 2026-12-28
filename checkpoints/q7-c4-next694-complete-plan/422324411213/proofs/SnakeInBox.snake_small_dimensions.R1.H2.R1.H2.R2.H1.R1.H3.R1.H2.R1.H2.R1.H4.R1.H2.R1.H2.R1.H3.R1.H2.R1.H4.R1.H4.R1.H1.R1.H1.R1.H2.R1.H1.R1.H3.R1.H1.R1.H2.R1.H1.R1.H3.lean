import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1857160 : Store4 := (node (node (node (node (node (lf 155655) (lf 837769598262853778) (lf 139652943790238) (lf 3424615)) (node (lf 1450129) (lf 139100906021037) (lf 68727060930605) (lf 10200743943)) (node (lf 10537361557) (lf 129207314784459) (lf 15168323762) (lf 11274993704)) (node (lf 102816082665643) (lf 120960574849172) (lf 3178773) (lf 138553095848026))) (node (node (lf 73733) (lf 31339772813353) (lf 15504007331) (lf 3252619)) (node (lf 1220629) (lf 17114325151) (lf 69826572574799) (lf 16107044871)) (node (lf 10671579287) (lf 15906611405) (lf 139104127525053) (lf 16107044916)) (node (lf 11879686315) (lf 1794139) (lf 3162411) (lf 139654889193596))) (node (node (lf 79791760533807327459983364) (lf 1531963) (lf 1044962122311188646) (lf 3383707)) (node (lf 711652314142883974) (lf 4765294659) (lf 140203773485231) (lf 1187912)) (node (lf 15235113123) (lf 7583965261) (lf 141304359002361) (lf 126456320278586)) (node (lf 7449600047) (lf 990912328639266970) (lf 3391803) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 855787295844221082) (lf 129207851638955) (lf 1089608)) (node (lf 102814874558611) (lf 116561924366468) (lf 141303419363565) (lf 102264782405656)) (node (lf 127005875364007) (lf 14295916739) (lf 3482023) (lf 128657088397396)) (node (lf 97318524526761) (lf 139103053766813) (lf 3424599) (lf 97318524526761)))) (node (node (node (lf 548899) (lf 11363464594523139899412) (lf 778321) (lf 3391851)) (node (lf 1812111379) (lf 1564735) (lf 132507057873069) (lf 425991)) (node (lf 12684894365) (lf 129207314768067) (lf 17181909224) (lf 131952670539816)) (node (lf 102816082649251) (lf 712777) (lf 3277079) (lf 136354877866086))) (node (node (lf 1122437) (lf 31339638497305) (lf 7315677221) (lf 3449251)) (node (lf 46732801155093) (lf 140200551866527) (lf 69826438291535) (lf 16912539772)) (node (lf 14966579351) (lf 6375989319) (lf 139104060407996) (lf 102266795671606)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3211569) (lf 12685025453))) (node (node (lf 368669) (lf 11584825526706189451290) (lf 136904835915945) (lf 3506559)) (node (lf 1253401) (lf 13624713411) (lf 9372026984762366017710) (lf 1187926)) (node (lf 3557105701) (lf 114912791199888) (lf 17249050873) (lf 138550948364346)) (node (lf 16040468655) (lf 8389369947) (lf 3277119) (lf 16040468655))) (node (node (lf 1433735) (lf 1548349) (lf 1062978719843958954) (lf 1089622)) (node (lf 120409073901723) (lf 113263053914246) (lf 141303419347177) (lf 119856968712216)) (node (lf 10920724719606218145828) (lf 1744981) (lf 3227913) (lf 139652204838996)) (node (lf 8855234388183685070992) (lf 1135028616360984732) (lf 3391835) (lf 8855234388183685070992)))) (node (node (node (lf 1597573) (lf 11437233557518980268054) (lf 876643) (lf 3408241)) (node (lf 10134659219) (lf 11732412989545260630046) (lf 139104396091565) (lf 1105992)) (node (lf 14832607389) (lf 7315628109) (lf 140754200363192) (lf 12214255668)) (node (lf 1053937981860438178) (lf 696393) (lf 3277083) (lf 136355146301546))) (node (node (lf 73735) (lf 12416639145) (lf 195719646969892) (lf 3375485)) (node (lf 117108525670547) (lf 12685090977) (lf 132507192090799) (lf 11274616849)) (node (lf 10805829785) (lf 16040730831) (lf 210015244632126) (lf 126456051843126)) (node (lf 8707709976289488486564) (lf 122610379350227) (lf 3473717) (lf 8707709976289488486564))) (node (node (lf 1286277) (lf 103916399648939) (lf 1925227) (lf 10200743941)) (node (lf 101715094462613) (lf 5704818755) (lf 1974385) (lf 16643981329)) (node (lf 1368103) (lf 5704933395) (lf 3187075) (lf 14630469704)) (node (lf 12819226791) (lf 8389369941) (lf 3227975) (lf 12819226791))) (node (node (lf 1695919) (lf 68723570860077) (lf 68727060930667) (lf 15704563818)) (node (lf 1286173) (lf 1663051) (lf 9445818464107209818288) (lf 136349643374616)) (node (lf 128104447402149) (lf 6241820741) (lf 3260685) (lf 16107044950)) (node (lf 3557187619) (lf 8523604055) (lf 3514795) (lf 3557187619)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 6913024035) (lf 3359091)) (node (lf 12013723795) (lf 17114325179) (lf 1957999) (lf 1106006)) (node (lf 6375858207) (lf 15906480331) (lf 208915598770236) (lf 704564)) (node (lf 4094042157) (lf 598041) (lf 3227943) (lf 138554572243056))) (node (node (lf 1122439) (lf 12416524441) (lf 1612349146651181094) (lf 3473789)) (node (lf 30238650343447) (lf 1153025970829459616) (lf 140203773485287) (lf 12214255633)) (node (lf 15235063971) (lf 16040714439) (lf 140754603065566) (lf 139650191573046)) (node (lf 4228243499) (lf 122610245001371) (lf 3424567) (lf 4228243499))) (node (node (lf 1679533) (lf 105015911276699) (lf 131407546245323) (lf 425989)) (node (lf 50031738724379) (lf 117111747289283) (lf 13577312605488510795824) (lf 17046839422)) (node (lf 56628540153895) (lf 6107586627) (lf 3260675) (lf 16643981384)) (node (lf 1450033) (lf 121510733455565) (lf 3342673) (lf 1450033))) (node (node (lf 401425) (lf 11658900734477227884572) (lf 68726792478797) (lf 16644087928)) (node (lf 4093878293) (lf 12175328513094859710530) (lf 203416228479026) (lf 100066832859176)) (node (lf 8560118009301034123400) (lf 120960574963908) (lf 3244303) (lf 126458467762266)) (node (lf 12282388643) (lf 140202699612367) (lf 3457381) (lf 12282388643))))) (node (node (node (node (lf 286727) (lf 11363464596172608782372) (lf 139652943691934) (lf 3457383)) (node (lf 1712273) (lf 139100906021021) (lf 8389500973) (lf 10201653272)) (node (lf 12684861595) (lf 120410416439491) (lf 2039929) (lf 119858042454056)) (node (lf 129204361732267) (lf 6376054855) (lf 3195157) (lf 139652607492186))) (node (node (lf 172037) (lf 31339772813337) (lf 15772442819) (lf 3375481)) (node (lf 29138736029715) (lf 105015911309487) (lf 69826572574767) (lf 16107233392)) (node (lf 12819095707) (lf 7449747535) (lf 140754468831452) (lf 16643981364)) (node (lf 12684992683) (lf 52233044189259) (lf 3195179) (lf 12684992683))) (node (node (lf 684626317392527492) (lf 34638576115739) (lf 1071983720075411622) (lf 3408255)) (node (lf 819738705199775878) (lf 5033730115) (lf 140203773452495) (lf 14227767313)) (node (lf 29139809902627) (lf 7583965257) (lf 141304358969585) (lf 128655343566906)) (node (lf 11879702699) (lf 999919527894007962) (lf 3440955) (lf 11879702699))) (node (node (lf 1302673) (lf 855787295844155546) (lf 1071986469458690250) (lf 14227767301)) (node (lf 120409073885339) (lf 56630687899719) (lf 132507192107185) (lf 10201137176)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 3547567) (lf 131955623329876)) (node (lf 11879702697) (lf 139103053717709) (lf 3178841) (lf 11879702697)))) (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 1585318752055590944) (lf 3457387)) (node (lf 5570207763) (lf 69823216705591) (lf 139104127639757) (lf 1105972)) (node (lf 14832378013) (lf 981897982156300482) (lf 140754200363192) (lf 136350717116456)) (node (lf 129205167055019) (lf 991319) (lf 3162395) (lf 138553901154406))) (node (node (lf 1220741) (lf 66524279119913) (lf 6644342821) (lf 3506553)) (node (lf 46732801187861) (lf 9371806279240076607646) (lf 132507192090855) (lf 17046757502)) (node (lf 14966841503) (lf 7449731143) (lf 2089087) (lf 12214403126)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3375413) (lf 15906250925))) (node (node (lf 630813) (lf 11584834533905444192282) (lf 136905372803241) (lf 3539327)) (node (lf 13745439023113) (lf 15235326147) (lf 8855513644349823500462) (lf 14630469649)) (node (lf 3557138469) (lf 1728595) (lf 17249050865) (lf 139650460008506)) (node (lf 11745452199) (lf 6241869853) (lf 3547567) (lf 11745452199))) (node (node (lf 1695879) (lf 33539064504365) (lf 1071985919098699946) (lf 14630469637)) (node (lf 120409073868947) (lf 126457193447558) (lf 132507057856689) (lf 126454038577176)) (node (lf 10920688686960707141640) (lf 5704933397) (lf 3178765) (lf 14630469718)) (node (lf 1466419) (lf 1826911) (lf 3490139) (lf 1466419)))) (node (node (node (lf 1204359) (lf 105015642841255) (lf 811075) (lf 3441009)) (node (lf 10403094675) (lf 12819325111) (lf 1135039063399416012) (lf 14227767303)) (node (lf 2080595991) (lf 14027432139) (lf 2072701) (lf 12482723892)) (node (lf 1053944579064422562) (lf 991317) (lf 3211553) (lf 138554169589866))) (node (node (lf 188423) (lf 16711622839) (lf 195720318058532) (lf 3391869)) (node (lf 117108525703317) (lf 17248526497) (lf 140203907735783) (lf 11275477032)) (node (lf 725166411895472272) (lf 14966972619) (lf 210015244501054) (lf 128655075131446)) (node (lf 3288719399) (lf 122610379350219) (lf 3522869) (lf 3288719399))) (node (node (lf 1679493) (lf 103916399648923) (lf 59930565173291) (lf 10201636888)) (node (lf 720660063086346376) (lf 5167980613) (lf 62129856946257) (lf 16644186232)) (node (lf 30239321546787) (lf 6107619411) (lf 3195139) (lf 15435874376)) (node (lf 16040452263) (lf 8389369933) (lf 3342663) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 68723570860061) (lf 8389501035) (lf 16107044869)) (node (lf 2214830107) (lf 58829040083011) (lf 811091) (lf 138548666662936)) (node (lf 128105521160359) (lf 5704818709) (lf 3293453) (lf 16643981398)) (node (lf 3959873587) (lf 8523604047) (lf 3375461) (lf 3959873587)))) (node (node (node (lf 1597587) (lf 855785096552431766) (lf 7181459523) (lf 3391859)) (node (lf 14161207443) (lf 12819292319) (lf 62129856929895) (lf 14630469639)) (node (lf 10805829787) (lf 14027432133) (lf 208915598639164) (lf 14630469684)) (node (lf 7315267629) (lf 991257) (lf 3424553) (lf 139654083887216))) (node (node (lf 1237127) (lf 16711622825) (lf 1612345298024710182) (lf 3506557)) (node (lf 47832447000599) (lf 1153025970829394080) (lf 131407411994831) (lf 12215001142)) (node (lf 11476983971) (lf 16040845519) (lf 140754603065534) (lf 12482838586)) (node (lf 7449468971) (lf 999920078253867210) (lf 3522871) (lf 7449468971))) (node (node (lf 918828892453732484) (lf 105015911211163) (lf 131407546245291) (lf 1089588)) (node (lf 50031738707987) (lf 112163408068740) (lf 1657386792661942320) (lf 92369177608216)) (node (lf 88859811120685952352403462) (lf 6107586579) (lf 3350935) (lf 16912449608)) (node (lf 62125695672361) (lf 139103053766869) (lf 3227987) (lf 62125695672361))) (node (node (lf 663569) (lf 12685107373) (lf 68726792478765) (lf 16912449541)) (node (lf 6241361941) (lf 120410416455883) (lf 1859795) (lf 102265856147496)) (node (lf 1400875) (lf 120960574963860) (lf 3260687) (lf 128657491050586)) (node (lf 12282388627) (lf 140202699612319) (lf 3539301) (lf 12282388627))))) (node (node (node (node (lf 286739) (lf 11363464596172608782356) (lf 778333) (lf 3539303)) (node (lf 1204243) (lf 16980091053) (lf 139104396091627) (lf 11274616839)) (node (lf 14832345243) (lf 129206509461699) (lf 25233924152) (lf 126455112319016)) (node (lf 102815948431523) (lf 12617996332616565440534) (lf 3227925) (lf 128658296356966))) (node (node (lf 303109) (lf 66524279136309) (lf 15772442787) (lf 3408249)) (node (lf 46732801122323) (lf 140200551866551) (lf 69826438324327) (lf 16643981319)) (node (lf 14966579355) (lf 5302214727) (lf 140754468831420) (lf 16912449588)) (node (lf 15906218155) (lf 51133398278171) (lf 3309867) (lf 15906218155))) (node (node (lf 756683911430455428) (lf 11584834534455804051498) (lf 136905372803303) (lf 3441023)) (node (lf 819742003801809030) (lf 6644392003) (lf 140203773452463) (lf 14228267092)) (node (lf 3557072931) (lf 101553901283135817486237712) (lf 17249067257) (lf 131953878499386)) (node (lf 11879702695) (lf 1810525) (lf 3522875) (lf 11879702695))) (node (node (lf 1695889) (lf 846779546229620890) (lf 1071986469458690218) (lf 14228168788)) (node (lf 102815008776339) (lf 98530627489893313900199942) (lf 141303419363561) (lf 116558433779736)) (node (lf 8486285992611741450374) (lf 14698569923) (lf 3383707) (lf 136353669906516)) (node (lf 11879686313) (lf 139103053717661) (lf 3277145) (lf 11879686313)))) (node (node (node (lf 1204357) (lf 11437260579666835947558) (lf 1859683) (lf 3285391)) (node (lf 1812127763) (lf 69823216705583) (lf 139104127639725) (lf 12214919222)) (node (lf 12684861589) (lf 1053955576194228418) (lf 17181909176) (lf 138549740404776)) (node (lf 129205167022243) (lf 712729) (lf 3195163) (lf 139653412798566))) (node (node (lf 1351813) (lf 66524279119897) (lf 195720318304324) (lf 3187075)) (node (lf 83418980732527781374738436) (lf 12819341497) (lf 140203907735787) (lf 10200743953)) (node (lf 8191210140627843104918) (lf 14027448523) (lf 69826438225983) (lf 12214517814)) (node (lf 12684992677) (lf 12765570287955624935450) (lf 3391797) (lf 12684992677))) (node (node (lf 630829) (lf 105016045559987) (lf 131957033582760) (lf 1089543)) (node (lf 1677910037) (lf 13624729795) (lf 9372026984762365821102) (lf 14630920282)) (node (lf 92370051022980) (lf 6107603027) (lf 17249018097) (lf 14227767368)) (node (lf 12819226795) (lf 68725718605909) (lf 3195205) (lf 12819226795))) (node (node (lf 1433759) (lf 33539064504349) (lf 1941613) (lf 14630821978)) (node (lf 837756402579759250) (lf 44535120453701) (lf 141303419314353) (lf 128653061865496)) (node (lf 10920724715757726105608) (lf 51132995624981) (lf 3195149) (lf 15435874390)) (node (lf 3691421747) (lf 6376087639) (lf 3318163) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 855785096552530086) (lf 811043) (lf 3457393)) (node (lf 12013707411) (lf 12819325103) (lf 1135039063399415980) (lf 14228185172)) (node (lf 4228112411) (lf 13758980293) (lf 68726792364093) (lf 589876)) (node (lf 3020251173) (lf 696345) (lf 3277089) (lf 139653681234026))) (node (node (lf 319495) (lf 136901614297257) (lf 1892455) (lf 3416479)) (node (lf 702645114753925252) (lf 855787295642878112) (lf 140203907735759) (lf 426001)) (node (lf 2885984291) (lf 16040714443) (lf 1720444884026638398) (lf 131953610063926)) (node (lf 4228259887) (lf 122610379350171) (lf 3359031) (lf 4228259887))) (node (node (lf 1417373) (lf 103916399583387) (lf 61030076801067) (lf 11274616837)) (node (lf 828750302635262088) (lf 5704851525) (lf 1657386792662171728) (lf 16912449553)) (node (lf 30239724216359) (lf 5839151171) (lf 3219847) (lf 15704342600)) (node (lf 16040583343) (lf 8389369885) (lf 3162443) (lf 16040583343))) (node (node (lf 139273) (lf 68723570810925) (lf 7315742797) (lf 16107217008)) (node (lf 1946378261) (lf 58829174300739) (lf 811059) (lf 139648178307096)) (node (lf 6789194545579406164104) (lf 12544200348022960848916) (lf 3162383) (lf 16912449622)) (node (lf 3959840803) (lf 8523603999) (lf 3391845) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 855784546461073558) (lf 15772475619) (lf 3424627)) (node (lf 12013756563) (lf 17114325175) (lf 69826572574827) (lf 15436144742)) (node (lf 12819112095) (lf 14832738501) (lf 1711436585126035516) (lf 15435874356)) (node (lf 4094009381) (lf 8120770585) (lf 3457321) (lf 138555109113976))) (node (node (lf 1368199) (lf 16711622809) (lf 1071984270166999238) (lf 3539325)) (node (lf 84022336846697872777953286) (lf 1153025970560958624) (lf 131407411994799) (lf 12483436602)) (node (lf 12013854883) (lf 8781650092566125297862) (lf 140754602934462) (lf 12482953274)) (node (lf 4228243495) (lf 999920078253867162) (lf 3178809) (lf 4228243495))) (node (node (lf 253959) (lf 102816351084699) (lf 131407411962027) (lf 12214902838)) (node (lf 10404368998033204142098) (lf 116561454579844) (lf 1657386792527724592) (lf 10200973336)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 3416479) (lf 17046683720)) (node (lf 11215841098488869093392) (lf 121510733455517) (lf 3277139) (lf 11215841098488869093392))) (node (node (lf 1187977) (lf 12685107357) (lf 8389533805) (lf 16912523388)) (node (lf 6241624093) (lf 120410282221763) (lf 1859763) (lf 11274879016)) (node (lf 32438613270563) (lf 117112082825364) (lf 3293455) (lf 131956025983066)) (node (lf 12550824099) (lf 139652943790286) (lf 3359079) (lf 12550824099))))) (node (node (node (node (lf 548883) (lf 11363446580124630417428) (lf 6376104017) (lf 3359083)) (node (lf 1543675923) (lf 16980091037) (lf 132507057873101) (lf 11275395112)) (node (lf 10805813397) (lf 129207314800843) (lf 141303956185273) (lf 128654135607336)) (node (lf 129205167038635) (lf 712789) (lf 3277077) (lf 131956831289446))) (node (node (lf 565253) (lf 31339772715033) (lf 1053968771877191842) (lf 3424633)) (node (lf 29139004497941) (lf 140200551866543) (lf 69826438324303) (lf 16912449543)) (node (lf 12819095703) (lf 7449731147) (lf 140754468700348) (lf 17046683700)) (node (lf 11879686309) (lf 52232909905995) (lf 3178801) (lf 11879686309))) (node (node (lf 237573) (lf 11584834534455804051482) (lf 132506789404841) (lf 3473791)) (node (lf 819742003734659206) (lf 13356277955) (lf 9372026984762366017742) (lf 704529)) (node (lf 29140078370853) (lf 132505178595533) (lf 141304224751857) (lf 136351925076026)) (node (lf 12819243183) (lf 6241869901) (lf 3178813) (lf 12819243183))) (node (node (lf 1302663) (lf 855786745484361882) (lf 1071986469458493610) (lf 704517)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 132507192074417) (lf 10201251864)) (node (lf 26940786663461) (lf 14698569875) (lf 3211529) (lf 138552693194836)) (node (lf 16174686381) (lf 1135028616763637916) (lf 3359067) (lf 16174686381)))) (node (node (node (lf 1335429) (lf 11437260579666835947542) (lf 843875) (lf 3375473)) (node (lf 5570256915) (lf 69823216705567) (lf 139104396091597) (lf 589831)) (node (lf 14832345237) (lf 6241755205) (lf 16712007864) (lf 139649252048936)) (node (lf 837765199746654370) (lf 5839069209) (lf 3244315) (lf 131957099724906))) (node (node (lf 1613957) (lf 11511308765289750265880) (lf 195720318304292) (lf 3219847)) (node (lf 117108257235091) (lf 17248542909) (lf 132507192090831) (lf 10201735192)) (node (lf 10625473221738958618640) (lf 14966989007) (lf 210015244632158) (lf 119858981978166)) (node (lf 15906349229) (lf 12765570287405265141786) (lf 3424565) (lf 15906349229))) (node (node (lf 9887797121271134814212) (lf 105016045559963) (lf 136355080093864) (lf 1089553)) (node (lf 3825410069) (lf 1613893) (lf 9372026984762097385646) (lf 16107044881)) (node (lf 94569074278532) (lf 5704933443) (lf 3162371) (lf 704584)) (node (lf 16040452267) (lf 68725718605853) (lf 3211591) (lf 16040452267))) (node (node (lf 1695903) (lf 68723570860085) (lf 7584194667) (lf 15436128358)) (node (lf 981871590655615122) (lf 5436416071) (lf 132506789224625) (lf 131951596797976)) (node (lf 10920724719606218129416) (lf 46734814781461) (lf 3244301) (lf 15704342614)) (node (lf 3959857203) (lf 8523604059) (lf 3490145) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 855785096552530070) (lf 7181492323) (lf 3482023)) (node (lf 10403111059) (lf 12819325087) (lf 1135039063399170220) (lf 704519)) (node (lf 4228112407) (lf 14832738507) (lf 208915598770268) (lf 14227767348)) (node (lf 7315234859) (lf 991305) (lf 3211559) (lf 136355548954736))) (node (node (lf 581639) (lf 136901614297241) (lf 1612349146651181126) (lf 3441021)) (node (lf 30238247673875) (lf 1153025970829459632) (lf 140203907735727) (lf 1187892)) (node (lf 6644129827) (lf 14966972615) (lf 141304358887647) (lf 138550679928886)) (node (lf 7449485359) (lf 121510733373595) (lf 3408183) (lf 7449485359))) (node (node (lf 1679517) (lf 105015911276715) (lf 13355938164705535475786) (lf 11275378728)) (node (lf 1269787) (lf 97926090784102505085681668) (lf 1657386792662171696) (lf 17046683665)) (node (lf 56628003282983) (lf 5839151123) (lf 3227907) (lf 16107044936)) (node (lf 8781505959783715651750) (lf 68725718556701) (lf 3195211) (lf 8781505959783715651750))) (node (node (lf 270353) (lf 68723570810909) (lf 7315742765) (lf 16643981317)) (node (lf 2214830101) (lf 12175256455500821782594) (lf 679987) (lf 11274715176)) (node (lf 8560118005452542083208) (lf 121510330671253) (lf 3211535) (lf 17046683734)) (node (lf 12550856883) (lf 69825364451415) (lf 3424613) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 1515577) (lf 15504007363) (lf 3473779)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 69826572574823) (lf 15704580202)) (node (lf 14966595743) (lf 15906480325) (lf 141304224522429) (lf 15704342580)) (node (lf 7315234853) (lf 12691900401952093700120) (lf 3522857) (lf 139654620758136))) (node (node (lf 1630343) (lf 136901614182553) (lf 1071984270166999206) (lf 3359103)) (node (lf 84023517438318590189256710) (lf 1153024871049330848) (lf 140203773485263) (lf 589841)) (node (lf 15235080355) (lf 7583965263) (lf 140203706269886) (lf 119859250413626)) (node (lf 7449468967) (lf 999920078253801626) (lf 3359035) (lf 7449468967))) (node (node (lf 385055) (lf 855787295844221098) (lf 131407411765419) (lf 589829)) (node (lf 120407194837147) (lf 954875284410613892) (lf 132507192107241) (lf 100065759117336)) (node (lf 127005875298467) (lf 14698586323) (lf 3449251) (lf 14227783764)) (node (lf 11216124826914795126800) (lf 139103053766861) (lf 3424597) (lf 11216124826914795126800))) (node (node (lf 1319057) (lf 16980091067) (lf 7584194637) (lf 17046741118)) (node (lf 10805813403) (lf 129206375243971) (lf 1728691) (lf 116559507521576)) (node (lf 10994736874783114616866) (lf 990909030104334484) (lf 3326223) (lf 136354072559706)) (node (lf 12550824083) (lf 122610177917086) (lf 3408231) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e3b283870ee5 0x1e8c1c9838b0ebd 0xe2c1cb874e8f47 0xb2c1648462872f) (w 0x1e9e2af86368f4b 0x15dc03047a98a2e 0x154c31785768f57 0x14c23d6c00b00c2)) (q (w 0x122c02d47af8516 0x19042da448b891a 0x108c1848468891b 0x153e2a7800a8f63) (w 0x15b23d9c49b0871 0x1ede02787b58aaa 0xc6402d47b98aee 0x1eee232846b035e))) (q (q (w 0x16a3dec2830915 0x154c00547bf87be 0x1f0e20e85008f83 0x83a3e2c1590419) (w 0x15842fc47c78176 0x1f2607583bc8bf3 0x148a301c6170c05 0x150c29c43198632)) (q (w 0x1f360ea80728f97 0x18c43e7c6410c0d 0x104423984568fa3 0x1f560c6846a8fa7) (w 0x2a3e6c3390f99 0x1f5e2aa85530826 0x10ba18cc3170631 0x19042fe47d9881e)))) (q (q (q (w 0x81c21d85ab0fb7 0x1f760f6822102b2 0x1f7e0f7826f0405 0x14322e8c6210ba1) (w 0x8c10347e18466 0x1f960f787e3804a 0x9142dfc5650b7d 0x1fa6119850a8fcf)) (q (w 0x10c22ccc6210b31 0xf2428d47eb881e 0x1fbe320863e8fdb 0x14323f8c5f90b61) (w 0xa1402d47f38a92 0x16ce2b185b28feb 0x18fc29847f7840e 0x18d431947f98aca))) (q (q (w 0x1ff61f185228ff7 0x1ffe224823b0a15 0x1862400c3070785 0x200e27c85ab0c82) (w 0x85a2b0c5610b39 0x18fc299459d83ee 0x18bc2c648058aca 0x18406e85770b1b)) (q (w 0x15943118504900f 0x202e29888098c7e 0x189a2c5c62d0b15 0x124402d46278abe) (w 0x17d631a85f4901b 0x16b2404c8090a5d 0x171c13c480f8c6a 0x171e222850884f3))))) (q (q (q (q (w 0x14ca261c4c30a71 0xa4c2ce481187e2 0x103c24f84388b3b 0x205620784369027) (w 0x1e9c2d74817893e 0x2036247880c9033 0x206e01380250fd5 0x166a40ec7ef0be5)) (q (w 0x12a4297459b8c52 0x158e2b1859e8953 0x145a2cfc38d0ccd 0x13f4232481f88fa) (w 0x208e13782469043 0x156e030855b0afd 0x10da2bfc47d0a31 0x209e20b882585c6))) (q (q (w 0xa442bd860d0b91 0x1f6c2f9429180c2 0x178631485e08b93 0x1f2a414c6410be5) (w 0x8f4286482b895a 0x18c2417c651105b 0x87c28648318fde 0x157431285049067)) (q (w 0x126429745ad8b5a 0x20de14e853c906b 0x186422b83a709f1 0x147431885650c0e) (w 0x14761f087be874f 0x181e2918525050a 0x16c3dfc2870a4d 0x181c248848f0a3a)))) (q (q (q (w 0x1fd614387f48923 0x20320bcc15d02f1 0x20e6293852507ca 0x20e43fa848f0ff9) (w 0xd7c1de448f8a96 0xb2418a82de8ffb 0x175631685d49073 0x17da41dc7f1085d)) (q (w 0x20f621687a98f52 0x153a41fc4730a2d 0x15ac027454f8aa2 0x5460a884388aa3) (w 0x1f022b5c7b900c1 0x154a168c55505a2 0x11bc21645538c5e 0x1ee623985188aab))) (q (q (w 0x10e23e0c1590875 0x9fc35e4841894a 0x1af6144828b0576 0x17da421c34309a9) (w 0x59c26b47a78f4e 0x21163d387b882cf 0x10ba423c3f10a5d 0x212631b855f0bee)) (q (w 0xb8c425c4a5086d 0x213e2f9842e909b 0xf0a428c63f0aca 0x10442174853861a) (w 0x1274428852e90ab 0x215e11986ba90a3 0x214242cc4990a71 0x14ba428c41108de)))))) (q (q (q (q (q (w 0x4e4280485b893a 0x217e0a4820690bb 0x218600c801b084d 0x18662b2861909f1) (w 0x1802431c41d08c5 0x219e32288658c52 0x10e22dcc6290b71 0x1914297486982b2)) (q (w 0x14ba2afc6010abe 0x11741334601893e 0x16d641485b490d7 0xdf2414c1490fb1) (w 0x21be050886d859e 0x14ba3eac4250fa9 0x21ce28b88719062 0x183a43ac8310a35))) (q (q (w 0x135431f88778c82 0x19403184028c7f 0x1574319851680cb 0x159431885168abb) (w 0x9bc28d45658bfa 0x1ec412e83c290f3 0x145a43dc4ff0612 0x17c42f7487d88e2)) (q (w 0x15e62bc80608bdf 0x205242ac46f10a9 0x185c30a481585c6 0x20403f86bc8c2b) (w 0x1af442b82bc8d7b 0x1af6040807f0512 0x99a42bc2390569 0x11f426a487f88c2)))) (q (q (q (w 0x16ee2e585ba9103 0x159623e8565102d 0x1432441c54d0b8d 0x18a42fb48858a8a) (w 0x212642485168bef 0x1b22443c1f70a01 0x1842360c6c10712 0x177a2aec4d50aba)) (q (w 0x7bc10145df8c52 0x15ec30685889113 0xdea05ec061017a 0xbc1bf488b821a) (w 0x1724216488d8056 0xb2418645c9886e 0x1fc63f88202911f 0x1e122bac62d0ae9))) (q (q (w 0x20a2448c40f0822 0x1ca23f8c1490fe2 0x1432449c1ef03da 0xa9c29d42ad855a) (w 0x186c27c4895896e 0x126c23884d48c37 0xf8c02d48978686 0xc6402d489987ca)) (q (w 0x226e1dd81af0206 0xd7c1ed85270ffa 0x227e0ae8214913b 0x10bc219841305ad) (w 0x124c02c84949143 0x97c08187ba8927 0x103c21c449584ce 0x229623e87629147))))) (q (q (q (q (w 0x17f23a6c3890e99 0x21de26a85fd90ee 0x229e08d80ff0265 0x98a454c18d04bd) (w 0x129429748ab830e 0x22be4188518915b 0x97a458c3c90a2d 0x149209dc13d0276)) (q (w 0x18bc2e648b384fe 0x2086410825e8b9b 0x77402787b50b51 0x154e2a9800a8f6b) (w 0x211a288c44b0a21 0x15fa31fc3430c7e 0x15ca319c6350c66 0x8122b9c04f0bda))) (q (q (w 0x13a053c0a704ee 0x145c13b827507a6 0x9dc28d48478a32 0x15d403048b587aa) (w 0x22de0c3825e8aeb 0x121e243848900b5 0x13a45cc12504c1 0x15b4423847b08f2)) (q (w 0x129c03085770c5e 0x3fc15c447b916a 0x15b631a860881ff 0x182a2bbc6290b5d) (w 0x88c3e345af8c2e 0x182e224850e8c13 0xc1c20e84bb08c5 0xbb617684d48c2f)))) (q (q (q (w 0x20e2423c8110ebd 0xc544474839805e 0x229e03f88a6911f 0x53a0a6c02d0299) (w 0xbc170402d805a 0xb6e01782da829f 0x59216fc02f05bd 0xec0634165807a)) (q (w 0x58e01e8162818f 0x312061c03b0185 0xec06040c58076 0xb8601f87cc8183) (w 0x10a03fc07f0265 0x2040f440438072 0x2d601580b48103 0x112041c0830691))) (q (q (w 0xbc16e40398072 0x4ce01f82ea808b 0x22ca0f4c03f05d1 0x1ec1a242dd8a92) (w 0x86010804085d3 0xb9a013c02705ad 0xdc1724041806e 0xd601a815a85af)) (q (w 0x2b20adc07903b9 0x1dc09740ad8046 0x77603c81de825f 0x209a05fc033017d) (w 0x152c24841df8936 0xb9e20785c885cb 0x2a175c47d1091 0x156400543458aae))))))) (q (q (q (q (q (q (w 0xd262b8804e8017 0x182027c56f009d 0x15f403044918af6 0x155e2ed835c80c3) (w 0x13e21aec5dd06b9 0x187427c45598c3e 0x15be2f885ea89f3 0x179a2b8c5cb0b89)) (q (w 0x18d42e0457b8c82 0x170631a85e88afb 0x13e22e2c6350c35 0x18b42d044f98c52) (w 0x160e31785828b43 0x175a2d1c62f0b45 0x18842b445c98c5e 0x161631085848ad3))) (q (q (w 0x155a1a2c6210689 0x183400545578c42 0xd2630683488017 0x182248c60d0921) (w 0xec00f40618bda 0x1ae035801e8077 0x7a01ec03d003d 0x19c00f403f807e)) (q (w 0x1a6034801e80cf 0x7a2e5c687003d 0x1a0c00f45d78d3a 0x1776345801e8bb7) (w 0x7a2f3c691003d 0x1aac00f45e98d3e 0x17b6354801e8bd7 0x7a2f8c68d003d)))) (q (q (q (w 0x1a6400f460d8d2a 0x7e351801e8c37 0x1ca009c01300e5 0x5c0394015802a) (w 0x1d40188020802f 0xc601480428043 0x172a014c0290071 0x19bc2eb40398cae)) (q (w 0x1ce32985da8087 0x179a03ac65b0bb9 0x19c42f445cb8cc2 0x176e33f85ea8baf) (w 0x17c22eec67d0bd9 0x199430645e78cba 0x17ae334861a8bd3 0x1cfa00fc675003d))) (q (q (w 0x69423545ed8792 0x17b428b45f188c6 0x18360a487de8bdb 0x186e23185f1092d) (w 0xfe01f803d0885 0x186c30ec05701d9 0xf410d461f8782 0x1462310c2010076)) (q (w 0x11f4314c60d1032 0xe2c391462d84de 0xe34378462f8e32 0xb6430d46358ee6) (w 0xe2c2f546418592 0xe2c1cd86e68cb7 0x9bc1e4871a8ce3 0x1a0e40f867d8a32))))) (q (q (q (q (w 0x1a1e1be810f06f1 0x1a2e34383e706f1 0x17b62f6867d0a2d 0x1c4233ec3c90ed5) (w 0x11f4341468d8c1a 0x1d1c31687228d07 0x1f401446918e16 0x1f633886348053)) (q (w 0x140231ac1290181 0x100a338c3610846 0xff234ac06b00ce 0x100a1fec40100de) (w 0x100619d84cf00da 0x14ca34cc3990eb9 0x11cc3c7469d8516 0x1044216469f88fa))) (q (q (w 0x10b2354c5d70d47 0x1e52355c89108e6 0x49407646f18d46 0x1cd442d87328e7f) (w 0x11cc3ca47cd8d3a 0x105c42046f18de2 0x1b8434e86de904f 0x11ac2f8818e9083)) (q (w 0x118a424c0710666 0x47c03f48b3890e 0x22f61e487829177 0x15aa420c8410de9) (w 0x1c0219fc341067e 0x63424a48bf8716 0x23061e4877e892b 0x8320c1c18308cd)))) (q (q (q (w 0xfb43c148c383e6 0xfc43b548c58eee 0x1eb2462c8c507de 0x1c623d6c413082a) (w 0x190a463c71b07da 0x232e34e88c98b8a 0xe1c1ca882d0dcd 0x233e1c38700919b)) (q (w 0x10205ec28d0179 0xa1c24544198832 0x1b92468c5230a4e 0x1d7c1c686e5905a) (w 0x832466c7a3119a 0x1fd429248d38b76 0xf941f188d58916 0x1abc32988d791a2))) (q (q (w 0x2366208882d0dda 0x210246dc2370a19 0x13e2420c241105a 0x1f84420864511b2) (w 0x20b437a484183de 0xd4c1c6884091b3 0x21041c487149083 0x23761c4875a9083)) (q (w 0x111428548419082 0x1df411987790a17 0x14bc42d872f094a 0x2c2c348df8d3a) (w 0x54c05d826d015a 0x8341078889040e 0x1f84397828b0442 0x16e427c835506ae)))))) (q (q (q (q (q (w 0x104446f86450aee 0x5240f788d70ef6 0x1c0c366871b0f02 0x1e0c335869b0cda) (w 0x1db2005c3691082 0x12943b882330a16 0x1a74297885b0e5a 0x160406680ac9083)) (q (w 0x81c0a9826d0a9e 0x884106820f1112 0xd643f0872d0516 0x15dc2dc84f906b6) (w 0x1dbc20888410c8a 0x1c640a481ef11ae 0x199c36486970ed6 0x19a43bb87750e02))) (q (q (w 0x2e1b488c50016 0x19e436988d70f21 0x1606208838b019b 0x1e5a420c22b0a09) (w 0x19e4066885b091e 0x186431188410da6 0x7bc1a985c50c86 0x237c1c5870a91bf)) (q (w 0x1e7c420870e91bf 0xd4c30c862311be 0xa342b548df83de 0x11dc136856b851e) (w 0x14cc29784a708ea 0x1dec217820308ef 0x235c2fa880f0fde 0x8ac42086250c46)))) (q (q (q (w 0x1c0c366877f0292 0x19ac34d86cb0cda 0x7bc2c088df0f06 0x1eda2c0c62f118a) (w 0x129c21787ab08ea 0x9ac147828d0822 0x14cc297876f04da 0x203c3f788d70406)) (q (w 0x7bc31286230bea 0x1c6411588410292 0x199c36486c70d2e 0x1dcc33487770e02) (w 0x1dd223ac8c50b02 0x11d43ce85818716 0x1d32005c8cd0016 0x17542a84475870e))) (q (q (w 0x9ac0a382028bab 0x10c443782068cdb 0x5ba366c5f5101e 0x127426a416f83ba) (w 0x11dc444474d8686 0x17d440787ef085e 0x8ac28286250c46 0x1bca23bc1490822)) (q (w 0x1e0e3ad877b8732 0x1b360a4840f0d99 0x153a1adc35b0689 0x10c2437c34f06a2) (w 0x19b21b7c4f306de 0x2336115866d83de 0x10f22b8c5710c95 0x8f436e464b8956))))) (q (q (q (q (w 0x23861ca88df8a1a 0xdea17cc41305f1 0x1cfa471c35f07b6 0xc641e088e58126) (w 0x2274471810d00b6 0x148c0d7835f111a 0x91a473c3db0a4e 0x1af406b88110ae2)) (q (w 0x9a436480650ffa 0x223a032c3db0a4e 0x19447345718666 0x1492032c1ef0482) (w 0xf8446a48e98916 0x1d8446ac8d107be 0x524172876310a2 0xef2332c6650d8a))) (q (q (w 0x1b1629385231136 0x1d7a44dc233056d 0x199633288eb87e2 0x1bfa403c1bb100d) (w 0x19603286658cca 0x19436c88e70ed1 0x23743ba40658482 0x23b61f8877491bb)) (q (w 0x196005806511b9 0x814477c0a106f5 0x23941bf48f18aee 0x1fd418c831f0782) (w 0x90435986c5050e 0x149c291835f111a 0x524444428787b6 0x9a432285770633)))) (q (q (q (w 0x10ca3fac3db0a4e 0x216c3cb48e58292 0x223436980cd05ca 0x2222479c35f07b6) (w 0x23cc47ac1490b5a 0xa1c1ed852704d2 0x227447a86d291e7 0x22343fa88f307d6)) (q (w 0x149c291826906be 0x21423fac28707b6 0xb941f587970292 0x8ac36980cd0d8a) (w 0xf6c44682870fea 0x4bc20540cd86be 0x11fc1a084d4850f 0x336066866488ff))) (q (q (w 0x8ac293826911e9 0x1c3c3b4879f07b6 0x21b421940cd819a 0x1774184846308da) (w 0x107428081f903f6 0x2843c986cd0f16 0x7bc0a4820708ee 0x17d433d86d50d4e)) (q (w 0x14bc24c8625101e 0x188c3f7869d0e6e 0x1e741af822b0a0a 0x92404480dc88ef) (w 0x188e2c685a302fe 0x11de3b384770e19 0x199610280f5048d 0xf223bc8ed08ed)))))))) (q (q (q (q (q (q (q (w 0x1e8233dc0170026 0x2c03280cd08ee 0x23441e2837480cb 0x10ac1a28707014a) (w 0x21bc27c84130822 0x51423f8551009e 0x1acc35882e50e12 0x177c34286570caa)) (q (w 0x191c30a864503de 0x9b40558204819b 0x2144384426d83de 0xf84245880d0e0e) (w 0x222413485270a4a 0x195c359826d019a 0x33629786450aee 0x332136c8d50e0d))) (q (q (w 0x20cc44440cd9066 0x15dc066826b0296 0x9b2066c52f0c8a 0x1acc1728709093a) (w 0x1c02066c0cd0cae 0x336066826d87e2 0x17dc1bac3730865 0x524103846d0c8a)) (q (w 0x19142bb81ef0a4a 0xc62215c0cd0a5e 0x19142bb842b04d2 0x194a18cc0cd0a5e) (w 0x1474054842b905a 0x9a414286c1040a 0x1efa23bc5250a46 0x52406643e187c2)))) (q (q (q (w 0xdd61ba820688ff 0x149423685f703de 0x19142bb888904d2 0x1ace3f0865c8bbf) (w 0x148c14286cd8a3a 0x8cc36f46d38a4a 0x6ac3664797847a 0x2a42938797056e)) (q (w 0x7bc444820704d2 0xadc1ca87968f7f 0x1e5e290851d0356 0xd2c30c84110edd) (w 0xf8424587970d8a 0x210c2e547978da6 0x19bc3f484450cea 0x3400780110cba))) (q (q (w 0x17e430a88290f2e 0x11b43df85b10b56 0xa2435e81ef0da6 0x11fc2ef85310f5e) (w 0x33418c83eb07e2 0x11fe16a84328633 0x16ac3f7869d0d65 0xa1436088890a3a)) (q (w 0x177e292852304d2 0x19142fb857706e9 0x1fa21bac46d03de 0xb94337865d088a) (w 0x6ac44d87cc8cbb 0xa241f0851d0916 0x197435985210a66 0x1efc2d885f91052))))) (q (q (q (q (w 0x14cc144869d08da 0xdd606685df06ea 0x10cc20882d50ea9 0x11fc330465d885e) (w 0x16c42fc865d11a2 0xdd429382691112 0xdd636085df08da 0x83c0468395017d)) (q (w 0x6ec24885890da6 0x19343278247048a 0x16ac28e848d0b7e 0x11dc13482850d82) (w 0x2fe0f785250a46 0x122c3b8849d0edd 0x194a23bc3e105ca 0x1b2423b882d072a))) (q (q (w 0xfcc1f8852d017e 0xc640a4837507ea 0x1b0436640bf819a 0xa162928523050a) (w 0x1d5218cc82d0dd9 0xb5420886b30916 0x11b41f08433085e 0xa14360814906eb)) (q (w 0x14bc32285f70442 0x14740d582b68867 0x18641a586c50a42 0x10ac24583190822) (w 0x17cc3f785310512 0xfc4364814906ea 0x87c142843307d6 0xa161f082290442)))) (q (q (q (w 0xc6424e882d0ddd 0xf8421582e50916 0xa1411482210da6 0x1aea142c1ef019a) (w 0x33411082850fc2 0x6fc0b440bf817e 0x35c1de40cd836e 0x6fe1b487a2836f)) (q (w 0x6fa142c03502d1 0x104441d40bf817e 0x5240548795040e 0x181c37a846d0916) (w 0x1b6433f83e1105a 0xb9630c884e8153 0xe4c3cf81ef0151 0x8a446c40a98e1e))) (q (q (w 0x1c3c1c9879f0152 0x2a6032800b017e 0x2fe1c9882d0f39 0x180205ec28f0179) (w 0xd442a9431987e2 0xe54379434f869e 0x19603280a9017e 0x1f5a054c8f10c89)) (q (w 0x7d416840bf882a 0xdbc05f86190862 0xb463f0871083eb 0xdbe38f849d0e41) (w 0x1c8a1bac3f10e31 0x1c5a1c9c39311c2 0x1adc392839311ce 0x2e120800b00ca)))))) (q (q (q (q (q (w 0x18dc032c5770c19 0xf441f0c8790727 0xe4441686e28857 0x1be2219c42b0452) (w 0x10ce14584330fc2 0x6fa23bc6030ab1 0x822219c00b0866 0x14760a4847f8156)) (q (w 0x52410480a503e9 0x1ab434086510f56 0x18c40f7826f105a 0x6ec31b85770bee) (w 0xfcc0df83950e02 0x14c4299881107ea 0x18c42df87ef048a 0x7bc13783d110f2))) (q (q (w 0x7d611588f4837f 0x19b40cb87e70b55 0x3740528208872b 0x11540bf8049028e) (w 0x16fc1238245026e 0x18dc318857709f2 0x1942e1445583de 0x7bc13781bb048a)) (q (w 0x162603286448a4b 0x6fe0058433037d 0x8ac11488d90f3d 0x6fc387842b0867) (w 0x15840b441bf8016 0x19b40cd80350b62 0xd2400484a9028e 0x16442cc85570922)))) (q (q (q (w 0xa3c04780dd0b1e 0xd720cdc28d0516 0x16940bf80050012 0x9240cb85730692) (w 0x1014297847b0336 0x22d4146828f03de 0x21e41e9826f0a32 0x1eda004c6450b86)) (q (w 0x164406e419b8906 0x19b410283490112 0x524142435d83de 0x128406e81dd000a) (w 0x16a43d585910952 0x120c3db83490b2e 0x9bc1ae85b10ac2 0x14bc146828b051e))) (q (q (w 0x4dc401860c83bb 0x65c2b985a502fe 0x14bc23d81dd0492 0xe840f78009080a) (w 0x146445a828d051e 0x170c43c83d304de 0x23d433b40098c8a 0x2447a86a483bb)) (q (w 0x5ba004c26f03ba 0x15842b385a90042 0x183424185b10f6e 0xe2c1c486910292) (w 0x146445a828d0482 0x5be43c83d304de 0x19da0eec38b0d49 0x26004816f0716))))) (q (q (q (q (w 0x2600480c900f9 0x32613788f50da1 0xe4c06480650011 0x146445a819a8013) (w 0x32643c83d304de 0x1eaa0b7c82d0d01 0x326146828f0192 0x115a0cdc45302fd)) (q (w 0x188c17984790836 0x15e43d583450f6e 0x7bc13783f30a5a 0x1cc2142c28d051e) (w 0x12843f087350b8e 0x14bc064c0c90952 0x5be417828b02de 0x1a5c297828b0191))) (q (q (w 0x10140b7838d0b3e 0x19431b864510f2 0x1f8435c40658012 0x26145800900ca) (w 0x822032c3f10ee5 0xe243ac40c9828e 0x524104416f8ee6 0x10ae115816e85e7)) (q (w 0x524229c8ef0411 0x11ee23e88a088f3 0x2c0df842b0011 0x12a63d385188857) (w 0x2410f850d0855 0x1c2a004c1bf0016 0x10ae37c88bf0fc2 0x1d92004c28b0012)))) (q (q (q (w 0xe520fac26f03ea 0xd74123439583de 0x191432185770afa 0x1edc3d585250a62) (w 0x21e428c83d3072a 0xfcc1fa81ef04de 0x22d440c80a6872b 0x14962c48846814f)) (q (w 0x18c42bb85bf0cc9 0x1b922abc8b50c6e 0x7d60fa85250452 0x155a292c40510f1) (w 0x14ca2abc1ef04de 0x21e41e285250152 0xd7c1c981ef04de 0x143403240a983ea))) (q (q (w 0x82404480ac80cb 0x1b4402785850292 0xf4c0cb850d0cee 0x9bc43c88b50a32) (w 0x91c12287fb03de 0x191432185770afa 0x8ac11480650a66 0x7bc13780a9043e)) (q (w 0x14c404488068153 0x1fbc1028247048a 0x18dc31885770b7e 0x9bc1fa83f30a4a) (w 0x155c34286b103de 0x1ee402f817e83eb 0xd242d2859101ba 0x4d404483d30ae6))))))) (q (q (q (q (q (q (w 0x21e41238245032a 0x1fec2be8889040a 0x14cc32286430aee 0x7bc137855703ea) (w 0x1c2a0fac6550d62 0x5401c45258a1a 0x149645f85248ac3 0x2405481f5043e)) (q (w 0x260df83a10016 0xd72054c26f11e9 0xe243bb41bf822a 0x20b434c86f483eb) (w 0x2c38780a90f3e 0x23406e435d8012 0x10cc1ae408d8226 0xf82004c0090e1e))) (q (q (w 0x20c429941138792 0xf241f7887906bb 0x44c054877e8acf 0xf243f0872e8227) (w 0x18342d9863d10f2 0x14ca089c28b0226 0x16cc3f7863d072a 0x1a6c365860d0b56)) (q (w 0x44c2ab85670cd6 0x10aa089c0090016 0x44c38185670516 0xe12089c0090016) (w 0x2f42a985d10832 0xb1406d87ab0af2 0x13e41d483ab064e 0x14bc3b983530712)))) (q (q (q (w 0x18c42f0857b0fde 0x1a9436888790c6e 0x7bc3bf88c10cee 0x24032828d051e) (w 0x88411582290016 0x1ba2032c113043e 0x143403240bd91b6 0x1dfa032c113043e)) (q (w 0x1942b3872f017a 0x2c110822b0452 0x87c29281130012 0xe2c3bb40658226) (w 0x1c3c45e83e0817b 0x24032870f0866 0x5403a40098016 0x19635b8013002e))) (q (q (w 0x13e2041c3130105 0x36c12183270f5a 0x18c42bd83ab0752 0x120c28c40db8c6e) (w 0x90e004862e8227 0xdd4162c69d05a1 0xb4600487270486 0x1c742e3881f0e41)) (q (w 0x1c4414588c302b2 0x1fec286821f0466 0xa3c14687aa8627 0x14640cb824486eb) (w 0xbd422b427184e2 0x14540bf841b094e 0x91c125854f0f56 0x2dc046815302aa))))) (q (q (q (q (w 0x89c10788c30172 0x15442c585a111be 0x7cc14582710f6e 0xf4c1ea87e10e22) (w 0x1fec2be856d0626 0xb4432286430b72 0x196437b83a10486 0x2c39386b50d12)) (q (w 0xfbc162408d8012 0x16e418940b78e36 0x18bc05b86450c86 0x1bdc046871b0792) (w 0x2600580090e4e 0x1dc2005c0a110bd 0x2c1bd408d8a96 0xc3424585288017))) (q (q (w 0x814037806304d2 0x24c07682c9062a 0x1ff41dd80a10202 0xf6c446837906f6) (w 0x203c462806386be 0xfac0f782410c4a 0x18a05bc22b0a0a 0x2dc13640638b5a)) (q (w 0x2de1f887a30eea 0x1dca05cc10106fd 0x18a05bc3f1016e 0x18e11581ef0482) (w 0x1a5a046c38b0119 0xe2c363415583ba 0x40404980b483bb 0x4bc1e3840a841f)))) (q (q (q (w 0x118a121c33f0f6e 0x36424583ad05e2 0x107412180f10796 0x1dbc3b6876b0cd2) (w 0x12442ca838b0d92 0x14cc146828f06ea 0x127c250885b0932 0x23340ee87e50a5e)) (q (w 0x18ac40785c10bde 0x8ac0aa85050c4a 0x24031839b011a 0x1652031c0b70f46) (w 0x2a046c12f0922 0x203c0f7835f07b6 0x2e11585050c4a 0xff205bc33f050d))) (q (q (w 0x2e3d180630016 0x22fa031c1250781 0xe12005c5810016 0x2b400380870082) (w 0x2e005816e800f 0x7e4020c4250a01 0x19143138840810f 0x2a4005816f117e)) (q (w 0x8ac45f400b917e 0x36a005c16f0016 0x18c1dd40a986a6 0x366184861f00c7) (w 0x322078c2c705b5 0xf02064c1ef04d6 0x152400541558e7e 0x1bfa0eec8dd0012)))))) (q (q (q (q (q (w 0xe643ab422b919e 0x90e2a682290c5a 0x92e00581dd0012 0x9ae3b883890ead) (w 0x9c613786370afd 0x82421784f3000d 0x174c1c4814908fa 0x7bc1ba855b0b06)) (q (w 0xa34147836904de 0xb161c486be850f 0x12c1c4814908f5 0xdd414385cd008e) (w 0x15dc2fb8369058a 0x128424f82710bc2 0x153413585330a5e 0x9c6137857e808f))) (q (q (w 0x199c05080c90f6d 0xa1e1e283d306f6 0xb162058343073d 0x178c1b4808d050e) (w 0x50c0bf42d18aea 0x3cc10482f58492 0x3ce02481ef01ee 0x178c16883d5058a)) (q (w 0x9bc1ba85750b46 0x1b1c146828f06d2 0x18ec2bb85bf0bde 0x11c13886370c62) (w 0x140c135885b0942 0x14cc297835f0a9a 0x1a3c1c48696808f 0x11e2023c04701ef)))) (q (q (q (w 0x1fec43c83c503de 0x11c32286430aee 0x774137835f0496 0x1a0a023c00b0012) (w 0x21e2125c6430ff6 0x2a43b842c58792 0xa3431887ef0a5e 0xf242b38879051e)) (q (w 0x1a8433986cf0efa 0x2c0ee80470a9a 0x1b2c2b540a98012 0xf4c1e484810cd6) (w 0x90443c88b50bda 0x1d441c4867c85a3 0xe243b543138792 0x1dc205433f8ea2))) (q (q (w 0xbe41d4407780f6 0xd041cf835309f2 0x23217cc40b0686 0x168c2e482f901e6) (w 0xbe624883750bca 0x17bc189833f00ee 0x18ec2bb85bf0af6 0x7bc16886370c62)) (q (w 0x90c1b4826f0a06 0x2c0ee80470012 0x14cc146828f10b6 0x90e054852f0942) (w 0xd4c31b85e10709 0x1a6c1e4869710f2 0x11c12180370066 0x11c054824b03ba))))) (q (q (q (q (w 0xfc43b8404783ba 0x16c430a84d88153 0x15ac14381db0902 0x1b1c29683f306ea) (w 0x199c20383d507a6 0x94104424387e2 0xd0c3a7424b8046 0x185423e83f109aa)) (q (w 0x1a5c12188790c72 0xfc41af852d0ee2 0x224064817e8487 0x50c1044287800a) (w 0x37402480f502fe 0x12442d28591050e 0x14c4251849d00c2 0x16fc3f78247048a))) (q (q (w 0x21e431b86310aee 0x7bc3638697080a 0xfcc1fa83ef04de 0x153412180a907e2) (w 0x7740048047118a 0x6fc17a40478016 0x190c2bb857d0fbe 0x12842d2852f0c8a)) (q (w 0x11c4240856b0ae6 0x198c36186930ec6 0x14641e983d10792 0x29c146826f10f2) (w 0x8a41c981ef0452 0x14641e888a4814f 0x6fe13780f590f2 0xf442b584a10ec5)))) (q (q (q (w 0xf4403b424387a6 0xf5412140778d86 0x134c0a488a08487 0xe2402580f30816) (w 0x17342ca875f016e 0x12841ba84910b46 0xa34147876310b6 0x12e29781ef0496)) (q (w 0xdd409783230815 0xdac27c80bf0b26 0xa3c0a48209014a 0x7bc13785770496) (w 0x90c025851d0a5e 0x15dc12585bf0bee 0x14bc0f7826f0c6e 0x17bc03b86310fde))) (q (q (w 0x1a025c1bf0c76 0x2b43af83570712 0xdd42ad85830ba6 0xf443b184a1093e) (w 0x1a05bc28d051e 0x2b41a1875f06ae 0x2342c185d30816 0x128424f83750ab6)) (q (w 0x1e146828f0ec6 0x5aa05fc4a10ee1 0x127c0ed817d006a 0x37401082e90492) (w 0x17642b485990816 0x156c2bc808d0b1a 0xe1c1c880bf06ea 0x32405b8007014a))))))))) (q (q (q (q (q (q (q (q (w 0x12c024804d028e 0xa2c147826f03de 0x17842bb859b051a 0x1fbc29785bf0c6e) (w 0x18ec2f780770c62 0xdcc4724007837e 0x1a8423e81490412 0x15dc2fb80070d26)) (q (w 0x6fc0f7826f0c6e 0x216c25082f8800f 0xa3414781ef0ec6 0x36a010c52f0aee) (w 0xa3c2818021069a 0x17bc2bd85bf051a 0x18dc2bb824b0c76 0x18c43f7852f03de))) (q (q (w 0xd341c286968043 0x8401b80330d26 0x17bc03b80070792 0x6fc31b863b0bc2) (w 0x812003c26f014e 0xf443af40219032 0x4dc1b584f88067 0x92c31c85af050a)) (q (w 0x37412486370aee 0xdd42c683ef014a 0x9bc14780ab07e6 0x7bc43c86310b7e) (w 0x76c20484d8806b 0x14b417980350902 0x18dc2bb86390c2a 0x1dc40f7826f10f2)))) (q (q (q (w 0x1d7c363869707e2 0x153400383f10066 0x190c3fd80f4800f 0x23ac019c26f0a66) (w 0x3740a1847e806b 0x164422a8351069e 0x18424887ab0b4a 0x91c31b85770496)) (q (w 0x18c42df82450376 0x14c434b86c703de 0xf4443c86310fde 0xfd41f983f1006a) (w 0x15342b3826f0066 0x2c0048047000e 0x364310400783ba 0x107428081fb03f2))) (q (q (w 0x126424f87070e0a 0x1c2432b852f10b6 0x18cc321403386be 0xf243818033006b) (w 0xa242898241078a 0xce384828b0df2 0x11e00383990df9 0x11f40a5815b09b9)) (q (w 0x8bc37e87df0686 0x12842ba85a70b7a 0x15dc30a87ef0a5e 0x21e431b86390c62) (w 0x1c24023826d0066 0xa3437c82330a9a 0x140c004828f0516 0x1a1435881dd04de))))) (q (q (q (q (w 0xd2019c00b000e 0x2044380403584de 0x15343844035806a 0x2c0048033006a) (w 0x1c115800703ba 0x2609b819a800f 0xdea005c0bd0f3d 0x7d43ae403386be)) (q (w 0xb6a023c007006b 0x1c62024c2c9062a 0x59c3ec404b8712 0x1462026c81308fa) (w 0x12c38a40618902 0x9cc28d4047808e 0x1e426d407787aa 0x17e42ac407980f6))) (q (q (w 0x216c24f878480f7 0x52442a408d8a5e 0x2ae3fc8630814f 0x2de09a819502fd) (w 0xe0205ec1e709e1 0x1eca05fc02b005e 0x8d40bb40c9882e 0x4643d540d982ba)) (q (w 0x151441640db8652 0x204c2fe84d681e7 0x127c23e81bd036a 0x3d43db80da81eb) (w 0x14c40ce82d301fa 0x10b440d85170a32 0x17dc3fd87ef0fb2 0x11f430986110c1e)))) (q (q (q (w 0x36e01b849f081e 0x11f406d82ef09a9 0x36e17186c7093e 0x17dc30a82ed0859) (w 0x36c29786450c8e 0x36e24f840f08fa 0xc3c0d980fd0f69 0x146403c84d7033a)) (q (w 0x206c409804d0a2e 0x1fec30a87d9085a 0x190c32385f710ca 0x127c207847d0c8a) (w 0xb041f882d6809b 0x101c28b412f8652 0x4bc21685f90c72 0x1e426a855b0ba6))) (q (q (w 0x3d408c840f08fa 0xca406d80370a62 0xde24f804d0a5e 0xc3c2e68371004d) (w 0x173c1c182d6804f 0x10b428b82c1004e 0x184c30885f70ff6 0x11f406d8329006e)) (q (w 0x127c026852f081e 0x184c20384d4804f 0x9c21b856510ca 0x103c24f804d0a5e) (w 0x7c42e2402788fa 0x9d40894037882a 0x1e620e864a809b 0x1ee208807b014d)))))) (q (q (q (q (q (w 0x99a06dc5f50c21 0x10e207ac2610346 0xc7c02d41138bfe 0x149c29182810506) (w 0xf0208cc8e707b6 0x11f400f412f8666 0x50e2a2853c826f 0x8fc28641478532)) (q (w 0x104c20a854e8297 0x34008865a82b7 0x151429d4167801e 0x5de2dd821082d7) (w 0xdfa0bec2c305ed 0x9d4030419586be 0x66e0b1844280c3 0x3400783910b95))) (q (q (w 0xd7c1f341b38022 0xac029837d017e 0x6cc2f48051005e 0x3c00680110a26) (w 0x1cc1c686688057 0x59c33c8549105a 0x3c008802b0bba 0xa9c133400d801a)) (q (w 0x62c133400f8316 0xae14e853a8023 0x118a017c1d102c9 0x14e1dd80518676) (w 0x14ca05fc44901b1 0x129429840d987ee 0x6ce013801e82cf 0x14420dac4b90a75)))) (q (q (q (w 0x33421c41bb846a 0x107422140cd82ae 0x17ac1c385e882af 0x1fe085807e837b) (w 0x3b20dfc1070575 0x3434a41d18206 0x172c1c485ea83b7 0x7c618f82da83bb)) (q (w 0x7d6088810504c5 0x122a0fdc00d0f79 0x343dd4205801a 0x16e006805a8457) (w 0x121a117c00d091d 0x3444c4243801a 0xfe006803e8497 0x1aa01ec00d0079))) (q (q (w 0x3401d406b801a 0x19e00680668077 0x1a2136c00d1165 0x3424a4069801a) (w 0x9d6006867a84e7 0x2352142c00d0c0d 0x3446b4287801a 0xb0600688e8851b)) (q (w 0x1c7a006c00d0231 0x4c03941198936 0xb0e3578015002e 0x4be1af812f0ff9) (w 0x5400980170bcd 0x15143ff42d18d76 0x131414f853a85a7 0xba6150853c85af))))) (q (q (q (q (w 0x16a176c35906b5 0x1922177c3210222 0x10a42e242f38ade 0xbde0c6846885eb) (w 0xbe10c802f042d 0x140210bc46f08ad 0x36204cc09b0132 0x1f1a04dc3531192)) (q (w 0x7c206cc5c50b6e 0x8843f841f18596 0xc4e16582da85f3 0xb5426a80db0859) (w 0x1fec43e43238686 0xca644b83d10c22 0xb7a1a0c0eb0781 0xfc42af434d8596))) (q (q (w 0x11cc3d486aa869f 0xd6623e883c86a3 0xb9a1adc473085d 0xeea1b5c49b08de) (w 0xd9c3e443718612 0x8c6118889e86e7 0x143a1bac3650a01 0xf5c28d4237846e)) (q (w 0xe0e26784648703 0x2d21c2c25d0a01 0x7b430443878036 0xb541e883588727) (w 0xe560f6821085ab 0x14221cdc2990a75 0x5dc302439f8a8a 0x4f609e816282ef)))) (q (q (q (w 0x149a0b1c26f0a31 0x5413a43c784fe 0x5c00a803e84eb 0x10a01fc6c10026) (w 0x1b0400a8013002e 0x260cb80088797 0xbda0abc4b902ad 0x105c4254197884a)) (q (w 0xf5e19d884885ef 0x190210bc411042d 0x14ac00343e18596 0xfce2958046800f) (w 0xfd626380710991 0xfde360810100b5 0x9d2202c4510d55 0xb820e9c1d30d82))) (q (q (w 0x4c2ee4127824e 0x9d63608015002e 0x14e2170c4c10a75 0x4a40e94407897e) (w 0x41418e83e88813 0xfa641c83c30776 0x1c72205c18904bd 0x10b208cc7210232)) (q (w 0x4140764413881e 0x1be220ac3c30776 0x52437d44198d1a 0xc3618b830c8837) (w 0x10ae38981f30e21 0x10be171847305cd 0x1f4a219c4a505cd 0x21c441f443785e2))))))) (q (q (q (q (q (q (w 0x1714321853488ab 0x11ee013872088f3 0x14e2041c32d0105 0x129438f432d896a) (w 0x30600d80c088ff 0x120611d854d0a21 0xc6630186470631 0xa1e3608549050d)) (q (w 0x119c21281cd031d 0x73c0c7448388c6 0xf020c7c46908c6 0x15d413c448787b2) (w 0xcac08b819901f2 0x3340b48203040e 0x228c21d820d0422 0x1f6c24685630b66))) (q (q (w 0x52421885f30bf6 0x3361108159081e 0x10fa07cc12b1171 0x1b0410c8441024e) (w 0x1b0400b8560822f 0x1b041028464824f 0x80e208835a8333 0x1b041ee83d900b5)) (q (w 0x7ee36081fa841b 0x8aa102c6c10409 0x1b0402d422b8d82 0xc6360803080b7) (w 0x90a117c6c1045d 0x1b0412542438d82 0x5e36080168497 0x52009c6c10025)))) (q (q (q (w 0x1b0413640158d82 0x9ce360827284db 0xa1213cc6c111cd 0x1b0414642858d82) (w 0xb0636082c0851b 0xbba006c6c10019 0x61412f42ef8d82 0xd6e14982148657)) (q (w 0xa0c21dc28100b5 0x9f413d805a8917 0x1246262853a891f 0x1c6224ac47d1161) (w 0x152414644a1800e 0x12942af88268947 0x131614088b6894f 0xeec071830100b5))) (q (q (w 0x6c2263c35f0ffa 0x16a264c4ed09d2 0xadc15c81e50216 0x12140c842b98476) (w 0x9840e181fd0102 0x6ac02d810503ea 0x229c13140818642 0x42c11e805b034a)) (q (w 0x152404082bb056e 0x542f540818642 0x520d2c0170026 0x70e19d812b03aa) (w 0x134e00980170bb5 0x1366095833b03aa 0x8c20e3c1c709e1 0x22ec15d4117822e))))) (q (q (q (q (w 0xa4c130423183ce 0x70e0e184d889b7 0x2d226cc3c506f1 0x5d226ec37d0d0e) (w 0x68c0c844e98062 0x4940fb826701f2 0x136616784d881f3 0xf02276c4b90a7d)) (q (w 0x140e1af812f111e 0xdc2269c01509a5 0xc04136437186ca 0xd7c022426d80b6) (w 0x1cc228ac3bb0a23 0x1cac39a8733112e 0x149624e863e8a3b 0x1402296c81d0859))) (q (q (w 0xbec16d453f8842 0x153e0fe85008a97 0x1d5a2a9c01d0089 0x77a2abc78705c6) (w 0x1dd43c9878b0632 0x2a43cd455b8f42 0x157e1f8876c8153 0x7b40664561804e)) (q (w 0x1e2c38687370e4a 0xeea066c6a70daa 0x154c1af801d0a96 0x1dc42ab84328a97) (w 0x1a7c3cd87870f1e 0x1bc406d88968867 0x15963ae87950f1a 0x1594046c52d0119)))) (q (q (q (w 0x14b6448869f0866 0x156e3ad855b0f31 0x56425345698a5a 0xccc0cb8568894f) (w 0xa64167854b07d6 0x14fc097824f0a52 0x152e0fe855306be 0x101228ac3f90a29)) (q (w 0x1e243ce8167103a 0x21740d8456b8f22 0xbec02d81fd03ce 0x38c12d835f0776) (w 0x152c2a9812f049e 0x153e210854e85f7 0x113e2a9835f089e 0x113c22383970ad5))) (q (q (w 0xbec19981970016 0x152c14482cf0532 0x154c097824f0a52 0x1c7c0a487068017) (w 0xbee4488431080a 0x1dd43c9884d0f15 0x17dc43282fb0eb6 0xa2401a85330c8a)) (q (w 0x10c622288910896 0x10c2223c5f705f5 0x65c097824f0a52 0x14541af83bb07d6) (w 0xb3c00582db062a 0x2e2a9854b003a 0x10e2218c3f9077d 0x77c38a4439882e)))))) (q (q (q (q (q (w 0x113e38e87190e3e 0x208a28ac5fd112d 0x4041bd454b83de 0x64097856b81da) (w 0x154c1af800b00de 0x5be1cb816e8017 0x3b22b7c0470e91 0x48c1df45758202)) (q (w 0x73423245798256 0xa5400a41cd83aa 0x1e4c23787988aff 0x15ac28145818d3e) (w 0x1b42a9835f0032 0x15ac21281cc8ad7 0x4ac09187fc8ad7 0x160c2b580148b07))) (q (q (w 0xb6a2b5c00b0aa6 0x15fa2c2c4f10636 0x15ac00585530b06 0x53c00d861c8017) (w 0x1a7c28c4553808a 0x1e4c2aa87988ad7 0xd941b380688aab 0x20e420183ba8aff)) (q (w 0x15fc14f806d00e2 0x15d604985748aff 0x162603680710805 0xb522bfc00b0afd) (w 0x1d743d0879b0822 0xb7a16ac7690f2a 0x162e00b80130c3a 0x10c400b80130379)))) (q (q (q (w 0xd941b3806a837b 0x16361fc83bb0863 0x20e42c6858b0379 0xd941b381da837b) (w 0x154c41c83c1077e 0x15fc41c8579037a 0x56406441bd8016 0xefe12c85008193)) (q (w 0x1141b282cb0782 0x66a0dec1bd1072 0x3ac0ed419b8892 0x5340d845538782) (w 0x48c2ba80328aff 0xdea019c1bd0a06 0x15343f0458d8aea 0x1ce411287268b1f))) (q (q (w 0x11fe23f871c8b27 0x15963d085650f35 0x165644782c900d5 0x165e28082cb03b5) (w 0x9642ca83bb0532 0xd7c019850301d6 0xbda019c00b037a 0x128439e459990ce)) (q (w 0xdbe1b787268943 0x1d743cd83290f19 0xca63ca87a10ed2 0x14163cf85930a09) (w 0xccc1a0c3670681 0x16541dd45938026 0x60c241459b86e6 0x1640c7418383aa))))) (q (q (q (q (w 0x5c1e082df09f6 0x120a2c5c8390b16 0xf5c19d834d00b2 0x60c2c584310776) (w 0x100a1a6c8390af2 0xdec2ba87fd053e 0xd342c1835f00e2 0xef21ebc00b0066)) (q (w 0x63a241c35f0b1a 0x3b402b80550626 0x160c1af80490782 0x63e0058033069a) (w 0x63c009858d025d 0xcc1a6858306be 0xef20c7c3d70016 0xd36091806706ce))) (q (q (w 0x119c27d825b0781 0xa640c743d788c6 0x163602483ba8b17 0x100a2cfc1bd06be) (w 0x160c0c78071054e 0x6922d0c59f037a 0x14d43228865104a 0x172c206841d0796)) (q (w 0x70c12d801708d2 0xf5c1e084990676 0xfac1af82890092 0xcc00585830b26) (w 0x6f40c7859f0b42 0x48c076400b8b16 0x20f2019c3c3020a 0x152441641059122)))) (q (q (q (w 0x6f62a487e0831f 0x70e005831d029d 0x1bc091888f0785 0x2c18e82da87af) (w 0x6c16480328b07 0x70c1af800b0b06 0xa7c00b82da8067 0xc74019812b07f2)) (q (w 0x153405e458b8016 0x416082855a817b 0xd443a4459f8b02 0x71a1a8c0470e86) (w 0x110c2b441c783aa 0xb3c18985010426 0xcbc19d82ab017a 0x4ac0b7840300e2))) (q (q (w 0x8342c5803307d6 0x3c40e1835f07b6 0x5a05ec00b063a 0x160c3d282138676) (w 0xcc09583b30306 0x1c82019c00b017a 0x11c3a540bd889e 0xaae1c4873c8307)) (q (w 0x9340d8432f8e76 0x7f40a6424d84ae 0xf5e09583d6889f 0xcf22b4c3f10edd) (w 0xaa400b83f9096a 0xcf400b42a9854e 0x13240d881c709ce 0x12d60c38468838f)))))))) (q (q (q (q (q (q (q (w 0x5a1dfc3bf0785 0x1e3a264c2a707f2 0x184426b8799107e 0x10b42fc85f50c72) (w 0xf0c095821289af 0x11a40e687a504b6 0x73616582c906ca 0x93c0d884ef038d)) (q (w 0x71e1b283c304b6 0xefa109c2590785 0x5a1dfc3650992 0xaa426487cb0662) (w 0x165c0e342a7854e 0x79c00e801b049a 0xf5c16482c7054e 0x5bc2c18365039a))) (q (q (w 0x2c0e1820d0066 0x160c00e844b029a 0xcec10941c782de 0x414443819b0a02) (w 0x16041df8295002e 0xb3c0e183db038e 0x740b7800b078a 0xf5c16582c70592)) (q (w 0xcc2c181cd06ca 0x1e1c252878e8017 0x127c24e87848067 0x1bc44740338066) (w 0x3b2082c3bb0906 0xc741dd41c38026 0x15d20e3c04905b6 0x224c21541cd824a)))) (q (q (q (w 0xeec0e683c08427 0x922153c37b049b 0x7341bd42a984de 0xada082c1050a06) (w 0x72c01f41cd83c6 0xfec29b815708ca 0x13b420e8617036a 0x55e0b18722807f)) (q (w 0xf2c00a81b309a5 0x11a20d9c01304ea 0xea0dac463039e 0x4340df40918122) (w 0xcc629b82ba837f 0x5fa07fc10301fd 0x6e612482470372 0x3721dfc38f0ddd))) (q (q (w 0x74c10d43d7822a 0x146183805083a7 0xea029c30700a5 0x1c38f4097812e) (w 0x1c390421b8e86 0x58c38e442b8e8a 0x1d3c1c8875e893f 0xe3c370447588ea)) (q (w 0xa9a264c73b0e7a 0xd7c02482db063a 0x1bc2ba42a7808a 0xd7c1268503111e) (w 0x1bdc4348710849b 0x1d5c1df877089db 0x13be2ab8770877f 0x6ca0b0c1610429))))) (q (q (q (q (w 0x19e034806b00ce 0x156c21985610a59 0x6d426741b38aca 0x12b4136443388c6) (w 0x14b64228404899f 0x99a29bc3d10ec1 0x12743d04557831a 0x5c40eb45618f32)) (q (w 0x2c0f4803e82e3 0x38c02d403f8c2e 0x160e1dd83bd062a 0x1e2a2c5c0330a5d) (w 0x14b43d042fb85f6 0x3c2c945978f2a 0x3e1fd81ff01d6 0x11a22abc1fd0aad))) (q (q (w 0xe0a2c9c3c104aa 0xe0e0ff825100d2 0x22a22d0c1ff03b5 0x20d426945a383fa) (w 0x21fa136c4cf04da 0x155a267c4fd0772 0x16121dcc1970772 0x8842a6816903b2)) (q (w 0x126410e85e702b2 0x176c136852f09fa 0xb6c02c80570016 0x14440e383eb00c6) (w 0x1ac034803b007a 0x17ec2b185f30fde 0xb3c03a81490fd6 0x112c01c84450086)))) (q (q (q (w 0x5bc15380490682 0x150c256853a8077 0xa9c2d1816f0076 0xe14234403d8016) (w 0xf04033841d00d3 0x168c28880490682 0xf601e800b054e 0x13f412f845d02d5)) (q (w 0xf402483c100d2 0x2c153816f0a22 0x12b401d403d8a52 0x1241e0825508ce) (w 0xee01e8511054e 0xd042c9841d00cd 0xa9c1dc85110092 0x12a421640758016))) (q (q (w 0x7c2ee840f08fa 0x1d401f800f0086 0xec01e8269059e 0x3e00582a70772) (w 0x16c2a083150aa5 0x3c14182810a46 0x1444153800b0772 0x14442c6803d02de)) (q (w 0x221c25385e6801f 0x175c2ed80430072 0x11142258341084e 0x1dbc17187dc8077) (w 0x12940a487550e66 0x224422386450a5e 0x19144568706807b 0xf601a8447007a)))))) (q (q (q (q (q (w 0x1c7c38c847f085d 0xf601e87270e2a 0x17ec0f682210fed 0x1c7417d87310292) (w 0xdec050803d0e0a 0x97c0a08887019a 0x1114022803b03fa 0xfac12082cf0896)) (q (w 0x18443a6403d8ae2 0x11c435485f50b96 0x175c2ee801f0bb6 0xfe2b88341059e) (w 0xcdc19d84430365 0x97c0c48141002a 0xf401f81fd0276 0xf62b88063059e))) (q (q (w 0x11cc171849905cd 0x150c2e580430a76 0x2d41bd4043888a 0xf442f480f300eb) (w 0x10c00f841106b2 0x3362eb85dd0bd6 0x3340fe840b0029 0x18c071803d07f2)) (q (w 0xb3c2b883410782 0x160c0fe832a807b 0x2c294803d0b36 0x3c0b78511054e) (w 0xfac01d803e807b 0x1e9c354403b8ae2 0x10c00f856b08e2 0x175c2ee803b0bd6)))) (q (q (q (w 0xee2b88341059e 0xfe2a6882d00e9 0xf040718341008a 0xa9c288816f0ae2) (w 0x15ac2aa4043801e 0x191432185f70ff6 0x22442cb80330a5e 0xfac1678043008b)) (q (w 0x2c134803b0a7e 0x3c2b883c104a6 0xa9c288816f007a 0x1d62a188948087) (w 0x3cc0f1823b09d1 0x4e409f8075089a 0x10c1fc80150a02 0x5bc005803b0a7e))) (q (q (w 0xf04129806304d2 0xf4288800f0ae2 0xc64412403b854e 0x1d543b7878f0066) (w 0x13ba021c7850f2a 0x219417b86a308de 0xcc29786450bee 0x1e6c171836a80eb)) (q (w 0x1d603a875d0eee 0x1db4066c3890ea5 0xb3c02180750273 0x140420681db0a7e) (w 0xec29185410a8e 0x15c41a083c104a6 0x5bc28882a707d6 0x14440e3803d001e))))) (q (q (q (q (w 0x14c0da8016801f 0x110a01dc36500c6 0x5c40d8403d838a 0xb6421d40538302) (w 0x127419140758a52 0x5cc0eb413b8822 0xcc20a0c1e3056a 0xfa0a0c14103c6)) (q (w 0xf04071816f0036 0x11d400782c906ca 0x5a62968742807f 0x5560a7805702a9) (w 0xb2c01d803f0209 0x5ae00783650592 0xfec29d84b7002d 0x5ac0aa417187f2))) (q (q (w 0xb2401f83650036 0x2394383403f801e 0x72401e41558d46 0x1404129844f0362) (w 0x11201ec181089a 0x7841fa805304d2 0xb6402d803d0892 0x11616582c7059e)) (q (w 0x14e0aa86a30e3d 0x66c0d941558bee 0x221c00b833b02d7 0x7400582cf008a) (w 0xb2c01d816f058e 0x38c031803f07d6 0x3c16483650782 0x5560aa8636808b)))) (q (q (q (w 0x5ce3ab83910ec5 0x18e442d85370a2d 0x14c2f985f90fde 0x1d6c09d876680a7) (w 0xb540b980530f26 0x5ca029c581059e 0x11241948891011a 0xb3c022858100a6)) (q (w 0xfac165803b02de 0x11600782c9007e 0x113424788a70281 0x14ec0e782d901e6) (w 0x5c24884750a8a 0x2c02283f90a8a 0xf04031803f02de 0xfe00782c906ca))) (q (q (w 0x74167888702d5 0x1332022c2cb058e 0x149439d40538676 0x11c250821b0856) (w 0x412046c5810306 0xb2c01d847506ca 0xfe01f800f0592 0x18c280825303a1)) (q (w 0xeea082c5290782 0xb241658105007e 0x3e007801b06ca 0xfe0fe818504cd) (w 0xfe41fd8491002d 0x34c02384c8820b 0x61c2018129023e 0xc4c16d87b100a2))))))) (q (q (q (q (q (q (w 0x8341bb844b0052 0x3c0b7831d029e 0x123c416823081a7 0x9a40b4413b8a9a) (w 0x11c0f381b10ade 0x34c09d8193029a 0x111400582cf0b12 0xf7416d801d0896)) (q (w 0xc740a783db041a 0x5c2069c00f02de 0x2c16d80d30a86 0x34e0b7800f063a) (w 0xa9c01f85a101e9 0x119c0c382a68277 0x50600783b30f4a 0x3c1da800b0275))) (q (q (w 0x10c01984548277 0x504448855b0aca 0xfac1e282cf0802 0x10e007820d01a6) (w 0x50615d85070569 0x68c0d08403023e 0xb2c00587b100a2 0x3c106813b02de)) (q (w 0x14c022808c80a3 0x4ec021844900a2 0x34c0b783b1041a 0xc740a78589001e) (w 0x15241424043801e 0x10e0b78043008b 0x604028c48f04c5 0x2212029c2db002e)))) (q (q (q (w 0x14042268201046a 0xa9c00d801d0596 0xed41d8831d00a6 0x5bc1fd83f90016) (w 0x34c021800f041a 0xb6c2a2810480a7 0x5bc007831d00a6 0xc740a780430016)) (q (w 0xe0c1314043801e 0xedc183803f01ea 0x19a01fc4b5030e 0x13f421280f501d6) (w 0xfe1ed820d007e 0x68c00b811b0281 0x1ec40da84af09ce 0xb6c106800b0f4a))) (q (q (w 0xf0c007831d0626 0x5bc024835f0086 0xadc11e88a680a7 0x15340f3848f0576) (w 0xb3c1e1805306a2 0x8341af83c50016 0xc74225804907b6 0x14e0b78043001e)) (q (w 0x83401f81870f61 0xf6c00582cf0366 0x167a01fc00f00a6 0xf0c076806f0866) (w 0xa9c00d82c90596 0xd7c1e282cf007e 0x3c02983db07ba 0x2c0b781430086))))) (q (q (q (q (w 0x56421c403f8086 0x1c043b6876f0e5a 0xd9402183e880a7 0xfc007831d05be) (w 0x11401f87a280cf 0x3a41e1403f80ce 0x135a022c365002e 0x55428b87930822)) (q (w 0x66c0d8849903b2 0x113c129825d0b02 0xb3c0348887007a 0x3c42248445078a) (w 0xb6c00e83db041a 0x140402480430786 0xc740a7835f0626 0xf601f816f001e))) (q (q (w 0x19e22284490119 0x1ec40d181a10281 0xf6c106800b00ce 0xb6c00d80ed0236) (w 0x12402183c3007a 0xc740a783dd06be 0x50c01f816f001e 0x2e0b780430016)) (q (w 0xeea007c0f50419 0x16a01ec3c505e2 0xef41dd80e305fa 0x59c2b4403f86ca) (w 0x10e3f788050abe 0x1ff2033c3f90659 0x7dc26d4069841a 0x9bc0f78244811b)))) (q (q (q (w 0xf1421b83ba81a7 0x3b62b687fb107e 0xde2078c1490405 0x17540be41058016) (w 0xc3c0ce80fd064a 0x80c20287b90fa6 0x1fec32285f708aa 0x3f629786430ada)) (q (w 0x16a09dc2770701 0x98412f80e3030e 0x49e009812681c7 0x9ca0a1c20d098d) (w 0xde20a6c42503fa 0x17c20a7c35f07b6 0xde20aac4230612 0x1342a8416786be))) (q (q (w 0xa4c24780e282d3 0x3f42cc40e383ee 0x1afc3aa84a50a5e 0xfc43a740fd8cbe) (w 0x5c60fe826482d7 0x5ce3b880270ee9 0x5d60d681a902e9 0xee21183090075)) (q (w 0x5f60e1801710a5 0x3a0c0c1490d61 0x12dc29d400f876a 0x7cc13782f8830b) (w 0x65409185748313 0x5409b41938ffa 0xc1c30d41378026 0x67618385f08337)))))) (q (q (q (q (w 0x68e037806d0995 0x5f20d6c4770f81 0x64c1ec83dd0542 0x137c005847506be) (w 0x14f40338539096e 0x1cea0bec16f0a86 0xd3c4124193808e 0x2244023873d0363)) (q (w 0x12940b7844b02fa 0x3f60b580fc8367 0x1dba0b5c3a10366 0x3f40b581b38712) (w 0x5bc22581830742 0x18a207ec8dd02fa 0x143410f871d04de 0x5f61c4876c82d7))) (q (q (w 0x1e143c5847302d5 0x112c07e87410e0a 0x3f60b7854d02de 0x1b9a0b5c38f0db5) (w 0x112c02341838732 0xaac0b780fd1056 0x3f4415844b0326 0x151441b40fd82de)) (q (w 0xcc24d87948327 0x9ac01380348387 0xc6440b41c581fa 0x1d6c3d0877505c6) (w 0x71607e81c50f32 0x5d20e3c0fd04d5 0x18dc15f886502a2 0xf14106881f03ca)))) (q (w 0xa8424c848300fe 0x8ec29e85390062 0x1134207854501e6 0x5bc23a81c501fa) (w 0x7f838e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,92367500042293),(4,1342132618984276011),(5,129758010237125),(6,1153060607526346949),(7,67405768890801585246396594),(8,8670825501388973662362),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,14056689230934203318292),(19,69827377897575),(20,1376393),(21,140754603065527),(22,11544076450),(23,69520023853916902279889046),(24,1245321),(25,1080992568865448047),(26,2080894),(27,229253677752355),(28,873790697559441448),(29,1062978719441445059),(30,999919527893114955),(31,8191345281054673428652),(32,129206710583459),(33,1860115304400543806),(34,67103463590368790980288686),(35,17047027771),(36,1663173),(37,598068),(38,208915598319661),(39,14610163604140780027908),(40,918838790138970266),(41,108207494967663788334891094),(45,13691617436),(48,1711436585461260333),(49,990912328639266975),(50,113261375897652),(51,1153061708514418895),(52,999919528095088794),(53,113812473921682),(57,873787398353469464),(58,626468994619286449688080244892),(59,208915598368797),(60,1085496718383702214),(61,4169446090902021226537),(62,2031768),(63,623992208215326404131261751399),(64,626472924255425520687281299624),(65,1712331),(67,129206710624419),(70,103366643867802),(72,106663500767381),(75,106663500800151),(76,15167840403),(77,4685914397519326462002),(83,1603343596931948585),(84,139654083772511),(85,209465488818238),(86,10182981046451145187346),(90,85772108734610),(91,1342130966160039973),(92,8117526774614708166811),(94,1612420623699329076),(95,9187518980837935972488),(96,107212988154007),(97,100065759912082),(98,100066162573463),(99,100066162565266),(100,13208377722364716572713),(102,15435874391),(105,11585118262331840045098),(108,242662544862056434120058617881),(109,3023205),(113,1058466322647048375),(118,126038708035597594008600683),(120,1603350194001715241),(121,17114800281),(122,855786745484386458),(123,7),(124,579423343010606505986220114079),(127,1153025970560802971),(130,8707912662465063330002),(137,1873557925038669862),(139,574474002033256276653447127206),(140,1080992568865316916),(147,927837192025522216),(151,990912328840634522),(153,15436669122),(155,72543150109230114643353709),(156,1884262),(157,1711436583582212125),(158,819753550150434983),(160,9187527991886756577440),(161,8670969634171584471212),(163,140204444467387),(165,140754199847065),(166,1071985916682657955),(167,139102919499972),(170,1071985918628880557),(171,14020642457454377795643),(173,1751954682080706564),(176,8523251547150365376687),(177,1711436585125765173),(178,1035923583082487970),(179,120960977641668),(180,960756323050346804231322861572),(181,756688306121023528),(183,248),(184,846779545692692634),(185,1135039056016367702),(187,13245014476742516326422),(188,70126220762173494508462216),(190,15435874377),(192,92362533806097),(193,10201251913),(194,1153061708514181295),(196,37782916823580283876319273),(199,16980582553),(201,140204444467383),(202,990912328840544404),(203,1062978718233223331),(204,9335124487216131555484),(205,623994324130717185557332091084),(206,8781708649257691111597),(209,1080995317913796767),(210,113261375897686),(214,31133455786248804363550761),(216,4685968447312663076937),(217,15704342601),(218,1062978719843958959),(219,999920078253867035),(220,6369414459848786694579663816376346),(221,1153058409979240617),(222,16980582583),(223,1153025970023932053),(225,76775645036653097404719207),(230,9445588753034933297321),(233,72240918636317558076326038),(238,13020446866),(239,13208377722364716834889),(244,13826056386),(248,15906660549),(250,995399983804268701),(253,1139541013624758459),(258,139104127639708),(262,121510733455532),(263,10403119253),(265,12483739699),(267,1630365194897940554),(269,1053944578661408874),(277,8781708649255677542556),(279,16980517077),(283,136904768413849),(289,132507057873052),(293,139103053717676),(294,70730278001253668527489173),(309,1966192),(312,1711436585461309493),(314,1135020367473262716),(316,1153060607526346938),(323,139104932946139),(326,140754468823253),(328,193137688850243785514731831302),(340,94905288791508336031121434),(342,140754200027325),(348,77380439929292655125037225),(352,1153060608599883932),(353,927837191354384408),(354,1711436583984914485),(360,927841590474686518),(361,140204444541097),(362,9372081028507650130046),(363,140754603008175),(365,13691822274),(366,139104932954299),(368,1153061708111528111),(370,486442641329111076),(372,140754602934431),(373,563012082405703716),(374,14647124667723489001476),(375,130306960498860),(377,3137883),(378,1878060973500547109),(390,1053963822665654466),(393,15235383493),(407,1523770),(415,1785946),(418,14647012050793696116740),(420,14794631044877875544068),(422,67103500542399335240056991),(429,842274297670418598),(430,209465488687166),(439,1144046262451822644),(440,1058467972988494019),(441,999920078253678739),(442,124259512377522),(451,107212853936277),(457,11437373172956055117849),(458,11437233557519181594646),(459,121),(461,140754603065531),(463,17114800360),(467,20771418766623103065175181218470658098),(479,16107372656),(483,140754468700347),(485,1035941175671111782),(491,10404369016175146000402),(496,76171182144862936817508547),(505,11275329595),(507,112161730027669),(510,17047478490),(515,1153061708111790287),(516,1076482920313839767),(521,195720318345284),(522,67103463608383188885553298),(524,93094003481842737564024886),(525,837761893560393765),(536,120410684907682),(537,628946084214071732561583390922),(553,762637562979131818253392166948),(570,212),(572,38387453497865138430525490),(573,1080933737946734644),(576,16712081577),(579,8080633286467893411994),(581,139101912670395),(582,3383607),(583,13691756731),(585,138554573168874),(586,208915598811227),(591,14020561392660279771195),(593,139104932946133),(602,8707921672961711890605),(609,1153061707843354831),(610,9335110951675620638893),(615,71032767728592055201939643),(620,117112081981509),(622,959382182505414802),(630,108205576227017358863777844),(636,231453774987314),(641,8634067138824910708890),(642,1693493114512523390),(645,1153058409979633848),(650,13245325257006467833929),(654,111230030895670033514471478),(667,1053958869426716765),(671,127007687327907),(677,11585118262331840045082),(679,127007687401635),(683,1058450378587398298),(684,233103042428978),(686,4612194985665668808784),(687,126452360855647),(688,9372081028500267327595),(689,3547433),(691,4686035994707587719221),(693,1711499815500619836),(696,128657827389637),(697,14942204997467551956996),(699,3449141),(700,990912328102305951),(701,3383643),(702,3416379),(703,71333560125763489681965218),(704,138554573144173),(709,14094393464882962882654),(711,16712081591),(714,1053953926456688786),(717,579423041886100376784526074018),(718,102816686727318),(721,1058450378654703779),(729,3547445),(730,2924855),(732,3449143),(733,3547447),(735,3383611),(736,3416411),(738,229254751731762),(741,106663500726344),(747,1053948976305422442),(757,106663500726358),(762,3416421),(763,3449189),(764,3481957),(769,3481959),(773,136904701313193),(774,11363757331797856657449),(778,3481969),(780,227055728476210),(781,76171182144862937689981130),(787,3449209),(794,122605748281490),(799,4685981961960506974281),(824,129206912049330),(835,117112082825373),(837,9298140914980463673540),(847,131957099831405),(957,138548666662985),(961,16912679036),(978,1071986469458452675),(983,1720444884026351671),(984,1062978719374139562),(988,208915598762044),(992,13208332681418425950249),(993,129208120131762),(994,93695551328666912121307177),(997,1148554810352320734),(999,3383659),(1000,3121515),(1002,1071985917487964323),(1007,11363757331797856657444),(1009,1387139475112869893),(1012,140754200363191),(1014,208915598630972),(1015,3383679),(1016,32644797429120939409686569),(1017,16980582584),(1021,3416445),(1022,999920078253891738),(1024,8670969634171383308442),(1028,572023680512278584),(1029,572023680512016440),(1031,3416373),(1034,1612349146651091017),(1040,71939794188723605458084010),(1044,1603340847884443689),(1045,1148554810352296158),(1046,17181909145),(1057,1657386792662171721),(1067,7010609521507941220505),(1068,140754602934383),(1072,128658297348243),(1073,1071986469458731210),(1074,3449191),(1076,13208364209366475661353),(1077,72241988714110318246510746),(1080,209465488818270),(1081,4686036005156035477596),(1082,210564866080828),(1083,1616854396015837264),(1085,71335294326897291684176051),(1088,1657393389933281360),(1089,16712081639),(1090,17114800312),(1091,124258908332215),(1092,11363464597822077575204),(1093,990909030104277149),(1095,128656686538949),(1096,15705358435),(1109,8670825501939333439642),(1111,210564866211900),(1114,208915598319645),(1117,122606352302232),(1118,1144034160576274525),(1122,17047437407),(1123,14630510644),(1124,210563054059570),(1125,38387010757986372278476850),(1129,15975159621799385645094),(1134,2064508),(1137,139102919499924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1857160,get4 s1857160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1857160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x237207ec1330679 0x8a436f407f80fe 0x145438f41518442 0x2f63908715017a) (w 0x93203fc07f0271 0xde4080800b040a 0xd7c1ed837b0ffa 0x1fe284807f08ea)) (q (w 0x1712080c38d0db9 0x2240dc41399122 0x5d60d782ee8113 0xaa20e2c35f090d) (w 0x10d40e141c783de 0x73e095834c8387 0x4da0e8c3770499 0x14840404137802e))) (q (q (w 0x3e603680f88103 0x70a05ec4350179 0x20416e41c389a2 0x3e609580f88103) (w 0x172a0d4c1a909e1 0x75e0098017002a 0x61614f85430309 0x232a0ecc29f05c1)) (q (w 0x108c1ba41db83e6 0xa2424c814c83c3 0x11aa0f2c5330a5e 0x21dc0ef41f38612) (w 0x8520efc49b0686 0x3d40c8420383ee 0xc1c21883c08323 0x87615c8080842b)))) (q (q (q (w 0x151413f83c707be 0x8428d42318532 0xf0c18683bc8043 0x1060fe8040849b) (w 0x2062a48081078d 0x95602b8055092d 0x1c74393847b0e49 0x9ce14c853c84db)) (q (w 0x9de37580270ddd 0x7320b9c1730ed9 0xe3c16141cd8476 0x2322141c1a503ae) (w 0x9dc379428583da 0x10fc19c844084ef 0xaa62a483c6854f 0x1d52155c23b0c15))) (q (q (w 0x119215bc757093a 0x1cca15cc1870912 0x64413342c78442 0xb2e43a852e8323) (w 0x11aa16fc54d0fd1 0x8d408b42e1897a 0xfec174411782ba 0x54213415d8a8a)) (q (w 0x5dc3e042e7802e 0xb8c0ac82270176 0x19c0c2828282ef 0x19e0ae80f30a8a) (w 0x89c302828911a5 0x175c064853b02b2 0xf2c26582d1003e 0x7e09380170586))))) (q (q (q (q (w 0xd0c05380db09a9 0x20a2064c7850e3a 0x21a405e85ff0bea 0x3260648752824f) (w 0x49c41480db0a39 0x1c0205ec0c9017a 0x1c1438386fd03be 0xefc4488581017a)) (q (w 0x80411880bd8f06 0x7c14f853b0932 0x19c0ae80f30a8a 0x7e1af850103d6) (w 0x14f415e81091175 0x151414f81cd03c6 0x8ec44240c98476 0x74a00fc01f01b7))) (q (q (w 0xa74119853b0c6a 0x4260ae85450326 0x17d409b882900c9 0x89c0ac82110b6e) (w 0x5c2f580bb03d6 0x19616880f30586 0x9d403280db0071 0xa340ec80170796)) (q (w 0x3cc2a28109003e 0xd7c280806702ba 0xc0c0a38414802f 0xd7c00b83f900d6) (w 0xfe4400401782ba 0x2a00fc1d90026 0x14241af837d0926 0x9e404a80670073)))) (q (q (q (w 0x140404e801f03fe 0xd7c2a2815d002e 0x541fc8406802f 0x6fc05a401f83b2) (w 0xa7c29d81c90072 0x9e400c806701e6 0x7c1af850103fa 0x7e2a2815d002e)) (q (w 0xe629c83350829 0x7f400f801507f2 0xd7c28080170032 0x69200ac15d0a8a) (w 0x7640358073071a 0x3cc2a284250846 0x9e200bc01502ba 0x2f200fc5450462))) (q (q (w 0xa7c064853b0932 0x3cc2a2810905ce 0x5400f806702ba 0x51c01c4017802e) (w 0x15141af801707f2 0x764430401782ba 0x540ae85450026 0x51c03f4013802e)) (q (w 0x4e2a2801307f2 0xb5c0ae80f30505 0x130a00ac5450026 0x1514009801507f2) (w 0x36006814e8027 0x5637583990ea5 0x119c02481f108d5 0xe2439540178092)))))) (q (q (q (q (q (w 0x804338401f8e5a 0x1dba01cc01b003a 0xe6438a4065871a 0x7e429f40678dba) (w 0x1ce25987ca80d7 0x5ba03fc50306f1 0x11cc3ce40138026 0x4c442b40958f22)) (q (w 0x2d6073824c813b 0x65205ec3d70491 0x3261af83bd041e 0x36e22b87d10ad5) (w 0x11d2073c1d111c5 0x3a412640138026 0x8611180208213 0x14f2093c2cd03d1))) (q (q (w 0x3740dc4137854a 0x5761128808828f 0x16a0c2c49d042d 0x6c0634193862e) (w 0x6560b98776818f 0x7261ff80130805 0x81a08bc449022d 0x16cc1ca816d0196)) (q (w 0x17cc2fd848d0ac6 0x22f43d040cb83da 0x1e841f7878082db 0x1ce4009872e839b) (w 0x6920e8c3f107da 0x1d520d2c1d70712 0xc7c1fb41d388de 0x15720ebc37906f6)))) (q (q (q (w 0x14ca0f1c3430792 0xaea0e0c52f0382 0xf020f8c48f052e 0xd940ee40df81be) (w 0xa9c26641f986ce 0xa5c0d24201887e 0x1bd424e86ec842f 0x5c60c68170844b)) (q (w 0x8c61b8837303b9 0x21ca058c0b103b9 0x152410e424d87de 0x8fc305421d891e) (w 0x1d6c0138752847f 0xa8c00842758eae 0x9e618e837c8023 0x13ec232833508d1))) (q (q (w 0x1fbc29885048507 0xa3631b86310c4e 0x1cdc39283ef02b9 0x14643d087810f3a) (w 0x14241348289051a 0x11b40ba85790536 0x57627084df0932 0x2ac3a0846d093d)) (q (w 0xa7e24c8289052e 0x1b8441481590195 0x8ec11e841b0df6 0x1ca4389880b0e8e) (w 0x1f1420c40cb843e 0x17fc302880f0b76 0x13b413787f0854b 0x1bda152c40f054a))))) (q (q (q (q (w 0x11b4152846d02c6 0x8ec0ab42a58932 0x1264236880b054a 0x84c06580ab043e) (w 0x11b41448297057e 0x47427184e10932 0x6940ae829b053e 0x121422c84b1095e)) (q (w 0x85a055c4ad0956 0x58a065c4b1095e 0x624387823b051a 0x1ce43c682890e4e) (w 0x2ac15f80cb0e96 0x138c270849908da 0x6940ae829b023a 0x121422c84b1095e))) (q (q (w 0x1f12055c4ad0956 0x32e0f688290b6a 0x8e4379839d0eb5 0x1c9410f80cb0e1a) (w 0x55e144878b0e6e 0x1c340ab823b0f39 0xa2415f821f0196 0x1c9439b878b023a)) (q (w 0x6940ae829b0156 0x13842718459095a 0x11b425884af0956 0x12c40d240ab890a) (w 0x7fc0ee40cb895e 0x55e19d81c8823b 0x57629e853b0346 0x231c1f880130e4d)))) (q (q (q (w 0x9c38241a38e32 0x84e15081a483ff 0x1f2a10fc5450735 0x8e60d281c9096e) (w 0x11d204fc09f03b9 0x5dc3bc422f845e 0x1d4438186e90e5e 0x5de27b84f306a6)) (q (w 0x1c02146c1830e9d 0x13040d2429b82d6 0x9dc37a429f897e 0x13fc27d811684ef) (w 0xa861458566822f 0xb7414c83210439 0x11d210ec541078e 0xf6c154400d801a))) (q (q (w 0x1e32073c14f01ce 0x11d20a7c75d03be 0x1bc05a40e781ce 0xb205ac3670036) (w 0xc405f8179034e 0xb6224823500d6 0x2d41e1859509b9 0x744396403186be)) (q (w 0x1e540a7879a80d7 0x6c431f8786816b 0x224405a803304ea 0x39c019c1950b02) (w 0x113405ac2ab0026 0x7b40a482e4817f 0xb020a7c3530822 0x148a0bcc52707ca))))))) (q (q (q (q (q (q (w 0x5e414081fb0496 0x69e1e4824c82f3 0x1df20e8c23d0a1d 0x4fc01741df8026) (w 0x2a2017c4fd0432 0x4720efc3ed03be 0xe34371411d83fa 0x26604c80c283fb)) (q (w 0x14e429e84bf0425 0x3ba0ecc54503b2 0x6c06140198032 0x6e00d80ee8187) (w 0x772042c08503b9 0xd8c0ee40938126 0x3ae07581dc81df 0x772057c0af03b9))) (q (q (w 0x3840ee40e581ca 0x3be1b080ee81c3 0x218a0eec28701cd 0x7dc00842138972) (w 0x86643d811c8023 0x5ba126c1f90b35 0x114406d40bf817e 0xa06077850081b7)) (q (w 0xde2143c5410a75 0x48400d42a58592 0x48400c42a9812e 0x11cc37641218552) (w 0xaee23987548553 0xcba15ec4730edd 0xe2c15e42bf808e 0xe3c41682a88583)))) (q (q (q (w 0x25434f854d0576 0x25615e85130582 0x1be20d8c4a50361 0x163c00f42a98902) (w 0xaf61f9832e8577 0x54436e82270e21 0xe3c3e086da82a3 0x18343ad422785c6)) (q (w 0x180c2d582270dfa 0x103c0bb85590c32 0x1dd404a8188844f 0x2220c4c2270e02) (w 0x133a044c0ad000a 0xf0409781a5039e 0x21c11880eb0022 0x7dc0f0835f110e))) (q (q (w 0x4c07382d48023 0xbac0a4836e839f 0x1c3c07387a1078a 0x1e6c3ca8411016a) (w 0x59c0e742278026 0x89c07384930016 0x1d4c24d8754839f 0x6ca0bec17d044f)) (q (w 0x9ac113817d0936 0x70e0e1878c82fb 0xd4113c49d04d5 0xb0e07986e88583) (w 0xbac0a480f30db9 0xe6413582c30792 0x29c38a42c38582 0x1d4424a86370bee))))) (q (q (q (q (w 0xb0e20882c30eae 0xb0c37e80f30535 0xa6e0be84490582 0x1d6c2b080f30ef5) (w 0x6cc3aa429b8536 0xb1c103429b8536 0x86c20684f5110e 0xdf40a480a105d6)) (q (w 0x4c3ca87070e3e 0xd7c28b86370aee 0x81e3c783910ec2 0x81c1e281670a6d) (w 0x1d54249800b0b02 0xa6c0be87930892 0x59e14d81cf044e 0x59c24c829d050d))) (q (q (w 0x3cc0c1417d806a 0x7b406c41838e9e 0x60a06cc3530446 0x73e01a81838712) (w 0x74c395814f0e29 0x1d443aa86fd0e9e 0x39c0e781d38eae 0x73e224817d02ce)) (q (w 0x1dbc1c6818f0dd9 0x81e0b3826b0936 0x39c3bc83530271 0x59c08c81ed0eda) (w 0x73c0be82070e62 0x52c03d87048273 0x1bac08c87850f0e 0x7b409c85b70726)))) (q (q (q (w 0x1db439883530232 0x5f40e782070ef2 0xd42a082870512 0x1ee0b380e70932) (w 0x89c03d81b3056d 0x1274032407b80f6 0x1ec0e8852b044a 0x1514015406584d6)) (q (w 0x70c03d839e8057 0x74a08cc06504d6 0x12643ae80130056 0x4e61cc802b80ca) (w 0x19409c81830de9 0xae03d81d10056 0x19401582d30069 0xe240fe402b8232))) (q (q (w 0x11a419a830a80cb 0x48c00c407b88ca 0x48e057837a8233 0xde4059820500e9) (w 0x140203ac36106f6 0xf640084139823a 0xfbc3be401181c6 0x734013877881c7)) (q (w 0x1ea071c0e307de 0x27a0a5c01d084a 0x44408680df0612 0x146c3d040df83f2) (w 0x7241dd416782da 0x15c41e0416d80c6 0x9920bec1f9049a 0x4c01a418381d6)))))) (q (q (q (q (q (w 0x1ab411486b08367 0x1a0e1c0f30902 0x1e0e186d70902 0x70e36787fb04e1) (w 0x1c3ef84810301 0xe5c368880f0386 0x60602f80dc800f 0x9c413541c3816e)) (q (w 0x23c0e141cd8ff6 0x70e14581db01a6 0x17c147817f01a5 0xaa4043808501ba) (w 0x35c1de83eb0386 0xd242d285910372 0x5240a284290ae6 0x1c2be81ef004a))) (q (q (w 0x114418888b50fda 0xec23a835f009a 0x11b4137851b078a 0xd7c22987fb02c6) (w 0x73423a880f03de 0x254137851b078a 0x1c0a042c7fb02c6 0x88c114872f0376)) (q (w 0x7bc44482090112 0xda42be880f04de 0x5242408702810f 0x15342d28587010e) (w 0x21433585730692 0x73423a8007009a 0x146c18888b50fda 0x58c04a845104de)))) (q (q (q (w 0x88c36d40858ff6 0x1df2043c1510df2 0x2140d94145858a 0x9bc28981668293) (w 0x2160a480850ff6 0x5ec23383330471 0x14ec144812b01a6 0x5462a1882b095a)) (q (w 0x11b40a8847d0289 0x58c04a81490afa 0x71a042c0850ff6 0x5161d282ed026a) (w 0xbd205bc0b701a5 0x58c2be81ef028a 0x5163fd826f0a36 0x34c2a581810011))) (q (q (w 0x2942e280dd022a 0x58c2be81ef06da 0x1fec09d826f0a36 0x169404481b9079a) (w 0xd242b985910b0e 0x15f40f7804d006e 0x58c1888023000e 0x1fec137851b01f6)) (q (w 0x1144407826f0412 0x7bc3fd8163012a 0x1a940ad81688013 0x1714004822d0146) (w 0x8c4448085000e 0x146c07d81630622 0x7bc13782090ff6 0x1341a44009901e))))) (q (q (q (q (w 0x58c18880070b0e 0xde3fd826f0a36 0x22c01b80cf0159 0x8c444800906da) (w 0x8243fd851b01f6 0x2640781ef04de 0x1c1e78145009d 0x9bc28d8311004a)) (q (w 0x243fd8163033e 0x1fb43dc81468047 0x6000805d0006 0x37402f8115016d) (w 0x7bc3dc81b9011e 0x16941a485910afa 0xc4400380250ae6 0x58c0cf826f0a36))) (q (q (w 0x372001c0090ff6 0x4d41228249051e 0x40118003000a 0x16442d284290b8a) (w 0x15f40f783490ae6 0x240cf8025000e 0x58c137851b0622 0x9bc28d83d50ff6)) (q (w 0xe9400140018ff6 0x15f4069854b026a 0x1fec137851b0012 0xde3fd80768047) (w 0xc00281350179 0x10a42c885c50046 0x146c0cf83110692 0x9bc0f787ed02c6)))) (q (q (q (w 0x94003857d0ff6 0x1b1a001c0370012 0x482002c6bf0712 0x1534285400781fe) (w 0x8e23682dc8013 0x1fca012c1f706b5 0x49c30d40378476 0x13620e843d0336)) (q (w 0x205202ec38904e9 0x13a02fc64510ca 0x3dc1a2404f800a 0x3dc002829080ef) (w 0x6b420b86ec800b 0x5dc171816b071e 0x7e407583c0810b 0x155c06f805a8113))) (q (q (w 0x3a413080f50602 0x3c074807e8117 0x47403781090256 0x22c031407f86be) (w 0xd7c0958129001e 0x3d2007c07f023a 0x3c08e8069052e 0x25428b400f81d2)) (q (w 0x8340c3805080ff 0xd7c1848063038a 0x18e14b800f01d2 0x4c0b7854d0065) (w 0x5042a682008117 0x4c036808b02de 0x27403e408b823e 0xad4045813d0476)))))))) (q (q (q (q (q (q (q (w 0x9ec02881a103e2 0x13f41ed820d07b2 0xa5c074806d0322 0x7403180f9023e) (w 0x5f41bc406d801e 0x74074835f00da 0xdf2036c063001e 0x4b415a803101a2)) (q (w 0x223c13d800f003a 0x18c037835f0786 0xf6402880690342 0xa5c074806d0ffa) (w 0x144098803080a3 0x74074806300da 0x3ac0be400f801e 0x140409e82a6803b))) (q (q (w 0x77c3b8403180e2 0x18e25d846a80a3 0x232016c1170059 0x8cc2ce8293000e) (w 0x61c0a5857e800f 0x72202cc05903ce 0x3bc1bd4069825e 0x1c627d837a80db)) (q (w 0x6a203ec3430ea5 0x86423381830106 0x32c244818702aa 0x3c1af81430082) (w 0xd4009833e8107 0x1dbc045c3f107da 0x91c0f587c2811f 0x14ac46283eb036e)))) (q (q (q (w 0x28e0458700813b 0x145a052c08b0ed9 0x1f3c31c8185007a 0x68c05385f30bf2) (w 0xaac051847506be 0x14ac46283eb011e 0x144013855f08fa 0x18c1708044807b)) (q (w 0x11620e81390612 0x9c054854d0105 0xd7c0c380450abe 0x23141f584750286) (w 0x120402340458a56 0x14ac2af80270152 0xc40f44027865e 0x111403c82df0072))) (q (q (w 0x13201cc41d0902 0x1ebc04e849907b2 0x1124016806b0516 0x18c42df82bd047e) (w 0x413781630c86 0x11f419785130346 0xd7c013803900a2 0x11d429588c5008a)) (q (w 0x61f581d9006a 0x9e00080090079 0x3ac13d820d007d 0x5940e5826704be) (w 0x7dc012813f004e 0xfac1198293110e 0x9e009803506be 0x56420b80ed0225))))) (q (q (q (q (w 0x23c1f5855f094a 0x1ac000835f006a 0x4c023832f004e 0x93406440278146) (w 0x17e431c807f078a 0xf42a6882d01e2 0x11c19780270a9e 0x404783eb0146)) (q (w 0x4c01a835f0346 0x9c24080b4804f 0x21c0c440278002 0x1cc240820b014a) (w 0x3cc00085130576 0x1514139832f03de 0x9c0d183eb118a 0x36c1d183a68073))) (q (q (w 0x254208803910b2 0x9bc19f8001011e 0x1514139832f03de 0x68c1f58027118a) (w 0x9fc003402788ea 0xcec2044007801a 0x8cc09b80250b3a 0x9aa006c21f0a8a)) (q (w 0x1fa01cc7fb092a 0x1201ec02b10e2 0xea41d58115064e 0x15ec299852f0382) (w 0x62c0d240058fde 0x4740758267025e 0x85a01dc00f0076 0xcec0d2403f852a)))) (q (q (q (w 0x62022c1d50256 0x168c2ab81250206 0x1360f6809a8033 0x1f0a003c549000d) (w 0xfbc01e405183ee 0x144031c0350792 0x94004815f01de 0x2619f84750466)) (q (w 0x9a42d180970119 0x19c400286310a36 0x9040b9803d06a6 0xd423a81f70416) (w 0x8cc2ce82930a26 0xcfc01a80e30792 0x82c15d80090a26 0x1400388dc800b))) (q (q (w 0x1e0778122800b 0x2fa002c00d0009 0x8d4287844b0892 0x136403f4009800a) (w 0x10c2f98631085a 0xd7c280840d006a 0x4c04a81f708ea 0x3600280e711ba)) (q (w 0x30411b858f017d 0xa24101813f084e 0x1404007802f001a 0x140fb847506be) (w 0x5840c840098012 0xd7403f400d83ee 0xa8c0d2812f078a 0x107c075800d0512)))))) (q (q (q (q (q (w 0xd400780090842 0x11d41af85010026 0x39c46e802703ee 0x140088233000a) (w 0x13f40ce400588ea 0x123c0c3804504ca 0xc1c1ec820d0786 0x1041af803f042a)) (q (w 0xd1c07e400986be 0x9dc06c8194801b 0x16c1fe800d04da 0xcfc14480b1015e) (w 0x31413c80068023 0xb6c345400781de 0x1174008809f000e 0x103420e818708c2))) (q (q (w 0x3bc08e813904ca 0x242518297007e 0x46002801f0532 0x11a424c846d034d) (w 0x108c182825708d6 0xfc004833f0ce2 0xa6401a84a311ba 0x4415782ac804b)) (q (w 0x15040bc4011804a 0xbe0558254804b 0xd41158499034d 0x7ec46e829904fa) (w 0x634212833f08da 0x26004801102e2 0x6340048283007d 0x792004c0110082)))) (q (q (q (w 0x23141d785c10c86 0xd2c06b87d505e2 0xd7c01a8009067e 0x128c01780410532) (w 0xd7c08c805700f6 0x19c412d8041084a 0xa12008c00904b2 0x654136853506a6)) (q (w 0xa2424c84af01c6 0xbe2518035067e 0xd4136804d0329 0x119c0c9837e8087) (w 0x1204121801700b2 0xfc14c802f0086 0xa24002801f0946 0x384049825b049e))) (q (q (w 0x19c4075833f01de 0x44140841d081a 0x1c2004c00904b2 0x16c27e84c507ce) (w 0xf841be40118012 0x4409c81990572 0x240a680ef00b6 0x240a6806c8023)) (q (w 0x5c0fa8010802f 0xc5c23340118012 0x5c008802f8642 0x5e24788208023) (w 0xbc00b820507cd 0x11aa00bc00903ea 0x3bc27e811d054a 0x5e00b8009029a))))) (q (q (q (q (w 0x5c338809304cd 0x46004814d0022 0x5e33880eb04cd 0x5c27e81f30239) (w 0x46004814d0022 0x4bc044825d03c1 0x50c10681a50666 0x5e0c58187001e)) (q (w 0x19c4017c09300e1 0x9e4004814d0502 0x61c070809300b6 0x240a680ef0ce2) (w 0x1c04f403f8022 0x7b4010400781de 0xff4006826d04ee 0x1c05080af043e))) (q (q (w 0x19c4002801f00de 0x9a41408461083a 0x984088805b078a 0x61c12588dd007e) (w 0x240a68011002e 0xac4159850c800f 0x341fe812c801b 0x9843388091043e)) (q (w 0x240a68017007e 0x440c58007034a 0x44402d831d06fa 0x5340778011030e) (w 0x1e004803f04c2 0xff419e812d0349 0x244099821f001a 0xde41bd83130636)))) (q (q (q (w 0x118401f8261000e 0x3bc3388281083a 0x53400880170316 0x13ac28440078012) (w 0x1e9402d854d037e 0x3625182d907c2 0x1a2c190831708c5 0x13ac0a0402186f2)) (q (w 0x15341bd810b0a12 0xf843d2800d00b6 0x3bc251802105b2 0x240a68017030e) (w 0x1c128811d09fa 0x7d40eb40078022 0xb2425a400d80aa 0x4e2008c4fd023a))) (q (q (w 0x10ca010c11d10d6 0x35427280290892 0xa611e850d0a1e 0x220423e841300f9) (w 0x17dc24a86390c2a 0x12b413584950c6e 0x1bc014803f8426 0x126400280c70186)) (q (w 0x237419f8423000e 0xcfc24c803e8053 0x1740ca403f91ba 0x4b406581a50976) (w 0xa401f803507fa 0xdec167824b0216 0x5c0da80550d0e 0x1c010842308d2))))))) (q (q (q (q (q (q (w 0xdfa014c0410012 0xa4164845f03ea 0xa600480070042 0x540ca805f04e9) (w 0x32c0d284bb0a5e 0x126401a83fd025a 0xb3c01f88dd0002 0x2640c5845f0d0e)) (q (w 0x41c131803b0a52 0xa4086810f0166 0x842118041000a 0xe200ac009000e) (w 0x744416864309ca 0x1c24c88dd0a5e 0xa619f8035118a 0x1d428f88ab0495))) (q (q (w 0x3cc014403982f2 0x1ec2014c0090072 0xa41c34017802e 0x1c0108017002a) (w 0x16a014c0410012 0xa41be82d90022 0x1c0108671002a 0x222c02d40118012)) (q (w 0x6bc0ba837905b2 0x84008845b04c6 0x32008c0070012 0x36008825d0012) (w 0x46c00d81570461 0xdec1c381d10282 0xb64006805b0356 0x94c02080070012)))) (q (q (q (w 0x361bc80110ce2 0x41f388730365 0x1c24c88dd078a 0x7d4102832108da) (w 0x44338825d001a 0xbcc297400d8012 0xd446283ad002b 0x12641e283e7004a)) (q (w 0x35c1bc833f000e 0xbfc1788041002e 0x108c00684690592 0x5e008867104ba) (w 0xb2400b81f50171 0x108c12e800d08d2 0x3600880090ce2 0x44006802f0271))) (q (q (w 0x122c1f340178082 0xf8c16588dc8037 0x9a401a88c50036 0xa7c12f8017078a) (w 0x38407580e508ba 0x44006811d0272 0x1c24c80090082 0xbc400a83ae801b)) (q (w 0x4601a80010932 0x5623688af03c9 0xd400a8011032d 0x1c46e800103b2) (w 0x9a400c833f0696 0x155c1af85a301ae 0x128c004800d01de 0x53c384400188ea))))) (q (q (q (q (w 0x1e390878f0ee2 0x4140e8400983c6 0xc40b6400d86be 0x74024800b083e) (w 0x32410780688017 0x153c006800b06fe 0x4002835f001e 0xcfa005c2ab08ea)) (q (w 0xf41e2800b00c6 0x9c0008493006a 0x240e9400b91ba 0x7c0058013067e) (w 0x401582ab000a 0x210c003400991ba 0x191c30a833f03a6 0x7c01a88c50a5e))) (q (q (w 0x39c01582ab000a 0x2410e80010012 0x8c46e40079106 0x1e0008007012a) (w 0x42a2829902b9 0x1c1364009800e 0x63c080400b8012 0x19a005c00b0e32)) (q (w 0x2e005854d105a 0x8ec24088850065 0x3e00380010a26 0x3e007803711b9) (w 0x14c1a9889108f1 0xa2429a864510ca 0xac19f8035118a 0x8bc073821d0102)))) (q (q (q (w 0x2c0f680070002 0x460078005003e 0x2401a80270079 0x5600888dd0002) (w 0x13c108815300ed 0xd5413b87e30176 0x13e4006822106ae 0x7b4448849303fe)) (q (w 0x15dc0078005003e 0x18423a86450b72 0x162c32187fb0016 0x1c0048035004e) (w 0xcfc00888dd0002 0x541e283d30792 0x190c3fd800b116a 0x1c01a80270b16))) (q (q (w 0x4446e80090002 0x1914432826b00a6 0xac00480350b16 0x3c00380050002) (w 0x2600888dd004e 0x21400981b10069 0xe3437686e3082e 0x7b40038001105a)) (q (w 0x2c0078005003e 0x1c06680090a9a 0x4416828c8003 0xa32000c0090a9a) (w 0x415f400580ca 0x190c0018714800f 0xd446e828b0a66 0x7c03280f3031e)))))) (q (q (q (w 0xe0458001065e 0x20b401a854d04e9 0x11a004c06501e6 0x194000832f01e6) (w 0x2c11f802c8017 0xc0de80030012 0xe240b940038e9e 0x2600181bd0b1e)) (q (w 0x12a005c18f0009 0x7c00588dd0542 0xc000832f0012 0x3cc0024009867e) (w 0x260048005806a 0x77400183890329 0x1a001c0090026 0x2400980030902))) (w 0x415e80048007 0xb780030556 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h90 h96 h100 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1857160 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1263 u90 90),(R (R Z2431 u107 107) u112 112),Z3787⟩,⟨(R u71 (R u70 Z344 70) 71),Z1516,Z2768,Z3943⟩,⟨(R u70 Z664 70),Z1886,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4038 u107 107)⟩,⟨Z1032,(R (R Z2169 u108 108) u122 122),Z3412,Z4138⟩⟩,⟨⟨(R u6 (R u1 Z36 1) 6),Z1377,(R u121 Z2529 121),Z3854⟩,⟨Z421,(R u96 Z1570 96),Z2814,Z3971⟩,⟨(R u71 Z723 71),(R u70 Z1951 70),Z3204,(R Z4059 u90 90)⟩,⟨(R u70 Z1086 70),Z2276,Z3517,Z4167⟩⟩,⟨⟨Z163,Z1428,(R Z2644 u123 123),Z3881⟩,⟨(R Z522 u107 107),(R u1 Z1644 1),Z2847,(R Z3992 u100 100)⟩,⟨(R u65 Z837 65),(R u48 Z2025 48),Z3291,Z4084⟩,⟨(R u7 Z1130 7),(R Z2327 u125 125),Z3591,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1477 u125 125),Z2745,(R Z3916 u100 100)⟩,⟨Z612,(R (R Z1745 u100 100) u114 114),Z2887,Z4018⟩,⟨Z942,(R u121 Z2098 121),Z3335,Z4118⟩,⟨Z1190,Z2365,Z3719,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z1294 u58 58),(R u48 (R u44 Z2440 44) 48),Z3803⟩,⟨(R u1 Z373 1),Z1534,Z2783,(R Z3947 u90 90)⟩,⟨(R u70 Z673 70),Z1895,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4044⟩,⟨Z1041,(R u48 (R u44 Z2228 44) 48),Z3427,Z4155⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1389,(R u50 Z2548 50),Z3861⟩,⟨Z437,Z1576,Z2823,Z3976⟩,⟨(R u71 Z730 71),(R u7 Z1976 7),(R (R Z3209 u122 122) u125 125),Z4063⟩,⟨(R u70 Z1097 70),(R Z2297 u61 61),Z3546,(R u70 Z1097 70)⟩⟩,⟨⟨(R u6 Z261 6),(R Z1453 u61 61),Z2682,Z3885⟩,⟨Z527,(R u65 Z1673 65),Z2854,(R Z3996 u107 107)⟩,⟨(R u50 Z860 50),(R (R Z2059 u100 100) u112 112),(R u96 Z3303 96),Z4088⟩,⟨(R u71 Z1146 71),(R u48 Z2332 48),Z3610,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1481,(R Z2751 u125 125),(R Z3920 u107 107)⟩,⟨Z622,(R (R Z1794 u100 100) u107 107),Z2896,Z4023⟩,⟨(R Z973 u52 52),Z2117,Z3353,Z4122⟩,⟨Z1212,(R Z2381 u112 112),Z3735,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1346 u59 59),(R u57 (R u50 Z2493 50) 57),Z3827⟩,⟨(R u65 Z396 65),(R Z1555 u32 32),Z2794,(R Z3956 u100 100)⟩,⟨(R u70 Z679 70),(R u6 Z1925 6),(R (R Z3103 u108 108) u123 123),(R Z4048 u90 90)⟩,⟨(R Z1053 u69 69),(R u48 (R u44 Z2234 44) 48),Z3446,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1406 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3873⟩,⟨Z454,(R u96 Z1625 96),Z2836,Z3981⟩,⟨(R u96 Z771 96),(R u71 Z1994 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4071⟩,⟨Z1105,Z2303,Z3568,Z1105⟩⟩,⟨⟨(R u70 Z274 70),Z1459,Z2700,Z3903⟩,⟨Z556,(R u50 Z1701 50),Z2859,Z4009⟩,⟨Z898,(R u57 Z2074 57),Z3318,(R Z4104 u100 100)⟩,⟨(R u71 Z1153 71),(R u48 Z2341 48),Z3645,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1490,Z2755,Z3930⟩,⟨Z633,Z1852,Z2909,Z4029⟩,⟨Z981,(R u44 Z2128 44),Z3376,(R Z4128 u107 107)⟩,⟨(R u57 Z1225 57),(R u48 Z2388 48),Z3763,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1372 u123 123),(R u57 Z2503 57),Z3833⟩,⟨(R u65 Z408 65),(R u96 Z1564 96),Z2806,(R Z3960 u107 107)⟩,⟨(R u7 Z706 7),(R u70 Z1941 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4053 u90 90) u107 107)⟩,⟨(R u6 Z1071 6),(R u48 (R u44 Z2241 44) 48),Z3501,Z4163⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1418 96),(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨Z480,(R u96 Z1636 96),Z2843,Z3985⟩,⟨(R u65 Z828 65),(R u71 Z2003 71),(R (R Z3258 u123 123) u125 125),Z4076⟩,⟨(R u7 Z1124 7),Z2317,Z3575,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1466,Z2729,(R Z3907 u90 90)⟩,⟨Z590,Z1724,(R Z2883 u64 64),Z4014⟩,⟨Z907,(R u57 Z2081 57),Z3323,(R Z4110 u100 100)⟩,⟨Z1163,Z2360,Z3696,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1505 u32 32),Z2761,Z3934⟩,⟨(R u6 Z650 6),(R Z1875 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4033⟩,⟨Z1002,(R (R Z2164 u108 108) u122 122),Z3385,Z4134⟩,⟨(R u121 Z1257 121),Z2422,Z3780,(R u121 Z1257 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1291 u58 58),(R (R Z2433 u107 107) u112 112),Z3789⟩,⟨(R u71 (R u70 Z345 70) 71),Z1517,(R u50 Z2771 50),Z3944⟩,⟨(R u70 Z667 70),Z1889,Z3052,Z4039⟩,⟨Z1034,(R u44 Z2175 44),Z3413,Z4139⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),Z1378,(R u121 Z2531 121),Z3858⟩,⟨Z424,Z1571,Z2815,Z3972⟩,⟨(R u71 Z726 71),(R u7 Z1968 7),(R (R Z3205 u122 122) u125 125),(R Z4060 u90 90)⟩,⟨(R u70 Z1091 70),Z2278,Z3519,(R u70 Z1091 70)⟩⟩,⟨⟨(R Z189 u100 100),Z1440,(R Z2646 u123 123),Z3882⟩,⟨(R Z524 u107 107),(R u1 Z1647 1),Z2849,Z3993⟩,⟨Z847,(R u48 Z2028 48),Z3295,Z4085⟩,⟨(R u71 Z1139 71),(R Z2328 u125 125),Z3593,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1478 u125 125),(R Z2747 u125 125),Z3917⟩,⟨Z616,Z1754,Z2889,(R Z4020 u100 100)⟩,⟨Z945,(R u121 Z2100 121),Z3339,Z4119⟩,⟨(R u96 Z1194 96),Z2372,Z3725,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1322,(R (R u48 Z2459 48) u64 64),Z3806⟩,⟨(R u1 Z377 1),Z1547,Z2787,(R Z3948 u90 90)⟩,⟨(R u70 Z674 70),(R Z1900 u69 69),(R (R Z3100 u122 122) u123 123),Z4045⟩,⟨Z1045,(R u48 (R u44 Z2229 44) 48),Z3441,Z4156⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1390,(R u50 Z2551 50),Z3863⟩,⟨Z440,Z1586,Z2833,Z3978⟩,⟨(R u71 Z732 71),(R u7 Z1977 7),Z3211,(R Z4065 u100 100)⟩,⟨(R u70 Z1099 70),(R Z2299 u61 61),Z3563,(R u70 Z1099 70)⟩⟩,⟨⟨(R u6 Z262 6),(R Z1454 u61 61),Z2691,Z3886⟩,⟨Z529,(R u65 Z1676 65),Z2855,Z3997⟩,⟨(R u50 Z863 50),Z2064,(R u96 Z3305 96),Z4089⟩,⟨(R u71 Z1148 71),(R u48 Z2333 48),Z3620,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1486,(R Z2752 u125 125),Z3921⟩,⟨Z625,(R (R Z1796 u100 100) u107 107),Z2898,Z4026⟩,⟨(R Z974 u52 52),(R u44 Z2121 44),Z3372,(R Z4123 u107 107)⟩,⟨Z1216,Z2382,Z3739,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1359,(R u57 (R u50 Z2496 50) 57),Z3828⟩,⟨(R u65 Z399 65),(R u96 Z1561 96),(R Z2800 u114 114),Z3957⟩,⟨(R u7 Z697 7),(R u70 Z1935 70),Z3158,(R Z4049 u90 90)⟩,⟨(R Z1056 u69 69),(R u48 (R u44 Z2235 44) 48),Z3470,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1408 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874⟩,⟨Z460,(R u96 Z1629 96),Z2837,Z3982⟩,⟨(R Z787 u112 112),(R u71 Z1999 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4072⟩,⟨(R u7 Z1116 7),Z2304,Z3570,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z276 70),Z1460,Z2707,Z3904⟩,⟨(R Z575 u108 108),(R u50 Z1705 50),Z2862,Z4010⟩,⟨Z900,(R u57 Z2076 57),Z3319,(R Z4107 u100 100)⟩,⟨(R u71 Z1155 71),(R u48 Z2343 48),Z3651,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1491,(R u50 Z2758 50),Z3931⟩,⟨(R u6 Z635 6),Z1858,(R u57 Z2926 57),Z4030⟩,⟨Z986,(R u44 Z2132 44),Z3378,(R Z4129 u107 107)⟩,⟨(R u57 Z1229 57),(R u48 Z2390 48),Z3775,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1373 u123 123),(R u57 Z2505 57),Z3835⟩,⟨(R u65 Z409 65),(R u96 Z1566 96),Z2807,Z3961⟩,⟨(R u71 Z714 71),(R u70 Z1944 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4054 u90 90)⟩,⟨(R u6 Z1073 6),(R u48 (R u44 Z2242 44) 48),Z3510,Z4164⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1419 96),(R (R Z2618 u52 52) u59 59),Z3878⟩,⟨Z484,(R u96 Z1637 96),Z2844,Z3986⟩,⟨(R u65 Z830 65),(R u71 Z2004 71),(R (R Z3259 u123 123) u125 125),(R Z4078 u100 100)⟩,⟨(R u7 Z1126 7),(R Z2323 u125 125),Z3579,(R u7 Z1126 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1468,Z2730,(R Z3908 u90 90)⟩,⟨Z599,(R (R Z1742 u100 100) u114 114),(R (R Z2884 u52 52) u64 64),Z4015⟩,⟨Z924,(R u57 Z2083 57),Z3328,(R Z4111 u100 100)⟩,⟨Z1176,Z2361,Z3701,Z1176⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1509 96),Z2762,Z3935⟩,⟨(R u6 Z651 6),Z1880,(R u121 Z2942 121),Z4034⟩,⟨Z1004,(R (R Z2166 u108 108) u122 122),Z3386,Z4135⟩,⟨(R u121 Z1258 121),Z2424,Z3783,(R u121 Z1258 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1292 u58 58),(R u48 (R u44 Z2436 44) 48),Z3792⟩,⟨Z368,(R u96 Z1522 96),Z2781,Z3945⟩,⟨(R u70 Z668 70),Z1890,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4042⟩,⟨Z1035,(R Z2196 u59 59),Z3415,Z4153⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1379,(R u121 Z2532 121),Z3859⟩,⟨Z431,Z1573,Z2817,Z3973⟩,⟨(R u71 Z727 71),(R u7 Z1971 7),(R (R Z3206 u122 122) u125 125),(R Z4061 u90 90)⟩,⟨(R u70 Z1093 70),Z2283,Z3524,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1450 u61 61),Z2678,Z3883⟩,⟨(R Z525 u107 107),(R u1 Z1659 1),Z2850,Z3994⟩,⟨(R u50 Z854 50),Z2034,(R u96 Z3297 96),Z4086⟩,⟨(R u71 Z1142 71),Z2329,Z3596,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1479 u125 125),(R Z2748 u125 125),Z3918⟩,⟨Z618,Z1768,Z2890,Z4021⟩,⟨Z947,(R u121 Z2107 121),Z3341,Z4120⟩,⟨(R u96 Z1200 96),Z2374,Z3729,(R u96 Z1200 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1344 u59 59),Z2488,Z3823⟩,⟨(R u1 Z379 1),Z1549,Z2788,Z3950⟩,⟨(R u70 Z676 70),(R Z1901 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4046⟩,⟨Z1048,(R u48 (R u44 Z2230 44) 48),Z3443,Z4157⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1391,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3866⟩,⟨Z443,(R u96 Z1614 96),Z2834,Z3979⟩,⟨Z735,(R u71 Z1988 71),Z3231,(R Z4067 u107 107)⟩,⟨(R u70 Z1100 70),(R Z2300 u61 61),Z3564,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 Z263 6),Z1455,(R (R Z2696 u100 100) u114 114),Z3897⟩,⟨(R u44 Z531 44),(R u65 Z1679 65),Z2856,Z3998⟩,⟨(R (R Z895 u90 90) u114 114),(R u57 Z2070 57),(R u96 Z3308 96),(R Z4102 u100 100)⟩,⟨(R u71 Z1150 71),Z2335,Z3633,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1487,Z2753,Z3922⟩,⟨(R Z627 u69 69),Z1800,Z2903,Z4027⟩,⟨(R Z975 u52 52),Z2124,Z3373,(R Z4126 u107 107)⟩,⟨(R u57 Z1220 57),(R u48 Z2383 48),Z3756,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1370 u123 123),(R u57 (R u50 Z2497 50) 57),Z3829⟩,⟨(R u65 Z402 65),(R u96 Z1562 96),(R Z2801 u114 114),Z3958⟩,⟨(R u7 Z700 7),(R u70 Z1938 70),Z3178,(R (R Z4051 u90 90) u100 100)⟩,⟨(R u6 Z1063 6),(R u48 (R u44 Z2236 44) 48),Z3472,Z4161⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1410,Z2594,Z3875⟩,⟨(R Z468 u90 90),(R u96 Z1634 96),Z2840,(R Z3983 u90 90)⟩,⟨(R u1 Z798 1),(R u71 Z2000 71),(R (R Z3237 u59 59) u61 61),Z4073⟩,⟨(R u7 Z1118 7),Z2306,Z3572,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1462,Z2713,Z3905⟩,⟨(R Z579 u108 108),(R u50 Z1707 50),(R (R Z2880 u52 52) u64 64),Z4011⟩,⟨Z903,(R u57 Z2078 57),Z3320,(R Z4108 u100 100)⟩,⟨(R u71 Z1156 71),(R u48 Z2345 48),Z3661,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1499,(R u50 Z2759 50),Z3932⟩,⟨(R u6 Z638 6),Z1864,(R u57 Z2927 57),Z4031⟩,⟨Z998,(R Z2142 u58 58),Z3382,(R Z4130 u107 107)⟩,⟨(R u57 Z1234 57),(R u48 Z2392 48),Z3776,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1374 u123 123),(R u121 Z2525 121),Z3837⟩,⟨(R u65 Z411 65),(R u96 Z1567 96),Z2808,Z3968⟩,⟨(R u71 Z720 71),(R u70 Z1949 70),(R (R Z3183 u58 58) u61 61),(R Z4057 u90 90)⟩,⟨(R u6 Z1074 6),(R u44 Z2243 44),Z3512,Z4165⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1420 96),(R Z2641 u123 123),Z3879⟩,⟨Z495,(R u96 Z1638 96),Z2845,Z3988⟩,⟨(R u65 Z832 65),Z2005,(R (R Z3260 u123 123) u125 125),(R Z4080 u107 107)⟩,⟨(R u7 Z1127 7),(R Z2325 u125 125),Z3581,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 Z292 7),Z1471,Z2739,Z3910⟩,⟨(R Z602 u5 5),(R (R Z1743 u100 100) u114 114),(R (R Z2885 u52 52) u64 64),(R Z4016 u90 90)⟩,⟨Z933,Z2086,Z3331,(R Z4112 u100 100)⟩,⟨(R Z1184 u32 32),Z2362,Z3703,(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1510 96),(R u50 Z2764 50),Z3936⟩,⟨(R u6 Z653 6),Z1883,(R u121 Z2943 121),(R Z4036 u100 100)⟩,⟨Z1009,(R (R Z2167 u108 108) u122 122),Z3388,Z4136⟩,⟨(R u121 Z1260 121),(R (R Z2429 u107 107) u112 112),Z3784,(R u121 Z1260 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1293 u58 58),(R u48 Z2437 48),Z3801⟩,⟨(R u1 Z370 1),(R u96 Z1523 96),Z2782,Z3946⟩,⟨(R u70 Z670 70),Z1892,Z3096,Z4043⟩,⟨Z1039,(R u48 (R u44 Z2224 44) 48),Z3417,Z4154⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1383,(R Z2537 u114 114),Z3860⟩,⟨Z433,Z1575,Z2820,Z3975⟩,⟨(R u71 Z729 71),(R u7 Z1974 7),(R (R Z3207 u122 122) u125 125),(R Z4062 u90 90)⟩,⟨(R u70 Z1095 70),Z2287,Z3545,(R u70 Z1095 70)⟩⟩,⟨⟨(R u6 Z258 6),(R Z1451 u61 61),Z2680,Z3884⟩,⟨(R Z526 u107 107),(R u65 Z1670 65),Z2853,(R Z3995 u107 107)⟩,⟨Z856,Z2040,Z3301,Z4087⟩,⟨(R u71 Z1144 71),(R u48 Z2331 48),Z3598,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1480 u125 125),(R Z2750 u125 125),(R Z3919 u107 107)⟩,⟨Z619,Z1769,Z2892,(R Z4022 u107 107)⟩,⟨Z952,(R u121 Z2109 121),Z3352,Z4121⟩,⟨(R u96 Z1204 96),(R Z2379 u112 112),Z3733,(R u96 Z1204 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1345 u59 59),(R u57 (R u50 Z2490 50) 57),Z3826⟩,⟨(R u1 Z386 1),Z1550,Z2793,(R Z3955 u100 100)⟩,⟨(R u70 Z677 70),(R u6 Z1923 6),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4047⟩,⟨(R Z1051 u69 69),(R u44 Z2232 44),Z3445,Z4158⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1400 u32 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3868⟩,⟨Z451,(R u96 Z1617 96),Z2835,Z3980⟩,⟨(R Z760 u32 32),(R u71 Z1993 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4068⟩,⟨(R u70 Z1103 70),(R Z2302 u61 61),Z3566,(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1457,(R (R Z2697 u100 100) u114 114),Z3901⟩,⟨(R u44 Z543 44),Z1693,Z2857,Z4007⟩,⟨(R (R Z896 u90 90) u114 114),(R u57 Z2072 57),Z3317,(R (R Z4103 u100 100) u107 107)⟩,⟨(R u71 Z1152 71),Z2339,Z3644,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1488,(R u50 Z2754 50),Z3928⟩,⟨(R Z628 u69 69),(R u44 Z1804 44),Z2904,Z4028⟩,⟨(R Z977 u52 52),Z2126,Z3375,(R Z4127 u107 107)⟩,⟨(R u57 Z1223 57),(R u48 Z2385 48),Z3762,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1371 u123 123),(R u57 Z2499 57),Z3830⟩,⟨(R u65 Z405 65),(R u96 Z1563 96),(R Z2805 u114 114),(R Z3959 u107 107)⟩,⟨(R u7 Z703 7),(R u70 Z1940 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4052 u90 90)⟩,⟨(R u6 Z1067 6),(R u48 (R u44 Z2240 44) 48),Z3500,Z4162⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1411,(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z477,(R u96 Z1635 96),Z2841,(R Z3984 u90 90)⟩,⟨(R u1 Z811 1),(R u71 Z2002 71),Z3245,Z4075⟩,⟨(R u7 Z1120 7),Z2311,Z3574,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1465,(R Z2721 u61 61),Z3906⟩,⟨Z580,Z1715,(R (R Z2881 u52 52) u64 64),Z4013⟩,⟨Z905,(R u57 Z2080 57),Z3321,(R Z4109 u100 100)⟩,⟨Z1158,Z2348,Z3663,Z1158⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1500,(R u50 Z2760 50),Z3933⟩,⟨(R u6 Z644 6),(R Z1874 u5 5),(R u57 Z2928 57),(R Z4032 u90 90)⟩,⟨Z1001,Z2161,Z3384,(R Z4131 u107 107)⟩,⟨(R u121 Z1255 121),Z2394,Z3778,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1375,(R u121 Z2528 121),Z3839⟩,⟨Z417,(R u96 Z1569 96),Z2811,Z3970⟩,⟨(R u71 Z721 71),(R u70 Z1950 70),Z3200,(R Z4058 u90 90)⟩,⟨(R u6 Z1076 6),(R u44 Z2247 44),Z3515,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1421,(R Z2642 u123 123),Z3880⟩,⟨Z496,(R u96 Z1639 96),Z2846,(R Z3991 u100 100)⟩,⟨(R u65 Z834 65),(R u48 Z2019 48),(R (R Z3263 u123 123) u125 125),Z4081⟩,⟨(R u7 Z1129 7),(R Z2326 u125 125),Z3589,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1476 u125 125),Z2742,(R Z3915 u100 100)⟩,⟨Z610,(R Z1744 u114 114),Z2886,Z4017⟩,⟨Z939,(R u121 Z2096 121),Z3333,(R Z4113 u107 107)⟩,⟨(R Z1187 u32 32),Z2363,Z3710,(R Z1187 u32 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1511 96),(R u50 Z2765 50),Z3938⟩,⟨(R u70 Z661 70),Z1884,(R u121 Z2944 121),Z4037⟩,⟨(R Z1027 u5 5),(R Z2168 u122 122),Z3390,Z4137⟩,⟨(R u121 Z1261 121),(R (R Z2430 u107 107) u112 112),Z3786,(R u121 Z1261 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
