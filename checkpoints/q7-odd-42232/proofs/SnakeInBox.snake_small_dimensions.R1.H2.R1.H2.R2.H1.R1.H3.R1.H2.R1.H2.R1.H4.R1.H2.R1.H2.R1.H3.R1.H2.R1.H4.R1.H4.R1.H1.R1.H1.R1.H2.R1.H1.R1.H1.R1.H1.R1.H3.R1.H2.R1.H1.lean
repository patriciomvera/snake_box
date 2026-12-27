import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1643516 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11732412989545260630046) (lf 62129856897103) (lf 141841429446674)) (node (lf 4093878293) (lf 7969930299079227113608) (lf 140754603065534) (lf 4093878293)) (node (lf 26940786663461) (lf 745555) (lf 3178833) (lf 26940786663461)) (node (lf 483379) (lf 9445746397715736690848) (lf 128653061865496) (lf 483379))) (node (node (lf 148439304618014) (lf 9371806279240076607646) (lf 140203907735727) (lf 148439304618014)) (node (lf 6375858207) (lf 5167996997) (lf 3350935) (lf 6375858207)) (node (lf 102816082649251) (lf 12765570287955625000986) (lf 3375461) (lf 102816082649251)) (node (lf 11437260579666835947542) (lf 195720318058532) (lf 128655075131446) (lf 11437260579666835947542))) (node (node (lf 204821) (lf 13624713411) (lf 1657386792527724592) (lf 204821)) (node (lf 15100813469) (lf 5436465227) (lf 3162395) (lf 15100813469)) (node (lf 15906218149) (lf 6510321741) (lf 3441009) (lf 15906218149)) (node (lf 12416639145) (lf 16175145129) (lf 1966192) (lf 12416639145))) (node (node (lf 50031738707987) (lf 1630279) (lf 17248886969) (lf 50031738707987)) (node (lf 95119098552483) (lf 8781650092566125297862) (lf 3522869) (lf 95119098552483)) (node (lf 12819226791) (lf 140202833862815) (lf 3441021) (lf 12819226791)) (node (lf 103366643761306) (lf 7584194667) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13020446866) (lf 12819325087) (lf 69826438324327) (lf 13020446866)) (node (lf 12684861595) (lf 1663051) (lf 17249067233) (lf 12684861595)) (node (lf 97318121824393) (lf 186923151409220) (lf 3473749) (lf 97318121824393)) (node (lf 3691405347) (lf 811075) (lf 109962437656616) (lf 3691405347))) (node (node (lf 13825851550) (lf 17248542905) (lf 140203773485263) (lf 13825851550)) (node (lf 14966595743) (lf 7315497029) (lf 3547567) (lf 14966595743)) (node (lf 837765199746654370) (lf 122610245001371) (lf 3359079) (lf 837765199746654370)) (node (lf 101167352037526) (lf 131407277777063) (lf 126456320278586) (lf 101167352037526))) (node (node (lf 87421443301523) (lf 4899512387) (lf 9445818464107210014896) (lf 87421443301523)) (node (lf 6644129827) (lf 6375989319) (lf 3277089) (lf 6644129827)) (node (lf 4228259887) (lf 123709890977949) (lf 3391859) (lf 4228259887)) (node (lf 1515673) (lf 61030076801099) (lf 131956025983066) (lf 1515673))) (node (node (lf 120407194837147) (lf 127007486189767) (lf 25502253116) (lf 120407194837147)) (node (lf 1368103) (lf 62128917192781) (lf 3522871) (lf 1368103)) (node (lf 1450033) (lf 1144037465621381278) (lf 3359103) (lf 1450033)) (node (lf 4094124061) (lf 925805) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 13423018121) (lf 17114325175) (lf 132507192090855) (lf 13423018121)) (node (lf 14832378013) (lf 120410416455883) (lf 2105585) (lf 14832378013)) (node (lf 8560118005452542083208) (lf 186923151294484) (lf 3391835) (lf 8560118005452542083208)) (node (lf 3422855189) (lf 7181459491) (lf 128654135607336) (lf 3422855189))) (node (node (lf 10403094675) (lf 1153025970829459616) (lf 9372026984762366017742) (lf 10403094675)) (node (lf 12819095703) (lf 15906480331) (lf 3260685) (lf 12819095703)) (node (lf 7315365933) (lf 120960977551514) (lf 3359083) (lf 7315365933)) (node (lf 3825655833) (lf 130857454854310) (lf 126457259802696) (lf 3825655833))) (node (node (lf 100066162573463) (lf 5167980613) (lf 811091) (lf 100066162573463)) (node (lf 93469629776035) (lf 14966989007) (lf 3309867) (lf 93469629776035)) (node (lf 7449600047) (lf 69825498701915) (lf 3539315) (lf 7449600047)) (node (lf 11584834534455804051498) (lf 131407546245323) (lf 131956428636256) (lf 11584834534455804051498))) (node (node (lf 120409073901723) (lf 44535120453701) (lf 69826438225983) (lf 120409073901723)) (node (lf 100617059377319) (lf 132505178595529) (lf 3440955) (lf 100617059377319)) (node (lf 11879702701) (lf 1585320401457348640) (lf 3473791) (lf 11879702701)) (node (lf 12685107373) (lf 132507057873069) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1417373) (lf 140200551866551) (lf 140203907735783) (lf 1417373)) (node (lf 4228112411) (lf 129207314800843) (lf 3187075) (lf 4228112411)) (node (lf 10994736874783114616866) (lf 14564270233) (lf 3408225) (lf 10994736874783114616866)) (node (lf 1387141673934684180) (lf 195720318304324) (lf 109963377180726) (lf 1387141673934684180))) (node (node (lf 1677893651) (lf 4765294659) (lf 9372026984762097385646) (lf 1677893651)) (node (lf 1318945) (lf 14832738501) (lf 3244303) (lf 1318945)) (node (lf 15906218155) (lf 6510321755) (lf 3285391) (lf 15906218155)) (node (lf 12416639145) (lf 132506789404841) (lf 1785946) (lf 12416639145))) (node (node (lf 7969822190145161560200) (lf 112163609419970) (lf 2105577) (lf 7969822190145161560200)) (node (lf 3020234789) (lf 16040714443) (lf 3391797) (lf 3020234789)) (node (lf 16040468655) (lf 123710025195727) (lf 3219847) (lf 16040468655)) (node (lf 105015911211163) (lf 1071986469458493610) (lf 139653412798566) (lf 105015911211163))) (node (node (lf 1286173) (lf 119310502125705) (lf 1720444884026638398) (lf 1286173)) (node (lf 127005875298467) (lf 132506252353737) (lf 3342663) (lf 127005875298467)) (node (lf 16174686381) (lf 123709622460577) (lf 1245208) (lf 16174686381)) (node (lf 69823216705591) (lf 1957999) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 1335443) (lf 11732696719070832476190) (lf 62129856897071) (lf 1335443)) (node (lf 6241624093) (lf 8560226109437932765320) (lf 140754602934462) (lf 6241624093)) (node (lf 10920724719606218145828) (lf 680003) (lf 3375445) (lf 10920724719606218145828)) (node (lf 417827) (lf 9445746396616225063072) (lf 131951596797976) (lf 417827))) (node (node (lf 1433759) (lf 12819341489) (lf 140203773485287) (lf 1433759)) (node (lf 10805829787) (lf 5436448837) (lf 3449251) (lf 10805829787)) (node (lf 129204361715875) (lf 12765561280206010400794) (lf 3391845) (lf 129204361715875)) (node (lf 11437233557518980268054) (lf 1892455) (lf 131953610063926) (lf 11437233557518980268054))) (node (node (lf 237589) (lf 13624729795) (lf 141303419314385) (lf 237589)) (node (lf 15100813465) (lf 6376005711) (lf 3195163) (lf 15100813465)) (node (lf 15906349229) (lf 6510321693) (lf 3457393) (lf 15906349229)) (node (lf 12416639129) (lf 15638012073) (lf 2080894) (lf 12416639129))) (node (node (lf 10404224882845128286226) (lf 56630151028807) (lf 15638143161) (lf 10404224882845128286226)) (node (lf 11275640994) (lf 1712209) (lf 3359031) (lf 11275640994)) (node (lf 16040452263) (lf 140202699612367) (lf 3473789) (lf 16040452263)) (node (lf 104466155389082) (lf 7584194667) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 40134926082057) (lf 17114325179) (lf 69826438291535) (lf 40134926082057)) (node (lf 14832345243) (lf 58829040083011) (lf 2105599) (lf 14832345243)) (node (lf 128104984289417) (lf 186923151409172) (lf 3490133) (lf 128104984289417)) (node (lf 3691405331) (lf 811043) (lf 1376296) (lf 3691405331))) (node (node (lf 1812111379) (lf 12819243169) (lf 140203773485231) (lf 1812111379)) (node (lf 10671579287) (lf 14027432139) (lf 3383707) (lf 10671579287)) (node (lf 1053937981860438178) (lf 122060556427466) (lf 3408231) (lf 1053937981860438178)) (node (lf 104465886920854) (lf 128108608413863) (lf 131953878499386) (lf 104465886920854))) (node (node (lf 100615582834835) (lf 5167947843) (lf 9445818464107209818288) (lf 100615582834835)) (node (lf 11208532131) (lf 7449862223) (lf 3408169) (lf 11208532131)) (node (lf 4228243499) (lf 121510666272924) (lf 3424627) (lf 4228243499)) (node (lf 12416524441) (lf 61030076801067) (lf 139652607492186) (lf 12416524441))) (node (node (lf 120409073885339) (lf 127007486173379) (lf 25502122044) (lf 120409073885339)) (node (lf 56628003282983) (lf 62128917192777) (lf 3178809) (lf 56628003282983)) (node (lf 62125695672361) (lf 1843297) (lf 3383707) (lf 62125695672361)) (node (lf 499771) (lf 893005) (lf 499771) (lf 499771)))) (node (node (node (lf 13423149193) (lf 17114325167) (lf 140203907735787) (lf 13423149193)) (node (lf 12684861589) (lf 120410282221763) (lf 2105569) (lf 12684861589)) (node (lf 8560118009301034123400) (lf 15101272265) (lf 3440987) (lf 8560118009301034123400)) (node (lf 1387141674337452068) (lf 7315677253) (lf 131952670539816) (lf 1387141674337452068))) (node (node (lf 10403111059) (lf 1153025970829394080) (lf 9372026984762366017710) (lf 10403111059)) (node (lf 14966579351) (lf 14027432133) (lf 3293453) (lf 14966579351)) (node (lf 11879686315) (lf 122060489179290) (lf 3391851) (lf 11879686315)) (node (lf 31339772715033) (lf 127558852591782) (lf 128656283091016) (lf 31339772715033))) (node (node (lf 100066162565266) (lf 598085) (lf 811059) (lf 100066162565266)) (node (lf 1351717) (lf 16040730831) (lf 3178801) (lf 1351717)) (node (lf 11879702699) (lf 69825498701903) (lf 3252619) (lf 11879702699)) (node (lf 11584834534455804051482) (lf 131407411765419) (lf 139653010145376) (lf 11584834534455804051482))) (node (node (lf 120409073868947) (lf 1477224663142137864) (lf 210015244632158) (lf 120409073868947)) (node (lf 127005338443943) (lf 132506252353743) (lf 3522875) (lf 127005338443943)) (node (lf 11879702697) (lf 1585320401457250336) (lf 92369177608216) (lf 11879702697)) (node (lf 12685107357) (lf 131957302051020) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1679517) (lf 140200551866543) (lf 132507192058063) (lf 1679517)) (node (lf 6375596059) (lf 129207314768067) (lf 3195139) (lf 6375596059)) (node (lf 102816082665643) (lf 123159866572952) (lf 3440993) (lf 102816082665643)) (node (lf 1387141674337337364) (lf 195720318304292) (lf 1490998) (lf 1387141674337337364))) (node (node (lf 1946329107) (lf 6644342851) (lf 1974385) (lf 1946329107)) (node (lf 1297054836638056472) (lf 15906611405) (lf 3260687) (lf 1297054836638056472)) (node (lf 12685025453) (lf 53332555816989) (lf 3309935) (lf 12685025453)) (node (lf 12416639129) (lf 15638257865) (lf 1835104) (lf 12416639129))) (node (node (lf 1269787) (lf 13423386818) (lf 2105561) (lf 1269787)) (node (lf 3020234789) (lf 14966972615) (lf 3424565) (lf 3020234789)) (node (lf 11745452199) (lf 140202833862875) (lf 3375485) (lf 11745452199)) (node (lf 104466222637226) (lf 129758144315562) (lf 131957099724906) (lf 104466222637226))) (node (node (lf 6241361947) (lf 128107132035269) (lf 141304358756543) (lf 6241361947)) (node (lf 819750800968704162) (lf 1008921229322191048) (lf 3457353) (lf 819750800968704162)) (node (lf 16174686377) (lf 9445746397716005191888) (lf 119856968712216) (lf 16174686377)) (node (lf 69823216705583) (lf 62129856929895) (lf 69823216705583) (lf 69823216705583))))) (node (node (node (node (lf 1597587) (lf 12819325111) (lf 69826572574799) (lf 1597587)) (node (lf 10805813403) (lf 8560262142083443769480) (lf 140203706269886) (lf 10805813403)) (node (lf 10920724719606218145800) (lf 679955) (lf 3391829) (lf 10920724719606218145800)) (node (lf 417811) (lf 843875) (lf 100066832859176) (lf 417811))) (node (node (lf 1695903) (lf 12819308721) (lf 131407411994831) (lf 1695903)) (node (lf 10805829783) (lf 6241787981) (lf 3482023) (lf 10805829783)) (node (lf 129205167055019) (lf 12765570287405265141786) (lf 3424613) (lf 129205167055019)) (node (lf 104465954168998) (lf 1612349146651181126) (lf 139650191573046) (lf 104465954168998))) (node (node (lf 10470203538) (lf 111063963566275) (lf 132506789224625) (lf 10470203538)) (node (lf 1008894837821505688) (lf 7449747535) (lf 3277083) (lf 1008894837821505688)) (node (lf 8707709976289488486564) (lf 761885) (lf 3482023) (lf 8707709976289488486564)) (node (lf 12416524441) (lf 1080992019110232232) (lf 123159932829786) (lf 12416524441))) (node (node (lf 10404368998033204142098) (lf 1468216364308684866) (lf 140753059381432) (lf 10404368998033204142098)) (node (lf 11544076450) (lf 62128917192783) (lf 3408183) (lf 11544076450)) (node (lf 16040583343) (lf 140202699612319) (lf 3506557) (lf 16040583343)) (node (lf 1548349) (lf 893035) (lf 1548349) (lf 1548349)))) (node (node (node (lf 110512261243017) (lf 12819292335) (lf 69826438291503) (lf 110512261243017)) (node (lf 10805813397) (lf 58829979607107) (lf 17249067233) (lf 10805813397)) (node (lf 8560118009301034123428) (lf 186922480205844) (lf 3539285) (lf 8560118009301034123428)) (node (lf 4094058533) (lf 7181492323) (lf 119858042454056) (lf 4094058533))) (node (node (lf 3422724115) (lf 855787295642878112) (lf 140203773452495) (lf 3422724115)) (node (lf 12819095707) (lf 13758980293) (lf 3178765) (lf 12819095707)) (node (lf 4094042157) (lf 122060556427418) (lf 3424615) (lf 4094042157)) (node (lf 1515577) (lf 131407143297191) (lf 139650460008506) (lf 1515577))) (node (node (lf 100615985504407) (lf 5167947843) (lf 9445818464106941382832) (lf 100615985504407)) (node (lf 11476967587) (lf 14027448523) (lf 3457321) (lf 11476967587)) (node (lf 7449468971) (lf 123160135041180) (lf 3473779) (lf 7449468971)) (node (lf 1531963) (lf 13355938164705535475786) (lf 126458870415456) (lf 1531963))) (node (node (lf 102815008776339) (lf 113263121064130) (lf 208914457788476) (lf 102815008776339)) (node (lf 56628540153895) (lf 12396644407632502292552) (lf 3359035) (lf 56628540153895)) (node (lf 1369121227842879528) (lf 53332690051153) (lf 3408255) (lf 1369121227842879528)) (node (lf 499757) (lf 892973) (lf 499757) (lf 499757)))) (node (node (node (lf 368669) (lf 17114325151) (lf 132507192090831) (lf 368669)) (node (lf 14832345237) (lf 129207314784459) (lf 17248952545) (lf 14832345237)) (node (lf 8560118009301034107016) (lf 123709622395033) (lf 3277151) (lf 8560118009301034107016)) (node (lf 1387141674337452052) (lf 7315677221) (lf 139649252048936) (lf 1387141674337452052))) (node (node (lf 84672462880915) (lf 1153025970560958624) (lf 8855513644349823500462) (lf 84672462880915)) (node (lf 14966841503) (lf 14832771277) (lf 3162383) (lf 14966841503)) (node (lf 11611234469) (lf 1810525) (lf 3441003) (lf 11611234469)) (node (lf 3825541145) (lf 130857387475110) (lf 131954818023496) (lf 3825541145))) (node (node (lf 6789122479188201341064) (lf 630853) (lf 679987) (lf 6789122479188201341064)) (node (lf 2751766563) (lf 13893198023) (lf 3211569) (lf 2751766563)) (node (lf 11879702695) (lf 69825498701855) (lf 3449251) (lf 11879702695)) (node (lf 11584825526706189451290) (lf 130857723322570) (lf 128658296356966) (lf 11584825526706189451290))) (node (node (lf 837756402579759250) (lf 128106595147973) (lf 210015244632126) (lf 837756402579759250)) (node (lf 127005875314855) (lf 123709085556937) (lf 3277119) (lf 127005875314855)) (node (lf 16174686383) (lf 1585320401323032608) (lf 100065759117336) (lf 16174686383)) (node (lf 103916332482716) (lf 131957302050988) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 1679533) (lf 140200551866527) (lf 132507192058031) (lf 1679533)) (node (lf 4228112407) (lf 981897982156300482) (lf 3219847) (lf 4228112407)) (node (lf 102815948431523) (lf 1794139) (lf 3490145) (lf 102815948431523)) (node (lf 1499191) (lf 195719646969892) (lf 119858981978166) (lf 1499191))) (node (node (lf 172051) (lf 6644392003) (lf 1657386792662171728) (lf 172051)) (node (lf 10805829785) (lf 8707854109071898132676) (lf 3293455) (lf 10805829785)) (node (lf 15906250925) (lf 761947) (lf 3375473) (lf 15906250925)) (node (lf 1515703) (lf 15638257833) (lf 1884262) (lf 1515703))) (node (node (lf 50031738724379) (lf 13691822274) (lf 1908953) (lf 50031738724379)) (node (lf 335909) (lf 16040714439) (lf 3473717) (lf 335909)) (node (lf 12819226795) (lf 123710025195679) (lf 3391869) (lf 12819226795)) (node (lf 104466222637210) (lf 130857655943338) (lf 139653681234026) (lf 104466222637210))) (node (node (lf 2214830101) (lf 128107668906181) (lf 140203773386943) (lf 2214830101)) (node (lf 1035923583082487970) (lf 1080978823360118984) (lf 3195211) (lf 1035923583082487970)) (node (lf 1080961229026328744) (lf 8302034753247350751392) (lf 123155503644696) (lf 1080961229026328744)) (node (lf 69823216705567) (lf 69826572574827) (lf 69823216705567) (lf 69823216705567))))) (node (node (node (node (lf 1597603) (lf 12819325103) (lf 69826572574767) (lf 1597603)) (node (lf 10537361557) (lf 8560262142083443753096) (lf 17249067249) (lf 10537361557)) (node (lf 97318121824421) (lf 5570600981) (lf 3424597) (lf 97318121824421)) (node (lf 3959873587) (lf 876643) (lf 102265856147496) (lf 3959873587))) (node (node (lf 1695919) (lf 12819308705) (lf 131407411994799) (lf 1695919)) (node (lf 12819112095) (lf 6241755205) (lf 3514795) (lf 12819112095)) (node (lf 129205167022243) (lf 122610379350219) (lf 3457381) (lf 129205167022243)) (node (lf 104465954168982) (lf 1612349146651181094) (lf 1523770) (lf 104465954168982))) (node (node (lf 10470228117) (lf 1613893) (lf 9445818464107210014928) (lf 10470228117)) (node (lf 2885984291) (lf 7449731147) (lf 3178785) (lf 2885984291)) (node (lf 3288719399) (lf 123709890977997) (lf 3359091) (lf 3288719399)) (node (lf 1515689) (lf 1925227) (lf 126458467762266) (lf 1515689))) (node (node (lf 102815008792731) (lf 127007083520195) (lf 25502253148) (lf 102815008792731)) (node (lf 11544101029) (lf 62127843418185) (lf 3473719) (lf 11544101029)) (node (lf 8781505959783715651750) (lf 1008928926708908190) (lf 3539325) (lf 8781505959783715651750)) (node (lf 4094124077) (lf 7315742797) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 11275534473) (lf 12819292319) (lf 110620845065368920025317422) (lf 11275534473)) (node (lf 12684894365) (lf 12175328513094859710530) (lf 17248952545) (lf 12684894365)) (node (lf 8560081976655523119240) (lf 1531274456344330260) (lf 3359067) (lf 8560081976655523119240)) (node (lf 4094058517) (lf 7181459523) (lf 126455112319016) (lf 4094058517))) (node (node (lf 10134659219) (lf 1153025970829459632) (lf 140203773452463) (lf 10134659219)) (node (lf 14966579355) (lf 14832738507) (lf 3195149) (lf 14966579355)) (node (lf 4094009381) (lf 999920078253801626) (lf 3457383) (lf 4094009381)) (node (lf 3825655849) (lf 130857454854342) (lf 1638472) (lf 3825655849))) (node (node (lf 86871620378770) (lf 565315) (lf 9445818463007429755056) (lf 86871620378770)) (node (lf 11476983971) (lf 14027448519) (lf 3195179) (lf 11476983971)) (node (lf 4228243495) (lf 1826911) (lf 3506547) (lf 4228243495)) (node (lf 34638710399019) (lf 13355938164705535475754) (lf 128657893703776) (lf 34638710399019))) (node (node (lf 120407194820755) (lf 126457663250626) (lf 2089087) (lf 120407194820755)) (node (lf 127004935774371) (lf 123709085573321) (lf 3391803) (lf 127004935774371)) (node (lf 1369155862660497452) (lf 1585320401457348688) (lf 3441023) (lf 1369155862660497452)) (node (lf 499741) (lf 132507057873101) (lf 499741) (lf 499741)))) (node (node (node (lf 147339658756124) (lf 105015911309487) (lf 132507192090799) (lf 147339658756124)) (node (lf 14832607389) (lf 120410416439491) (lf 3162371) (lf 14832607389)) (node (lf 32438613270563) (lf 15101272217) (lf 3318163) (lf 32438613270563)) (node (lf 1387139474911428628) (lf 7315431461) (lf 102266795671606) (lf 1387139474911428628))) (node (node (lf 1220629) (lf 1153024871049330848) (lf 9372026984762365821102) (lf 1220629)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 3211535) (lf 8191210140627843104918)) (node (lf 12684992683) (lf 6510321755) (lf 3457387) (lf 12684992683)) (node (lf 1405154423445192728) (lf 16175145191) (lf 139651399532616) (lf 1405154423445192728))) (node (node (lf 7969822190145161576584) (lf 112713432342723) (lf 203416228479026) (lf 7969822190145161576584)) (node (lf 303139) (lf 14966972619) (lf 3375413) (lf 303139)) (node (lf 12819243183) (lf 12913153249393756454942) (lf 3187075) (lf 12819243183)) (node (lf 103916399583387) (lf 130857723322538) (lf 131956831289446) (lf 103916399583387))) (node (node (lf 981871590655615122) (lf 119311039013063) (lf 210015244501054) (lf 981871590655615122)) (node (lf 127005338427555) (lf 132505178579145) (lf 3547567) (lf 127005338427555)) (node (lf 11879686313) (lf 123710025113761) (lf 109961363914776) (lf 11879686313)) (node (lf 1564735) (lf 131957301805228) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13691617436) (lf 140200551833775) (lf 140203907735759) (lf 13691617436)) (node (lf 6375596055) (lf 1053955576194228418) (lf 3227907) (lf 6375596055)) (node (lf 129205167038635) (lf 12765570287955625001034) (lf 3514795) (lf 129205167038635)) (node (lf 11437260579666835947558) (lf 1603340847549022244) (lf 126456051843126) (lf 11437260579666835947558))) (node (node (lf 1946361877) (lf 13356277955) (lf 1657386792662171696) (lf 1946361877)) (node (lf 15100813471) (lf 1695823) (lf 3326223) (lf 15100813471)) (node (lf 12684992677) (lf 794717) (lf 3408241) (lf 12684992677)) (node (lf 101717107875993) (lf 16175145161) (lf 1917034) (lf 101717107875993))) (node (node (lf 50031738740763) (lf 13691846853) (lf 1908921) (lf 50031738740763)) (node (lf 368677) (lf 16040845519) (lf 3506485) (lf 368677)) (node (lf 16040452267) (lf 140202833862863) (lf 3416479) (lf 16040452267)) (node (lf 855787295844155546) (lf 1941613) (lf 139654083887216) (lf 855787295844155546))) (node (node (lf 4093911069) (lf 8560262142083443769540) (lf 140754603065566) (lf 4093911069)) (node (lf 1384489) (lf 1080987069898670284) (lf 3260747) (lf 1384489)) (node (lf 450611) (lf 9445746397716005191840) (lf 126454038577176) (lf 450611)) (node (lf 69823216672799) (lf 69826572574823) (lf 69823216672799) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15822f0c24107a9 0x178e23384a38946 0x12da2f2c4b70041 0x4010849b0ab2) (w 0x17a614b82448bcf 0xcaa2f5c1f908e9 0x15ac27145ed86c6 0x125c2ab84ac89c7)) (q (w 0x10c2f7c001002e 0x125c00045f1807a 0x17ce1fd83a6892f 0x5c257c49d095d) (w 0x7a25bc4b70beb 0xf5c1ee81430562 0x17e625285268bef 0x14ba2fdc0730659))) (q (q (w 0x1042be45fd8a8a 0x17fe15883308afb 0xa2300c48708fd 0x15ac298460382ca) (w 0xe1c1f283cc8a63 0x181e20d80288c0b 0x182607783bd0765 0x182e1c383e1079d)) (q (w 0xa2306c12707b9 0x180a307c42f05ba 0xe24000460385ba 0xe6a24ec49d0936) (w 0x94c1ce4611870a 0x18562b585288c27 0x185e0c081eb0325 0x15a2276c4ab09d9)))) (q (q (q (w 0x17e426e46198ad6 0x14162af850489bb 0x186e285851f09bd 0x187629385450a11) (w 0x129c285461f861a 0x1382285c30d094f 0xa6c19944a98952 0x18862af855c89c3)) (q (w 0x1332311c4190901 0x14f421f44cd894a 0x8d2312c5690956 0xfa4308462782f6) (w 0x130e2ac84c28c53 0xb2e23b82cb08e9 0x148a260c5570981 0x157c26c45238abe))) (q (q (w 0x18ae162847289b3 0x11fa0b0c1610051 0x3d41d8462d885a 0x18c610281a68c5f) (w 0x18ce1c283ff074d 0x18d61ff83850749 0x136a31bc4a30a0d 0x186429046398946)) (q (w 0x11ca31ec4770c77 0x1cc0f1463f8816 0x190e1f484668c83 0x7ac0e946458ac2) (w 0x8425084be8c8f 0xb0e161862a8943 0x13d225fc3e908d1 0x80427ac4bb0a72))))) (q (q (q (q (w 0x185429042018042 0x192620986008c57 0xe72325c6190ab5 0x129628484a50a4e) (w 0x111a27dc54509f5 0x11ca293c44f02b2 0x1074303464d87f2 0x193e13483ae8c0f)) (q (w 0x1132328c2110905 0x8ca329c2d9059a 0x1132052c0a50162 0xae412e4655883a) (w 0x16bc18985ba8caf 0x120c10a86028cb3 0x3dc1d8465b88fe 0x15a42f5465d883a))) (q (q (w 0x15a6235855b0956 0x197e12082ad04b9 0x103c25e85170a75 0x1874184440f8042) (w 0x149229dc2530732 0x94c30ec3990bc6 0x198e02081948cc3 0x125a332c3e508cd)) (q (w 0x94c1cc44978932 0x199e020830a8933 0x82256c4ad002d 0x156424d44b7896e) (w 0xe1c1f083988937 0x19ae1f284688cd3 0xe9a336c33f08cd 0x128c292466f8812)))) (q (q (q (w 0x10fa338c46d0947 0x128c33541018202 0x19ce290839a8cd7 0xe6a33ac29f0665) (w 0x3e41da4677870e 0x19ee1fe84728cf3 0x115a33ec2530611 0x184a2a3c4ab0a8e)) (q (w 0x19fe06e819309ba 0xe9a296c5550a59 0x1040cb468181da 0x1a1606e86108d07) (w 0x11ac28cc6210a31 0x192c239468786e2 0x11aa345c4670d13 0x15ac29e468d8c96))) (q (q (w 0x1a46067812a8d1f 0x14a4255855b08cd 0x1a4e0f5846a8957 0x19d600280730ce9) (w 0x147234ac3e308cd 0xfe4225451d8a3e 0x14e426480ba8a3f 0xe9234bc0210976)) (q (w 0x82297c5450a5e 0xf8433b44b98972 0x150e2a285428cef 0x1262188c2530621) (w 0x13a224cc38507d2 0x1fc1b844e989ee 0xfa4255863480ff 0x18d624983808957)))))) (q (q (q (q (q (w 0x15c234cc48b0905 0x1554292452f8a5e 0xc242f185068a4b 0x155428345e384a6) (w 0x178e1f485e28a0f 0xc2234dc56108d9 0x6040c944a5894a 0xe9431583988d3b)) (q (w 0x1a7e120829e8c57 0x12d226ec4dd0325 0xe1c2ea44b58aae 0x13743424557870a) (w 0x5fc2cb44dd81ba 0xc0433e46a18302 0x1a8e10984808cfb 0x1a96210821b0901))) (q (q (w 0x14ea2a4c54908ad 0xadc17d453b870a 0x83c02681a68d4f 0xfec1f1843c809b) (w 0x1fc23543fb85d6 0x1fe2b0851b0686 0x74a28dc0f90355 0x692354c18703f2)) (q (w 0x741fa46ab81ea 0x2242fb43f387e6 0x14fa1fac1e303b6 0x17de21f84690c42) (w 0x1192356c385074d 0x1a3c29446af8786 0x2fc03880b68a53 0x28c04280c4816f)))) (q (q (q (w 0x1ac609381da8d1f 0x100c01084f50405 0xce423342038802 0x3418c80568803) (w 0x13d606781da8807 0x112359c0cd01c9 0x1192018c031010e 0x1352043c3c30632)) (q (w 0x12be0b68017095e 0x7a24dc49b0001 0x2a411a46b58122 0x112415b844c8d6f) (w 0xde61bc844e856f 0x12fa1f1c3e308d1 0x12ca2aec55f0aba 0x652259c0170a2e))) (q (q (w 0x11da35cc03f03de 0x1af60ff86bb86aa 0xd0e1a181ef08d5 0x8235fc35b0905) (w 0xfc400f44b5896a 0x105401446c187de 0x2bc0ee46c3882e 0x1b1e04282308d8b)) (q (w 0x136a299c55f0a65 0x186433d44db8aaa 0x1b2e00680588d93 0xf5229bc5450a6d) (w 0x10f22a2c299084a 0xb4422646cd84e2 0x3402b46cf85be 0x1a7e156869e8da3))))) (q (q (q (q (w 0x13209ac1350d65 0x72c201404d8376 0x21e0e580868377 0x80a201c3850c55) (w 0x127c000420387fe 0x5e25880168003 0x8224fc4bb0041 0x153422b4021897a)) (q (w 0x12ee2a584568963 0x115a25ec54f08ad 0x13dc27944578aa2 0x13de2b5850e89e7) (w 0x1442277c55f09dd 0x157c2a4450f8abe 0x12ee2aa84ba8a23 0x13f2267c559099d))) (q (q (w 0x154c00044fd8ab2 0x13fe29c84fe8003 0x127a00bc539002d 0x145c010449f8a72) (w 0x36e06d86108043 0x4e61ea813907b9 0xfda28bc0dd0c2d 0x1d229cc3d50272)) (q (w 0x4cc1eb45498036 0x15360be813d0a97 0x11da2a7c02306d1 0xf942ed455183f2) (w 0xe1c1cc455387d2 0x155c1f283988aab 0x157e2aa85dc8ab3 0x17722b5c0af00e9)))) (q (q (q (w 0x157e2af862b87ca 0x142337c38d0cdd 0x4e409440518166 0x1ace01382d707ba) (w 0xed2369c6c107a9 0x58c06846d581ee 0xce42e546d782be 0xb9425b46d98ba6)) (q (w 0x49c1fa42e585d2 0xb4416d828485d3 0x12de0c3819e85a3 0x170c2dd83510b71) (w 0x1b762a8859a8db7 0x17922f3c38b0bcd 0x131c05d46df8986 0x179e1c485e68dc3))) (q (q (w 0x1322371c3850b79 0x13fe05d828f09fe 0x5e05d80170991 0x144236fc6df00c5) (w 0x6b40ca46e58302 0x1ba603085ee8dcf 0x9b2375c2cf05f5 0xcdc18546ed85ba)) (q (w 0x3b433746ef8082 0x79c06c81928de3 0xdd605d83748327 0xe742f282a90be9) (w 0x1bd602085728de7 0xc1e22883070739 0x6040c946f7832e 0x1be620883ae8327))))))) (q (q (q (q (q (q (w 0xe8237dc2d70d3d 0x103437946fd81ba 0x1bce06e83850d0a 0x19237fc0f70051) (w 0x133c08c81d50056 0x2a411944cf8986 0x7a402181948e03 0x94c1d047038302)) (q (w 0x1c16161836e8743 0x92e181824b0611 0x19ca383c2530619 0x33c09446738a8e) (w 0xc0c182849a8e13 0x12761c5849c8607 0x1794256824b0935 0xd4c382424b896a))) (q (q (w 0x2ea125c24b0e0b 0x4ec26381f500f2 0xb141188235096a 0xdc4239836f0172) (w 0x158426d851680f3 0x12ea09dc33f0d26 0x14942f2849d060e 0x3740cc803d0ac2)) (q (w 0x136c0fd81fd0302 0x159428e87050ac2 0x1a4c0f5855b0c32 0x37c12542c5867e) (w 0x65401e861901ae 0x7f40c0869d0e06 0x35c181424b83f6 0x6dc02086670332)))) (q (q (q (w 0x1c1425a85e509d6 0x1474162824b0302 0x159428384db0c32 0xcfc34985610ab6) (w 0x7ec0fc81fd03d6 0x92e1df8464836f 0xb1618c83bb08c9 0xc2a0dbc1b70b75)) (q (w 0x662183c305007a 0x1a7606e84eb8086 0x66418580c70605 0x179426280650086) (w 0x141c18e8307093e 0x5340e9856109b6 0x7ac0c084ed03a2 0x11dc1a9835508ea))) (q (q (w 0xcfc349855b0c32 0xc1e01e8198818f 0x46400a80d900ca 0x74c0e880c90796) (w 0x156c26d84bb09da 0x16ea00ac1810ac2 0x31e2e181b7018e 0xb0c1a0801706e5)) (q (w 0xf3200bc3530e0a 0x133c14583e7071e 0x12e42f280010bea 0x6040f5835308e2) (w 0x662064c1fb03fa 0x3740cc40d981b2 0x159428e8370836f 0xd0c31c86b88517))))) (q (q (q (q (w 0x1a4c32584768683 0xdce19c83510687 0xdc425a807d0dc1 0xce42dc407d8e0a) (w 0x145c25485670d26 0xe3e2c585bb018e 0x13fa03cc6db00f1 0xc241b8836f0546)) (q (w 0x186428e80788797 0xcfc349855b0aca 0x7ec0fe81f7039a 0xe3c0d681b5018e) (w 0xb1c03085e680f3 0x186418f832108e6 0x15842ad84bb09ee 0x1b6c19e83010d26))) (q (q (w 0x7f40fd80790b8a 0x1a4a03cc0c70302 0xcfc1a1438f8c96 0xe3a1f3c6db0687) (w 0x171436d8477067a 0x162c063807907ce 0xf2c1c8849680f3 0xdbc05d82c1098e)) (q (w 0x18402f823d06e2 0x1b6c18f832100ba 0x4ec18081b50976 0x141c2e585d30302) (w 0x14742ad84f70ac2 0x165436c86930aca 0xbea02fc0c700f2 0xfb423440618556)))) (q (q (q (w 0x2ee1f680da80f3 0x31e0fe81fb0bc9 0xd5a06dc2e506e9 0xcc211ec49f0a2a) (w 0x17419042c1815e 0xb0419542e58676 0x8fc13a82588583 0x6040f380d884b3)) (q (w 0x79e2b5833081b3 0x134217dc1eb097d 0x14641b7433b8966 0x35406443578d26) (w 0x14bc31f40398072 0x1a4a064c40b04c6 0x6d409d4263867e 0x5c34b83708277))) (q (q (w 0xcfc34e81fb03fa 0x6040f5856109b6 0x159428e855b0c32 0xcfc03e401784c6) (w 0x7ec0fe801701b2 0x156c30c856109b6 0x4ec13185650a3a 0x6540c98038802f)) (q (w 0x136c29b84ed0c2e 0x1a4c2b085630ab6 0xd041a881eb067e 0x36a01cc181036a) (w 0x127c26485650a3a 0x7f4021835303f6 0x8ec184407d8d26 0x45c18180010976)))))) (q (q (q (q (q (w 0x10c03281d500fa 0x12e426181b7007a 0xd4c0fd81fd018e 0x136c2ad84ed0a0e) (w 0x6040f586930ac2 0xe419f83510b82 0x198a00bc491002e 0x3542754039836a)) (q (w 0x54182830300ca 0x127c2f284d1098a 0x74c2b084db0042 0x156c27681d1029a) (w 0x156c30c84750302 0xd541a9833f0d26 0x5c1b981eb0686 0x15742b6401580be))) (q (q (w 0x5600a858a802f 0x8606e83070939 0x11da00ac0150b75 0x542e14017802e) (w 0x17e1458692802b 0x1961b7851908cd 0x184203ec33f0c85 0x35631983e90202)) (q (w 0x3660c081e909d5 0x36e30c867b0b7d 0x11d2080c2530cd1 0x4ee0fd8117880e) (w 0x11cc33d83ff0ba9 0x64e30d830c829b 0x1c1a0dbc0dd0ced 0x129c25e41d18082)))) (q (q (q (w 0x8ee279856683d3 0xa2e2ad84f7063d 0x3741f480210735 0x14940fd81fd0bca) (w 0x6040f5856109b6 0x156c30c8473080a 0x170400b85c105f6 0xec24e401783d6)) (q (w 0xb0c15180c70bea 0xe6c37e8199087a 0x149426d85430c32 0x15842b1855b02d6) (w 0x3741f484690bee 0x5c23881eb0302 0x842f2403b8b82 0x74c09d82cb0136))) (q (q (w 0x136c27686190736 0x11a42b0855b0a4a 0x7ac0c080dd07d2 0x162c00b85c10076) (w 0x8620883b0802f 0x17ca01dc0c300b1 0x2842f240c7871a 0x186c185416b8592)) (q (w 0x7ee0f5833d032a 0x5243198529087d 0x53e1ff83e9029e 0x5ac041812d0be9) (w 0x11d42338469029e 0x14842fc86190ac6 0x10fc17382710732 0xffc1c283e9087a))))) (q (q (q (q (w 0x5ae2fa816a825b 0x4bc1288083029e 0xe64233846908ea 0x149431086190c22) (w 0xfa42a0853f0a7a 0x4b609683ff070a 0x14942a186cd0731 0x4b4239856f0ae2)) (q (w 0x4b61ff838507d2 0xa9c0a38083095d 0x119c234843f025e 0x18441cc863301aa) (w 0x149429686210a86 0xfa42b7856d0ae2 0x99206ac3ff070a 0xbb20a3c2c90472))) (q (q (w 0x158c23382a506da 0x13e40a383990bf2 0x10f425a84a10a02 0x53c050838507d2) (w 0x11cc164812d08ea 0x5aa096c3ff01aa 0x11a41538083025e 0x1884308839908ce)) (q (w 0x4b42a0853f0a4a 0x53c239838507d2 0x4b61ff80d508ea 0x4bc25682c30969) (w 0x1844234843d0106 0xa9c29186210a82 0x100c255852b0a5a 0x2840a7812d074a)))) (q (q (q (w 0xffc06a847508e6 0x1442041c3e9070a 0x1e2050c38b0306 0x60c25d407983da) (w 0xabc00f40d58716 0xcb4096c333012e 0x51e291853e825f 0x68c0cf809d0405)) (q (w 0x148430a84e3074e 0x5fc1c2868501da 0x77409b81e2813b 0x53e2928398826f) (w 0x1bba0b5c23f04dd 0xefc143419f8602 0x80e2a3855a8347 0x8e612a824f0bdd))) (q (q (w 0x9b2128c20b0d31 0xc5c01d42558776 0x9962b084688077 0x184c0cb84510325) (w 0x125a0c9c0dd04a6 0x147a137c3890716 0xe9c1ef816905c6 0x17f41cc810504e6)) (q (w 0x139c29184cd09f6 0xe1407684b709ca 0x2d405781de820b 0x14441c98308815f) (w 0x9c631084670a0a 0x59a139c12507ad 0x7f435d416782e6 0xa8e0ac817c83fb)))))))) (q (q (q (q (q (q (q (w 0x120a0fdc04103f5 0xa9610a848d06c2 0x1c419983d303c5 0x7ee18081fa854f) (w 0x18a161c4bb0d35 0x27c23b40638056 0xed204fc1ff0342 0x3ec1d841a181f6)) (q (w 0x92e248824a83ff 0x78a164c24f0001 0xf5a165c1250436 0x4940f142ed82b6) (w 0xc0419e830a860b 0xc3619e846a860f 0xd0621483630909 0xd0e19582df07a9))) (q (q (w 0xdb614c841507a9 0x92612483890739 0x3740c984530c25 0x3f40b182ec8327) (w 0x7bc01f819a85db 0x94c30f8192807f 0xdbe055804e8327 0x9ca1b8c41107a9)) (q (w 0xf042324273884e 0x64e020819286e7 0x60e06b8183032d 0x8ca1bac0910189) (w 0x22403a408d811a 0x2760d7809c871f 0xe4604b808b03bd 0xe9617c84950705)))) (q (q (q (w 0x120a1e5c42f0d45 0x3cc1d843d3842a 0x1b7a1dcc3b907cf 0xc9418f809900f6) (w 0xaec04b801e80f7 0x8840128436864b 0x52408b440782ca 0x52609383da822f)) (q (w 0xa1a20ac3e10799 0x14a0b5c28502d6 0xbe02c8057005e 0x137221fc4f501f5) (w 0xcfc3304451835e 0x10f40a3839888a7 0x1a52175c2eb04a6 0xfec19f853f0c42))) (q (q (w 0x12160398330887b 0x187224bc33d08cd 0x1cc0f0449f87d2 0x113430c864c8943) (w 0x12be0dc86aa8957 0x3421a2c34508d5 0x90c13644b381ce 0x94c19f849e896f)) (q (w 0x130e1058480897f 0x11204ec3e90139 0xe1422944c58006 0x131e0f5846888a7) (w 0x652264c3530c7d 0x692266c0410362 0xcc1b744cf8432 0x183c0b083b286df))))) (q (q (q (q (w 0x193c01444d1885a 0x13960ad870889c7 0x1aca1dcc41d0771 0xe1c20a44e785be) (w 0x7ee0c081fa882b 0x10ca275c3850cc1 0x1562218c431004e 0x58c0144433878e)) (q (w 0x13e6006811289e7 0xe0227dc0b10c05 0x72411844ff8186 0x145610a80288a03) (w 0x120c23f81650852 0x147e21586a28a33 0x14a60b2841f0a29 0xd321fac12507e9))) (q (q (w 0xccc195808b0572 0xaac17f452f8cbe 0xad41a642ab859a 0xaac199832b0116) (w 0xbfe09081da8557 0x14f619f833d0b89 0xd3229fc03300e9 0x22c03a45418032)) (q (w 0x165a2acc3330656 0x16ac2c385a9013a 0x159e10184668abb 0x195a2c3c2af053d) (w 0x3c0d18285047e 0x92c1bd81c9038e 0x68e1df82f90626 0xc7c0a882c7081d)))) (q (q (q (w 0x186427b847708e6 0x165e1098028881f 0x59e065816701cd 0xec41d782db02c1) (w 0xa2430245c5816a 0x179e34486648b97 0x120a201c2530805 0x121c294c6010a52)) (q (w 0x2cc05a81a68bdf 0x117422c837a8be7 0x12602480088bef 0x1b2a030c2cd00c1) (w 0xf7c03246018396 0x196226844905c6 0x165a302c0b10069 0x107c23f460f842a))) (q (q (w 0xc7c04d8062883f 0x10b401440638646 0x2b4196432388fe 0x2ac29f4611816a) (w 0x185e1de83b08a7f 0x7c1a480690659 0x90c14e4069852a 0x12441b9461b85aa)) (q (w 0x5740944373838e 0x187e0b180fa8253 0x14fa319c0b50d89 0x13ec1d846398116) (w 0x3a27dc1a90766 0xeec141827f0632 0x18fe19f866484ff 0xdfc1c082b505f9)))))) (q (q (q (q (q (w 0x120427981aa8c87 0x193e09f80e48c9b 0x47c330c06b003d 0x76a331c1db03ba) (w 0x7c400f411d823a 0x110c1bf466983e6 0x110e217848086ff 0x120405a835f0b2d)) (q (w 0x48c014459788fe 0x19de04185bc8247 0x1a161d886ed0765 0xcac0358295003d) (w 0x3d40d44689865a 0x8c40bb86b48353 0x1a234cc1c7045e 0xb3c136406986ba))) (q (q (w 0x83c10680288d37 0x12be27d84ae841f 0x6a227dc20503b9 0x8ec0e941b98372) (w 0x1ba211dc1eb098e 0xc042dc405d80ba 0x1a8e10682348d3b 0x7d2359c49509fd)) (q (w 0x1b4a0fac01b003a 0xe6235ac01f052a 0xb8231dc4770c76 0x170a35cc1490862) (w 0x18ec2e1414d829a 0x155c1a7855303ee 0x52413a83bb0d72 0x97432f825b0566)))) (q (q (q (w 0x18ee1058007048e 0x16542ec809d0b49 0x157c0a383fa813b 0x174c2db85dd0bb2) (w 0xfee1df825a828f 0x164231dc63b000e 0xe761ce843301ba 0x1aee29286b98aae)) (q (w 0x170c35d856f08ed 0x1b2e32f83308d8b 0x6c366c0750661 0x197c001800704ba) (w 0xe9a31dc63b004a 0x60432343a7871a 0x1b4e2a983988c8f 0x16b42d480830b55))) (q (q (w 0xc36645a9802a 0x2d4056832e8d9b 0x112a366c6cd0db3 0x6c36646df892a) (w 0x1b36003825d0cbe 0x1b860b2815d07ad 0x3b42908615018d 0x17742ef85a50abe)) (q (w 0xa22cac5950bb2 0xcbc03886e9840e 0x15bc29286d2865f 0x155c2ca86d388ee) (w 0xcbc05a86e88ddb 0xcbe366863b0cbe 0x96a31dc12101a1 0x97a13ac275047e))))) (q (q (q (q (w 0x152213dc27b0566 0xace12d825f000a 0x176431584530ba5 0x154c23445498b6e) (w 0x18ae33b85c08bb3 0x19de2ab86d30a91 0x112c23d86df06d1 0x55c0b2802704f6)) (q (w 0xf0c376447b8046 0x84c10683bb0d9b 0xd3c0fb824708f6 0x197c19882b30656) (w 0xe1c25f447b8046 0x17742db85df0ba6 0x17b62f68028897f 0xf0c2d446d38cbe))) (q (q (w 0xcac1ac83bf0776 0x1b4c36582b30052 0x17b2159c65f0db2 0xaca2d4c65f0db2) (w 0x11ee10382b388f6 0xcaa063c0ed018d 0xd3c36245ed8cbe 0x91c1e083b70656)) (q (w 0x11ec2d4865f03ee 0xcc403980088d8b 0x6861de81a08d97 0xb7c0d086cd0ced) (w 0xd3c102802906b2 0x91c2d486c50bda 0x1b6413a832f03ee 0x9d623d82b30cbe)))) (q (q (q (w 0x177a159c033009d 0x9c1b44147828e 0x16a6120800888f7 0x8ea362c0170b4d) (w 0x16a4195423b8302 0x5941ea45a98bf6 0x1b4e37082748d9b 0x1b7e19582990051)) (q (w 0x1b7c273c4e70051 0x1b4c19782750c22 0x5942f080088c23 0x1b7e16f80288da7) (w 0x121419586d307aa 0x9d4197865f0db2 0x17ec00442758c22 0x27604e85de865f))) (q (q (w 0x22e04580ad00e9 0x18722efc62108cd 0xcca308c5530aae 0x197c32b80050116) (w 0xeec308408b84ea 0x97c19a8247077e 0x177a308c2750572 0x9c11045df8aa6)) (q (w 0xd601a80088443 0x139a30ec0150b4d 0xa2273c657000e 0x2d427346d386c6) (w 0x9d404583270d9a 0x123427f408b8c22 0x13fe068800889cf 0x89e11382290701))))))) (q (q (q (q (q (q (w 0x1702110c0250441 0x16ec2df85bd087a 0xd2400f42298b5e 0x1b3600a85ac887b) (w 0xc9c1ea82df0871 0x9d632b82748873 0x1b7a36cc11f07b5 0x17840ec8333016a)) (q (w 0x178612083db0dc2 0x55e0ae81570289 0x22c13a85e10c21 0x175c20485da8117) (w 0xffc1fe85d484eb 0x128c332427584ea 0xe922eac5dd0abe 0x6fc15943a5817e))) (q (q (w 0xa407881a50356 0x6ae037800881e3 0xf6a068c0e101a1 0x220dfc3d502be) (w 0x16ea159c0290daa 0x24c04645db867e 0x22604486c6811b 0x24e2d385db0d25)) (q (w 0x7540e9814b0231 0xcc41b1869e8233 0x13cc27f41d5865a 0x512091c12307ae) (w 0xa641a1414582e2 0xce019800882e3 0x16f21a1c0170b55 0x8d227fc5bf0812)))) (q (q (q (w 0x122435f45ab888a 0x184619f85d08bc3 0x8bc11981c90189 0x12040fa83650546) (w 0xefc1e1848b0906 0x97412d801b003a 0x96a0fac08b0bc2 0x14fc198469f8776)) (q (w 0x157229fc1bd034e 0x22c29f85c3002e 0x6c32f865703ea 0xeec1e183bf04ba) (w 0x18ac0a341f584b6 0x14fe013854e828f 0x10ca31dc63b0051 0x9cc014466b8cd6))) (q (q (w 0x49e09381e28d7f 0x12041b186d70869 0x6dc2c246c78906 0x18ea36ac17f0b46) (w 0xb7c1da463b8dfe 0xff431246df85b6 0x1c40f146258cf6 0x198237fc0290ddb)) (q (w 0xab6195832d055a 0x11ca330c6fb0d95 0x18642af870384ea 0x157e2b0855b0a4a) (w 0x16fa335c66b0bb9 0x7c40ed470787ca 0x1c2e344811f0e13 0x49a386c32903b9))))) (q (q (q (q (w 0x1b2a387c1490652 0x22c0fa86b10e1a 0x7d404586b1065e 0x1c3c32f86ca865f) (w 0x22358c08b03ea 0x1c409f82990246 0x17ec195832d0d12 0x48e0fa832f0d62)) (q (w 0xe7429086190299 0xf0c2af84670c22 0xed42a981470aae 0xa416d82df06b2) (w 0x198427a81db0242 0xb041a7824707f6 0xbfc014414d8df6 0xb040a683630012))) (q (q (w 0xab20a6c6fb090a 0x22c0a685a9023a 0x176208ec12303ea 0x9d4239856d0c42) (w 0x91c1fd814d8cd6 0x48c0f2869f069e 0x121c35242ad823a 0x96c1e180e685ff)) (q (w 0x1a7c22c86c7027e 0xab41b1802905fe 0x1bec160808b0cc2 0x17b40fa811d0246) (w 0x5c40df8028823b 0x46c0a241238582 0xed20b8c1f1028b 0xbaa0fac15b02be)))) (q (q (q (w 0x96e1f0838707fa 0xe0a156c37f06f9 0xbae247827b08ba 0x170c23986bb0add) (w 0x123c0ba844b07f2 0xd3c12382eb06ee 0x17840df83b70782 0xd6401482410116)) (q (w 0xa2175c11d06ba 0x1732197c36305fe 0x11cc2df84090c7e 0xd3c35d85610ade) (w 0xcbc1e082470a92 0x47412081230582 0xbae17583b7077e 0x79a197c0890ad5))) (q (q (w 0xbac1df825f0036 0x79e08e80050482 0x5163348145003d 0x155429086c90b81) (w 0x154c1a782470b7e 0x76c0a9822e85d7 0x155437e859086fb 0xbae17585c286ff)) (q (w 0xbaa1bfc52506fd 0x48c04585e103ce 0xe62175c11d0482 0x15bc29285530aae) (w 0x6842ca82470e06 0x8fe11f8007048e 0x17641bfc37f0ac1 0x7409581db03ca)))))) (q (q (q (q (q (w 0x3f42a983bb04be 0x91c11f81bd034a 0xef40a3423f800e 0xa416f823f0786) (w 0x173a0a3c34f048e 0x11ec0a3423f867e 0xb040f381230116 0x51e175811d0482)) (q (w 0x38c1e282570289 0xf0c1144145800e 0x122c0148443028a 0x48c045814706c6) (w 0xcc403582c103ce 0x51e175811d0482 0xd6412bc35d0051 0xe7636286cc85d7))) (q (q (w 0x15b40e785330c15 0x5342d385bf0cee 0x12fc13a87030b82 0xbac1ce83c3077a) (w 0xe0a0a6c34f048e 0x15ac197808508c6 0x155c0a741cf8926 0x9ec0e78330829f)) (q (w 0x8c1b48241000a 0x48c045814d004e 0x51c0f3811d0482 0x15ac00d825e829b) (w 0xa8c24041cf83aa 0x9d61e1848b0466 0xe3c00c8085039e 0x5340ea83650ad6)))) (q (q (q (w 0x48c002808b028e 0xcac0f3811d0482 0x77a042c11d0482 0xefc12f411d8cd2) (w 0x51e04282b90247 0x175438185df0ad9 0xbac12f81bf0776 0xd3c15c8335048e)) (q (w 0x5360a38085064e 0x6fe11984610459 0x10e409583910739 0x1c1e183bb0032) (w 0x14fc12e825f069a 0x21415c808b029a 0x9d412f414d828e 0xd3400c8091012e))) (q (q (w 0x17840a380850572 0x97a0a3c14d0116 0xeec12f414d8572 0x7563838466839f) (w 0x16fc2cd80ed074d 0xa20f3c58b0b7a 0x1b6421882e1028a 0xccc1a48071003e)) (q (w 0x197c12c81470a5e 0xf0c091825d04f6 0x48e04282b904be 0xd2403a80a30c69) (w 0x197c0a3852f0666 0x974002827d04f6 0x48c04282b904be 0x1d42f0852e80eb))))) (q (q (q (q (w 0xcca03ac1470116 0x73a045c02900e2 0x1d603a80850572 0xa2042c01d0a81) (w 0x134c0b74123852e 0x10242df4145896a 0x5be20b83f4828f 0xd1c21e41cf8dc2)) (q (w 0x4dc09781dc8483 0x4dc09681dc825f 0xcaa096c0730bf6 0x7a123c3350512) (w 0xcb4195806b0526 0x9761b1841e84b3 0x2213ac66909f5 0x14dc2b8427b8096))) (q (q (w 0xa5e2f5859a84fb 0xd12151c40b0de5 0x103435641ef83de 0x19a433140eb81d6) (w 0xcbe251866c864f 0x81c1a2c2090051 0x2ec1f6832e871f 0xcbe0e780288177)) (q (w 0xcca1c8c2410d11 0x1814014439d80d6 0xa540a443a7825a 0xf8605180288293) (w 0x148c26c86f70a21 0x19a4103823287eb 0xfee0c085468467 0x14aa206c15d03b9)))) (q (q (q (w 0x3740d786f107ea 0x1c0220bc17f070a 0x20c2e04431816a 0xd1c17a837a8873) (w 0x10f604185d085eb 0x22225c11f0941 0x120210dc21b05d2 0x1084240421f843e)) (q (w 0xdb6360836c88c3 0x11460c381eb08a1 0x22231c2af0665 0xcaa23dc21d025a) (w 0xfa42e044858576 0x15a250c62108ce 0x14e225ac0a70162 0x59428a44d38532))) (q (q (w 0x4e614c81388a47 0x15d2246c48d07a5 0xb6414f45338cce 0xcac31c83328a83) (w 0x97430784828a93 0x10242db4555890e 0x51c2e144098b66 0x9842e582e0828f)) (q (w 0x16fc1f281470806 0x94c0a785350b7a 0xbcc2d785bf07ca 0x79a130c555077e) (w 0xe642908615041e 0x16fc0a383e504a6 0x83e2ab85bd0b5e 0x3ac11e809b0c8d))))))))) (q (q (q (q (q (q (q (q (w 0x13c42b7861508f2 0x94c219814f0a42 0x16f42d785bf07ca 0xfe42e185a70b16) (w 0x7dc10782bf04c2 0xefc1b583c1063a 0x3a40d2409b8aaa 0x18540f3866f037a)) (q (w 0x51c12984330a42 0x170c2de85af0b7e 0x15541e083bf0136 0x3a612986b88137) (w 0x2c0fc81b30209 0x155404d861c8017 0xf0430e409b8782 0x2a082c09b0c92))) (q (q (w 0x162c2cd857904a6 0x12c1a480448017 0xc5c02b8059055a 0xefc1e080130186) (w 0x6d433f414f837a 0x15e40c081eb0367 0xe141e0814f0b16 0xbc05885aa83f3)) (q (w 0x30c18b80570702 0xefc1e080130392 0x7e400580b1891e 0xefc2d7848f0782) (w 0x2c2005c1050b4e 0x2c2e140b1829e 0x2e2de809b0c92 0x122c328409b8872)))) (q (q (q (w 0x146204dc09b0b86 0xfa422941058916 0x53e2e085bb0b5e 0x7e614a83470655) (w 0x1704107c0830b85 0x9862468028847b 0xfda156c00b0479 0x19c424c42bf8576)) (q (w 0xcd42d781eb063b 0x53c13082d90656 0x17041f484830426 0x2c156848b08fe) (w 0x11442cd414f8b4e 0x17041f483c30b16 0x2c0a783c30aba 0x6d42ba400b8136))) (q (q (w 0x2c2de409b835e 0x53e0f483088017 0xc402a42ad84a6 0xd260f5867e80ab) (w 0x8da201c2b5089d 0x100a048c0970122 0x2441a640978576 0x71c30e4091812e)) (q (w 0xab61c282ac812f 0x25c048817b0c39 0x3c215dc4910016 0x1aa40fb859b009a) (w 0x156c32984ed03a6 0x6040f5869302f6 0x170c2d3805b002a 0x7dc0e9404d8922))))) (q (q (q (q (w 0x5ec2ad823509da 0x540c081eb0d26 0x1a3c02d85a70922 0xcb419585db009a) (w 0x8f404b800b0576 0x14bc1558286809b 0x13602685bc812f 0x3c62e6843d0ba5)) (q (w 0x148a0e9c5550099 0x191c02d833305b2 0x120c0fb847f09da 0xfa430842bb8916) (w 0xaec2ad846b08d2 0x169c02681d303d6 0x8dc0a08378809b 0x454065864f01ca))) (q (q (w 0x162a065c17b0226 0x15e432c81d38366 0x16f40f58181070a 0xc4c008836b0196) (w 0x2c2478465062e 0x6d40c942bb809a 0xaee15d85a68327 0xe142d783490b15)) (q (w 0x71c35085bd0b4e 0xaec0d681bd0346 0x196215dc04d091e 0xcac19a81eb063a) (w 0x11fc109826105b2 0x20c1f485c30bc2 0xc76249836b0b82 0x84c11382d304c1)))) (q (q (q (w 0x170410785e108fe 0xaec005831d08ca 0x1192005c04d0926 0x13624983170392) (w 0x2e2d3800b0b79 0x83e18b81cb08c9 0xc92113c3190c01 0xb6c13642618286)) (q (w 0x86e215821a8577 0xdf20d1c4910345 0x4d40b3431d840e 0xc9603983a682cf) (w 0x392065c4950195 0x2a40dd416782ce 0xf0c16883690166 0x11820ddc319001a))) (q (q (w 0xd940148213090e 0xf0425542d186c6 0x542ad82e302f6 0x16ec2ed809306ae) (w 0x12441a782d10b86 0x72418c824a85a3 0xb4616885a685c7 0x56426d86e70469)) (q (w 0x17c24085610172 0x7ac10980410d26 0x16ec2ed80290af2 0xd8c1a781810916) (w 0x176c02f434986ca 0x56411a80b90b76 0x72401482130902 0xd94245834f0692)))))) (q (q (q (q (q (w 0x24a1a4c5a706c6 0xffc239856d0c42 0xb441a485c30b82 0x24e2de800b069e) (w 0xb4622686a70891 0xd262df851f0051 0x1b3c1b480b50d6d 0xd5e24881c702f6)) (q (w 0x123c1df82f90a4d 0xde60d684dc86d7 0x32e0e380cb06e5 0x92c1ef83790b15) (w 0xdae189836b06e6 0x16bc00880cb03a5 0x604014857906d6 0x6cc2d741d383d6))) (q (q (w 0xf041df85790b16 0x6ce0f5818103a6 0x1140ba820d0119 0x16402b804b0052) (w 0xb8c1e08013005e 0x13406181c9062e 0x3c0b5404b8926 0xc4c17c8373011b)) (q (w 0x8f402581b282d7 0x6ce1ae835906b6 0x12e02583bf02d5 0x169c00581b30125) (w 0x71c35740938b7a 0x24e371809282d7 0xdb20d9c317005d 0xba20e9c299073a)))) (q (q (q (w 0x11dc23981f707f2 0x8f604282be841b 0xf72101c17f0405 0x10ac092821b0536) (w 0xdae14d808a8437 0x49c011836508f6 0x1cc165436d80e2 0x5fc25d421b8436)) (q (w 0xd9410e84828597 0xde609b812a843b 0x86c1a0836d0051 0xfdc15f85fe8437) (w 0xdb612c80088683 0xc240c581890591 0xa2164c5070976 0xbfc243825d043a))) (q (q (w 0xbfe0de84ce84bb 0x1b0c1e08357054d 0xfbc0a486b505da 0x694193801b003a) (w 0x5260498205037a 0xcb41f88071065d 0xd5c04881d30d12 0x12440bd83c1038e)) (q (w 0x4dc29f8690854f 0xb8c1b7812f03c6 0x8140de81a7034a 0x7a60f4866685db) (w 0x512197c62b0b85 0x1ab407586bd0816 0x132c295856d0206 0x2ec0d780ed07ea))))) (q (q (q (q (w 0x5fc153858b01ba 0xe1404981490b36 0x170c197843b0b7a 0x60c18140bb8b76) (w 0x1040d886670bca 0x11d42bc859b0296 0x186417182ed079e 0x16bc28384db0a6e)) (q (w 0x158c2ad835506a6 0x18fc2f384530ac2 0x2ec2df814707ca 0x176c2de83850126) (w 0x2ee2dd85c3065e 0x8d4117808f0189 0x31c2c581c7010e 0x1a542cd85610a5a))) (q (q (w 0xd2411482ff02b2 0x176c10d84f3086a 0x87424085c106c6 0x122c105825d0906) (w 0x23e04985bd0176 0xcb205dc1430681 0x8fa062c3330b0e 0x31e235846907ca)) (q (w 0x31a075c40d03c1 0xabc08e40ed8c96 0x8c038808b0256 0x6c43414103804a) (w 0x3b607684728257 0x120a0a1c0410331 0x94400541458416 0x8c012836a8017)))) (q (q (q (w 0x4b40938008828f 0x13320a4c14700e2 0x30c0d9414b82fe 0x42c11a41af8392) (w 0x46c1b6410b878a 0x9620d9c5fb0242 0x504072421b8482 0x8761b781e28283)) (q (w 0xf04065820f0021 0x105c2c440cb891e 0x8a62d885990b66 0x3a4290861503cd) (w 0x3a62e184ff0452 0x2720f3c35d0291 0x134046409d8c56 0x236249831302d6))) (q (q (w 0x8a600e83470d11 0x83e24783c1041d 0x976097836f034d 0x162153c4090b61) (w 0x30c18b80b10216 0x4bc12e8031009a 0x6f4102808f0926 0x8d4061836e8063)) (q (w 0x1660ad815503c6 0xc5417a86690461 0x124c12e80310186 0xbac0de8205011e) (w 0x6f431881a500b2 0xc60478493040a 0x16604780cb065d 0x2c60e68031013a))))))) (q (q (q (q (q (q (w 0xd12085c229064d 0xe441f8810b039e 0x16405880e903a6 0x27202cc031011e) (w 0x164189816b0346 0xc40478493039a 0xa40b780e880b3 0x276374832f0196)) (q (w 0xd7404e804b065d 0x23c018805906b2 0xf0c0e584f88063 0xc601880928097) (w 0xc4047835b0015 0xec416e83b28017 0xb6416a83ae8063 0x9b4304800880b3))) (q (q (w 0xecc27983ae8127 0xacc06786ec813b 0x33c37f40b1876a 0x682074c3b101ee) (w 0x109c014410b886e 0xba20e7c2b302df 0x3cc1d9416f82de 0x58c21b41d3877a)) (q (w 0x1afa12ec3b3075e 0x48c19542af8292 0x1512091c027004a 0x1c2412c42b3847a) (w 0x158c2ec42598366 0x10542df42dd8a6e 0x59c1fc85c105ba 0x76c31d801d03ca)))) (q (q (q (w 0x6cc12c8009053e 0xa24038870b0052 0x17ec005832b065a 0x176c333857882cf) (w 0x16fc1f185610a0e 0x9660e381128367 0xef4334843f0769 0x16414882d50cf2)) (q (w 0x16ba148c02705b2 0x31c16ec37f04a6 0xcaa174c55303ca 0x59c09180090522) (w 0xaba091c00b0bf6 0x59e091800b047a 0x71c07981730219 0xa44129837e8523))) (q (q (w 0x16fc33285af01ca 0xa462a9825d04ce 0xeec16ec2dd08cd 0x40c0148291077a) (w 0x2142a983350012 0x59c005812d0246 0x11540a185788523 0x119c2b084db0366)) (q (w 0x794073804b0b82 0x1b5c0af80d303b6 0x9b41d6843702b2 0x154c19a825d01d2) (w 0x12e003800b010a 0x2c40ed815f086d 0xef41dd826d05d2 0x59c14880070096))))) (q (q (q (q (w 0x12e091800b025a 0x14bc069c26b0bd1 0x9fa0a1c00b0012 0xad4174816784d2) (w 0x195c27a80ef0cd2 0x116411741b3800e 0x6fc1ba81c904ff 0xef41dd817d05d2)) (q (w 0xacc0a181b30062 0x2140258025004e 0x12e005812d0246 0x1b04004806b09c1) (w 0x22091c12d055e 0xcb4038809d0486 0x107416841b38656 0x274014826702ea))) (q (q (w 0x240d980850206 0x4b400583b70246 0x1c409741038922 0xedc081865d0052) (w 0x121422341038016 0x2427a84910cd2 0x1641d7826b059e 0xedc081841b0062)) (q (w 0x12e025812d0016 0x40e1e6827d08e9 0xec2091c165086d 0x4be04e81610c06) (w 0x19d20b0c38f0095 0x8f419541bf88c6 0x8f600585450532 0x58419980730285)))) (q (q (q (w 0x68616a81a08287 0x8140a182d900b2 0x584013804b0016 0x2140ec84b28287) (w 0x18320ecc32b0666 0x154c16e427d884a 0xcac19a81670523 0x2c018805901de)) (q (w 0xb82157c52f0556 0xef40ec83ab0752 0xff408141d98016 0xa44308823f070e) (w 0xeec25f81d90512 0x8f42a982af077a 0x5840fb800b0556 0x9f2081c04b0286))) (q (q (w 0x82409741d98532 0x78402a831a847b 0x8ac112822308ca 0x4c0298491089a) (w 0x3bc07c80cf0d36 0x106c01884e3075e 0x1c32e8161004a 0xedc02581430006)) (q (w 0x17ea025c00b0206 0x14e2029c073037e 0x2414d8029084e 0x40e097812d00ab) (w 0x8a4081820903cd 0xe02081c04b0016 0x29c0238459062e 0x51c0f38009064a)))))) (q (q (q (q (q (w 0x50e1c880190046 0x112c014826104e5 0xbf40a180550bf6 0xeec02582290722) (w 0x5ba02ac00b0206 0x15411e81038292 0x82408141438016 0x9b40e7800b00aa)) (q (w 0xc00381430776 0x38a02ac00b00aa 0x124c0b886690d32 0x22c011812f07e6) (w 0x6cc12183470482 0x2c12e80530012 0x77a045c0550096 0x904085811b02ae))) (q (q (w 0xfcc199832d0486 0x14c00483bd01c6 0x7c4014807104ea 0x2410d801d02e2) (w 0xfcc1de805301c6 0x12c02a800b0116 0x119413c80108117 0x13407381c70226)) (q (w 0x5640ed813f0926 0x18ec12e812f01d2 0x1c401480f70242 0xc7207bc007018a) (w 0x117c073c0e7027e 0x18ec07b83bd08b2 0x2c06280710052 0x22c003804b00aa)))) (q (q (q (w 0x82421b80b080ab 0x22e00380030046 0xe4408f83f107ad 0x4bc0ed40b18822) (w 0x3de1db80230236 0xa410480a5016d 0xd1c334817901ee 0x14c00481b30436)) (q (w 0x154058848f076e 0x312029c00b0096 0x1c32e802900e2 0x1541db80b100a6) (w 0xcaa029c04b0016 0x109409c80558482 0x64425d40a58532 0x3a058c525073e))) (q (q (w 0x124c189828502d6 0xb4c12f80b7809a 0x241358245075e 0xcac199834700e6) (w 0x68207bc00b00b2 0x4b4199820505b2 0x1d4069800900e6 0x29401380f707e6)) (q (w 0x3de005804b00a6 0x17da081c2ef02cd 0xb72085c32b059a 0xcac19a86570206) (w 0x1c018805901de 0x14c05280f70aa6 0x16d207bc04b0016 0x40e2c185930326))))) (q (q (q (q (w 0x2942a9833505b9 0xef41dd804b00a6 0x3dc085800b01ee 0x152052c0530096) (w 0x1642268447027a 0xedc247841b05e6 0x12c0058053014a 0x56c0af83b08097)) (q (w 0x5640aa83b080a7 0x3de1bc81e2814b 0xf7419480bb01d5 0x2ee1398427024a) (w 0x3ae16d82df075d 0x17042ec80db0ab5 0x12c1a781e50b86 0x4bc014805303b6))) (q (q (w 0x14e005804b01d6 0x91419482930239 0x16fa06dc20703ea 0x8d40b485c30c4a) (w 0x154c1a7845f0b82 0xa4103849300a6 0xaf41bb804b06b2 0x90c198806b003e)) (q (w 0x14c1f9807501b6 0x2c02583590052 0x7d4320406b8482 0x5c4035800904da) (w 0x12c1ac8029040e 0xef407183f30776 0xda2035c00b00a6 0x13ec07d40d381a6)))) (q (q (q (w 0xda429f82e90dbe 0x1ac069800900e6 0x1d41dd83bd0096 0x1ae005805307e6) (w 0x1ce01480e70c75 0x17042c581b7047d 0x10fc0fb82910c7a 0xd6407c84bf05d2)) (q (w 0x117c03980270dbe 0x12c1a7806b08b2 0x2c02983bb077a 0xd6405d8028804f) (w 0x3ac1b440538016 0x6f40eb827e80d7 0xf742a68341040a 0xb7c2a2813901f6))) (q (q (w 0x2ec1de86df05ae 0x14c03580bb0052 0x14e005804b004e 0x2ec02981d90051) (w 0x9e013804b0016 0x16fc2f383fd0b81 0x22c12a80e880a7 0x8c0128437000e)) (q (w 0x1c4011800b01ee 0x1ae0258027016a 0x17ca039c4a10ad9 0x1a342394075837a) (w 0xcd41fc85c30117 0xa541a082c107aa 0x18cc193813703ca 0x2d4038806b069e)))))))) (q (q (q (q (q (q (q (w 0x8ca013c04b004e 0x5d432a82b706ee 0xda40758257083a 0x9c1db80eb0922) (w 0x3da035c00b0096 0x3b42e140bb8046 0x3a431983f903ca 0xedc075834f0176)) (q (w 0x12c1ae8071016a 0x2ee005802700d6 0x2ec208812703fd 0x2d4038802300ea) (w 0x2c01383b706ae 0x9e025806b06ba 0x82c12884430da5 0x12e013800b0916))) (q (q (w 0x9c025836504a1 0xecc30186aa8097 0xef407a81c10c2e 0x164121809c80d7) (w 0x3d40e084ae80e3 0x276136809c80eb 0xcca05dc42707cd 0xf4a069c0eb00b2)) (q (w 0xeba06dc48b06ca 0x2b401440e38486 0x3a603780c481cf 0xf2a076c1c50da1) (w 0x2ea07bc00b0916 0x3dc01440bb877a 0xc2085c36306ca 0x18b428a411b81de)))) (q (q (q (w 0x47e06780fa823b 0x2c07b810b0645 0xe1c2b340f78916 0x36c07b410b830e) (w 0x3de109848281b7 0x1122090c2190905 0x1052096c3f10a96 0xb7c1c0413787fa)) (q (w 0x14f4185413985a6 0x36c1b4413d8d3a 0x5dc072413f86ce 0x4fa089c1130222) (w 0x16414f41438166 0x5261de8074828f 0x1a720abc0a50ca9 0x50a0b0c5c301b6))) (q (q (w 0x6a4196833105ae 0x59e0f2808a8287 0x5a623384a30df9 0x1442016c02d04e1) (w 0x12b4016818f04de 0xc2409880810552 0x1414180830d08ce 0xc4c0b5402d8c42)) (q (w 0x187c1d940818926 0x43e099810e8263 0x16820b7c3e90801 0x94c2bb41018202) (w 0x61e249846482e3 0x11da0c7c1c50c4d 0x1ea0a8c47302a2 0x6240c58001051a))))) (q (q (q (q (w 0x1ee099817c8003 0x15e42c581930b5d 0x5f606d85b88267 0x8c408384070761) (w 0x8840974189846e 0xc421b412f814e 0x8bc0b981070762 0xd12083c189025e)) (q (w 0x76a094c12902ba 0x43c068412f8412 0x18dc18340d181c2 0x5fc09540e1892e) (w 0x4ae1a8868a821f 0xc3a0aec67d0b69 0x141c25d86130322 0x20c2d841898a4a))) (q (q (w 0x85c182418b8b6a 0xf74158829c8323 0x9342fa41a187ae 0xa2c23341a98936) (w 0x1a603482c08367 0xa20dfc0070d09 0xb7c09f41c186c2 0x7061af81c0838b)) (q (w 0x1942098c131075d 0x5d435141cf8382 0x766041858e83af 0x130a0efc1c50901) (w 0x55422441e18916 0x64c2cc415582c6 0x15fa0f3c5850aea 0x64e2d8858f0326)))) (q (q (q (w 0x12f20e8c1d10ae5 0x1bbc2e641f58302 0x190a0ffc57f0b8e 0xfa40b440a7814e) (w 0x1c20b4c33d04a6 0xb6421b85410046 0x1c4071814680e3 0x38e080859880e3)) (q (w 0x16ec2df825b0b81 0xff42b441018b5e 0x166c2df85a70bb6 0xcfc08541478b82) (w 0x174c2d681610b4a 0x42e2a981470bba 0x1c606d829300e1 0x10da0a3c01104b1))) (q (q (w 0x36c07783b10a9e 0x81e00583bd0236 0x81c049c0810125 0x2c1de80090236) (w 0x2408d8092840f 0x312049c00b077a 0x7940e3822d0d1e 0x24c027851b0216)) (q (w 0x5640918023040e 0x46c07783b1086e 0xef406d80270012 0x7ac2d3404f8016) (w 0x9c0a480938216 0x10da062c0db0016 0x1ac31780250046 0x8e00583bd01b6)))))) (q (q (q (q (q (w 0xbac21b80250ab1 0xef403880db004e 0x99c0a3406b8016 0x1ac0e980f3014a) (w 0x2c02780c5077a 0x193c249810680d7 0x5dc02a40a5877a 0x44052811500ab)) (q (w 0x99c07982eb038e 0x1ac30b8027075e 0x36c06280070046 0x2c1de804f00e2) (w 0x8e3278106800f 0xcb402c806f0139 0x20400283bd00aa 0x972027c1770482))) (q (q (w 0x20402780eb0576 0x13e1de800501b6 0xda405a80a90461 0x94074405581d6) (w 0x4241414059800a 0x16401482690062 0x79402a852f0556 0x524027831b0216)) (q (w 0xef406d802708ca 0x5cc0e380070016 0xc424980c48063 0x39404281428063) (w 0x3d40dc810d06de 0xef406d80270126 0x71c00380030016 0x8c08a404f8062)))) (q (q (q (w 0x124c04080110292 0xc402781c7077a 0xc00580db004e 0x32c18d4007800e) (w 0x39c11a402386e6 0xcb4195868f0ca6 0x8c04083570122 0x71c248817b0772)) (q (w 0x2c1de80db000e 0xa4056818e800f 0xcb41dc865307c2 0x5ec04883570656) (w 0x1340e580db0922 0x12fa011c00b077a 0xef402680db0202 0x9e00380230016))) (q (q (w 0x3418c81bb012d 0x13406d8023004e 0x1e00583bd000e 0x168a006c1bf0225) (w 0x37433940238596 0xd7c279402782fe 0x1224241848106c2 0x4aa018c4cf0432)) (q (w 0x1094271404f8672 0x90403440558052 0x120421581c080b3 0x382034c4890906) (w 0x1ae2dc85790082 0x1da037c33d0b19 0x1403b40038006 0x16002804480e3))))) (q (q (q (q (w 0x6a2004c06d0011 0x12741cd839901ae 0x1b60e08482808b 0x1de0c2803d032d) (w 0xb6282802d060d 0x84410f81630349 0x21624481bd039e 0x138a048c1bd030d)) (q (w 0xbe424a81570c0e 0x8409684e48127 0x2ac03840978822 0x2ac00140338066) (w 0x1c30e40038066 0xb2019c0db0096 0x8140d2402d867a 0x276237801480e3))) (q (q (w 0x29619e87070a75 0x1b6244844300d9 0x16e403680a50b79 0x58418980db0b5e) (w 0x15ea034c06908de 0x87432640a58082 0x2b610580688153 0xe14129850b03e9)) (q (w 0x16bc2bc85bd0082 0x11bc0b08313062e 0x472056c0ad0b4e 0x2b403482130382) (w 0x57c05440698912 0x70c1b081c106be 0x86401881210902 0x122420f40318912)))) (q (q (q (w 0x84c10a80290382 0x2b624485968153 0x3c1a582b90501 0x4e41bd84e70182) (w 0x196c0b2802905de 0x5ac06d8483054a 0x2d6056848900d2 0x7940f581db0b4d)) (q (w 0x1b540bf85a08183 0x1672062c5250976 0x11b40378027067a 0x154c06080c50ac2) (w 0x11bc0b5808502c2 0x11f4034848901b6 0x10bc2ab815f0842 0x2b405a81c10856))) (q (q (w 0x1be01280a6804f 0x169c35081eb0585 0xdec19a81450ca2 0x10a416985570e0e) (w 0x594054806f0052 0x2b403484890906 0x2162378161004e 0x169c01880e30045)) (q (w 0x149425d818102fe 0x9942378161004e 0x57c2ab87070182 0x70423e842b0842) (w 0xa2011c0ad010a 0x10b403681c100de 0x12240118419085e 0x8e01380ad00d2))))))) (q (q (q (q (q (q (w 0x9e00a804b0b4d 0xc604b841107ad 0x572034c1eb0295 0x171423f406d866e) (w 0x216245806f8902 0xe9204bc5e30b5d 0x24c13382870cae 0xbe417180b7001e)) (q (w 0x1742007c3bb0626 0x1a2a049c5c906a2 0xc2a053c6db0a7a 0x14f434e856f0a0e) (w 0xd4404185c68153 0x1272041c0f10126 0xae24f830f0056 0xac150824f051d))) (q (q (w 0x101404c85e509fa 0x141c239847702a2 0x119c2ad86190ac2 0x69a015c32107d2) (w 0x16023800504f6 0x1442049c3bd0099 0x2b60c083850d3a 0x17408c80d90675)) (q (w 0x1b940508389072a 0x13bc26c81eb0302 0x1761f283eb07da 0x7ac056830d0b8d) (w 0x14f434940a18c42 0x16740a4858c815b 0x6042bd80690072 0xbec2e440b583d6)))) (q (q (q (w 0x188405a804d076e 0x17423640b589b2 0x18840f5869d067a 0x1bd202ec0a1016a) (w 0x7ac0c081950a2e 0x188402e80ac8143 0x71c0e480a080bb 0xedc2e040a1835a)) (q (w 0x1d406585a2815b 0xc4c03480390b16 0x6040f580ad08ca 0x15e426c80a10926) (w 0x188417d80ad009a 0xc2034c05d0016 0x73426380c707be 0xbec056806903d6))) (q (q (w 0x17602e800b0c42 0x17403ac6110d25 0x1244310806905f6 0x1a431082fb00ea) (w 0x16140d8857280bb 0x45c0b640698136 0x226044800280eb 0xf5a04dc41900dd)) (q (w 0x212050c1350282 0x1702042c3bd0846 0x1a7429e80ad812e 0xa5c02e856c816b) (w 0x31602580c18b4e 0x14f413840b5816a 0x1742d3804b0d3a 0x5242b6859b02fe))))) (q (q (q (q (w 0x1a7429e8096818f 0x166c2a885a70096 0x170c0a480c70b82 0x34c13640c7810a) (w 0x169c11d805b09c2 0x1b6c2e083e90096 0xebc063834f08e2 0x170c1de80b507f2)) (q (w 0x14e202dc149010a 0x2d61d784d3096e 0x5dc11b864f0229 0x109401480bf00b2) (w 0x3407781f9016a 0x16e419e8096801b 0x3202cc69d0b82 0x4405d805905d6))) (q (q (w 0x71c02d8493009a 0xb3c226400d877a 0x1be40bd80cb05a2 0xef400684110922) (w 0x5ec13b844c801b 0x104412584910df2 0x4600681c7077a 0x4f402cc31f0149)) (q (w 0x15842ad850709ee 0x14f40ee81e508d6 0x12c004869d0db6 0xf5c144812909ca) (w 0x2ec02a802507aa 0x341338081010a 0x261de83b101de 0xfdc15882c100d5)))) (q (q (q (w 0x5dc00483df057e 0xec407780a1022a 0xef405d8055038e 0x29a02dc00d0022) (w 0xf7c1e882bf0582 0x143c02c40a187f2 0x14f4239856d0152 0xa24062869d0db6)) (q (w 0x34406680a107b6 0xfe41d681130222 0x5242e1827900b6 0x21400880bb00aa) (w 0x119400680870102 0x15f202cc3bd038e 0x2a431080a502de 0x1b6c2e084730ada))) (q (q (w 0xebc1fc80c10096 0x170c1de808700b2 0x20404280110292 0x5fc1384059801a) (w 0x16e29e869d0a66 0x2f411380370151 0x15bc2b6850700b6 0x2042e186db08e6)) (q (w 0x3b201bc5c3018a 0x22024c0bd0092 0x12400d801907ee 0xebc13383b101de) (w 0x524008803707f2 0x15402c845b010a 0x6600683bd0176 0x152419682950699)))))) (q (q (q (q (w 0x12c0d5803500a2 0xd630d85388037 0x7400483df00d5 0x64023801b006a) (w 0xec413380ef0092 0x116c01b83f9075e 0x20402a801100b2 0x2ec1de8149001a)) (q (w 0x7241624009810a 0x13dc33d802a801b 0x6cc233855b0c32 0x4619e830107d2) (w 0x78c00cc15300f5 0x3dc014401b846a 0x75c014401d827e 0x124c06185008057))) (q (q (w 0x81404484fa806b 0x15a01bc1bd0c62 0x5f2023c0a30156 0x1262e0832f02de) (w 0x158c09b824708cd 0x6dc29085f90a62 0xd3c2df80070b16 0x17041f4846f0db6)) (q (w 0x15604e85a680a3 0x1b6c025808f0012 0x1661a781050b86 0x14203dc0090029) (w 0xd3c2f7405180b2 0xcc36d40878b86 0xce02c808708de 0x1a542ad816107f5)))) (q (q (q (w 0x170406d83870a7a 0x5142d380590b7e 0xcc02885c30916 0x121c3114033869e) (w 0x6840ad811e80a3 0xec41d7826904ce 0x1a02cc0db0846 0xda043c00b0012)) (q (w 0x204007408983ca 0x23e0e88588801f 0x16204dc4870135 0x6342364059810a) (w 0x151c2fc85610c52 0xfa428185090a0e 0x5bc2e0409d870a 0x1b72050c56d0c42))) (q (w 0x170c02e856d0066 0x141c02d40a38b4e 0xfe4239856f0ada 0x5ec24882e300ca) (w 0x16e41a883c3067e 0x16ec2e180a30096 0x2962e1862b00b7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427168890484478487884139451902799893477351470),(1,119857237680279),(2,7010591510957252640917),(3,15705268393),(4,15772475561),(5,1884379),(6,140752992149657),(7,132506655137993),(8,69826572435547),(10,139653010489403),(11,131952670662715),(12,131953275003048),(13,633897842673896600805127225498),(14,1153061707373461662),(16,1085496718383702182),(17,2089185),(19,139653010907304),(21,77380144713822485775384734),(22,3416155),(23,65288783480752204265234568),(24,77380144848958515431923898),(25,1835103),(26,123707810349209),(27,1153041363992273079),(28,1387141673934725145),(29,1013411081496985736),(31,1387139473971847193),(34,14500744182779632386066),(35,7969822189595540005000),(36,208923317289057),(37,1794235),(38,15571099801),(39,572017633064132699),(40,140203907670206),(41,1080992561952964700),(42,123157785935999),(44,9408897951063156007094),(45,9372031480113441194153),(46,3416123),(47,436900847075942432),(48,123159329726664),(49,7018411948854286449054533474811925),(50,633898146676441593118957748316),(52,100066833662009),(53,14630977644),(54,12544866943991743783003),(55,1153061708313198823),(56,102816686727334),(57,25704661084),(58,115463631965613179963539496),(59,169328549068819),(60,3113005),(61,1144043513472352315),(62,25502294113),(63,230903952162845),(64,15101141161),(65,76775645018635407406915679),(66,140203505017001),(67,1794217),(68,1153041363925131325),(69,572017632124567612),(70,8560325201824545620169),(71,12544686782417147150376),(72,127558450086071),(73,127008693887129),(75,109958746832978),(77,140203907678439),(78,1535789602253275218),(79,115463853326510728799469599),(80,210572583641179),(81,139653010636982),(82,9371981940517540118697),(86,131954817859666),(87,1004406083547381919),(88,15532644952704771719189),(91,1044958822568370374),(100,4685936919366223913033),(101,132506252279977),(106,28253503523),(109,2089179),(112,7248502804),(129,8855337967675237072978),(135,169328481959961),(147,1058450378587398298),(151,103366643761311),(152,8560329690579020873890),(153,109962438312018),(157,1720444884227678255),(162,140754602934459),(164,15503646889),(165,169328817659929),(166,14832697541),(167,441403346520670258),(168,210015244501039),(170,9445818463007429484711),(171,9445818460808339390639),(179,851250155944132700),(180,62128514474025),(183,208914793373787),(184,109961363890200),(193,169328549060628),(196,15532599913409963171908),(197,1080990367828926536),(200,1058448729051619482),(201,8486403086201045958738),(207,186923487027225),(208,8781708644858772078762),(209,132506252460233),(215,1013409982320943240),(226,131406673731742),(234,25503285340),(236,1035920281795698728),(239,9445881506804539048094),(240,17114710203),(243,7379517376985180028982),(244,441403346520522777),(247,3112989),(253,50031738945561),(254,1720444883153936415),(255,102767181178443559743570002),(256,2877975834164675854366),(257,209463542431799),(262,14094370921041806483550),(263,132506252026009),(284,310772565826306066),(292,195717969240100),(305,25502163003),(311,26106159122),(313,1062978720179380399),(317,873798943896707223),(337,881451695461604599521620508700),(339,9371999958214516793416),(342,463921344657563698),(356,15533946492997752995895),(357,231453774987319),(369,16174882969),(370,104575662488404121520398365),(381,25502294075),(390,25502113852),(392,186923151335444),(407,17047617766),(417,1080966176425631856),(440,1085497268340842698),(464,195720318099492),(519,68623971425746554798507030023783464990),(536,1153044112771252383),(555,237501088940082),(587,25502253147),(594,441403346520670244),(595,3514709),(596,3547445),(598,213310356422684),(600,233103042428978),(602,7969853728537095381128),(604,217708537167902),(605,231453774987314),(608,3186971),(610,10940022933),(611,25502253115),(612,1720444883556900943),(616,9408915965461665407134),(621,3449141),(628,3547447),(629,59380540866633),(633,131405465313438),(635,3383643),(643,3449173),(654,3514721),(658,3449189),(660,140754603090142),(665,12544605708823734927414),(673,3481969),(675,227055728476210),(680,1720444882952609847),(683,15705358435),(754,215509513912350),(760,342309858516942869),(761,122607896027295),(762,216059135492124),(766,3481959),(774,1071985917487964323),(777,195719647010852),(780,3383679),(782,139653010636968),(784,3416445),(802,28186648668),(819,186923151409177),(822,25502253153),(830,186923151482953),(832,13208364209366475661353),(833,1387139474911428633),(835,436900847075950624),(840,1053937981860438183),(841,25502122043),(843,2877899259225504448536),(848,12483739699),(857,8892344075504450142361),(859,9445737372922148159647),(862,1720444883153903647),(866,131953878958207),(881,1884259),(885,1008921229187940551),(892,1085496718383702214),(894,195720318058537),(898,14094897809208430526543),(899,1917037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1643516,get4 s1643516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1643516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x29e2dd833f00a5 0x16e41a8805b0012 0x16ec2e180a30096 0x33c0d0405b814a) (w 0x9cc010841101f6 0x99c03583df0e0e 0x1c1c03540a384d2 0x169c02580a30df2)) (q (w 0xeec02d82e3002a 0x13cc0b3812e80d7 0xecc06783f9084a 0x16e2051c131075e) (w 0x1ac02a804b0142 0x2862dd85c300b6 0xec40d0812501f5 0x284239820d07f2))) (q (q (w 0x12c051826904ce 0xcc03580a700aa 0x16c2dd85c3067e 0x442e040558776) (w 0x170c00585b906a2 0xb6016856c80d7 0x7c014806703b9 0xf7c22382f705e2)) (q (w 0xb2425c401f88ce 0x1c141c286bd0053 0x141c28e81ff0a66 0x54418085610aca) (w 0x79400f406786a2 0x5e40ba8067061a 0x11dc1fc81f700ca 0x542d3802d08e6)))) (q (q (q (w 0xd4419f849105c6 0x1ac1df85c30b72 0x15400585bb00b6 0x169c03d800a803f) (w 0x1e01380070096 0x141c310816f00d9 0x1b2013c56f0ada 0xd442b085070022)) (q (w 0x1af420740118b86 0x5bc03685a30a06 0x9c02983c70022 0x170c1a88301067e) (w 0x33c1ec40118746 0x111c0aa806101f6 0xf7c00484110042 0x12441db846703aa))) (q (q (w 0x3ec306861c804f 0xf541f786eb02ae 0x2420886f90042 0x1662010c491076e) (w 0x425d402d8cfa 0x103c16383c90972 0x1544027847702a2 0x84383802d0d7a)) (q (w 0x186427b831f0512 0x9c2b0855b0a0e 0xcfc1d180110876 0x16e41a88301003e) (w 0x62dd85c3000e 0xa2008c67d054d 0x19f42d883850992 0x1af41a881510602))))) (q (q (q (q (w 0x862dd833f0b86 0x9e14483df07a9 0x144c2b0831f08ce 0xc0419f80110042) (w 0x16ec1a8847307f2 0x9c0ea40118b86 0x13dc2b0831f08ce 0xfe400885030a0e)) (q (w 0xd44180833f08e6 0xb2a008c5bb0b86 0x141c33e85b1070a 0xc0419f80110ade) (w 0x2642f240118b76 0x17d423b81510642 0xfac1f6861909ee 0x140c283807f0192))) (q (q (w 0x167c016838509d6 0xd4400080110b32 0xcfc00385b90602 0x600f85bb0b86) (w 0x1ca003c0410aed 0x1f42e04011867e 0x2642028200803f 0xc8423b847302a2)) (q (w 0x16e42e0830106a2 0x67419f81cd0096 0x156c27b85c30022 0x862dd8001003e) (w 0xb9420286970d0d 0x21c04185b908e6 0x4ec00a81fd0292 0x156c27b85c30022)))) (q (q (q (w 0x170401085a703d6 0x7c2b085070cce 0x462dd833f0002 0xc0400a80870b71) (w 0x842d38011003f 0xd441c2840e8023 0x21c2ab85b9078e 0x540fe85470292)) (q (w 0x156c00f81810b86 0xcfc02e82630ada 0x4421d80010b76 0x2641638200802b) (w 0x11dc0a8831f0642 0x22c2ad861909ee 0x124401b81e5061a 0x12c2dc8301033a))) (q (q (w 0x12c2dc83510b4e 0x170c19f80150b4e 0x600880010b76 0x122c24185f303bd) (w 0x460008211037a 0x4006c48b0019 0x1bc10a84d0802b 0x17c0f085a6803f)) (q (w 0x74017842d0172 0x7c22f845d096a 0x42dd833f0026 0x7600a80330022) (w 0x400e83bd003d 0x7424380ac803b 0x16e418085bb067e 0x5600a800101b6)))))) (q (q (q (q (q (w 0x1704180833f012d 0x16e42dd8051003b 0x3400a800101b6 0x67c2bc400d8002) (w 0x16ec33685610a0e 0x1c1c00680db0b72 0x7e0008085002b 0x16e418083bb0265)) (q (w 0x7c006800101b6 0x16ec04d801c801b 0x3400080db0b72 0x402c8014803b) (w 0x3600e800d0022 0x78410586b70389 0x1704350817b0a52 0x16f41c2809d03d2))) (q (q (w 0x71c2458301001a 0x16ec0cf8011067e 0x406d85b90af2 0x16fc2098018802b) (w 0x7941c68431015e 0x166c0bf814b03d2 0x169c0f08145038a 0x122c00a806903f6)) (q (w 0x67c28684a90b7a 0x16e418085bb067e 0x44006800101b6 0x19f42d740158af2) (w 0x5fc2a382e30a06 0xcfc2e0859b0dc6 0x36c2dc83010b76 0x54008800d0002)))) (q (q (q (w 0x1243718202802b 0x16ec00a843b0b36 0x406d85b90602 0x1a42000c00d0022) (w 0x7cc00181e302b6 0xdc0d381a503e2 0x3f2006c1bd040a 0x7cc00181270322)) (q (w 0x81401b81a7034a 0xb6c0464003837a 0xbe400781a3016e 0xeec197400f877e) (w 0x4011800f009a 0x166c06e810e8023 0x191426d85790b16 0x562dc833d0b82))) (q (q (w 0x24400683bb0005 0x5404084930626 0x12c00780810022 0x5c2e140038002) (w 0x20400b400d8b4e 0x169c00080230b86 0xe000800f0006 0x23c0c982a30d01)) (q (w 0x140c2fe84e9013e 0x12c422b856f0a42 0x79c0bf84bb0a8e 0x2242d3400f83de) (w 0x16e419e8693061a 0x136c01c858a8023 0x12c2d381eb0302 0x123c1db8030802b))))) (q (q (q (q (w 0x131c1a183df0e0e 0x401185c305f6 0x5e02585a70016 0x5600b80150ac1) (w 0xfb41f5838b0be1 0x184c12481990033 0x15cc0b880dd0dfa 0x149426d80150aee)) (q (w 0x6040f580170ac2 0x56001804b0b4e 0xc3c30982490031 0x3742bb81710dfa) (w 0xfc0f68238802f 0xc3c0c1819b00ee 0x37400b8041036a 0x149428384db011e))) (q (q (w 0x129c1c9830e802f 0x6626b84df0a8e 0x1a0c1ca8397029d 0x65a00ec0410032) (w 0xdc400740198032 0xf4031826f0512 0x12b406e84c10032 0x79c0bf801d0ae6)) (q (w 0x40c247801100d2 0x7541ef83e907d6 0x7bc03c8693092e 0xcf400b85130ac2) (w 0x170c00a85b90602 0x3e00180010046 0x41f480cb0b05 0x460018041001e)))) (q (q (q (w 0xe142c080090afd 0x125c2b080b1070e 0x1c02082530022 0x21c2dc83010006) (w 0x6341564007801e 0x16d42eb8385094a 0x32c2da40118196 0x11ac0088253002b)) (q (w 0xcf418080030002 0x241f480870b72 0xc4400a40098e0e 0xfa400485610a0e) (w 0x16e419e80030002 0x16e400380e1010e 0x24c003c00f010e 0x1d422040098002))) (q (q (w 0x1142f884d505ce 0xf406a838901be 0xc3c0c483a10086 0x1864004818b04a6) (w 0x156c29285070a86 0xfa424b85610ac6 0x16e42e08301067a 0x170c07f8087041e)) (q (w 0x400380030046 0x62c0b485b88013 0x8c2e1800b03b2 0x170400480030002) (w 0x3e40f980048017 0x1c410280350076 0x8c2e181c30d8a 0xc00480130002))))))) (q (q (q (w 0x6a002c00b000e 0x30c0e484b5008e 0x8c00681af0926 0x240098001062e) (w 0x1600280070006 0x25412284c504f5 0xe0c16b82db029a 0x9417981af0d66)) (q (w 0x72402b803b091e 0x6ba005c3170186 0x724061848f0056 0x8d422286b2801b) (w 0x2c00684b50166 0x13406181c900ae 0x4c002848f062e 0xc00080070012))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4053 u43 43) u90 90) u107 107)
  have u42 := (R (R (R Z4113 u43 43) u106 106) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1643516 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1555 u32 32),Z2812,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z650 6),Z1847,(R (R Z3259 u123 123) u125 125),(R u6 Z650 6)⟩,⟨Z952,(R u57 (R u42 Z2070 42) 57),Z3689,Z952⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2486,Z4027,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1586,Z2841,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3328,(R u7 Z706 7)⟩,⟨Z1041,(R Z2299 u61 61),Z3775,Z1041⟩,⟨(R Z1345 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4072,(R Z1345 u59 59)⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u65 Z1673 65),(R (R Z2885 u52 52) u64 64),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u96 Z781 96),(R u7 Z1962 7),Z3441,(R u96 Z781 96)⟩,⟨(R u70 Z1102 70),(R u62 Z2343 62),Z3828,(R u70 Z1102 70)⟩,⟨(R u124 Z1410 124),(R u124 Z2691 124),(R (R Z4128 u43 43) u107 107),(R u124 Z1410 124)⟩⟩,⟨⟨Z599,Z1746,(R u124 Z3096 124),Z599⟩,⟨Z872,Z2005,Z3570,Z872⟩,⟨(R u71 Z1153 71),Z2418,Z3876,(R u71 Z1153 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u50 Z2754 50),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u96 Z1563 96),Z2817,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z667 70),Z1852,(R u124 Z3296 124),(R u70 Z667 70)⟩,⟨Z983,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3712,Z983⟩,⟨(R u57 Z1231 57),(R u57 (R u50 Z2496 50) 57),Z4036,(R u57 Z1231 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1620 96),Z2846,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z721 71),(R u6 Z1924 6),Z3339,(R u71 Z721 71)⟩,⟨(R Z1051 u69 69),Z2317,Z3784,(R Z1051 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2627,Z4084,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z501,(R u50 Z1696 50),Z2907,Z501⟩,⟨(R u1 Z811 1),(R u7 Z1976 7),Z3472,(R u1 Z811 1)⟩,⟨(R u7 Z1118 7),Z2359,Z3835,(R u7 Z1118 7)⟩,⟨(R u124 (R u96 Z1420 96) 124),Z2712,Z4136,(R u124 (R u96 Z1420 96) 124)⟩⟩,⟨⟨Z610,Z1778,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z610⟩,⟨Z898,Z2025,Z3579,Z898⟩,⟨Z1163,(R Z2433 u107 107),Z3880,Z1163⟩,⟨(R u26 Z1487 26),(R u62 (R u50 Z2764 50) 62),(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1567 96),Z2833,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z674 70),Z1880,(R u124 (R u96 Z3308 96) 124),(R u70 Z674 70)⟩,⟨Z1001,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3735,Z1001⟩,⟨(R u26 Z1277 26),(R u57 Z2506 57),Z4043,(R u26 Z1277 26)⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1636 96),Z2853,(R u65 Z399 65)⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),Z3376,(R u71 Z729 71)⟩,⟨(R u6 Z1077 6),(R (R Z2327 u105 105) u125 125),Z3801,(R u6 Z1077 6)⟩,⟨(R u26 Z1378 26),(R (R Z2642 u113 113) u123 123),Z4107,(R u26 Z1378 26)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u50 Z1705 50),(R u57 Z2926 57),(R (R Z525 u67 67) u107 107)⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1993 71),Z3524,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1130 7),Z2385,Z3841,(R u7 Z1130 7)⟩,⟨(R Z1450 u61 61),Z2729,Z4143,(R Z1450 u61 61)⟩⟩,⟨⟨Z622,Z1800,Z3231,Z622⟩,⟨Z929,Z2043,Z3593,Z929⟩,⟨(R u96 Z1191 96),(R (R Z2458 u44 44) u64 64),Z3884,(R u96 Z1191 96)⟩,⟨(R u96 Z1509 96),Z2783,(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1573,Z2837,(R u70 Z277 70)⟩,⟨(R u7 Z700 7),Z1892,Z3318,(R u7 Z700 7)⟩,⟨(R Z1027 u5 5),(R u124 Z2269 124),Z3759,(R Z1027 u5 5)⟩,⟨(R (R u26 Z1294 26) u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4065,(R (R u26 Z1294 26) u58 58)⟩⟩,⟨⟨(R u26 Z424 26),(R u1 Z1644 1),Z2857,(R u26 Z424 26)⟩,⟨Z739,(R u70 Z1949 70),Z3385,Z739⟩,⟨(R u70 Z1093 70),(R u62 Z2332 62),Z3823,(R u70 Z1093 70)⟩,⟨(R u96 Z1406 96),Z2680,(R (R Z4123 u43 43) u107 107),(R u96 Z1406 96)⟩⟩,⟨⟨Z579,(R (R Z1742 u66 66) u114 114),(R u124 (R u122 Z3089 122) 124),Z579⟩,⟨(R u26 Z856 26),(R u71 Z2000 71),Z3564,(R u26 Z856 26)⟩,⟨(R u71 Z1146 71),Z2410,Z3868,(R u71 Z1146 71)⟩,⟨Z1468,(R Z2750 u125 125),Z4157,Z1468⟩⟩,⟨⟨Z633,Z1834,(R (R Z3237 u59 59) u61 61),Z633⟩,⟨Z939,Z2054,Z3651,Z939⟩,⟨(R u96 Z1204 96),Z2479,(R (R Z4022 u43 43) u107 107),(R u96 Z1204 96)⟩,⟨Z1547,Z2806,Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1558 u32 32),Z2813,(R u65 Z31 65)⟩,⟨(R u6 Z653 6),Z1848,(R (R Z3260 u123 123) u125 125),(R u6 Z653 6)⟩,⟨(R Z973 u52 52),(R u57 (R u42 Z2072 42) 57),Z3707,(R Z973 u52 52)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2487,Z4028,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1615 96),Z2843,(R u71 Z311 71)⟩,⟨(R u71 Z714 71),(R u6 Z1918 6),Z3333,(R u71 Z714 71)⟩,⟨Z1043,(R Z2301 u61 61),Z3776,Z1043⟩,⟨(R Z1346 u59 59),Z2594,Z4073,(R Z1346 u59 59)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u65 Z1679 65),Z2902,(R u42 (R u26 Z440 26) 42)⟩,⟨(R u96 Z784 96),(R u7 Z1967 7),Z3443,(R u96 Z784 96)⟩,⟨(R u70 Z1103 70),(R u62 Z2345 62),Z3829,(R u70 Z1103 70)⟩,⟨(R u124 Z1411 124),(R u124 Z2693 124),(R (R Z4131 u43 43) u107 107),(R u124 Z1411 124)⟩⟩,⟨⟨(R Z601 u5 5),Z1752,(R u124 Z3098 124),(R Z601 u5 5)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z2011,Z3572,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1155 71),Z2422,Z3877,(R u71 Z1155 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u62 Z2755 62),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1564 96),Z2823,Z161⟩,⟨(R u70 Z668 70),Z1858,(R u124 (R u96 Z3297 96) 124),(R u70 Z668 70)⟩,⟨Z996,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3713,Z996⟩,⟨(R u57 Z1232 57),(R u57 (R u50 Z2497 50) 57),(R (R Z4038 u43 43) u107 107),(R u57 Z1232 57)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1621 96),Z2847,(R u1 Z373 1)⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z3341,(R u71 Z723 71)⟩,⟨(R Z1053 u69 69),(R (R Z2323 u105 105) u125 125),Z3786,(R Z1053 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2630,Z4086,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z503,(R u42 Z1698 42),Z2909,Z503⟩,⟨(R u65 Z821 65),(R u7 Z1978 7),Z3509,(R u65 Z821 65)⟩,⟨(R u7 Z1124 7),(R (R Z2380 u106 106) u126 126),Z3837,(R u7 Z1124 7)⟩,⟨(R u124 Z1421 124),Z2713,Z4139,(R u124 Z1421 124)⟩⟩,⟨⟨Z616,Z1784,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z616⟩,⟨Z905,Z2028,Z3581,Z905⟩,⟨Z1176,Z2435,Z3881,Z1176⟩,⟨(R u62 (R u26 Z1488 26) 62),(R u62 (R u50 Z2770 50) 62),(R u62 (R u26 Z1488 26) 62),(R u62 (R u26 Z1488 26) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1569 96),Z2834,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z676 70),Z1883,(R u124 (R u96 Z3309 96) 124),(R u70 Z676 70)⟩,⟨Z1002,(R u124 Z2266 124),Z3737,Z1002⟩,⟨(R (R u26 Z1291 26) u58 58),(R u50 Z2547 50),Z4044,(R (R u26 Z1291 26) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1637 96),Z2854,(R u65 Z405 65)⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),Z3378,(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),(R (R Z2328 u105 105) u125 125),Z3803,(R u70 Z1086 70)⟩,⟨Z1383,(R (R Z2644 u113 113) u123 123),Z4108,Z1383⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u50 (R u42 Z1707 42) 50),(R u57 Z2927 57),(R (R Z526 u67 67) u107 107)⟩,⟨Z845,(R u71 Z1994 71),Z3545,Z845⟩,⟨(R u71 Z1139 71),Z2390,Z3854,(R u71 Z1139 71)⟩,⟨(R Z1451 u61 61),Z2742,Z4146,(R Z1451 u61 61)⟩⟩,⟨⟨Z625,(R (R Z1825 u44 44) u52 52),(R (R (R Z3232 u59 59) u61 61) u64 64),Z625⟩,⟨Z931,Z2045,Z3596,Z931⟩,⟨(R u96 Z1194 96),(R (R Z2460 u44 44) u64 64),Z4015,(R u96 Z1194 96)⟩,⟨(R u96 Z1510 96),(R (R Z2800 u114 114) u126 126),(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1575,Z2838,(R u70 Z278 70)⟩,⟨(R u7 Z701 7),Z1895,Z3319,(R u7 Z701 7)⟩,⟨Z1032,(R (R Z2271 u106 106) u107 107),Z3760,Z1032⟩,⟨(R (R u26 Z1295 26) u58 58),(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4067 u43 43) u107 107),(R (R u26 Z1295 26) u58 58)⟩⟩,⟨⟨(R u26 Z427 26),(R u1 Z1650 1),Z2859,(R u26 Z427 26)⟩,⟨(R (R Z760 u8 8) u32 32),(R u70 Z1951 70),Z3386,(R (R Z760 u8 8) u32 32)⟩,⟨(R u70 Z1097 70),Z2333,Z3824,(R u70 Z1097 70)⟩,⟨(R u96 Z1407 96),(R u124 Z2681 124),(R (R Z4124 u43 43) u107 107),(R u96 Z1407 96)⟩⟩,⟨⟨Z580,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u124 (R u122 Z3090 122) 124),Z580⟩,⟨(R u50 Z858 50),(R u71 Z2002 71),Z3566,(R u50 Z858 50)⟩,⟨(R u71 Z1148 71),Z2411,Z3873,(R u71 Z1148 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2751 u113 113) u125 125),Z4158,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z642 6),Z1837,Z3247,(R u6 Z642 6)⟩,⟨(R Z945 u67 67),(R Z2059 u72 72),Z3656,(R Z945 u67 67)⟩,⟨(R u96 Z1207 96),Z2482,Z4023,(R u96 Z1207 96)⟩,⟨Z1549,Z2807,Z1549,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1561 96),Z2814,(R u65 Z32 65)⟩,⟨(R u70 Z661 70),Z1850,(R (R Z3263 u123 123) u125 125),(R u70 Z661 70)⟩,⟨(R Z976 u52 52),(R u57 (R u42 Z2074 42) 57),Z3708,(R Z976 u52 52)⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u57 (R u50 Z2490 50) 57),Z4033,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1618 96),Z2844,(R u71 Z312 71)⟩,⟨(R u71 Z717 71),(R u6 Z1920 6),Z3335,(R u71 Z717 71)⟩,⟨Z1045,(R Z2302 u61 61),Z3778,Z1045⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2615 u52 52) u59 59),Z4076,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R Z1687 u105 105) u113 113),Z2904,(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R Z787 u72 72),(R u7 Z1968 7),Z3446,(R Z787 u72 72)⟩,⟨Z1105,(R u62 (R u42 Z2348 42) 62),Z3830,Z1105⟩,⟨(R u96 Z1418 96),(R Z2696 u114 114),Z4132,(R u96 Z1418 96)⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z1768 u3 3) u43 43),(R u124 (R Z3103 u123 123) 124),(R Z602 u5 5)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z2019,Z3574,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1156 71),Z2424,Z3878,(R u71 Z1156 71)⟩,⟨Z1481,(R u62 (R u50 Z2758 50) 62),Z1481,Z1481⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1565 96),Z2824,Z187⟩,⟨(R u70 Z670 70),Z1869,(R u96 Z3300 96),(R u70 Z670 70)⟩,⟨Z999,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3715,Z999⟩,⟨(R u26 Z1274 26),(R u57 Z2499 57),Z4039,(R u26 Z1274 26)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1634 96),Z2849,(R u1 Z376 1)⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),Z3372,(R u71 Z726 71)⟩,⟨(R u6 Z1071 6),(R (R Z2325 u105 105) u125 125),Z3787,(R u6 Z1071 6)⟩,⟨Z1375,Z2639,Z4089,Z1375⟩⟩,⟨⟨Z506,(R u50 Z1699 50),Z2910,Z506⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),Z3512,(R u65 Z824 65)⟩,⟨(R u7 Z1126 7),(R (R Z2381 u106 106) u126 126),Z3839,(R u7 Z1126 7)⟩,⟨Z1428,(R Z2721 u61 61),Z4141,Z1428⟩⟩,⟨⟨Z618,(R (R Z1794 u67 67) u107 107),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z618⟩,⟨Z907,(R Z2033 u8 8),Z3589,Z907⟩,⟨(R (R Z1184 u8 8) u32 32),Z2437,Z3882,(R (R Z1184 u8 8) u32 32)⟩,⟨(R u62 (R u26 Z1499 26) 62),(R u62 (R u50 Z2771 50) 62),(R u62 (R u26 Z1499 26) 62),(R u62 (R u26 Z1499 26) 62)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1570 96),Z2835,(R u6 Z261 6)⟩,⟨(R u70 Z677 70),Z1886,(R u96 Z3310 96),(R u70 Z677 70)⟩,⟨Z1003,Z2267,Z3754,Z1003⟩,⟨(R (R u26 Z1292 26) u58 58),(R u50 Z2548 50),Z4047,(R (R u26 Z1292 26) u58 58)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1638 96),Z2855,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),Z3382,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),Z2329,Z3805,(R u70 Z1089 70)⟩,⟨(R u26 Z1389 26),(R (R Z2646 u113 113) u123 123),Z4109,(R u26 Z1389 26)⟩⟩,⟨⟨Z574,(R u50 (R u42 Z1710 42) 50),(R u57 Z2928 57),Z574⟩,⟨(R u26 Z847 26),(R u71 Z1997 71),Z3546,(R u26 Z847 26)⟩,⟨(R u71 Z1142 71),Z2392,Z3861,(R u71 Z1142 71)⟩,⟨(R Z1453 u61 61),(R (R Z2747 u113 113) u125 125),Z4153,(R Z1453 u61 61)⟩⟩,⟨⟨(R Z627 u69 69),Z1828,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z627 u69 69)⟩,⟨Z933,Z2048,Z3610,Z933⟩,⟨(R u96 Z1198 96),(R (R Z2461 u44 44) u64 64),Z4017,(R u96 Z1198 96)⟩,⟨(R (R Z1532 u90 90) u126 126),(R (R Z2801 u114 114) u126 126),(R (R Z1532 u90 90) u126 126),(R (R Z1532 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1576,Z2839,(R u70 Z279 70)⟩,⟨(R u7 Z703 7),(R Z1900 u69 69),Z3320,(R u7 Z703 7)⟩,⟨Z1035,Z2276,Z3762,Z1035⟩,⟨Z1322,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4068,Z1322⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u1 Z1659 1),(R (R Z2880 u52 52) u64 64),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u96 Z771 96),Z1952,Z3388,(R u96 Z771 96)⟩,⟨(R u70 Z1099 70),(R u62 (R u42 Z2335 42) 62),Z3826,(R u70 Z1099 70)⟩,⟨(R u124 (R u96 Z1408 96) 124),(R u124 Z2682 124),(R (R Z4126 u43 43) u107 107),(R u124 (R u96 Z1408 96) 124)⟩⟩,⟨⟨Z590,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u124 (R u122 Z3092 122) 124),Z590⟩,⟨(R u50 (R u26 Z860 26) 50),(R u71 Z2003 71),Z3568,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1150 71),Z2412,Z3874,(R u71 Z1150 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z2752 u113 113) u125 125),Z4161,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z644 6),Z1839,Z3257,(R u6 Z644 6)⟩,⟨(R Z947 u67 67),(R Z2060 u72 72),Z3663,(R Z947 u67 67)⟩,⟨(R Z1212 u72 72),Z2483,Z4024,(R Z1212 u72 72)⟩,⟨Z1550,Z2808,Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u96 Z1562 96),Z2815,(R u65 Z33 65)⟩,⟨(R u70 Z664 70),Z1851,(R u124 Z3295 124),(R u70 Z664 70)⟩,⟨Z978,(R u42 Z2126 42),Z3710,Z978⟩,⟨(R u57 Z1229 57),(R u57 (R u50 Z2493 50) 57),Z4034,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1619 96),Z2845,(R u71 Z313 71)⟩,⟨(R u71 Z720 71),(R u6 Z1923 6),Z3337,(R u71 Z720 71)⟩,⟨Z1048,Z2304,Z3780,Z1048⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),(R (R Z4080 u43 43) u107 107),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1693,Z2906,(R (R (R Z473 u66 66) u90 90) u106 106)⟩,⟨(R u1 Z798 1),(R u7 Z1974 7),Z3469,(R u1 Z798 1)⟩,⟨(R u7 Z1116 7),Z2357,Z3833,(R u7 Z1116 7)⟩,⟨(R u124 (R u96 Z1419 96) 124),Z2700,Z4134,(R u124 (R u96 Z1419 96) 124)⟩⟩,⟨⟨Z609,Z1775,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z609⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z2023,Z3577,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1158,(R Z2430 u107 107),Z3879,Z1158⟩,⟨(R u26 Z1486 26),(R u62 Z2761 62),(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z1566 96),Z2829,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z673 70),(R Z1875 u5 5),(R u124 Z3307 124),(R u70 Z673 70)⟩,⟨Z1000,(R (R u42 Z2142 42) u58 58),Z3733,Z1000⟩,⟨(R u26 Z1275 26),(R u57 Z2505 57),Z4042,(R u26 Z1275 26)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1635 96),Z2850,(R u65 Z396 65)⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),Z3373,(R u71 Z727 71)⟩,⟨(R u6 Z1074 6),(R Z2326 u125 125),Z3789,(R u6 Z1074 6)⟩,⟨(R u26 Z1377 26),(R (R Z2641 u113 113) u123 123),(R (R Z4103 u43 43) u107 107),(R u26 Z1377 26)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u50 (R u42 Z1701 42) 50),Z2911,(R (R Z522 u67 67) u107 107)⟩,⟨(R u65 Z830 65),(R u71 Z1991 71),Z3519,(R u65 Z830 65)⟩,⟨(R u7 Z1127 7),Z2382,Z3840,(R u7 Z1127 7)⟩,⟨Z1430,(R Z2722 u61 61),Z4142,Z1430⟩⟩,⟨⟨Z619,(R (R Z1798 u67 67) u107 107),Z3211,Z619⟩,⟨Z928,Z2042,Z3591,Z928⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2456 u44 44) u64 64),Z3883,(R (R Z1187 u8 8) u32 32)⟩,⟨(R u62 (R u26 Z1500 26) 62),Z2782,(R u62 (R u26 Z1500 26) 62),(R u62 (R u26 Z1500 26) 62)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1571,Z2836,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z679 70),Z1889,Z3317,(R u70 Z679 70)⟩,⟨Z1009,(R u124 Z2268 124),Z3756,Z1009⟩,⟨(R (R u26 Z1293 26) u58 58),(R u50 Z2560 50),Z4063,(R (R u26 Z1293 26) u58 58)⟩⟩,⟨⟨Z421,(R u96 Z1639 96),Z2856,Z421⟩,⟨Z735,(R u70 Z1947 70),Z3384,Z735⟩,⟨(R u70 Z1091 70),(R u42 Z2330 42),Z3806,(R u70 Z1091 70)⟩,⟨(R (R Z1400 u32 32) u60 60),(R u124 Z2678 124),Z4112,(R (R Z1400 u32 32) u60 60)⟩⟩,⟨⟨Z578,Z1720,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z578⟩,⟨(R u50 (R u26 Z854 26) 50),(R u71 Z1999 71),Z3563,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1144 71),(R Z2404 u43 43),Z3866,(R u71 Z1144 71)⟩,⟨Z1462,(R (R Z2748 u113 113) u125 125),Z4154,Z1462⟩⟩,⟨⟨(R Z628 u69 69),Z1830,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z628 u69 69)⟩,⟨Z937,Z2049,Z3620,Z937⟩,⟨(R u96 Z1200 96),Z2470,Z4020,(R u96 Z1200 96)⟩,⟨Z1534,(R (R Z2805 u114 114) u126 126),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1578,Z2840,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z704 7),(R Z1901 u69 69),Z3321,(R u7 Z704 7)⟩,⟨Z1039,(R Z2297 u61 61),Z3763,Z1039⟩,⟨(R Z1344 u59 59),(R (R u50 Z2566 50) u58 58),Z4071,(R Z1344 u59 59)⟩⟩,⟨⟨(R u26 Z433 26),(R u65 Z1670 65),(R (R Z2881 u52 52) u64 64),(R u26 Z433 26)⟩,⟨(R u96 Z775 96),Z1958,Z3390,(R u96 Z775 96)⟩,⟨(R u70 Z1100 70),(R u62 (R u42 Z2341 42) 62),Z3827,(R u70 Z1100 70)⟩,⟨Z1409,(R u124 Z2690 124),(R (R Z4127 u43 43) u107 107),Z1409⟩⟩,⟨⟨Z596,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u124 (R u122 Z3093 122) 124),Z596⟩,⟨(R u50 (R u26 Z863 26) 50),(R u71 Z2004 71),Z3569,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1152 71),Z2416,Z3875,(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),Z2753,Z4164,(R Z1478 u125 125)⟩⟩,⟨⟨(R u6 Z647 6),Z1846,(R (R Z3258 u123 123) u125 125),(R u6 Z647 6)⟩,⟨Z951,(R Z2061 u72 72),Z3666,Z951⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2484,Z4026,(R u57 (R u26 Z1220 26) 57)⟩,⟨Z1553,Z2811,Z1553,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
