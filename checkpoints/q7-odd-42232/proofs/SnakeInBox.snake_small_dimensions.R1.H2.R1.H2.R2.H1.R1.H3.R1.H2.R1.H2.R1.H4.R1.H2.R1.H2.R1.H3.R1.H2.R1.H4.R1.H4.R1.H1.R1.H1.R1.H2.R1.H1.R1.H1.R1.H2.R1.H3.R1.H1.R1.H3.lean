import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2264998 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (lf 11879686309) (lf 15906480331) (lf 62129856929895)) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 188022797295638) (lf 24831082546)) (node (node (lf 14832345243) (lf 138552693194836) (lf 14832345243) (lf 14832345243)) (lf 140200551866551) (lf 8523604055) (lf 3514795)) (node (lf 10847144907794660253730) (lf 113812943986883) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 13423149193) (lf 3342703) (lf 13423149193) (lf 13423149193)) (lf 11879702699) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 32439015923739) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (lf 4094042145) (lf 140202699579599) (lf 3260687)) (node (lf 31338833174565) (lf 1477224663142154248) (lf 1117024664621220008) (lf 3490115))) (node (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 50031738724379) (lf 119858981978166) (lf 50031738724379) (lf 50031738724379)) (lf 4094124077) (lf 1810525) (lf 2089087)) (node (lf 270361) (lf 1614019) (lf 193520221159456) (lf 3244315)) (node (lf 1400875) (lf 8560262142083443769480) (lf 130857723322538) (lf 3195211))) (node (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835947558) (lf 1761475) (lf 1657386792661942320)) (node (node (lf 981886983818403986) (lf 139650460008506) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341815) (lf 139103053766869) (lf 141304358969585)) (node (lf 2751766563) (lf 117111747322053) (lf 1603340847549022244) (lf 3457321)) (node (lf 1053944579064430763) (lf 981897982156300482) (lf 8389501005) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14832738501) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 122610110881991) (lf 25233924152)) (node (node (lf 14832345237) (lf 128657222615126) (lf 14832345237) (lf 14832345237)) (lf 140200551833759) (lf 52232909938767) (lf 3211529)) (node (lf 127005338443943) (lf 127008023060679) (lf 132506789404841) (lf 3440955))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 14966989007) (lf 140203907735787)) (node (node (lf 101715094462601) (lf 1753174) (lf 101715094462601) (lf 101715094462601)) (lf 11584834534455803985946) (lf 1794139) (lf 208915598770236)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 1441185969645944864) (lf 1144036915530088606) (lf 3522835)) (node (lf 10920724719606218129416) (lf 128107668906183) (lf 61030076801099) (lf 3162439))) (node (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 10404224882845128286226) (lf 136351656640566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 6241869853) (lf 210015244501054)) (node (lf 1335331) (lf 1613893) (lf 811043) (lf 3178789)) (node (lf 10994520702001000833058) (lf 58829979639883) (lf 1941613) (lf 3178833))) (node (node (node (lf 116558434312338) (lf 3506559) (lf 116558434312338) (lf 116558434312338)) (lf 105015777091751) (lf 981902380739608722) (lf 132507192107185)) (node (node (lf 4093878299) (lf 126457259802696) (lf 4093878299) (lf 4093878299)) (lf 4228309039) (lf 139103053717661) (lf 141304291852528)) (node (lf 11544076450) (lf 1630279) (lf 61029808136231) (lf 3195179)) (node (lf 7315234859) (lf 5167996997) (lf 132507057873101) (lf 3359067)))) (node (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1695823) (lf 69826572574767)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 101717040758936) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 2214846491) (lf 139652339056726) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 69825364451359) (lf 3195149)) (node (lf 127005875298467) (lf 963883583378350274) (lf 136905372803273) (lf 3350935))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 16040583343) (lf 16040714443) (lf 132507192058063)) (node (node (lf 6789122479188201341064) (lf 1966192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 1558296054712582170) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4765294659) (lf 6376103969) (lf 3326229)) (node (lf 101716168319113) (lf 128107668906181) (lf 13355938164705535279146) (lf 3342663))) (node (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 131955422773452) (lf 1974385)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021037) (lf 68725718605901) (lf 141304358887615)) (node (lf 2886000675) (lf 5704818755) (lf 7181459523) (lf 3326245)) (node (lf 129204227498147) (lf 12175328519692063703115) (lf 8389501035) (lf 3375445))) (node (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 186923151433748) (lf 141303419314385)) (node (node (lf 6241394717) (lf 138551887888456) (lf 6241394717) (lf 6241394717)) (lf 8523341855) (lf 1135028616763637916) (lf 3195139)) (node (lf 56627600613411) (lf 56630151028807) (lf 1612349146650951718) (lf 3457325)) (node (lf 4094009381) (lf 6241787981) (lf 139104396091597) (lf 3375457)))) (node (node (node (node (lf 145140367032329) (lf 3457387) (lf 145140367032329) (lf 145140367032329)) (lf 4228243495) (lf 7449747535) (lf 69826438324303)) (node (node (lf 963870386017198226) (lf 131952670539816) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638710399003) (lf 119311441666201) (lf 140754200363224)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 4228358177) (lf 140202699612375) (lf 3326221)) (node (lf 1035927981531660455) (lf 44535120453701) (lf 1117024664621465800) (lf 3473729))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 7969822190145161560200) (lf 102266795671606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 14832853147) (lf 140754468831452)) (node (node (lf 270367) (lf 139654620758136) (lf 270367) (lf 270367)) (lf 6644392003) (lf 1585318752055590944) (lf 3490073)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 131407546245291) (lf 3457353))) (node (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (lf 11289668611578869858322) (lf 1794261) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 138551150198940) (lf 8389369933) (lf 140754602934462)) (node (lf 11476967587) (lf 5704884293) (lf 7315431461) (lf 3309863)) (node (lf 129205167055019) (lf 129207314784459) (lf 7584194637) (lf 3490133))) (node (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 85837127663781805736280084) (lf 126458065109076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672815) (lf 6376087631) (lf 3350935)) (node (lf 56628003266595) (lf 56630687948871) (lf 131407143297191) (lf 3195187)) (node (lf 11879686315) (lf 7315628109) (lf 1080994218401956012) (lf 3490145))))) (node (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (lf 12685025453) (lf 14027432133) (lf 69826572574827)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3825541145) (lf 188022327394326) (lf 2039929)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 140200551866543) (lf 6376054815) (lf 3547567)) (node (lf 100616656707747) (lf 127007083520195) (lf 130857387475110) (lf 3506487))) (node (node (node (lf 368669) (lf 3375473) (lf 368669) (lf 368669)) (lf 12819243183) (lf 7449862223) (lf 110621361578709332567638062)) (node (node (lf 10330428900450345598996) (lf 1523770) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 94902964506261946789871642) (lf 136903761928345) (lf 2072701)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (lf 3825606689) (lf 140202699579551) (lf 3293455)) (node (lf 22542605918217) (lf 1477224663142137864) (lf 1925227) (lf 3178821))) (node (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 7583965261) (lf 140203773452495)) (node (node (lf 50029859659795) (lf 126456051843126) (lf 50029859659795) (lf 50029859659795)) (lf 4094124061) (lf 6241869909) (lf 69826438225983)) (node (lf 10805821596) (lf 13624729795) (lf 843875) (lf 3277083)) (node (lf 58827831877675) (lf 8560262142083443753096) (lf 1071986469458493610) (lf 3244363))) (node (node (node (lf 1243008891927830546) (lf 3408255) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11437260579666835947542) (lf 1761427) (lf 1657386792527724592)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 4228341807) (lf 139103053766861) (lf 141304224751857)) (node (lf 3020234789) (lf 116561655931074) (lf 195720318058532) (lf 3506473)) (node (lf 1417261) (lf 1053955576194228418) (lf 8389500973) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 15906480325) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 102265856147496) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 14967038151) (lf 25233924152)) (node (node (lf 14832607389) (lf 131955757547606) (lf 14832607389) (lf 14832607389)) (lf 860289795624386718) (lf 69825364451415) (lf 3227913)) (node (lf 127005875314855) (lf 127007486173379) (lf 136904835915977) (lf 3522875))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 16040730831) (lf 132507192090831)) (node (node (lf 119307280507017) (lf 1785946) (lf 119307280507017) (lf 119307280507017)) (lf 11584834533905444192282) (lf 52233044189259) (lf 208915598639164)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 1441185969377509408) (lf 1144036915530023070) (lf 3178773)) (node (lf 101716705222823) (lf 119310502125705) (lf 13355938164705535475786) (lf 3211591))) (node (node (node (lf 3422773267) (lf 3539321) (lf 3422773267) (lf 3422773267)) (lf 97318457409704) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107757) (lf 51133398294605) (lf 1720444884026638398)) (node (lf 2617548835) (lf 46734143692867) (lf 7181492323) (lf 3195173)) (node (lf 10994736874783114616866) (lf 58829979607107) (lf 7584194667) (lf 3211601))) (node (node (node (lf 116558702747794) (lf 3539327) (lf 116558702747794) (lf 116558702747794)) (lf 101717107859607) (lf 1744981) (lf 141303419363561)) (node (node (lf 6241361947) (lf 128656283091016) (lf 6241361947) (lf 6241361947)) (lf 4228309023) (lf 1135028616763703500) (lf 141304157634800)) (node (lf 11544101029) (lf 47833655337027) (lf 1612349146651181126) (lf 3244331)) (node (lf 3288703013) (lf 6241755211) (lf 132507057873069) (lf 3391835)))) (node (node (node (node (lf 40134926082057) (lf 3359083) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 5436465227) (lf 69826438324327)) (node (node (lf 118209782210711) (lf 119858042454056) (lf 118209782210711) (lf 118209782210711)) (lf 136351858360472) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 2214846487) (lf 126458467762266) (lf 2214846487) (lf 2214846487)) (lf 1144019320927797406) (lf 69825364418639) (lf 3244301)) (node (lf 127005875364007) (lf 1035941177416278210) (lf 136905372803241) (lf 3375425))) (node (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 14966972615) (lf 132507192058031)) (node (node (lf 7969714099905612644488) (lf 2031736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 1558297154224209946) (lf 141304224653533)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 6376005665) (lf 3227927)) (node (lf 128105521160357) (lf 119310502109321) (lf 13355929156955920744490) (lf 3375433))) (node (node (node (lf 1220755) (lf 3391869) (lf 1220755) (lf 1220755)) (lf 3691405331) (lf 131955422773448) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 117660227125306) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 6241820749) (lf 141304358756543)) (node (lf 3422871587) (lf 46734412161093) (lf 7181459491) (lf 3162407)) (node (lf 129205167038635) (lf 120410416455883) (lf 7315742797) (lf 3391829))) (node (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 186922681532436) (lf 9445818464107210014928)) (node (node (lf 4093878293) (lf 139651399532616) (lf 4093878293) (lf 4093878293)) (lf 69823216705591) (lf 1135028616360984732) (lf 3219847)) (node (lf 30239724216359) (lf 56630687899719) (lf 131407277777095) (lf 3457327)) (node (lf 7315234853) (lf 7315529805) (lf 139104396091565) (lf 3408225)))) (node (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 5302214727) (lf 69826438324271)) (node (node (lf 963870386419859607) (lf 136350717116456) (lf 963870386419859607) (lf 963870386419859607)) (lf 33539064487979) (lf 136903762043033) (lf 140754200363192)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 4228325409) (lf 122610245099679) (lf 3162383)) (node (lf 1035927981531652258) (lf 40136939708425) (lf 1117024664621465768) (lf 3506497))) (node (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 7583703087) (lf 1712209) (lf 131407411994831)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 14967070875) (lf 140754468831420)) (node (node (lf 2214830105) (lf 139654889193596) (lf 2214830105) (lf 2214830105)) (lf 11880144576919061954627) (lf 193520355475488) (lf 3522841)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 130307900137643) (lf 3490121))) (node (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 1745091) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 1135011022429847708) (lf 8389369885) (lf 140203706269886)) (node (lf 11476983971) (lf 11953868503918762827842) (lf 195720318304324) (lf 3326247)) (node (lf 129205167022243) (lf 129206509461699) (lf 7584194605) (lf 3539285))) (node (node (node (lf 30238650327059) (lf 119856968712216) (lf 30238650327059) (lf 30238650327059)) (lf 3825655849) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 69823216672799) (lf 8523604059) (lf 3416479)) (node (lf 56628540137507) (lf 12027664488512367419458) (lf 130857454854342) (lf 3359031)) (node (lf 11611234469) (lf 14027432139) (lf 1135037413930401964) (lf 3514795))))) (node (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (lf 15906250925) (lf 14832771277) (lf 62129856929871)) (node (node (lf 10256777044239291965458) (lf 139648178307096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8120639529) (lf 14967054551) (lf 3080313)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 140200551866527) (lf 8523604047) (lf 3383707)) (node (lf 127004935774371) (lf 118211393167559) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 630829) (lf 3408241) (lf 630829) (lf 630829)) (lf 16040468655) (lf 14027448523) (lf 110621361574202983892762670)) (node (node (lf 10330428900450345598984) (lf 1638472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11584834534455804051498) (lf 977398781112287384) (lf 68726792364093)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 1441185969646010416) (lf 1144036915530088654) (lf 3326223)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 61030211084363) (lf 3227973))) (node (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 11216124826914795126824) (lf 7583965257) (lf 140203773452463)) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (lf 8389107771) (lf 6241869901) (lf 210015244632158)) (node (lf 10805821592) (lf 1630403) (lf 876643) (lf 3391773)) (node (lf 58827831894059) (lf 1663051) (lf 129758144315562) (lf 3260747))) (node (node (node (lf 1243039678521843730) (lf 3441023) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 11437233557518980268054) (lf 1794243) (lf 132507192107241)) (node (node (lf 2214830107) (lf 117661166649416) (lf 2214830107) (lf 2214830107)) (lf 4228341791) (lf 139103053766813) (lf 141304291885304)) (node (lf 1315075283132653602) (lf 116561924366530) (lf 1892455) (lf 3522857)) (node (lf 3288703019) (lf 1053962173398212802) (lf 110016824881924623630434348) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 15906611405) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 14967038103) (lf 25233924152)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196298414) (lf 52232909938719) (lf 3326217)) (node (lf 100617059360931) (lf 127008023044291) (lf 136904835915945) (lf 3277117))) (node (node (node (lf 1679533) (lf 3506545) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 13893198023) (lf 132507192090799)) (node (node (lf 119309428007063) (lf 1884262) (lf 119309428007063) (lf 119309428007063)) (lf 105016045559979) (lf 1558297154291458122) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 1441184869865881632) (lf 1144036915261587614) (lf 3195157)) (node (lf 101716168335497) (lf 128106595147913) (lf 13355938164705535475754) (lf 3227975))) (node (node (node (lf 10109040946669330530323) (lf 3187075) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 131953275027628) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 8389107741) (lf 68725718605909) (lf 1720444884026638398)) (node (lf 2885984291) (lf 4899512387) (lf 6913024067) (lf 3227941)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 68727060930667) (lf 3244369))) (node (node (node (lf 116558702772373) (lf 92369177608216) (lf 116558702772373) (lf 116558702772373)) (lf 105015642742935) (lf 51132995510293) (lf 141303419347177)) (node (node (lf 2214830101) (lf 131954818023496) (lf 2214830101) (lf 2214830101)) (lf 8523341879) (lf 995415378645057692) (lf 3162371)) (node (lf 1368103) (lf 56629748359235) (lf 1612349146651181094) (lf 3260715)) (node (lf 4094042157) (lf 7315497035) (lf 139104127639757) (lf 3440987)))) (node (node (node (node (lf 145138219417609) (lf 3391851) (lf 145138219417609) (lf 145138219417609)) (lf 3154468903) (lf 5436465223) (lf 61030076833871)) (node (node (lf 819742003801809042) (lf 126455112319016) (lf 819742003801809042) (lf 819742003801809042)) (lf 1531963) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 4228128799) (lf 128657491050586) (lf 4228128799) (lf 4228128799)) (lf 4228358201) (lf 69825364418591) (lf 3260685)) (node (lf 819750800968704162) (lf 1035945575865442498) (lf 132506789159081) (lf 3408193))) (node (node (node (lf 148439304618014) (lf 3424627) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 16040714439) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 2064508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 122610379350219) (lf 141304224653501)) (node (node (lf 2214846493) (lf 139654083887216) (lf 2214846493) (lf 2214846493)) (lf 5033746499) (lf 6241787937) (lf 3277079)) (node (lf 101716705222793) (lf 128106595131529) (lf 13355938164155175485482) (lf 3408201))) (node (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 131955422757064) (lf 62129856946225)) (node (node (lf 102815008776339) (lf 119859250413626) (lf 102815008776339) (lf 102815008776339)) (lf 103916332482716) (lf 8389369941) (lf 140754603065566)) (node (lf 3422904355) (lf 5167980613) (lf 7315677253) (lf 3211559)) (node (lf 102816082649251) (lf 129206509478091) (lf 7315742765) (lf 3424597))) (node (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (node (lf 6241361941) (lf 117661971955796) (lf 6241361941) (lf 6241361941)) (lf 69823216705583) (lf 1826911) (lf 3227907)) (node (lf 56628003282983) (lf 47834057990211) (lf 131407277777063) (lf 3522863)) (node (lf 7315365933) (lf 6241755205) (lf 1135039063399416012) (lf 3440993)))) (node (node (node (node (lf 11275534473) (lf 3285391) (lf 11275534473) (lf 11275534473)) (lf 7449600047) (lf 7449731147) (lf 69826438291535)) (node (node (lf 963870386419851410) (lf 138549740404776) (lf 963870386419851410) (lf 963870386419851410)) (lf 33539064487963) (lf 136903762026697) (lf 140754200232120)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (lf 4228259873) (lf 140202699612367) (lf 3211535)) (node (lf 1384489) (lf 1477224663142154308) (lf 1080992019110232232) (lf 3522881))) (node (node (node (lf 13825851550) (lf 3252619) (lf 13825851550) (lf 13825851550)) (lf 3288703017) (lf 7583965263) (lf 131407411994799)) (node (node (lf 50029859676187) (lf 116560447045686) (lf 50029859676187) (lf 50029859676187)) (lf 104466155389082) (lf 14698504347) (lf 140754468700348)) (node (lf 2214830105) (lf 13356277955) (lf 1585318752055590944) (lf 3162395)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 131407411765419) (lf 3539273))) (node (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 1745043) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 136351925076026) (lf 837756402579759250) (lf 837756402579759250)) (lf 138551150084252) (lf 68725718556749) (lf 141304359002361)) (node (lf 93469629776035) (lf 112713432342723) (lf 195720318304292) (lf 3375401)) (node (lf 837765199746654370) (lf 129207314800843) (lf 68727060930637) (lf 3359063))) (node (node (node (lf 47830836371475) (lf 126454038577176) (lf 47830836371475) (lf 47830836371475)) (lf 3825655833) (lf 188022797295686) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 105015911309487) (lf 6376087583) (lf 3449251)) (node (lf 56628540203047) (lf 12027736546106405347394) (lf 130857454854310) (lf 3408183)) (node (lf 12684992683) (lf 13758980293) (lf 1135039063399170220) (lf 3539297))))) (node (node (node (node (node (lf 141841429446674) (lf 3506533) (lf 141841429446674) (lf 141841429446674)) (lf 12684992677) (lf 15906513101) (lf 62129856929839)) (node (node (lf 100615582834835) (lf 1376296) (lf 100615582834835) (lf 100615582834835)) (lf 8120639513) (lf 14564384967) (lf 25233924152)) (node (node (lf 14832378013) (lf 126458199326806) (lf 14832378013) (lf 14832378013)) (lf 140200551833775) (lf 8523603999) (lf 3178761)) (node (lf 100617059377319) (lf 127007486189767) (lf 132506789404873) (lf 3391803))) (node (node (node (lf 147339658756124) (lf 3441009) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 14027448519) (lf 132507192090855)) (node (node (lf 10330428900450345582600) (lf 1736788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11584834534455804051482) (lf 1117012018962530456) (lf 208915598770268)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 1441185969646010400) (lf 1004422578034032798) (lf 3391763)) (node (lf 10920724719606218145800) (lf 119311039013063) (lf 59930565173323) (lf 3342661))) (node (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 12396716465226540220488) (lf 9372026984762366017742)) (node (node (lf 50031738707987) (lf 131953610063926) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 8389369947) (lf 210015244632126)) (node (lf 10805805208) (lf 1663171) (lf 811075) (lf 3490077)) (node (lf 58827831861283) (lf 58829979623499) (lf 130857655943338) (lf 3342667))) (node (node (node (lf 85772108734610) (lf 3473791) (lf 85772108734610) (lf 85772108734610)) (lf 11437260579666835849238) (lf 1794195) (lf 132507192107217)) (node (node (lf 1946378261) (lf 119860189937736) (lf 1946378261) (lf 1946378261)) (lf 8523341883) (lf 139103053717709) (lf 141304291885296)) (node (lf 95119098552483) (lf 116561924391109) (lf 61029808365639) (lf 3162411)) (node (lf 3020251173) (lf 5436448843) (lf 139104396091627) (lf 3539287)))) (node (node (node (node (lf 13020446866) (lf 3424615) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (lf 136901614182553) (lf 122609976533143) (lf 25233924152)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 1144019321196298398) (lf 69825364451407) (lf 3178765)) (node (lf 127005338427555) (lf 127008023109831) (lf 128108608430249) (lf 3309885))) (node (node (node (lf 13691617436) (lf 3539313) (lf 13691617436) (lf 13691617436)) (lf 16040452263) (lf 14966972619) (lf 140203907735783)) (node (node (lf 101715094446217) (lf 1917034) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559963) (lf 1558297154291458074) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 6376104017) (lf 3277077)) (node (lf 128105521160359) (lf 128107132035269) (lf 109411845445267746617638954) (lf 3293511))) (node (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 114912791199944) (lf 9372026984762097385646)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 11658900734477227884572) (lf 51133398294557) (lf 141304358887647)) (node (lf 3422855203) (lf 46734412128323) (lf 6913024035) (lf 3309861)) (node (lf 102815948431523) (lf 12175328513094859710530) (lf 62129722712141) (lf 3342673))) (node (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 186923151433796) (lf 132507057856721)) (node (node (lf 4093911069) (lf 136352864600136) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 1135028616763703452) (lf 3187075)) (node (lf 30239321546787) (lf 47834058006599) (lf 1612345298024710182) (lf 3309867)) (node (lf 7315267629) (lf 5436448837) (lf 139104127639725) (lf 3318163)))) (node (node (node (node (lf 145140366901257) (lf 3441003) (lf 145140366901257) (lf 145140366901257)) (lf 7449468971) (lf 6376005711) (lf 61030076833839)) (node (node (lf 963857191877664914) (lf 128654135607336) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638710399027) (lf 136903762043081) (lf 136904835801273)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 4228358193) (lf 122610245099727) (lf 3293453)) (node (lf 1035923583082487970) (lf 1646665) (lf 136904835670185) (lf 3440961))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 16040845519) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 2080894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 14832853195) (lf 141304224522429)) (node (node (lf 2214846489) (lf 138555109113976) (lf 2214846489) (lf 2214846489)) (lf 6644359235) (lf 193520355475536) (lf 3424537)) (node (lf 6789194545579406164104) (lf 119311039013001) (lf 131407546245323) (lf 3424585))) (node (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (lf 3959840787) (lf 1761493) (lf 62129856716849)) (node (node (lf 120407194820755) (lf 126456320278586) (lf 120407194820755) (lf 120407194820755)) (lf 138551150198956) (lf 6241820701) (lf 140754603065534)) (node (lf 11208532131) (lf 5704851525) (lf 6644342821) (lf 3227943)) (node (lf 129204361715875) (lf 129206375243971) (lf 8389533805) (lf 3473749))) (node (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (lf 104465886920854) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 6241624093) (lf 119860995244116) (lf 6241624093) (lf 6241624093)) (lf 69823216705567) (lf 6376087639) (lf 3326211)) (node (lf 56628540153895) (lf 56630687883331) (lf 128108608413863) (lf 3309873)) (node (lf 90673421238059478307651620) (lf 7315497029) (lf 1135039063399415980) (lf 3473761)))) (node (node (node (node (lf 13423018121) (lf 3309935) (lf 13423018121) (lf 13423018121)) (lf 91277957943850287122169894) (lf 6375989319) (lf 69826438291503)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 119311307448473) (lf 136904768684216)) (node (node (lf 6375858207) (lf 128658296356966) (lf 6375858207) (lf 6375858207)) (lf 4094107681) (lf 140202699612319) (lf 3244303)) (node (lf 26940786663461) (lf 1477220814650114056) (lf 1117020816129196200) (lf 3547567))) (node (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 5436448841) (lf 140203773485263)) (node (node (lf 32437539397651) (lf 117659958689846) (lf 32437539397651) (lf 32437539397651)) (lf 1548349) (lf 999920078253801626) (lf 139104060407996)) (node (lf 270365) (lf 13624713411) (lf 193520355377184) (lf 3195163)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 130857723322570) (lf 3162443))) (node (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 1794263) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 138550948364346) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 68725718556701) (lf 141304359002353)) (node (lf 1351717) (lf 117111478853827) (lf 195719646969892) (lf 3424553)) (node (lf 1053937981860438178) (lf 129207314768067) (lf 68727060930605) (lf 3408215))) (node (node (node (lf 47832446984211) (lf 128653061865496) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 1540282755446259734) (lf 811059)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 105015911309471) (lf 6376054863) (lf 3482023)) (node (lf 10846928735012546469922) (lf 12027736550504854511682) (lf 127558852591782) (lf 3424567)) (node (lf 15906218155) (lf 14832738507) (lf 1957999) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3249ec27f1141 0x6142bf468d84fe 0x20c4430883e927f 0x215a4a0c6810d0e) (w 0x251635389438dfa 0x1c724a3c71d0069 0x1c01a86f1109e 0x252e0bd817d1293)) (q (w 0xba4a6c2f30d8d 0x15aa4a7c5ef0bda 0x21343e449519016 0x1c1441f868492a7) (w 0x254e4a9871a92ab 0x20fc4abc8610ef5 0x1bb4426870e92b3 0x1a4adc007004e))) (q (q (w 0x18042b646ed8dda 0x9c379871092bb 0x57238ec71d0e23 0x1004017495f82be) (w 0x25862e085c70416 0xba4b1c2d3129d 0x1c144a8496589c6 0x259e38287d092a3)) (q (w 0x1e413149698fba 0x25b637f880492d7 0xd442ad496f8ab6 0xc1429186da92e3) (w 0x25d6415881092e7 0x1fc4a549778f02 0x215442049798102 0x1b7c36a497b9002)))) (q (q (q (w 0x16ba4bfc63512fb 0xc0c01e45af8b96 0x100435c4981860a 0x202c430875c9307) (w 0x75415e475d834a 0x261e0b6815c930b 0xf24c4c6e10da9 0x2184409498b8462)) (q (w 0x16aa4c6c8511027 0x15fa4c7c5450ba2 0x16b24c8c1850b1a 0x171a4c9c5450b96) (w 0x10d401e499583b6 0x10d44c549978c8a 0x266e10781c89333 0x1bcc3788547000d))) (q (q (w 0x260e1ff89828de7 0x13c41ff840d0b89 0x150c2ae499d8216 0x26861ab855e933f) (w 0x1db24d1c8611015 0x11f23b6c743103a 0x1eb2284c50906f2 0xe242bf47ad907a)) (q (w 0x269e4228864934b 0x108c2b549a98fc2 0x1eea4d5c37908fa 0x1d8e3b187bb8e02) (w 0x1c144d6c83f0d1d 0x1d5e41e8756935f 0x1aaa4d8c5430abd 0x211441349b3898e))))) (q (q (q (q (w 0x218442f49b59086 0x1f4a4dcc83f136f 0x26f63da89bb90aa 0x26fe402882b0fad) (w 0x1a223ecc7010fb1 0x18dc01e49c19372 0x1a224e2c5231387 0x13ec36449c79082)) (q (w 0x272e37d880c9393 0x1aaa4e6c4950d3d 0x273e26386fb10a6 0x21044e8c85510a5) (w 0x275634786ab13a7 0x1d824ebc62f0dad 0xb1435547618dfe 0x1c14411865c93b3))) (q (q (w 0x183c36249db90be 0x11f421086c493bb 0x27864dc86c893bf 0x175c4cf49e38d12) (w 0x1cfe427873e93cb 0x279e26082bf0d79 0x108c36349e9864e 0x210c34349eb8d92)) (q (w 0x27be3cb89ed8dfa 0x27c642188450f2d 0x210a39ec84d0e79 0x21843c949f38dfa) (w 0x12423bdc77b13eb 0x164434c49f78712 0x269e4d386c693f3 0xba39cc7fb0e71)))) (q (q (q (w 0x215440049fb8be6 0x27fe4e086c493fb 0x280638088490d11 0x1a6220cc4190d89) (w 0x259c42f4a038b0a 0x281e37e87f4940b 0x1b62504c22d0079 0x1fc24e2c6d7138a)) (q (w 0x28363628a0b936e 0x15ea507c95510bd 0x190c36a4a118712 0x19ea50ac5211427) (w 0x14043644a17886a 0x286e18082b69433 0x15b250ec18b0af9 0x15ba50fc5430c12))) (q (q (w 0x150c2b54a218a86 0x27ea512c6091447 0x1ffc2af49fb8be2 0x289e363885f0e0a) (w 0x28a6097822d0621 0x1d7a515c9b70ffd 0x1874362475f908a 0x1d963818764945b)) (q (w 0x26b4382880b1441 0x28be06d82bc935b 0x1fca518c5d70d4d 0x14fa519c7d310aa) (w 0x1be43924a35888a 0x105c20c46f9806a 0x1c961b9856a8833 0x164c3734a378a96)))))) (q (q (q (q (q (w 0x28ee4d187fe9473 0x11143ea8a070a6d 0x28fe43087dc947b 0x11f23f0c8450fc1) (w 0x140450c8a419352 0x1b22522c3731487 0x29262808a4785da 0x262232fc5c90cbd)) (q (w 0x126c34f4a4b8c52 0x293e4db8850949b 0x20142af4a518d4e 0x1b1a402c7d70dfe) (w 0x26ec4204a5385da 0x295e1798a1894ab 0x160a52cc16d04c1 0x13dc29d4a5b86d2))) (q (q (w 0x297e0c8827294bb 0x15ea530c16d0b05 0x20ac3dc4a638c62 0x299650786c88f73) (w 0x1bec533c8410d09 0x29ae23987d314d3 0x1a12536c18304e5 0x161c2be4a6f92f6)) (q (w 0x29ce1c3857a94e3 0x112e31a844b0cf5 0x29d621884250cf5 0x19ea4b2c4e512c9) (w 0x10241b24a778c66 0x298e1c78a6294f3 0x29ee319818f0af9 0x1af435d84e913f5)))) (q (q (q (w 0xb6401482d694fb 0xcfc1fe836485af 0x1efe42687be85b3 0x29fe1e583c712b5) (w 0x12b4540c0c1018e 0x2a0e0e181c7095e 0x188439187ef103d 0x26fc237481f806a)) (q (w 0x214a4dfc3570ab6 0x2a163538a6994d2 0x2a1e2ad89451005 0x1f642384a8986ae) (w 0x17443534a8b9092 0x2a3e1b9847c951b 0xef2376c6ef0dd9 0xd5c2ad46ef8692))) (q (q (w 0x174426a8a849523 0x2a4e4a28842950b 0x202a54ac70f004d 0xbac195495592aa) (w 0xfb41e64a978272 0x208a54cc5b50b5a 0xdcc222865b12a2 0x7c40f5832c92a3)) (q (w 0x2a7603c84829537 0xc9254fc3690905 0xd2550c1f103d6 0x2a8e09f871d8e3a) (w 0x156a378c84f0de1 0x1dfa552c5450b96 0x1ae2553c261134e 0x93c3404aa98dba))))) (q (q (q (q (w 0x2ab62e886a89557 0x15142e983590ab5 0x2ac60bb856e955f 0x1a9a559c4c10d7d) (w 0x2ade2e88ab589aa 0x2ae603c82e104c5 0xd361a6836b073d 0x198a55dc6130ad9)) (q (w 0x111432d4abd888a 0x250e4a18802957f 0x98a560c19f0cb9 0x259c4184ac3849e) (w 0x2b1628086c492cf 0x184c2b54ac78c06 0x1c0e381879c9593 0x1ae23cec2870d15))) (q (q (w 0x5041934acb8dbe 0x1aea567c2e7159b 0xb9c4e44ad18dbe 0x2b562a2855c95a7) (w 0x210437d88010ab9 0x50451a48018d12 0x2b660c8857e95af 0x157256dc1910b05)) (q (w 0x1efc3874add94de 0x1afa387c027079a 0x29bc4d04adf857e 0x2b86145827294df) (w 0xef2571c5ff0da9 0x119c06e4ae586d2 0x2ba630186c495cf 0x1114575c4f70a6d)))) (q (q (q (w 0x2bbe26a846e95db 0x1972578c35708dd 0x28043f24af38486 0x2bd603c84809403) (w 0x14ea57bca3f107d 0x1fc429d4af98282 0x120457dc7dd0e0a 0x69a57ec0790282)) (q (w 0x281c4214aff8486 0x504344853b1087 0x11ba580c287140f 0xd5c4b4c47d12d2) (w 0x20ca582c3731607 0x1a02583c7df10aa 0x1e0a584c7051062 0x20b2585c7e50ff6))) (q (q (w 0x15b2380cabd0e02 0x291a586c54302f6 0x1a2a382c70510be 0x1f642374a8b9516) (w 0x21144074b0f90d2 0x1dfa589c8651623 0x2c56432877f908a 0x2c5e1768a4704c2)) (q (w 0x14da4e5c9cb1065 0x5dc2b64b19888a 0x2c7624b869e9637 0x1f4e37d87d315e1) (w 0x203c37e88650d89 0x2c7e30486c48dfb 0x14ea590ca0f0d89 0x17fc36b4b238632))))))) (q (q (q (q (q (q (w 0x1c0638087f8964b 0x20a437f87f70a6d 0xafc2e486ba8dff 0x2ca605d84ae964f) (w 0x2cae300854b0ad5 0x1aac596c9d10fe5 0x18245904b2f8a76 0x27b64f688569663)) (q (w 0x19e2599ca930d0d 0x293c36246e58dca 0x1aaa59bc6a7166b 0x21844114b39949e) (w 0x15b242fc85f1677 0x175c5494b3d8cfe 0x1a9a59fc6871527 0x1fc237dc6fb10a6))) (q (q (w 0x175c3584b41947e 0x26364c685ac9687 0x1fe25a2c5cd0d4d 0x2d1e2a087f98ff6) (w 0x2c82421c8430d1d 0x282c29d4b498c26 0x21843f88af89697 0xc6c3474b4d8fba)) (q (w 0x2d4629d8a19169f 0x11145a9c1410a81 0x20ac408856a96ab 0x2d5e23e87e31023) (w 0x210c58c4b5986e6 0x2a4e54986849087 0x98238fc71f0069 0xc925adc26312f2)))) (q (q (q (w 0x1f4c4204b27964e 0x3423447d38d0a 0x2c2c13144698012 0x1e413e8af505da) (w 0x2d7e1b98a2296bb 0x11ba5b0c2e70d8d 0xe7252ac68514aa 0x20a25b1c373088a)) (q (w 0x2d9e3308b659056 0x1b225b4c1850af9 0x1e625b5ca251626 0x26bc405479996ca) (w 0x2db64ba87e2935f 0x2dbe36f862f0da9 0x2dc622283570739 0x2dce2a185d71521))) (q (q (w 0xcaa5bac6390da9 0x175c32d4b778cae 0x1e163cf878496f3 0x1eda5bdc0ef0a75) (w 0xa4434f47b7908a 0x2046408886696fb 0x290239bc8450e6d 0x21a43624b7f86d2)) (q (w 0x200a5c0c7e50ff6 0x1bec4124803908a 0x25143ea4b838cb6 0x2e161ab894588de) (w 0x2e123eac8450fa9 0x90c3314b858bae 0x2e2636e86d4970f 0x11ba5c5c0a108e1))))) (q (q (q (q (w 0x2e361ab839d137a 0x11ba5c7c44506e6 0x207439a4805900a 0x2e4601a80830e42) (w 0x22a25c9c6eb0da9 0x2c1c23e4b9588ae 0x28ec2ad4b978d02 0xcfc1f14a3b8ad6)) (q (w 0x25be4b78836867f 0x15aa38dc84d0e35 0x272e1b986811396 0x2c1e5558b0715e9) (w 0x2e662a18545123d 0x2e6e25f834707c5 0x2e7618485230db1 0x19bc22784050d71))) (q (q (w 0x25be4b786808cdf 0x22344478b9f86ae 0x17c42274ba19732 0xb525d1c6750cf6) (w 0x1ae433e810b0406 0x27e624b89f8974b 0x1b5a5d3c52112fd 0x16025d4c6370606)) (q (w 0x148c2448bab9412 0x2dbc50185850dae 0x2eb65d386e10c5e 0x20c643088311555) (w 0x130c23789671555 0x228445588a706ae 0x117c5cc88a51146 0x115c52583091302)))) (q (q (q (w 0x148c37089f9175a 0x1a024b3cba7007a 0x1df4419c8551066 0x2e6416f82611557) (w 0x2e8c33786790bce 0x18dc3708ba713f2 0x5dc5d689670446 0x115c5d04baf84f6)) (q (w 0x93c5d785e70b92 0x88c5d1866f0cf2 0x2e9c5d689670c6e 0x260445186e113f2) (w 0x259c18388a1174e 0x2e8c2c98bad115a 0x27e44b386370446 0x1b844e28ba70dc2))) (q (q (w 0xb84130466f974e 0x271613d824f12cf 0x113a5d0c543137d 0xb1446c4407880e) (w 0x18042e6865a9747 0x1b8434c4ba7888a 0x2ebe0978310975b 0x9c413986d31451)) (q (w 0x4841384a298922 0x1a725d8c1030286 0x2ec405b83ad1452 0xb52514c28d011a) (w 0x11f25d8c02b005a 0x2ece27f853f082a 0x6c60d981b10785 0x2ed627484e7005d)))))) (q (q (q (q (q (w 0x19da5dbc2ff1331 0x2ee61c88427086a 0x1b224d3c9a7101d 0x1aaa5ddc2fb0a2a) (w 0x215c3fa84db16f6 0xc9c4fa87dc96f7 0x1f7613e814115ea 0xc3618780370619)) (q (w 0x138429d84f71155 0xa42fc430f8982 0x64413b49f58056 0x2114407856c977b) (w 0x2efe0c5826e901f 0x17da3d4c84d0f51 0x1c1a2fac5f5005a 0x25822fbc0350e36))) (q (q (w 0x2f0615e82b501fe 0x1aa45e1c9d11049 0x150c2b64bc58cba 0x202e59d880a978f) (w 0x23ea59dc5d71789 0x76c15a4bc98b9a 0x2c8627d8b209797 0x111c4a9c9530069)) (q (w 0x2f3e30986c4979b 0x17fc36d4bd189f6 0x2f5631c86da97a7 0x214e42a88530d51) (w 0x21da5ebca4f0d51 0x131c3534bd980f2 0x2f7629a866297b7 0x5a25efc15b0569)))) (q (q (q (w 0x3f40354be182b2 0x128c3504be380a2 0x172c47d4be58b2e 0x84c108826097cf) (w 0x1e9641e87a497d3 0x1f7a378c6f1000d 0x20ac3fb4beb93a2 0x131c47b48299052)) (q (w 0x2fbe2e686a897db 0x1c5a5f8c50b08f9 0x1b2238bc0270fde 0x86c1304bf38a0e) (w 0x7fc0ef4bf5843a 0x2fe61ea85be97ef 0xad238dc71b0069 0x17ac0174bfb83a6))) (q (q (w 0x4a415b45e98bd2 0x2ff608082b68bd7 0x2052429c8531081 0x214c344481590aa) (w 0x2066415881890a7 0x2ffe1ee863b0b7d 0x19f2600c3990cb5 0x19ea601c6750856)) (q (w 0x16fa602c4370852 0x217c3634c0787ba 0x302e1c785829813 0x13cc606c02d05b9) (w 0x2a7c2c04c0f8216 0xcfa54fc26702da 0x7944cd433f87fa 0x7ee0fd8be09337))))) (q (q (q (q (w 0x28da5f0c28f17c9 0x150c51d4a378c02 0x1bd637a80069477 0x9a003c6f7000d) (w 0x1c4c01346f78e2a 0x9e38c80268e27 0xd238ac7210069 0x1ca402640358e46)) (q (w 0x136393804c8e33 0x3e2390c74701f1 0x1dc40fb40f98e8a 0x1c8e3ba821e83ef) (w 0x96210fc773043d 0x1e8419d42598ef2 0x1c9e41b86808677 0x1a02394c8350d01))) (q (q (w 0x20ec34047459072 0x7de41581f68d03 0x1f9210fc82b043d 0x1fec39047478ff6) (w 0xcee3fd833a8e43 0x1e2a39dc79f0e75 0x1e7c38c47718f3e 0x1c8e3cf87228e33)) (q (w 0x1e1a3b9c8610fd1 0x21543f5477590aa 0x13642a804c8ef3 0x1ca207cc85501f1) (w 0x21343a94729908a 0x1d9e42687668ea7 0x1d2a396c84f0e59 0x213c3b4474b909e)))) (q (q (q (w 0x1e1e42787c08ed3 0x1c2a12cc84f04b1 0x20f4399470b907a 0x1d3641e874c8e67) (w 0x1f1237ac83d0de9 0x207437b478b903a 0x1c5640e87148def 0xd23cfc7ef0f5d)) (q (w 0x1e4439840358fde 0x1c363c8870c8e63 0x1d423adc7910eb5 0x1e4400347518f22) (w 0x9e3c88026800f 0x1e4629e88290cc5 0x5a3d0c163133d 0x9ec0bb81a715ea))) (q (q (w 0x9843bd83248f5f 0x93c170827b02ee 0x504141832c8f83 0x16fc0ff85c68f8b) (w 0xb8413d83248fcb 0x1fae2c5869e8fd3 0xa3445047ef893a 0x17f240ec86f0ff7)) (q (w 0x22aa415c5bf0fca 0x20de3538835898e 0x20e643d80791181 0x20ee141827b10e1) (w 0x20ec444827d10d9 0xd861b083ba9077 0x16fa41ec12d012d 0x1492422c66b0cda)))))))) (q (q (q (q (q (q (q (w 0x14b2292c5290072 0xbcc3644529806e 0x175c2e88928909b 0x21562a2855a909f) (w 0x156a430ca471171 0x24ba5f2cb990ba2 0x18042d54c1190aa 0x30562e8892e9827)) (q (w 0xb9c3644c119822 0x2aea430c861182f 0x2e1c4364abb8a96 0x4b404d4c199102) (w 0x306e2c3857a8137 0x10bc2e387e503b9 0x17a42df4c1d8076 0x76c2f485c0983f))) (q (q (w 0x308e0c785829843 0x3096115822f02b9 0x1c72613c5d11189 0x2f02614c443087a) (w 0x10cc1e04bc183b6 0x148c01e4c2b8852 0x2462617c521185b 0x93c1304c31898e)) (q (w 0x244427b891c9867 0x13ec2808904986b 0xa044504c35986a 0x30e63438c37910e) (w 0xf3a61dc285110d 0x252261ec9470f0e 0x1cfc4a34c3f8a92 0x30fe2a38c3e9883)))) (q (q (q (w 0x310e45584f71151 0x1f0a622c5431065 0x11ba623c3cf0dea 0x312e2698c4986b2) (w 0xdf4626c0070f61 0x172435c4c4f8836 0x314e419886298a3 0x218c60b4c55909a)) (q (w 0x3166399871e98af 0x316e2a18549189d 0x1c4c1e785d50f41 0x95437a8c4f0f86) (w 0x27f420d8c5b1066 0x20cc2a486f098b7 0xbd414f841d128e 0x1d1c43486c90d8a))) (q (q (w 0x3040638c5b08fa 0xd5c1ac8351018a 0x1de423784af095a 0x22a42618c571376) (w 0x22dc45388871156 0xa3434d4c57986a 0x317e2ea81f698bb 0x228a620cc410191)) (q (w 0x2a0c2d64c5798ae 0x315a630c7731026 0x10462d4c578db2 0xd5c1ac835101da) (w 0x11f424084ad0a76 0x1de43fc846f08e2 0x218c43487d50fc2 0x221c36484c310ca))))) (q (q (q (q (w 0x30d445488ab116e 0x316c4434c63914e 0x10419a83e906ae 0x12b4237853b01da) (w 0x31963bc84c308e2 0xdf2631cc631145 0x1ea4376881d161a 0x2294251872b0d3a)) (q (w 0xd5c1a8886f00c6 0x11bc02080a101da 0x18e44574c6788e2 0x31a62a18545115a) (w 0xf3c11b816318bd 0x1bd44a387c30e26 0x95414e82a10de2 0x31c19a83e70e8a))) (q (q (w 0x1dcc25784ad0182 0x319c3e887d70fb2 0x14dc29d84150226 0x1fcc406847d0902) (w 0x18a11bc4c30fbe 0x316c395847d169a 0xd641a880c10dda 0x12b412a825706ae)) (q (w 0x20cc238846f095e 0x31a411b89bb0ef2 0x221c45a8b890bfe 0x8de45488ab0986) (w 0x151447c863911f5 0x8dc4534b4d8a86 0x1f0612187c0846f 0x1fe423e8c650901)))) (q (q (q (w 0x20fc42489bb147e 0x22cc45586851082 0x310c11b88a71152 0x235c31c88d8846f) (w 0x1a7262dc5430a8a 0x228a632c28d0946 0x315c16f8c63046e 0x315e2c58698846f)) (q (w 0xb844664c63893a 0x108410b871e98cf 0x3140638af30dea 0x179c15382a51162) (w 0x1af435c82bf0b92 0x31ae063895a98d3 0x12bc09f81e307ce 0xc3c5da84ad0a6e))) (q (q (w 0x1fe423e8c690982 0x1f843ba877916ca 0x2194431886710d2 0x151445782e71432) (w 0xc3e33f85470a92 0x14ec1f880f71529 0xcac16082390e36 0x50429f8bb3064e)) (q (w 0x9c413c881d00ee 0x1204127806f1142 0x1f8439487f90e06 0x2864432886910d6) (w 0x221c45a830f05ce 0xa3434e4c69916e 0xca2637c4a118db 0x179c458824317ba)))))) (q (q (q (q (q (w 0x1af435c82bf0b92 0x70c62f4bdd8982 0x317e0b182c1047a 0xdac4568c631149) (w 0x2f744574c7186ee 0x1324262871318be 0x31ce63886f516ca 0x3043898c5f079d)) (q (w 0x14dc257841b07ce 0x1bd43e18c73095a 0x11f412a825718e2 0x1ca43bc87f90e06) (w 0x219c434886b0fc2 0x2864187886510c6 0x22d416f88b7110e 0x161434d4c5f98d2))) (q (q (w 0x317e62f88aa98d3 0x22a2638c0a10a75 0x1bd262fcc3518be 0xa7c38f84b3066a) (w 0x1b24210811d05ea 0x95412b847d0902 0x1de44198a3f136e 0x1a145908841107e)) (q (w 0x221c45988ab061e 0x22d44548c35116e 0x149414a823718be 0xc3e21a8390846f) (w 0x21aa62fc2f304c5 0x2d0458c4c738e06 0x31de08584ec98eb 0x28363048a0d1631)))) (q (q (q (w 0x2a5263cca3308dd 0x11144754c7b8f7e 0x90c3304c7d9252 0x32060bb8aba98ff) (w 0x1e8a641c2430f89 0x2341384c858f52 0x32261218324990f 0x131421fc43f0a6d)) (q (w 0x323621d86789917 0x323e0ba81711291 0x196a648c4950d31 0x2132649c4450c06) (w 0x1a1a426c6871372 0xcc41bf49b99876 0x1794013881a86ff 0xb9c14289e28bcb))) (q (q (w 0x22c24f1c8b31037 0xc9c12182bf14fa 0x125434e82790656 0x1aec2e48abc992b) (w 0x22c412187e9057e 0x22b462b8a03114a 0x207464bcc3302ee 0x1a7413c8c950282)) (q (w 0x2d9438189e3092a 0x2194433886b0efe 0x22ac27d82e70d92 0x8dc45b8887116a) (w 0x278e2618af0846f 0x11ba21fc4d3087d 0x32661ab8c958faa 0x326e26b84d30e21))))) (q (q (q (q (w 0x311a64ec6270af5 0x14dc1ac80c70826 0x15242a284af095a 0x1de43fc846f0a8e) (w 0x218c43487d50e52 0x13ec60b84c310ca 0x176c11f81f6988f 0x1f2454a844702c6)) (q (w 0x30414e84130dda 0xd441ac83570542 0x11bc25784ad0a6e 0x21a43ea87790ff2) (w 0x130c432886310ce 0x22920fbc25704aa 0x7dc60b423f86ae 0x229c45584fb188e))) (q (q (w 0x7de11b88b7110e 0x196a11bc94f0d75 0xe8a623c5d90886 0x4fc29d4c9f8026) (w 0x4e41934ca189ae 0x32960e885c09947 0x2422653c4a318ad 0x1db40e54ca98a8a)) (q (w 0x125c62b476d8196 0x32b620c85369957 0xf21a7c34f08dd 0x126c6364caf871e) (w 0x2a5464d834e9963 0x1c6c4a3871f0dea 0x32d62808b1e9967 0x22ba65bc5010901)))) (q (q (q (w 0x15243794ad595aa 0x32e63c389468de7 0xd3e54a834f0de1 0x1bc265dc5871421) (w 0xd641a88a9500be 0x251c64d8a8b08de 0x5044374cbd8e36 0x330622f88a8997f)) (q (w 0x20fc661c9b71432 0x29a662c2e70d0a 0x180c4584cc780c2 0x18244564cc9915e) (w 0x1aea666c8b11997 0x14046604ccf93f6 0x126c64b88a099a3 0x16445d24c979962))) (q (q (w 0x27ec21d88a50d76 0x1304272853715e2 0x334e2a288ae974b 0x1ae42e485e715a9) (w 0x2c9c5794ad5974a 0x95c3764b278486 0x156c3948333174b 0x151455785ab152a)) (q (w 0x179c4fd88af01c6 0x1c7266ac8030b92 0x4fc11c841506b2 0xc9429b846f0272) (w 0x1ae415f84c1064e 0x5840b18cd50d76 0xa5459388b115aa 0x1f8423e87d51006))))))) (q (q (q (q (q (q (w 0x69453088ac964f 0x2b5445882430c12 0xd445d24ad58bfe 0x2abc2ad8729152a) (w 0x27ec45780e30a8a 0x2e9640185c90bce 0x259429b82031919 0x2e9435d86b90982)) (q (w 0x2f746148536974b 0xcac45782c30272 0x90c3088603064a 0x5840b18ba51162) (w 0xda459385ff15aa 0x1d7c3ea829508fa 0x1fe443188150fc2 0x2d94435870310d2))) (q (q (w 0x1b24432880310ce 0x27a429d4ad599a2 0x22a464b886f0282 0x2d943fc870315aa) (w 0x219c434886b0efe 0x27a666886c910ca 0x2ec410585850bf1 0xdcc35e86b9115a)) (q (w 0x11bc23e84c117ba 0x1f543f08b650e06 0x2194433886b06ae 0x128c2808a19114a) (w 0x3174658869d1152 0xa0c13d886f1142 0x22cc17389e904f2 0x22d44438295198a)))) (q (q (q (w 0x2b5622c88a693d3 0x7de0fb88b713d2 0xd3e38d834f128d 0x11f24f4c5051959) (w 0x144c4ef4b278842 0x128c2c586a093bf 0x2f7639e8a94974b 0x14f2646c0470901)) (q (w 0x1042404c978832 0x216c3fc853a995b 0x3346250869c998b 0x335608f84ff128d) (w 0x11e08c80470195 0x27625f6c4d517d9 0xb145664cd789aa 0x335c6618850959b))) (q (q (w 0xfec2274cc385ce 0x218c4e889d899b3 0x107461f872899b7 0x12bc25680c7053e) (w 0xa7e42b88510ee6 0x251c3b987f113d1 0xb2414c8711095e 0x20dc35581f50bc2)) (q (w 0x1b1417b82f5053e 0x22ac27d84d50d92 0xf3c20985368533 0x1ca43e383390b4e) (w 0xfb4164829d004e 0x1aac25784ad03ea 0x27443bc87f9106e 0xa64432886310d2))))) (q (q (q (q (w 0x135466188ab09f6 0xa7e1738acc8533 0x1e8219cc24f18bd 0x7a415245a78bc6) (w 0x2b520f4c2c70d52 0xa660fb88b70532 0x131c66d8ad31155 0x7dc45b82991156)) (q (w 0xa660e085c083ef 0x30ca41bcc9b128d 0x25660bb868712b2 0x4c1d0837f0745) (w 0x30fe0c6826e86ff 0x317e29f83f10a75 0x12ca52dc16d14b5 0xfac2594cc38ef2))) (q (q (w 0x30425743eb895e 0x33760e082a499b7 0x173e22085cf0cb5 0x111458c80f10a7d) (w 0x336e2648cda99bf 0x14da0e5c7670395 0x176c32e4ce18886 0x339622e800e99c7)) (q (w 0x1fc2673c5430e51 0xcdc1be4ce98ee6 0x1fae25187ea866f 0x33ae046849b016d) (w 0x2842676c7ab06f5 0xda423e4cef8b16 0x2dc081814299e3 0x28fc3d94cf3816a)))) (q (q (q (w 0xdc44088a2c99eb 0x116461a43718c3a 0x1114446481188ae 0x33e64e8877c99ef) (w 0x33ee09f80f50a75 0x150267ec36b08f9 0xe7267fc537022e 0x1c0c3fe4cf599ea)) (q (w 0xb8c17289489a03 0x341638587129a07 0x341e2a781710ad9 0x22a4684c45f1155) (w 0x1b2450c84fb1a17 0x1a2441f89b705ce 0x22cc61d88b3116e 0xa0c0a0832a9a1b))) (q (q (w 0x1c442ec86629a1f 0x184430789471852 0x20743f588ac9a23 0x5c0d3817302ea) (w 0x110c61487110e12 0x1d7c4528d110cc2 0x21bc4338b6510ca 0xc9416082c31a1e)) (q (w 0x221c121832b0272 0xb9c364886b0e06 0x251c2ec87108e13 0x2af433086110c1e) (w 0xb0409c8709088a 0x90c192832b0586 0x1c0c4338b65110e 0x1c2617386c910d6)))))) (q (q (q (q (q (w 0xb0c05f8257054d 0x10f40ba8c29191e 0x1bb412b87289a23 0x4e419482c3152a) (w 0x176c4d883311a22 0x287c57986610342 0x341c5b58543188e 0x22943f588ad0c12)) (q (w 0x1dd44328b111006 0x21bc4338b6510c6 0x1b2443587031a1e 0x26c613c82e70486) (w 0x14f419484c115bd 0x95c041848095bf 0x1c7c15288a90e66 0x4cc09c831f19d6))) (q (q (w 0x22bc2e081c115be 0x17fc30886030c1e 0x8455e86610b92 0x22844d88397088a) (w 0x21bc384827904f6 0x2d943fc87031a1e 0x21a443587e10eea 0x1b24432886310ce)) (q (w 0x1c26443824305ce 0x1cce27d85011a15 0x343437188b10e12 0x7de45b81f7116a) (w 0x287c2eb8ac1133d 0x1f545c584808e13 0x177c35449b18fc2 0xa7a163c2c71583)))) (q (q (q (w 0x161434f429f8506 0x2dae22c88aa95bf 0x276426a84c7114e 0xb9c364886313a2) (w 0x7de45b81f70e66 0x20ca5c5c0270f9d 0x180c3634ceb8a96 0x34461ab8aa49a1b)) (q (w 0x1ca2689cb650cb5 0x2ba268ac8650a8a 0x2a3a68bcaa51456 0x10b41c84d198fc2) (w 0x82c16a4d1b8686 0x347e3ec87449a3b 0x12b23b8c77110b9 0x251a690c8510ee6))) (q (q (w 0x1f842414217842e 0x349628786c49a47 0x28b2693c6270af9 0x152c4ae450f8a1e) (w 0xdae1b5848292bb 0x107c694c11f128d 0x34b609280949a57 0x34be29086430db5)) (q (w 0x84c50f880b0cb9 0x84e30485d70432 0x34ac07b81ed0e21 0x1b1c35386a90426) (w 0x1ffc4b689b710b2 0x197422083990ab6 0x18242a185d70cb6 0x34c63888d2a8883))))) (q (q (q (q (w 0x7c41aa80f70426 0x156c35386a90d8e 0x200c4e889b7133e 0x175c41388251046) (w 0xd5622086090a86 0x200c5b28c010ab5 0xd54362886510ce 0xd5630485430bae)) (q (w 0x110638b874f02c9 0x7c40a583f501ee 0x287c38486a70d52 0x27445b2899f0ab6) (w 0x218c43388031622 0x18242a185d710ca 0xcc4280837a8e13 0x14bc3534c01883e))) (q (q (w 0x30042ad896d10b2 0x175c32d86f90f62 0x1b1c109811f0a86 0x1c24362841f06aa) (w 0x7c469843558c12 0x1aa4600c3f501ee 0x27444cf855b0d4e 0xd5441388251006)) (q (w 0x84c36285430bae 0x84e30487090d8e 0x209c35483170cb9 0x15ac4068b1113a2) (w 0x182438486c70426 0xd6a109c5d70a86 0xc0415a431787d2 0xb3409d832c86ab)))) (q (q (q (w 0x34ce4fe88248e13 0x1514301855b15e6 0x8540a881c89a6b 0x34e64da86869a6f) (w 0x7f415e4d3b8cb6 0xcf41ca4d3d856e 0x350655582629a7f 0x350e1bb83791291)) (q (w 0x35161a284270729 0x69c052831d04cd 0x1f9c3b0873b0f0a 0xdcc0098a9d0fc6) (w 0x15ba54ec17700f2 0xa42fd4b6d96da 0xb2c35845fb8056 0x140443046b18bc6))) (q (q (w 0x352609181429a8f 0x2142680cd01064d 0x13543554d4b9612 0xd641a8895a9a9b) (w 0x35462cb869e9a9f 0x2be26a9c077191d 0xe426aac85b0ff2 0x18e436b4d578b16)) (q (w 0x356e63a8a8e9ab3 0x6923f4c2430fd1 0xa3c34e4d5d8486 0x1e726b0c49b1abf) (w 0x504193879713e6 0x27064e088608f3b 0x11ba6b1c1330161 0x15564dd88330aaa))))))))) (q (q (q (q (q (q (q (q (w 0x1a9a6b2c6271975 0x9822aac9d10aaa 0x7642e04d6785da 0xbe45fa86c69ad3) (w 0x35ae16286a885f3 0x35b611d8bf50cb9 0x35be30785050d89 0x35c607b80f308e1)) (q (w 0xc9c07880ed08e1 0x3bc19240ed9ae2 0xbdc5f94d738656 0x2fce27a86da85ef) (w 0x2a4a6bacb09107d 0x2042404a9389aa 0x35e62a289409aef 0xf326bdca690d55))) (q (q (w 0x35fe20e8d7d8666 0x1a9a6c0c5d110a5 0x150c5cb4d8389ba 0x1bdc3c64d8586e6) (w 0xb7c05d82b69b0f 0x362627d86c9095e 0x1a246c5caf70905 0xbec03a82629b1b)) (q (w 0x363e1fa86a685f7 0x160a6c8c6190e35 0x164c1484d93832a 0x365e11582bc9b2b) (w 0x1a326ccc4f715e9 0xd4437a4d9b93a6 0x367e2c6869e9b3b 0x27c634489f1064d)))) (q (q (q (w 0xaf26d0cc450ef9 0xc4a6d1c1d90606 0x89c2e04da58462 0x36a620f856a9b4f) (w 0xaf200acd050029 0x18a43754d0583b2 0x36b60c485809b57 0x90c6d7c4450cc1)) (q (w 0x36ce4328a489b63 0x1aaa6dac4cd08e1 0x1f8454f4db7899a 0x19641964a9f8efe) (w 0x21044e88d4c9b73 0xd2e1a5895a9a9b 0x36ee2a08417088d 0x120a6dec2531065))) (q (q (w 0x8441924dbf9616 0x27443ca4dc18432 0x371619286a91b87 0x1b6a6e3c22d032d) (w 0x19ac36c4dc98602 0x88c1264dcb8db6 0x45408b86c89b9b 0xf7431585be9b9f)) (q (w 0x374e27b84809ba3 0x1b226eac6df0db1 0xbc438e4dd78a16 0x376e18086d69bb3) (w 0x1a3a6eec23b1851 0x142c2404d4d9a9a 0x378621d83bc9bbf 0x369a6f1c6130d8d))))) (q (q (q (q (w 0x9da6d3c197045e 0x58c0d24de58126 0x1bc13b4de7847a 0x37ae27b847c9bd3) (w 0x49404b4ded86e6 0x178c16586a89bdf 0x37ce36f86d69be3 0x35a26fac16d1bcd)) (q (w 0x1e40514d698c7a 0x58c0b0895a9bef 0x120c20f84809bf3 0x37f628085369bf7) (w 0x37fe28a82f10d95 0x34a2700c6390b05 0x3fc06e4417882e 0x1e76143879c9a53))) (q (q (w 0x1a12701c2030499 0x1b12702c5451aea 0x344c4234e078a16 0x42c08082b89a27) (w 0x2806500847c9c13 0x1c72705c33108f9 0x1f044514e0d8482 0x221c45688a11162)) (q (w 0x383e30088ae8f83 0x22c4454837316ae 0x14c0344e11914a 0xf0c6a283be80d3) (w 0x9cc09580969a8b 0x134c6fe4e1384de 0x15c41e4e158886 0xf3c3c587429c2f)))) (q (q (q (w 0x1a1c4bd8aa48f17 0x36f412886f49c33 0xe0c0c8800e9c37 0x232a70ec57d0af6) (w 0x27c270fc8df12ce 0x14c64f686ab0a62 0x27ea0c4c1890af9 0x27b635e86b905a6)) (q (w 0x12b408d80eb1881 0x8745e64c418966 0x1b244f485370236 0x1fe41ac8357095e) (w 0x2c8452a8779136e 0x1a14420883f1092 0x9544194e2189f6 0x1d0c37a86f30192))) (q (q (w 0x87438a871f128e 0x107408d804301ce 0x1de425684af0d92 0x1034085802e9c47) (w 0x389e232800e9c4b 0x26d432e4e2988ce 0x11f2715c2430d0e 0x10841be4e2d947e)) (q (w 0x38be28086c508fa 0x1712718c6f91041 0x371c1384e3383b6 0x172c2d54dc784e6) (w 0x38de145869a9c6b 0x1d640bf4e398b26 0x34fc1e14e3b806a 0x13c04e4d3f8782)))))) (q (q (q (q (q (w 0x2772027c0b9016e 0x135454449dd936e 0x196c699855a9c7b 0x2d1271fc44506ae) (w 0x13544128e4193a2 0x13545a24ba7974e 0x39160a08b4a9c87 0x37aa723c5010df9)) (q (w 0x17344a24e49947e 0x392e2eb8a86928b 0x1a9a5c5cb8b088d 0x17442ae4e4d8bc2) (w 0x1a144bd855e9c9f 0x9dc0d7827092f7 0x1afc15f8324835f 0xc92728c5c90caa))) (q (q (w 0x36e429f4e5383de 0x39562e58adc9b73 0xcb2191c3231579 0xbb44b54e578486) (w 0x396e16583249cb3 0x3976177861f0d8d 0x277e51f89b713bd 0x1202593c423164d)) (q (w 0xaf272fc0770a2a 0x398e1898e6182b6 0x177e2ef82410cb9 0x1a7a706c23b1c19) (w 0xd4c2374e65851a 0x137c355435389ba 0x1bec3ef44df859a 0x1b2408e84808df7)))) (q (q (q (w 0x39a62858a8e9ccf 0x36ca078c0f1064d 0x179c35c4db38fc2 0x39b627d8a469cd7) (w 0x6fc0de815702d1 0x131c5288e6c82d3 0x39be0bb880e94a3 0x2bca738c2390e35)) (q (w 0x1b1a604c6031812 0x269c2b64e7390ce 0x269e176854302ee 0x1a1a73ac5db1529) (w 0x131c5464e77850a 0x39ee27d86c49cf3 0x1b2273ec16b02b9 0x3a062838e7f85e2))) (q (q (w 0x1502741c2cb0e21 0xcb2742c3f907e6 0x2952743c1ef03ea 0x1bec23e4e8986b2) (w 0x2b7a37dc50109aa 0x156455e4e8b8942 0x1edc5b281a9193e 0x14fc3fa87f70ebe)) (q (w 0xa0c0a08243088a 0x1a541384e8d8026 0x3a4658986ca9d1f 0x187c3638219178d) (w 0x29c63178a709d27 0x197272ac5451ca9 0x341c84e958b96 0x189671886249d2f))))) (q (q (q (q (w 0x3a662a4814b0ab9 0x3a6e1ab84d51c95 0x1d9640487651ab9 0x2b0a5f9cbf30a75) (w 0x60c1374ac385c2 0x3a7e4dd846e9d3b 0xb3a750c1db0b81 0x370c3f44d879b0e)) (q (w 0x3a965b28b869d47 0x69271ec5431c79 0x2cca0d2c1f103da 0x183441b4ea789aa) (w 0x19e0048066906f 0x1a62754c30104dd 0x4e45514eab890e 0x3ab627f847c9547))) (q (q (w 0x28e051873b0fb5 0xf26f7c0551bdd 0x2e1445d4a7394e6 0x34b602a8d2c9d5f) (w 0x2b2218bc333062d 0x10dc60e4ac98a96 0x313e19a8c4e983b 0x2a7271ac5451c69)) (q (w 0x150c5444a9d84f6 0x386e33f8e1a9513 0x13ae275802b09dd 0x13be323803b0c91) (w 0x3962323c5a317c9 0xa14503464984fa 0x2f962e58d34940f 0xf269acbed0d4d)))) (q (q (q (w 0x4ac4cc4e59845e 0x17242df884e9d63 0xf0420183649d67 0x25e42404eb5877e) (w 0x23c45f088829d6f 0x8c43254eb9913a 0x111467a8a8e9d77 0x1b5a67ac37306ae)) (q (w 0x18fc36a4ebd8c82 0xc1c75e4ebf8a42 0xddc3c28b5a9d7b 0x3b065cb868106f2) (w 0xa2c15e815b032d 0x3b160c3826e9d87 0x3b1e21283fb08a1 0x383e4588e0f1159))) (q (q (w 0x23e447e85431c95 0x3b2e2a1855a9d93 0x22b45b9cb731149 0x22c2766c8b1114e) (w 0xb845664ecf8bae 0x21bc4518ed184fa 0x21743818ed39142 0x13ce01484f29dab)) (q (w 0x1f0276bc12b0615 0x1a9a76cc8a3058a 0x93c4504edb9a96 0x93c76d4edd9146) (w 0xd5c1b98a3a9dbf 0x3b861ef83909477 0x228a771cd570af9 0x107440f4ee5982e))))))) (q (q (q (q (q (q (w 0x1b2436284ad043a 0x269a773c9b70ee6 0x293c60b4ee98c26 0x2292776cd6b1dd7) (w 0x14cc3904eef9d36 0x31c02f8cdb0592 0x1e1c378899b079a 0x83c61489470ed2)) (q (w 0xd440a681e7087a 0x2abc2ae865b0cba 0x216c2e885451c96 0x1dcc5b288571006) (w 0x20644c9898f10a2 0xb2626a8a8d10b2 0x2a32390ce83128d 0x218c3664b35966a))) (q (q (w 0x64c2be4e839066 0x151426a8a869de3 0x2d845278d6a950f 0x3bd60e085ac9de7) (w 0x2c6277bc1391851 0x214277cc35718f2 0x84c45847058e0a 0x22b477ec8b71df7)) (q (w 0x1c1638286a69dff 0x21ba780c1f71145 0x6d400e4f0380f2 0xde42f18b8a836b) (w 0x1aac6fe835901e6 0x11bc238847d0d4e 0x1f543f089d10ff2 0x2c14432886310d2)))) (q (q (q (w 0x19ca782c4d50a02 0x215a783c5c90876 0x93c6ba4c95992a 0x18d436a4f098d16) (w 0x3c3600d84a69e17 0x2a546e081510395 0xa941fc80eb0b9a 0x35ac1638c33054e)) (q (w 0x2744162824f13b2 0x20fc4ab88410eea 0xc92075c84b0e06 0x5920e5c2cb0482) (w 0xf2163c17702f6 0x3c461848f0f860e 0x22ba789cc451159 0xa742574f158c26))) (q (q (w 0x3c6616288a29e2f 0x388278dc5431521 0x388659084c30c12 0x25a78ec6450db5) (w 0x24413b4f1f8016 0x26962c789a49e43 0x1bc402f80bf0e31 0x16342be40bf8e22)) (q (w 0x341ed81de8e33 0x10b41a183e09e47 0x25d44338cb49e4b 0x3c9e11481dc996b) (w 0xb845adc27f16b5 0x338e1208ce29e53 0x17142df822b03b9 0x3cb617686ca9e57))))) (q (q (q (q (w 0x3a463048e91143d 0x3cbe3658b13178d 0x17aa798c22f0329 0x3ac42be45eb825e) (w 0x12fa758c2730afe 0xabc017896507b2 0x1702799c2d305a2 0x4bc7874f35929e)) (q (w 0x3c3e36b86d5142a 0xef41dc84a30039 0x140c6624f378b16 0x33ec5c54cc58272) (w 0x118c04a4cfb8a6e 0x9fc07586869e73 0x3cee176893481d7 0x3cf636b8e5904ed))) (q (q (w 0xf2544c5d11511 0x3d0628e8f3f8a3e 0x170a727c5451c9d 0xe1c5044f438bce) (w 0x3d163178a710af6 0xf27a3c3870b01 0xad27a4c62b0c5a 0xbc09382d1039e)) (q (w 0x5bc6b34f4b81be 0x394a0b7c27b04a2 0x27ac40f4d6783ea 0x10cc2c14e538d8e) (w 0x26327a6c6430db6 0x26362a28aad0ba2 0x1b6c13b82891079 0x27b241ec3011d52)))) (q (q (q (w 0x175c5ed4f4f8dbe 0x29f41688bb49ea3 0x3d4e36f8f4f9e9e 0x308c7aac1910625) (w 0x10042fe4f578b06 0x26542e089630416 0x3d6e17688be9eb3 0xba7aec3c70e39)) (q (w 0x1b5a7afc2d305a2 0x7fc35d4f618c8a 0x75e0eb803c83ff 0x15fa7b1c2e101d5) (w 0x39b2187c57d061e 0x343a7b2cacf18e6 0x1bf455d4f678486 0x2a5c61446fd8c26))) (q (q (w 0x3dae1838f1c9ed3 0x2baa7b6c1fd03c1 0x3dbe261835718f2 0x3dc624e85911759) (w 0x3dce7098183001d 0x3dd6143827f10e1 0x165c24e828b0d3d 0x2fee1688bfa9eef)) (q (w 0x3de6146828b0039 0x2a2a7bdc467001d 0x1fe45a84f7d8986 0x214442d89f3136e) (w 0x2d4626a850110ae 0xc5418f8b4b1431 0x2c8c50c4b4b8a02 0x20fc42489b70ff2)))))) (q (q (q (q (q (w 0x2d443558b4b0d12 0x9ca591c50109aa 0x18d401e4b4b8316 0x1a125a8cba90dae) (w 0x186c6c84d8b9b16 0x3646322803c8c37 0xc1c1374f7f8c86 0x274c4ec4f818326)) (q (w 0x3e0e213839093a7 0x1b6a7c2c9d117b5 0x8041264f878c7e 0x1e520ddc1bd0376) (w 0x8061628acd139e 0x1b624e7c9ef1ecd 0x10404249ef8dd6 0xf43218c0a810b))) (q (q (w 0x90c5e24f898322 0x3bd677a82b4978b 0x3a7c5c3df1e55 0x92a7c6c46108c6) (w 0x3e3e33d8673040a 0x18ce31886330079 0x3e4631e863b0079 0x257a7c9c461001d)) (q (w 0x4ec663495f8382 0x2a8411e81a88277 0x10dc097898a998f 0x3e561c685829317) (w 0x3e5e17e82ff0079 0x3a6f2c3091bc9 0x37947908f7f1f2a 0x3e560498f7e9e43)))) (q (q (q (w 0x3e66184808904e9 0x9da7a3c6431e8d 0x3d1a7cdc309011e 0xa247cc4f9d8b1e) (w 0x3e860c382749f3f 0x37ca7d1c3090079 0x1cf40644df38c6e 0x1dc63b882a69f4b)) (q (w 0xc1c1848f891f25 0x3e545de8f929f13 0x3e262318f890db6 0x3e2429085231b21) (w 0xc1c79e4d919e1e 0x3c842478c229e1f 0x1b3c616819304ee 0x123e2908d910da6))) (q (q (w 0x7f40ef4d919f12 0x3c8609482bd0bd6 0x6527c9c2d90779 0xa146444fa7845a) (w 0x31ae0608c6a9f53 0xcaa69ccd391579 0x50400a4ef79dee 0x18e45084015827e)) (q (w 0x3eb626689449f57 0x2f1a7d7c2571611 0x1eec3a249af935e 0x25ba3ddc373073a) (w 0x49415e4fb18a8a 0xf6460f4fb38256 0xb4c0174c1f805e 0x22bc13f8e189f6b))))) (q (q (q (q (w 0x10e27dbc8a11162 0xd941b18403074a 0x3edc4594fb988b2 0xd2416c8e331f6f) (w 0x1afa7ddc30108b2 0x1afa7dec4bf055e 0x3efe7de83d31ebe 0x24247e0c4d51289)) (q (w 0x39f27e1c8f51216 0x162c2cb82b30332 0xb641b1802d097e 0x3eec180803b06ca) (w 0x66622c800d0a3a 0x3eee4858aa51211 0x251652a89451255 0x26dc4b686c91821))) (q (q (w 0x23f27e2c7d10fae 0x3f1e48188fb1a2e 0x24cc49d8d171259 0x242c78286c89f93) (w 0x2bba7e5c9351242 0x158a7e6c8070fb2 0x2b144814563909e 0x158c3ff8fcd136e)) (q (w 0x395449645639f86 0x57c2b18933126e 0x17fc277857502ba 0x3efc25f8fb90566) (w 0xb64006845f1c66 0x25122b1c3490332 0xb7c7ab8fcb09aa 0x25167e48fc70072)))) (q (q (q (w 0x25147abc6e90d71 0x117c2b184f5086e 0xb641b18e33074a 0x158e0cc800d0692) (w 0x25163648a2b0ab5 0x158a7e1c5011219 0x13bc21c456388b2 0x3f0447f44ef9c66)) (q (w 0x2bbc4814fc19256 0x3f067e089309f8f 0xb7c7e289451f8d 0x25165cc84f5109e) (w 0x172c2ad8a2b158d 0x24cc49d890f125a 0x24a43098f2e9f8b 0x2f9448f4fc79242))) (q (q (w 0x3f1c74888951f93 0xab40ae816d116e 0x25147e286bf02d6 0x13bc27a85171732) (w 0x38cc1d2858b0b2e 0xb641b1802d0806 0x3416f834906ca 0x23b20ccc5630332)) (q (w 0x24a228bc92106e6 0x158e49a89210dfa 0x2b1c4a2cc731ecd 0x241c44a891f10fa) (w 0x14044854fc5924e 0x14044834fc7926a 0x24ec280890e9f97 0x66622c81989f9b)))))))) (q (q (q (q (q (q (q (w 0x248c47c8b23120d 0x1afc12586e49f9f 0x3f464bd89388dcb 0x3f4e28e86351f71) (w 0x25d42b68fcf1249 0x5740b688b71ce6 0x3f42739cb9905be 0x17fc739815f144e)) (q (w 0x3efc25f8fb90566 0x117c7198b9905be 0x3f4c1a483630b0e 0x289e006819905b2) (w 0x1a1449586fd1245 0x5740b688b713c2 0x1b9427a82df055a 0x289c0b584370076))) (q (q (w 0x38cc2c385951fa6 0xb641b1802d0806 0x1b960cc800d06ca 0x34372859106c5) (w 0x28ac32341998332 0x24ac49189371bc6 0x278632388ae8dcb 0x12fa0ccc4590331)) (q (w 0x3741888a278a3a 0x241b282d90056 0x66401d8039001a 0xc462a5856c8333) (w 0x2d405b810300d5 0x22bc51b88a48207 0x24b2515c8ad1152 0x66251bc933154a)))) (q (q (q (w 0x26dc6f1419988b2 0x3ee60fb88de9ce7 0x236a07ec0fd01b9 0x7dc47088d70426) (w 0x8a40ae4fbf9f72 0x12fa7e7c03d1412 0x3f3c7e8c12f024e 0x3f4e00683629f9f)) (q (w 0x3eda7eac7031ecd 0x1b4c33c816b0b2e 0xf411182311e22 0x3f5e00480dd097e) (w 0x2e644bd86e51271 0x3f5c22f852c8dcb 0x37411884bf0b7e 0x3f3c0168009007a))) (q (q (w 0xd9416c8fd10056 0x3f4c1d7800d0692 0x8a42e04fcf8332 0x18247e54fd38462) (w 0x3f5e36486c71f8e 0x5dc3ff89a312b9 0x24bc49a88cd1822 0x3f6644f893b124e)) (q (w 0x24a27e4cfc91241 0x22527edc2131bc6 0x1ffc4db8fdb1f92 0x39cc4924fc98abe) (w 0x157c7e487ff125a 0x165c2c88fd91732 0x574611815f0dca 0x2824118830305fa))))) (q (q (q (q (w 0x12fc06c82b3007a 0x1b9671982df1f7a 0x3eda739cf750d0d 0x38cc0ae816b0b2a) (w 0xf417e81d51412 0x172c4994fbd825e 0x39f27e4c84f125a 0x28240ea8fbd0b2e)) (q (w 0xe94372812f007a 0xd9416c8363005a 0x3f3c0cc800d0692 0x1b96182803c8333) (w 0x6627dec1d502b9 0x31cc14f419988b2 0xe9419e8362853f 0xebc2018366867b))) (q (q (w 0xe96608893a86cf 0x38f21d7c2131261 0x23cc49d8927182a 0x213c3544c119206) (w 0x25c07e80b8982b 0x3f0449b40fd80aa 0x3f0642c8d6a98e7 0x38a27e7c15f036d)) (q (w 0x151474d41998332 0x24bc479893b126a 0x13c41d4e9b9206 0x3f6e0bb895c9fb3) (w 0x3a6c9c58d1b25 0x15404b4fdd81b6 0xa7e14f8c169fbf 0x1b3278acf151159)))) (q (q (q (w 0xec1854fe18c26 0x22bc5d388a69fc7 0x2e9e45888ad114a 0x3f964698af510e5) (w 0x3f9e49785cd1269 0x22da7f4cb131591 0x115421c4feb9992 0x23ec5f788fc9fdb)) (q (w 0x378a5f7c6ab09aa 0xebc4914fef9626 0x29e21d7c939126e 0x11bc47f4ff188ca) (w 0x25b43ec88470d0a 0x3fc40cc4ff3900e 0x3fd62c18b988333 0x6627fbc0b30521))) (q (q (w 0x256444e419988b2 0x237c4658925126e 0x3fe631f803c92b3 0x1b524e7c287139d) (w 0x28ac4584ffb8462 0x22c45a288ae9457 0x3ffe0fb88e09ffb 0xf2800c12f0079)) (q (w 0x74c2e250038256 0x24ac5528930a00b 0x23ea803cff314aa 0x3fcc80388fd154a) (w 0x248430989289fe7 0x1824301891ea00f 0x2a345d15007a00e 0x1a1446e50098d56)))))) (q (q (q (q (q (w 0x191c4b688471f82 0x353447d4fc18ba2 0x35367e0892b1746 0x232c14082e112b1) (w 0x256646f8937113a 0x22d27e0c4e114f1 0x30fe61f82791a9a 0x25646a682791fb1)) (q (w 0x3d047148143187e 0xec41da85870b2a 0xd8c28f8acb0056 0x117c6e58a7906ca) (w 0x30fe0cc834908b2 0x3c026a6c2e711b1 0x250c5464fd98b2a 0xe96497893b074a))) (q (q (w 0x1afa805c19304ed 0x353450c500d9762 0x3f641b14d4d9212 0x3a61fcc3f08b2) (w 0x30ec4ff4fd9994a 0x40460bb89aea01f 0x33c06b8fd9005d 0x3f660e885c481af)) (q (w 0x3c02809c1d70b81 0xb642ca85bf0c52 0x30fe61f845906c6 0x211280ac2ed1171) (w 0x405e22c8e6b05b2 0x3f7a19fc431067d 0x61c13782770512 0x2bbc47d4fdf807a)))) (q (q (q (w 0x26ec51b88552033 0x31cc342884113fa 0xd2480dc4591f92 0x89c01e501d987e) (w 0x147c3678e010b82 0x407e5ea8bff1ab2 0x572810c0370c9d 0x8ac2e2502382ce)) (q (w 0x10dc25f50258b7e 0x3c02813c0dd03ae 0x27ba814c6390b1e 0xe4814864f0a3e) (w 0x17148128f2b204e 0xb64015802d0b7e 0x119c53c836506c6 0x30fc0cc901d08b2))) (q (q (w 0x3c0e78188a8987f 0x2d72795cfe51171 0x308c0074fe5849e 0x93c419501d807a) (w 0x3f048068364a04b 0x30fe61f900d88b2 0x3d653580f514a9 0x231a535c2e11179)) (q (w 0x176c220502785c2 0x23d2814c97b0ab6 0x3094714502b89aa 0x23d454788e2a05b) (w 0x63413b502f91f2 0x22ec54788c2831b 0x40ce1b98ab0a063 0xe7281acaef114d))))) (q (q (q (q (w 0x11141b98aef137a 0x12fc067802e873b 0x12fa2dec5bd03a2 0x3a19fc6db067e) (w 0x21fa4dec03d031a 0x21f281bc90915ea 0x234a81cc90715ea 0x49425f503b8a02)) (q (w 0x24e67e18938a07b 0x235a7e1c12d2079 0x1354468503d85ce 0x319c470503f91be) (w 0x410602a800e98cf 0x233a80cd0191259 0x22401e504385ce 0x24cc5b188f0a08b))) (q (q (w 0x1aaa5b1c925121e 0x5dc4e250479e32 0x3bae77589d8938b 0x24ca824c4d51249) (w 0x40ac487504b89aa 0x413682488f8a057 0x234446d839d11a5 0xe7646788df11ae)) (q (w 0x413e45384d51169 0x414645a8c95208d 0x413c8288ec91201 0x30fc1a483630b22) (w 0x4146320803c9d93 0x1ae2764c4591d91 0x30fc36e845914f2 0x162c22c8362a0a7)))) (q (q (q (w 0x3b2661f90531d92 0x414e4438b1b1141 0x16442cb858b1f7d 0x30fe7648c3f06c6) (w 0x269a764c19304dd 0xec2944fbf8c12 0x30fe22c8c3e8a53 0x14044488be51211)) (q (w 0x3f0c04b50559f8e 0x416665b8906a0af 0x3a61fd00d187d 0x18a460f500d9c66) (w 0x3ef67de803c983f 0x75419f8a271e7d 0x3ba445e4a278562 0x3ba647c888f11f6))) (q (q (w 0xcfa82dce930e39 0x23ea19fc0d90a3e 0x76c15e505d89aa 0x24a472b8896a0bf) (w 0x41860a0887c9caf 0x1b6a831c8150b59 0xaf40ae84bb0aea 0x3d347de5065944e)) (q (w 0xcfe19f906517be 0x28a832d04b11f9 0xbb446140a380f2 0x3cee79d88c6a0cf) (w 0x30fc1a4900d2035 0xd8c2c382d908ce 0xcfc007501b88b2 0x119c61f8199203e))))))) (q (q (q (q (q (q (w 0x163c0b5833d05b2 0x11641b2802d06c6 0xd8c2c3901b1eae 0x1f6481a433f88b2) (w 0xd2445a89e1100e 0x30fc806833f08b2 0x278622c82d908ce 0x406e2cd81831f6d)) (q (w 0x5740d98ea91f6d 0xb640cc8a272036 0x3c2cd86bf08b2 0x119c19f8c3f13c2) (w 0x40344f08f570692 0x30fc22c82d908ce 0x22a478a8ac4944f 0x22dc342883f136e))) (q (q (w 0x2b2c80b88b308be 0xcfe19f89e1144e 0x3ef24f0c58b06c5 0xadc5ef84bb09de) (w 0x24848338fc489df 0x3ede4c988b0944f 0x204c3ec85ff2032 0x12ec3ff88070db6)) (q (w 0xad415b855b0382 0x2e6422c8fc905ba 0x30fc0cc83491552 0xd94016802b13c2) (w 0xcfc22c83630b22 0xadc06c84ee900f 0x30fc0cc800f05ba 0xcf416c836708ce)))) (q (q (q (w 0x165c0b585910056 0x201c1b2802d06c6 0xcf622c833f13c2 0x1bf21b3ca27124d) (w 0x20547db44efa0aa 0x41540e086c510c6 0xd9c277816d02ba 0xd9e45b88af200e)) (q (w 0x50c05c809704e2 0x40c1b344ef80d6 0x3dec2778fc304e2 0x201c19e86b90d26) (w 0x119c22f81990692 0xec401582d913c2 0x165c0b58591076a 0xd94016833f06c6))) (q (q (w 0x119c16c900d08b2 0x5720cccc3f08b2 0x10dc2c1433d839e 0x180c4ed433f8866) (w 0x36415e436795d2 0x1b121dac03d0763 0x6cc0ae44efa00e 0x1b12403c18304de)) (q (w 0x276e41f89b71e2a 0x2ea24f0c2b10b89 0x291c4624a278dc2 0xf40ca833e9553) (w 0x247c5478908987f 0x8ce0c382329f6f 0x1b245548ae91e75 0x2ba67db88ea9553))))) (q (q (q (q (w 0x3cee2a286031c7d 0x15144964fb78b96 0x403642a88ae9f8b 0x3f2443290179006) (w 0x405e80b8856a037 0x24b44788f3b1201 0x407e26a88bc9e77 0x3cee7e48f3b1265)) (q (w 0x415a81acaf31139 0x11940cc5055851a 0x274482388b48333 0x419e34290579082) (w 0x22ea830d0610a75 0x233c44688e9138a 0x90c5b387f6a0d3 0x27448234b67888a))) (q (q (w 0x223c0bb88bca0d7 0x41be22288e2a0db 0xc42838c4b91a79 0x241c48488bf02ee) (w 0xb9c63350739122 0x41de546891ea0eb 0x66622c8ff10331 0x13ca83cc20705b9)) (q (w 0x147478544f3805a 0x41f626a88e2a0f7 0x16ec15d507f91e2 0x15342b545bb897e) (w 0x21e043800e8a9b 0x350a5e2c2c51789 0x2064433508180e6 0x231c7d48888a107)))) (q (q (q (w 0x421e5b088a2a10b 0x31f64948c7d0cb5 0x34da844c06f04e5 0xf342d585b50baa) (w 0x1e1c41982590006 0x341c1738aaf0ed2 0x221c4538d2b1902 0x20544fe8b990952)) (q (w 0x403c564841f1082 0x26dc6f182190c26 0x211c4ba8abb107e 0x22bc45684591372) (w 0x3a4c6008de284b3 0x191c5468aad1592 0x27444ba89b71c9e 0x2104423883f13fa))) (q (q (w 0x106c63d8d7c9803 0x263c1fa81f101ee 0x2cd47278647155a 0x20544e888651006) (w 0x32f259ac6c510c6 0x27cc73b4c7b8a0e 0x17842ad500f90ca 0xdec2b7508b86b2)) (q (w 0x5a002c00502e2 0x7d438581a90f8a 0x1c7c3d0816303de 0x1b0c1778d0718f6) (w 0x5c614285070a0a 0x251a0f7c4df1bb1 0x328e3888d871946 0x111c26d813f0a79)))))) (q (q (q (q (q (w 0x373c29f508d8e22 0x1c443e78947088e 0x1364726508f804e 0x163d680049c9b) (w 0x103a11ec23d1cb5 0x363c7654e5b87b2 0x363e4e889fd0bc2 0x274416680f10d55)) (q (w 0x3c642587031082 0x156a848c1d3005d 0x187c5e343f987f2 0xb34355509382ea) (w 0x141c4a3871109b6 0x1438f50958a0a 0x1404282850718f6 0x424c2a188411376))) (q (q (w 0x1502002c84712ea 0x117c7e54c7b888e 0x161cb8004a12f 0x1d844dd81711acd) (w 0x211c4ba884b0e06 0x1442089fd0f42 0xa1434388a7072e 0x140422f8890800b)) (q (w 0x162cf9097000a 0x5c64e88d8f03dd 0x26dc51686c9116a 0x25d48498841107e) (w 0x34c84841ef908e 0x22d2848c2b7056a 0x21044fe81ef0b4e 0x1f2484641ef9cee)))) (q (q (q (w 0x1b2417889470e36 0x24046f88d8f145a 0x26dc3fc909303de 0x20fc42489d112ea) (w 0x194473b8841108e 0x7be002859f072e 0x3a4c51685e3211d 0x25d44db87f9156a)) (q (w 0x27cc5bd89d11b1e 0x2104423883f1092 0x7bc447889d0d0a 0x142cf83970ca2) (w 0x32f40b081a883df 0x281c0f1831d002e 0xa1426089650a76 0x3ed20d4c71b0e0e))) (q (q (w 0x228c2d3d09117f6 0xf64226840e8e0f 0x206c17881a90e0e 0xb7c51685e7072e) (w 0xfcc2ad41a98d92 0x1c6c3e4844706b2 0x1c1e29d85371b9e 0xf6422684e3081d)) (q (w 0x1fe40d44a078bce 0x187c4dd8761136e 0x2104423883f1092 0x6a61428e7713fe) (w 0x26dc36482df0b4d 0x39dc40d883f11a2 0x15aa0d4ca070352 0x6640d4481b882a))))) (q (q (q (q (w 0xb4c35f41a98bce 0x7dc0f1888b005e 0x130426984d7211e 0x1b14516861f0e0e) (w 0x27f44db87f90a86 0x1a14420883f1092 0xe5c32881a9111e 0x7bc2f38199140e)) (q (w 0x22b400282590b3e 0x6a612b8d42800b 0x26dc6f88e932129 0x20fc4e88d8f12ea) (w 0x120f7c841108e 0x250c55a400588b2 0x250e223853684b3 0x4012002c0051165))) (q (q (w 0x76c7bd4a07896e 0x1b1c16f82bc96f7 0x17042e285ff097a 0x20fc4db846516f6) (w 0x3c6c4804b7b8d0a 0x16ea78dc92511e2 0x1a9c35484c1057e 0x27f44e88f1b0b92)) (q (w 0x116406986851082 0x16545bd85c90bd2 0x233a2ddc4f5000a 0x276446b45e993b2) (w 0x3ed6316901296f7 0x3e2a802c1ef11ad 0x3ed401e4f8b801a 0x7bc47c4fb59ba2)))) (q (q (q (w 0x16ec80289d309aa 0x3d42f245bb8d0a 0xd5c2d186511896 0x27f478d81f31376) (w 0x150c53786851082 0x16ec48088f1124a 0x16ee002859508b2 0x179610c80f51a61)) (q (w 0x274e47c8c0111f5 0x274455b81ef123d 0x17920f7c84113a6 0x378c1ab8aaf0baa) (w 0x240478d8abb1592 0x26dc492892d11e2 0x20fc0f789fd12ea 0x16543428841108e))) (q (q (w 0x7be22c85bb000a 0x34dc2ea81e70ab9 0x2a640a8817f05e6 0x1c7c3b487870eae) (w 0x107c695836d023e 0x2aec5648de30432 0x27f440a8975136e 0x47e4208847107e)) (q (w 0x1c1a0f7c1ef1165 0x40f4364436da0fe 0x5c60f981708b77 0x2a421b6c36d11c5) (w 0x27f42a18a6f02e2 0x229c4db86c9145a 0x1fe47498a2d06da 0x21244fe8975136e)))))))))) (q (q (q (q (q (q (w 0x1a144208847107e 0x22d42a185950ca2 0x22cc0f78005115a 0x2cd47f4417188b2) (w 0x7be47586130d8a 0x7cc4a38c9b0fa5 0x141c4538a6f1522 0x21044fe84230c3e)) (q (w 0xdb634288a50a86 0x17964b285e7140d 0xdb44528b5f1151 0xdb6342884712ea) (w 0x22a2383c50111c9 0x16541b649d38a02 0x1422c845f1f96 0x32846ec436d9166))) (q (q (w 0x410c60b88d1087e 0x1b143648a2d0c3e 0x26dc2f2896503c6 0x1a1442487f9107e) (w 0x23a43e988f88bcb 0x3a2f2c4c10bca 0x11942338a079782 0x300654788a8966b)) (q (w 0xb7c59a845f2086 0x26dc36286c90bfe 0x1654342883f147e 0x76c33585c09a57) (w 0x16ec2f38e290d72 0x34ac342883f136e 0x1422c85950bca 0x5c6459836d02e2)))) (q (q (q (w 0x3d61bd835101e9 0x1be438d8a950f62 0x14142838aaf0432 0x378c5648abb0a02) (w 0x47a1b6c8eb11c6 0xdb4457811f8c26 0x211c4ba883f136e 0x1c1a1b6c84113fa)) (q (w 0x7cc1b645bb88be 0x27f447d8a6f1522 0x16ec342811f1082 0x11642ca819d0952) (w 0x1600281711732 0x1408fcb49115d 0x378a002c8ad02e2 0x144594171a086))) (q (q (w 0xdb657384be800b 0x22da2ddc229056d 0x5b44d74005800a 0x1f2c09c8c7a8bcb) (w 0x19ae54a87110e36 0x2a54537cfaf0dd9 0x19e466c85c29577 0x2bde57b8a8e95cf)) (q (w 0x3bec45a4b498d16 0x196c308909498f7 0x37c4353852f09b2 0x210442389d116ca) (w 0x34ae49286850bae 0x136426d86111bb1 0x1a9c3628d6f0d92 0x20fc4e889b71be2))))) (q (q (q (q (w 0x34ac34285d71082 0xebc63d8921124a 0x76c0ae43af800a 0x8640a98e3a98f7) (w 0x3dca10cc6c71066 0x22da695c46508ce 0x252c13243af875e 0x22e2698cd8d06ee)) (q (w 0x2b72529cb6114a6 0x14047964d378a86 0x6de0c181b69adf 0x37662718f5f0d75) (w 0x228c283894d0431 0x287c5128ee5083e 0x1ba46ec88b10c12 0x25d441f89b71082))) (q (q (w 0x6742a18685108e 0x3d5c1d780050b36 0x8664568005075e 0x287c00781c1130d) (w 0x25d423284671326 0x57c4208847102a 0x22bc2e58add0d0a 0x3a6422046e99162)) (q (w 0x19746238a1f03d6 0x211c4fe8b6512ea 0x33343428add1082 0x253c07185431162) (w 0xebc10c85c9033a 0x1ba210cc0050b36 0x1410c90070a86 0x258c35e4005915a)))) (q (q (q (w 0xebe4a784e50433 0x1645b80051165 0x18343298cff128d 0x25361a88aba8dd3) (w 0x18345e382110cb9 0x16fa4c3c97516ca 0x2aee314802f07b2 0x243c81589d911a5)) (q (w 0x11cc1ab907e99ff 0x146436a447388e2 0x3a4e83d803c9bc7 0x41fc2f44efb860a) (w 0x32947144f1b91e2 0x307a796c0050c52 0xc1482f4f578056 0x2aec0698e291f6a))) (q (q (w 0x16fa55dcf2d000a 0xa927b9c629096e 0x3b74823903f058a 0x70416f830912b2) (w 0x3ed428f85c11b96 0x1dd43148467001e 0x21044e88f2d1f16 0x3e2e0028abb1372)) (q (w 0x3cb47c589651595 0xc0c77d4f2d800a 0x3e2e4ec88b89df7 0x43402d8473114d) (w 0x329406b8121183e 0x396c2328e291f6a 0x19c40cc86291ee6 0x26ec55d86df05ae)))))) (q (w 0x165400286851082 0x2a3c49240d79e5a 0x411c26a88a68333 0x13d428c8cff0332) (w 0x28fc78d80d71b96 0x1a14420883f13a2 0x3cb42ca80050dbe 0xd79576))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1144050660432199899),(3,224854557343762),(10,342297763620593673),(19,224855228514332),(26,222656339492894),(35,1270064574820999191),(38,15384809751750262292499),(39,534854781291855223646099546248),(51,89620667891861),(52,14228324501),(66,10256777044239291965461),(67,873798943896707223),(77,1004420376862851223),(81,103064136107847780455882772),(95,71952436469305585431718450693019025430),(107,42706479998930562261229676167712899193),(117,4612231016108867936311),(118,12545227168736659046429),(120,1697925783156621341),(122,807173478793334111298919129117),(124,126033911165968225795260436),(126,4381530368947414688892457042763912),(129,65289816507423682427240584),(143,1053912139914076254),(157,10330559518033947336712),(180,8560118009301235474568),(183,1396185707164540963),(184,115459795308565926865854536),(196,1071984270166581417),(198,855784546259722390),(210,10920747242002669969446),(212,255041944849068353699174432798),(215,1049443179064270998),(216,65289669010055928265121957),(218,101716705083529),(219,55617340003330373889319048),(221,72544109294885952004866184),(229,11806479219254102523949),(235,1058459173606678686),(244,114859537981652103437107245),(247,4746653360123539170862875938603080),(251,17047027771),(253,1400997),(255,1153060605445644459),(256,4612095880082298961945),(265,69827377897575),(267,1765472082059419678),(268,9445872506752915439803),(271,128452426897000134244384806),(281,71938096854073946102120617),(283,1153060608599883932),(286,11806479191216153272361),(287,13422469189),(300,196271215050837),(332,130857723322411),(335,4686035996356653686809),(355,10773362440047520178213),(356,4612194985665601642526),(364,14228742341),(379,210015244214303),(380,115463853326510728799469615),(381,93696436745360302324047897),(390,139650796044470),(391,8560329699376322068646),(392,1612349146919657510),(395,1459212463790161989),(401,13577312604386650169377),(411,12027736557651680100423),(412,11437553315291949621270),(413,15827747808692906000451),(414,842268249215500451),(415,127008559980710),(421,210472778962622732014591377426),(422,1477228511432826888),(423,56494056013015842981386567069385064466),(425,1531292598487588937),(426,1148521271623344298),(432,65289853509026811628535944),(435,4685981960860928294960),(437,1540278906216013846),(438,67103500542403732950991004),(440,4685936919366223913033),(447,6653437517734143567478510691098649),(462,5111761500860208718544468785528890),(466,9372081025201866506308),(471,9445872506752915431611),(472,986392784549527711),(474,8080601750274177351850),(501,1558297154224234522),(508,1603335349655412804),(515,130306155331784),(523,1765463286167887918),(524,210015244394575),(543,1585318751585804361),(544,2804103279580172009500),(549,77380661380308926490812592),(564,119861130461347),(583,1148544913539522743),(623,208915598581789),(629,138553297944788),(631,14094393464882962882654),(633,138553297895597),(644,1540287703517159503),(647,1720444883556851791),(651,8855473093253559672903),(658,139652943790294),(660,139652943757487),(664,4612231006213263294520),(678,1612349146650951747),(682,1878069770264944690),(689,76775645036653097337471014),(723,9335110967619680190651),(727,109411956134739388129689642),(733,846779546028302490),(734,4848077794194713902457427101769887),(743,13577312605488443662409),(751,1657393389933281325),(754,752167665607172152),(756,14020426318207704072264),(757,122608164495519),(762,138554573168874),(763,145690525548574),(765,138554371817629),(781,1751970081485447198),(786,38085258972482823352860702),(793,132507192058014),(803,1603407919570575428),(804,11437553330685045260313),(815,13577871053491706396720),(821,7139685506862359799936136750923804),(823,1148557009912471767),(832,28991832114),(838,25233924151),(856,208915598639149),(882,1148531167496462510),(884,970651380441328343035581005902),(886,213859441066002),(887,8560226109437932273733),(888,216058464321554),(889,26374594578),(890,218257487577106),(891,220457182003228),(892,224855362748446),(893,4686036004055114489926),(894,572015983461122086),(895,202866204311632),(896,1589832798117109808),(897,3547457),(898,4686036004055584309303),(899,963880279943667784),(900,11806479187917081387033),(901,3252489),(902,3350793),(903,27203708975719462916685852),(904,216059135492124),(905,217708402933788),(906,220457316237342),(907,222656205258780),(908,1121527164602491046),(909,213860246470686),(910,2878034374362090684444),(911,217708537167902),(912,37781809897339770271678492),(913,130870278536229392593797158),(914,13208364209366475923529),(915,28454961202),(916,28253634610),(918,3219733),(920,3350805),(921,1040479),(923,3449113),(924,3514649),(925,3547417),(926,3186971),(927,3219739),(930,28723396658),(931,3514711),(933,3219749),(934,3252517),(936,3350821),(937,3186983),(939,3252519),(941,3350823),(942,13245014472893621649444),(943,3449129),(944,3481897),(945,2695465),(946,13171484206175590072356),(947,3186987),(948,3219755),(950,17614096474918247351157474233877225490),(952,14056698240332883968026),(953,3383643),(954,3416379),(956,3416411),(957,2629943),(959,3449143),(962,3547447),(963,3219787),(965,10441334570166161858626),(968,34156139324222143325405216),(972,3023169),(974,66524614721561),(975,3318087),(976,1603340847884378153),(978,3252549),(980,3187015),(982,3252551),(983,56830501066711308511998840672438583337),(987,3449161),(988,3481929),(989,31133455808772301266649138),(991,3187019),(992,8855473085561676562492),(994,1441184869328953369),(1001,66526628192329),(1002,3449173),(1004,3514709),(1006,3468379733113864380441),(1008,3449175),(1010,130857655943341),(1012,11806425146921314607145),(1013,1121523314298650777),(1015,1121523315104096440),(1020,3514721),(1021,136901614051382),(1024,544994935116857380),(1025,3449189),(1026,441403346721996836),(1027,8597038522894575280291),(1029,3023207),(1031,1896075923175522342),(1032,17047396447),(1033,3383659),(1034,3416427),(1036,3481963),(1037,13208364209366475874383),(1038,136901613240344),(1039,33854018603831621241389086),(1044,3023201),(1045,9298240007917838893258),(1048,227055728287799),(1049,27985199154),(1050,14630756445),(1051,279808000370438408770792292382),(1052,8043600154838470156311),(1053,100066833662009),(1054,631421359017859747929111445650),(1057,4464621024278825476152),(1058,1157557611157856458),(1062,4686017981958144327735),(1063,131957099831405),(1065,563016481123041336),(1066,195720318378052),(1071,3137905),(1072,1720477324451766366),(1180,1144050659156230239),(1182,12214804537),(1183,1044962120431902883),(1184,66527030607922),(1185,871611341558249403838341152840),(1186,1724940783850954777),(1187,215509513912350),(1188,2877989338365145890834),(1189,31132717844420014532444178),(1190,8376877828248317702314981658476572),(1191,139104127639708),(1192,34156213174254881469030473),(1193,185272944148510),(1194,2941049),(1195,3383607),(1196,76171477256712379035877500),(1197,2804202360970796040210),(1198,1612350796187099174),(1199,91270404202533),(1200,1071985916615409820),(1201,1139541013624758459),(1202,139103053766828),(1203,11437247068867953836070),(1204,3468402264857574424644),(1205,93694961032856553415655449),(1206,3481957),(1207,59380205125682),(1208,1603340847549161539),(1209,1148548761293119647),(1210,3481959),(1211,2941239),(1212,31133049939862585220587543),(1213,66527030706212),(1214,1148557009375576286),(1215,1148557009375445199),(1216,140201558532283),(1217,140754468577483),(1218,855786745282977946),(1219,1914091971288031279),(1220,1148554810352320734),(1221,16040845503),(1222,563010433741979690),(1223,1630371791967707210),(1224,1121523314097201315),(1225,1630365194897940522),(1226,1071985917487964323),(1227,1148549312122773662),(1228,131404995747998),(1229,1342104578082299938),(1230,9298217480572712231082),(1231,195720318345252),(1232,1603335349118509092),(1233,3383655),(1234,1040449724912836774),(1235,572017632728244265),(1236,3137879),(1237,13209409044480025878607),(1238,544992184458739750),(1239,544996034964029478),(1240,127242910916704578211946521),(1241,208915598630972),(1242,3088753),(1243,3383679),(1244,25234309241),(1245,3416405),(1246,62266837902638546922160274),(1247,486442642000486473),(1248,6863008520379243937848),(1249,1148550412171329694),(1250,1396172513293557801),(1251,27918278712),(1252,210015244476478),(1253,4058747620859629346866),(1254,1121523864994226360),(1255,544997681479884825),(1256,3416445),(1257,14362337375),(1258,563016480049299512),(1259,1153061708514517182),(1260,208915598639163),(1261,1697985717815205982),(1262,1860056472676450383),(1263,227057674674255),(1264,8707921659766699942043),(1265,186923084324937),(1266,1603350194404778020),(1267,140754467659837),(1268,1720568580225597519),(1269,210015244378174),(1270,1153060609002799291),(1271,9408974521053518479550),(1272,544969643799281696),(1273,3449209),(1274,131957302050973),(1275,8523395679932774949014),(1276,1153058409979502793),(1277,139104396091548),(1278,3416421),(1279,572023680512278584),(1280,544987237797380152),(1281,1153058409979633880),(1282,3137877),(1283,8781708631663558746258),(1284,113262516822174),(1285,3137889),(1286,4685981958111276793929),(1287,3137657),(1288,1071984270166909129),(1289,1153061707843354831),(1290,1153061707843297487),(1291,77380144830929271837483184),(1292,210015244443710),(1293,1148521271623344282),(1294,1071984270166646953),(1295,1612358493171146790),(1296,196819494158374),(1297,196819964190790),(1298,1612358493171146822),(1299,1148554810351902895),(1300,5050896936657500187238431068463253),(1301,13208949749344905117896),(1302,1720444883556876367),(1303,986392784549527699),(1304,208915598811228),(1305,2892117),(1306,1585329197550215200),(1307,13135216819544397938756),(1308,9482770506747238752425),(1309,4058770141606545367113),(1310,1535789601649295433),(1311,3383639),(1312,210562785665094),(1313,69824827408446),(1314,572013783363952702),(1315,210015244501047),(1316,210015244443703),(1317,1148554810352296158),(1318,1121523864993988761),(1319,3137917),(1320,572025879401291831),(1321,1720477324451766382),(1322,66526628192324),(1323,1720444882482847799),(1324,11437733460926311882802),(1325,130857386434599),(1326,1585317652476911648),(1327,1040432681274597526),(1328,130857387474983),(1329,1085495069049020623),(1330,69827109306430),(1331,3407993),(1332,3121273),(1333,954863182198333499),(1334,828762948092846230),(1335,15238762559019636187170),(1336,1148550411634417830),(1337,8781695141206379839646),(1338,9445818460806728736944),(1339,77380144830941916288123055),(1340,121510263562434),(1341,1085495069048692899),(1342,1153060609002741948),(1343,32342123319906909152313362),(1344,32342123319915156160659483),(1345,104576031423286146071224363),(1346,68727597785173),(1347,563009334230556740),(1348,4612167960218540089417),(1349,544986138151419924),(1350,208915598762076),(1351,1540287703718486089),(1352,1603340847549161545),(1353,68727597834325),(1354,213310356422684),(1355,1441182670775517215),(1356,7343049350197241128486661276581930),(1357,1441182670104338464),(1358,3800421132487614603289),(1359,8539483772722273414750446920589334),(1360,1441185969377484837),(1361,351322555464122401),(1362,195720653922372),(1363,38387453335714659312222246),(1364,115461787800179096280883294),(1365,20871659570),(1366,208915598762044),(1367,195720251088973),(1368,13208332681418425950249),(1369,139104060145757),(1370,208915598770261),(1371,208915598762069),(1372,93694961019345754533543961),(1374,1657386792527667248),(1375,1657386792662171721),(1376,1711436585461317677),(1377,1396148323836420118),(1378,210015244632151),(1379,1720444884228071511),(1380,1612358492768493638),(1381,1148557009375559900),(1382,11806479191216354689049),(1383,11806488197316097802265),(1384,1148557009375559868),(1385,210015244476475),(1386,1794132),(1387,1585329197550215193),(1388,1044962120432017571),(1389,1071983718196240547),(1390,66527702040612),(1391,1121528813870317752),(1392,1121496923871953046),(1393,140754602934383),(1394,8560226109437798056007),(1395,5192893617573557370555400063418538),(1396,103371791689222865969561694),(1397,1585317652476911696),(1398,12987016785233059700809),(1399,186925366026308),(1400,186923151433801),(1401,1657386792662171689),(1402,1540282755446136857),(1403,1697913690676453449),(1404,193520355475481),(1405,188572553150496),(1406,423388948346626073),(1407,10920981429183024775176),(1408,66526762467353),(1409,3468402264857574449222),(1410,3800452668132514504777),(1411,3615985224644760625177),(1412,27716763698),(1413,2810167),(1414,1612349146650828835),(1415,210562651430980),(1416,3449191),(1417,3137895),(1418,3137847),(1419,4685896363877215911974),(1420,1585329197550370889),(1421,13208364209366475661353),(1422,1121523864994128056),(1423,1720444884228038750),(1424,69827109437531),(1425,572025880273674325),(1426,140754602672239),(1427,188023938146383),(1428,1558330689530331227),(1429,1612350796187099206),(1430,3121505),(1431,563001636642324512),(1432,572023680713678942),(1433,563016481123303480),(1434,1071985918628839611),(1435,4686036005156035477596),(1436,210564866080828),(1437,563012083210747952),(1438,1612349146650796070),(1439,563016481458847800),(1440,2892119),(1441,1711436585461579836),(1442,1711436585461702748),(1443,235851418828832),(1444,4464575988282216226872),(1445,1040432681274646678),(1446,1148549310846885972),(1447,206716306710561),(1448,9445881516148173267102),(1449,193520221159449),(1450,1585329197415997465),(1451,4058747620860099223622),(1452,4058747620860099223625),(1453,6287846589754574833312759177207858),(1454,4685896380919646142489),(1455,1612349146651091017),(1456,210015244632123),(1457,812164836953318282927878930500),(1458,3481969),(1459,1589832798251327529),(1460,1071984270166532259),(1461,1744986),(1462,1544791303614152742),(1463,1148557009375518942),(1464,1477242805889343558),(1465,13134982569133735731285),(1466,1153061708111864030),(1467,96718235033275085355417632),(1468,1657393389933281360),(1469,14020561426196525269084),(1470,9187523502580377649304),(1471,210569832153175),(1472,188574767890526),(1473,4612194985665668808784),(1474,563012082002993225),(1475,1657386792527724585),(1476,1148557009912447198),(1477,33852911673072115048087580),(1478,414377900331573318),(1479,4169428082003351871561),(1480,23576045938027306682605586),(1481,9408974521053518610654),(1482,1744982),(1483,441404446367858738),(1484,15705358435),(1485,70730351792736862132076698),(1486,1153061706769293471),(1487,486442641530626098),(1488,486445390779555913),(1489,1053944575775555645),(1490,9445854489053589078169),(1491,8855491124151455383677),(1492,1153061708514156719),(1493,71939646596765414036332702),(1494,1148554810352271576),(1495,1144036913717919918),(1496,13758865594),(1497,1585455091161882656),(1498,139103053717676),(1499,1076469725167837367),(1500,596758434119163686108693807280),(1501,1720444882482815007),(1502,1040435979809480854),(1503,1040435979876753577),(1504,1071985916682657955),(1505,3121521),(1506,4612194985665668538409),(1507,196819964190758),(1508,8634031058344133632084),(1509,1058450378654703779),(1510,33852911673072115048103966),(1511,1720444883825385566),(1512,1720444883825385563),(1513,140202632265839),(1514,1148547113099706558),(1515,210564866211900),(1516,7822104082230603603991),(1517,208915598770267),(1518,155585995964444),(1519,855787295844130979),(1520,1153058407294771353),(1521,14228349077),(1522,572019282264227881),(1523,1053958868621434964),(1524,11437233557518980358191),(1525,3121495),(1526,119860995530845),(1527,14020606488586916700220),(1528,1540300897656692806),(1529,12987656376651138957344),(1530,11437481256048577101871),(1531,1067481766225600674),(1532,1071986469458534605),(1533,1139539911093215405),(1534,995399983871516829),(1535,1062978720179642575),(1536,1540348727217864777),(1537,9445818463007429746864),(1538,9445818460807802511536),(1539,1071986469458632911),(1540,4685981960860928032809),(1541,1071983719337287846),(1542,138552223965340),(1543,138553297895613),(1544,76776087758510873078464638),(1545,109411956125732189210689610),(1546,1711499815500619836),(1547,210015244501051),(1548,111230030598389572188110872),(1549,1085498367583789254),(1550,1058468521871622306),(1552,8892402629444485013660),(1553,1071983718196175011),(1554,131403384914083),(1555,1053942376752324662),(1556,4169328977519896150044),(1557,8560293671679284551816),(1558,1148540514956066990),(1559,140202699579566),(1560,1117012562744901725),(1561,11437260581316170539046),(1562,139652608213087),(1563,100066833408057),(1564,206720401211513),(1565,11275280441),(1566,32039412254177979615526942),(1567,69823694150352510267965598),(1568,7017946483096804039786753329315858),(1569,14631485535),(1570,27985240114),(1571,202317723713613),(1572,186923151433805),(1573,22817710157),(1574,179774580604946),(1575,3763473600595984924690),(1576,140754468700269),(1577,25703497778),(1578,4685914399166714798130),(1579,1153058409308422345),(1580,153387106943006),(1581,1148549309102055482),(1582,1153058409375260825),(1583,193520355352608),(1584,8376907545761727842981900853141563),(1585,1153058409308397769),(1586,1153058407294886041),(1587,1144016572148334655),(1588,1153058409979633848),(1589,27505866598602031528951835),(1590,1153058408301519001),(1591,1153058408100192409),(1592,12986931216835709952021),(1593,76171477301774765601521732),(1594,1544796800904036425),(1595,995415378645057725),(1596,194069977014340),(1597,1058448727910678691),(1598,111230030895653536008077418),(1599,1657386792661942313),(1600,13208440772759499759657),(1601,1441214007192395801),(1602,2679109),(1603,968378385838825625),(1604,11806425148020893351977),(1605,1585318751988457545),(1606,1540282755445907475),(1607,31132717844412317951049746),(1608,1153058409375523029),(1609,13577375657532561645641),(1610,209463139803204),(1611,115465402853033813605998624),(1612,231453372358729),(1613,216060276678700),(1614,1085496718383702214),(1615,12101424440460393652249),(1616,193520355418141),(1617,53171635043329105730034357416740880412),(1619,1153058409308299417),(1620,128657222557782),(1621,1153058409308414153),(1622,1540282755445858323),(1623,1040449724778659998),(1624,1153058408234410137),(1625,6896229738623997239905925789351954),(1626,1616862092798517335),(1627,188025011888150),(1628,181974409265182),(1629,1085498367583903945),(1630,6896318872423626617281830531121182),(1631,1245217),(1632,1794134),(1633,1878052727767515162),(1634,209463139819551),(1635,96724986320915936273833992),(1636,131957099847791),(1637,126452360945775),(1638,131956831412335),(1639,1153060609002537116),(1640,1153058408100200601),(1641,1917027),(1642,1765463286570541102),(1643,208915598581819),(1644,114912791191752),(1645,1558297154224087069),(1646,11585325427914766245938),(1647,1585329197550215197),(1648,1585329197550370893),(1649,202317723713581),(1650,14295777442),(1651,28253675570),(1652,2892123),(1653,229255355883570),(1654,14462634706242028232770),(1655,1121527164602867913),(1656,188029843783767),(1657,7969822189045649948808),(1658,4169428083102863499337),(1659,900812292034797608),(1660,3121463),(1661,7139685507467339227586915228549141),(1662,1540282755446284355),(1663,14020660520787329368150),(1664,1589804757349236768),(1665,2877989347712672481298),(1666,1058450378587496602),(1667,1612349146650714147),(1668,1761370),(1669,737366),(1670,1720444884228071486),(1671,1441185968840581145),(1672,1603343596932210761),(1673,1697919189308506192),(1674,25703571506),(1675,572019282264440900),(1676,1896072074280755273),(1677,117661368910023),(1678,130304812990620),(1679,22884925490),(1680,1715923141249425482),(1681,231453036691478),(1682,1720444884026613839),(1683,1085496718383702182),(1684,851282594758877330),(1685,8080637775772392956056),(1686,100065961246871),(1687,1148544913002586302),(1688,421970241644703555866239658678572338561042),(1689,3023205),(1690,1711487719396319340),(1691,66527702081572),(1692,4464621031974131662896),(1693,4464621033075992297528),(1694,104466155413658),(1695,574473699433001613256558190728),(1696,3615841092413986062358),(1697,31133049908326391303356434),(1698,70126184012817579273388168),(1699,1720477324451766359),(1700,14966595740),(1701,25569280050),(1702,14094366432287129591914),(1703,3136257265096450080786),(1704,1121515067961442473),(1705,2089303614319446347206424774500370),(1706,209463274078233),(1707,75264229494198190269325506),(1708,1153061708111863998),(1709,4169428083103199060041),(1710,10920981429183024775204),(1711,1153058408301404313),(1712,1153058408234295449),(1713,6789090952341407989793),(1714,1085496718316462281),(1715,1441211808303480877),(1716,1062978720179380399),(1717,208915598770235),(1718,911217564834510596294926811183),(1719,1720444884026581047),(1720,186922681475101),(1721,1441185969377509405),(1722,25300844594),(1723,1540282755446136863),(1724,66527634587698),(1725,68727597662268),(1726,12175256455500821782597),(1727,12175351037690066329669),(1728,563016481055932472),(1729,1711436585125978189),(1730,463922444504735794),(1731,4575134837390646280220),(1732,115465181766875636000587867),(1733,66526292525078),(1734,544983388365717526),(1735,229256563843149),(1736,140203236450487),(1737,616566079247609626062098907298),(1738,9187564044323074261144),(1739,1076464777096978586),(1740,1540281106178695193),(1741,25569468471),(1742,1787975785941057554),(1743,1121523315305283753),(1744,20871700530),(1745,1148547110146531482),(1746,1144045709810909342),(1747,8707921675158453280930),(1748,13208364209366475989071),(1749,9482775010346799063275),(1750,8781695141206178521257),(1751,1657386792661884976),(1752,1657386792661884969),(1753,188574767702071),(1754,1531292598890307604),(1755,1711436583985127484),(1756,871606505891931988561775493152),(1757,871611341558253907437834272800),(1758,229254751510547),(1759,170979897163798),(1760,1441184869865873447),(1761,3121473),(1762,4612172441276031369264),(1763,8486331036854419472534),(1764,1148548761762881719),(1765,1148550411768807614),(1766,131954214576300),(1767,210015244001311),(1768,1085497268340744399),(1769,188022595969046),(1770,1148557009375445182),(1771,1720444882751512638),(1772,9445872506202220093627),(1773,1153061708312830135),(1774,4169328979169163591708),(1775,1540300897656692758),(1776,8560194582591139020881),(1777,1153061708313092311),(1778,1148536114761744543),(1779,1333096279047479334),(1780,104465886920727),(1781,188022595969094),(1782,1540287703517159497),(1783,117658147291287),(1784,25502392365),(1785,1148557009375183023),(1786,1333157302681051177),(1787,84628017358724685541613588),(1788,2804202359321729925138),(1789,188022327468054),(1790,1585336893997506640),(1791,1720444884026581023),(1792,1148547113099509926),(1793,131954080358574),(1794,8121049138),(1795,1720444884026613847),(1796,995399983804268701),(1797,1540282755446251587),(1798,4169315483214023999516),(1799,131957100691567),(1800,72544183216984524885606494),(1801,7896035226495579521170),(1802,12987079847172446527565),(1803,122609909039255),(1804,544997684500004920),(1805,1878219302101246003),(1806,8781695141206379913362),(1807,767598993546580010801077567526),(1808,572023680042491989),(1809,8458710629300250970653815149707285),(1810,130306960498860),(1811,14698168466),(1812,1794210),(1813,4464621033075992100905),(1814,227055460081734),(1815,945889565199456730109604069442),(1816,201765618565150),(1817,1062978718233223331),(1818,1630365194897940554),(1819,1153058409375260841),(1820,1153058409979240617),(1821,23576045938032805247467550),(1822,563009333962121289),(1823,4169459615997574684745),(1824,1878069771674411100),(1825,1711436585461702741),(1826,210562785706009),(1827,197370860912727),(1828,227055258755142),(1829,563012082405703748),(1830,25502392397),(1831,195721459228708),(1832,792358097817810361451045961784),(1833,945824577541351404649922805790),(1834,66528037658660),(1835,792354169325653143197533536288),(1836,131405465313438),(1838,210015244574767),(1839,1540300897387798553),(1840,855786744746107034),(1841,628930063954438724548272832666),(1842,1121523865061089433),(1843,14094852773211955453983),(1844,12618144960200965808201),(1845,1153060609002922204),(1846,210015244476471),(1847,15532653962653879164969),(1848,1751943139289276446),(1849,206720401080441),(1850,1747458785142210588),(1851,25233924137),(1852,208915598762075),(1853,210015244632155),(1854,774712605671735459),(1855,210015244501023),(1856,25636626463),(1857,4685968444563615367218),(1858,193521361985568),(1859,1441211807900737568),(1860,66526628192333),(1861,9187564043225441697945),(1862,508958439838654489),(1863,9482747969503688581270),(1864,4685981958111276548134),(1865,9445881516150119317662),(1866,1657386792662163504),(1867,963883583378350243),(1868,195720317820963),(1869,76776087785534669865943166),(1870,855785096552456355),(1871,229254349103172),(1872,1071986469458370723),(1873,14056927923913879904297),(1874,1914091971287842857),(1875,563016481123246136),(1876,1148520721666203814),(1877,1153058409375523015),(1878,188022327468102),(1879,60453006158586371015090230),(1880,8560329686730864517286),(1881,1080994766009639021),(1882,70125667485961969869537416),(1883,846782120179434926642609709095),(1884,77380550735813898563551256),(1885,8855513644349823500479),(1886,1153061708111470767),(1887,1153061708111732943),(1888,255045270243748628157595836466),(1889,5050889501158213557734320394002586),(1890,855785096552505513),(1891,16107839691),(1892,1040435979876753583),(1893,195720318345284),(1894,13135162770849835581565),(1895,16107151469),(1896,1441220604195168281),(1897,1441254147555000445),(1898,1715973724824600701),(1899,860289795624386711),(1900,8855473085561676562557),(1901,563009333626634290),(1902,12483739699),(1903,4612172461069388177463),(1904,71032472540147332377280711),(1905,616566079173746092972782928038),(1906,210019204194398),(1907,8376949636931952490052127688450078),(1908,70730646904592900950057044),(1909,572025878461775931),(1910,572025879401316411),(1911,900788652534939733),(1912,1071984270166646959),(1913,572025879535648827),(1914,896326019355865019238262333538),(1915,6490650872100448527294598884982812),(1916,508958441114083401),(1917,9445881516150119456955),(1918,139654083879015),(1919,139654084739197),(1920,17047175336),(1921,117657945169943),(1922,115759333264106998689620053),(1923,9445818464106940571729),(1924,544989434941472823),(1925,1153061708514443471),(1926,74961407666921880757280905),(1927,77380661222655999350128790),(1928,140201558532279),(1929,27986280498),(1930,128658296529007),(1931,104575551798932478599061555),(1932,12483272765),(1934,1148544913472209071),(1935,963877533245440151),(1936,70730388551099426396192927),(1937,7637866384454172639403),(1938,119860459299015),(1939,860289794953273506),(1940,6287846589754574833312758975881266),(1941,103371053621283938575827002),(1942,41210956514425603644410726046349197433),(1943,4685968447312394436646),(1944,1076460377775333538),(1945,76473229060259465408258235),(1946,1139541563380416668),(1947,75264155603631956639121576),(1948,968373986047230103),(1949,76171182126835893051318396),(1950,77380661222659848177696918),(1951,1148540515224502446),(1952,140202699612334),(1953,9335137999664885350570),(1954,77077913376038258524807326),(1955,9408884439712907468966),(1956,132507192090782),(1957,626463553862685261213461602450),(1958,1148544912465576102),(1959,9445881522748665798843),(1960,208915598811227),(1961,1148557009375371451),(1962,76775312801574203954585758),(1963,9408924974309382398124),(1964,72544330885506665060581539),(1965,963870384338944063),(1966,264946674347497482404600463388),(1967,139101912670395),(1968,1153061707843092655),(1969,563016481458577463),(1970,38386752350434308429111321),(1971,1441214007326613529),(1972,6490650872100227161862114742992924),(1973,1148544913472151727),(1974,1053946229137195179),(1975,409875400551432265),(1976,1148554810352115913),(1978,100065759666233),(1979,1121513418693992617),(1980,136901614297225),(1981,14698430626),(1982,544985588395606036),(1983,140203773452446),(1984,1148544910922014895),(1985,963885232645791938),(1986,229256563884123),(1987,1148547112495603902),(1988,1148544913472413879),(1989,14020363265613897629750),(1990,1761442),(1991,77380144857964063808143528),(1992,131407411994782),(1993,70125519893996081396629640),(1994,9408915964910835785879),(1995,113262516986039),(1996,9408668240539762811033),(1997,1148518521434792083),(1998,9408879922918737649830),(1999,9408663729243554046105),(2000,7010591510958125162646),(2001,1148531167496429742),(2002,14351828114618972332050),(2003,860287595661549730),(2004,11806461204855593074729),(2005,9408897951063156121801),(2006,4612194984015260459076),(2008,59380809105458),(2009,102815747006615),(2011,572019282264367177),(2012,1144052856300830844),(2013,13135162773048992120900),(2014,7600900822769125843102),(2015,572019281995685929),(2016,1139532216458059970),(2017,990912328102043799),(2018,138554169589859),(2019,1144046261109653599),(2020,138554573144173),(2021,1035945570563047519),(2022,1144052858179518559),(2023,6789194545579405934629),(2024,990912328102305951),(2025,129758144225455),(2026,1950120765219479577),(2027,115461787800176899405111358),(2028,1062978718233108643),(2029,13208377722364716572713),(2030,986394983572717723),(2031,64685132263725575039074459),(2032,14093884488297558556734),(2033,932350138709885086),(2034,4685896380919914618905),(2035,9372026982006338330733),(2037,139654084771951),(2038,594283158134536328401124917446),(2039,1616862092395864126),(2040,121510733447365),(2041,9150666053127594803268),(2042,1071985367463542883),(2043,534846016505812990894424621192),(2044,1148549312391004318),(2045,1153061707239121071),(2046,1711499815500619868),(2047,139650460352638),(2048,122609372487854),(2049,113262516879511),(2052,1711496513744511068),(2053,1040435979809579158),(2054,195728774103108),(2055,25703686185),(2056,4464607518425329623081),(2058,837769594772381754),(2059,209472669450308),(2060,12544921005885680861252),(2061,1725017211856044100),(2062,71939609590682877617750162),(2063,954863184950042678),(2064,9372026984762097385631),(2065,779216205366214819),(2066,229254751543351),(2067,1080963973643755579),(2068,7220837434545272041214426063585308),(2069,1135024768069378134),(2070,131406337794212),(2071,103371644043211582743494740),(2072,103371643980144688172294198),(2073,108202661326189092441350185),(2074,111230473320231948390350956),(2075,103371791617131180762841143),(2076,103371644043178590817992759),(2077,963872583362273338),(2078,1035930177400258623),(2079,1135023666812919866),(2080,106663500800151),(2081,900822188578897983),(2082,927842140230459543),(2083,208919692550236),(2084,1135033556780425301),(2085,1135039055009652821),(2086,1135033564162474077),(2087,16913170525),(2088,1148549312391266462),(2089,13208688504274579939426),(2090,5050864751123136243077158024700050),(2091,207274854793308),(2092,12618608891987896352790),(2093,7748766872050261587590893558546460),(2094,1053958869426716765),(2095,1058450378587398298),(2096,12987543739375549136988),(2097,15385080012813586153514),(2098,1135039061720694877),(2099,138550948339804),(2100,93700237423229859704143944),(2101,229260657664092),(2102,7822239234750920949799),(2103,954873079749312593),(2104,995415926924337325),(2105,886435798775245876927977603158),(2106,1144016572147818555),(2107,14020579464784290562140),(2108,138551150026908),(2109,1153061708514418895),(2110,954873080554692680),(2111,1135023667752443976),(2112,255041944849009797557095964695),(2113,3137899),(2114,792354167407191767778211627062),(2115,210019204194414),(2116,101167352037399),(2117,1603350193397997645),(2121,1612358492499599401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d5a0ccc6290da9 0x19e4573844f039a 0x147428f803d048e 0x35c79685950332) (w 0x19e206bc0050c52 0x25942718249089e 0x35e22c80d6839b 0x926342906b1081)) (q (w 0x274416bcd6b1145 0x1a1445a84739082 0x35c2f386718b92 0x281e1818a068cf3) (w 0x2ea43148f410da9 0x1406b866d0cf2 0x19e680488b481af 0x35ac55dc5d1115d))) (q (q (w 0x11ca573d009207e 0x22d406b86851576 0x307e00286df08e7 0x1b546e586371f45) (w 0x396e18386d6994b 0x41ec6524f1b8c6e 0x1b543328aca994b 0x2c247888edc8ccb)) (q (w 0x3cb641f907b1b96 0x23e447a8b5f11c5 0x35c5cc8f2c9eaf 0x3cb60028c1f0d0a) (w 0x7364b285f30399 0x2b2c2e48a91114d 0x2294342884113fa 0x147428f89c3039a)))) (q (q (q (w 0x35c5cc859f1e5a 0x1460f847308b2 0x37cc18388a0839b 0x22b4443803d138a) (w 0x1a1441f89571146 0x1654796851d0a3e 0x7360028473039a 0x27444578a8d1169)) (q (w 0x11ce49e86871082 0x2c22548d05d1259 0x229a12ec56f04ba 0x140c6504acb956e) (w 0x21044e88aca983f 0x116445788b50d0a 0x35e00286df01ae 0x1efc2d68d7f0b65))) (q (q (w 0x7c415a8a950382 0x393c1fa82bf01ee 0x2a343238aad0ba2 0x7345d4803c9597) (w 0x41ec4e186d49aff 0x35c0e68dcb060a 0x14746bf41cd800a 0x1406b81cd0a3e)) (q (w 0x7361808b5081af 0x270e47a8ab7121d 0xa6206bc0d71165 0x1dd46b582a50b92) (w 0x1b5a14cc2c513a2 0x326442b4d7f8c6e 0x3dce26a86ab1e5b 0x6627d7c5031295))))) (q (q (q (q (w 0x12d473541998dbe 0x2b2a25ac2291e86 0x2b2e4fe89d1102a 0x3bee36f8efb0db1) (w 0x3d047a1c3031be5 0x30cc45e4efb9df6 0x2dea7dac8d120da 0x2ac25bdc8f92092)) (q (w 0x25de1b989c512ee 0xdb27f4ca311161 0x232a802c02b081a 0x1baa418c8df1062) (w 0x1d6c3e3500781ae 0x404e09386da8eb7 0x28c2812d025118d 0x197282ec921209a))) (q (q (w 0x2fc2ed8add03d6 0x21044e88fe8817f 0x48409580b6a0d7 0x25840fe82daa0db) (w 0x3ca61278f2885b7 0x407a846c9d115cd 0x41ac832903f01d6 0x2104846863f1f46)) (q (w 0xb7c11884590d0a 0x35c00286d90daa 0xf7441540eba00e 0x1b641188fa29057) (w 0x5fc3ad8d7ca0d7 0x261c74c85ab04b6 0x3f244968a371062 0x24cc25484110c7e)))) (q (q (q (w 0x150c4ba85ff178e 0x140c05f89468eb7 0xde41bb89790902 0x2c340be845f121e) (w 0x1d6c83588cb049e 0x17fc6238bc70ad6 0x2d944ba8a3f1726 0x20fc42589fd102a)) (q (w 0x24043428841108e 0x249446f854308b2 0x67400280eb1266 0x2fe80380d70b36) (w 0x304a075c3dd0fc9 0x18fc603475b8a96 0xe401b864a946f 0x235c2a18940980f))) (q (q (w 0x22b40b2899e9827 0x259425b87e4a00f 0x75c0fe81dc8fcb 0x77635f85c1146e) (w 0x3c2ae81831f9d 0x42362a188ac9f9f 0x156c6258aa11299 0x19fc12a88a70aba)) (q (w 0x26ec4fe883f1e26 0x1a1442587031082 0x150c7e7494d81c6 0x9e469588ad0036) (w 0x17bc6e688a3129a 0xc240ee85c9129e 0x119c22f8465060e 0x1a1442089fd05be)))))) (q (q (q (q (q (w 0xfd41fc41dd8fca 0x170415f8cdc87f3 0x25344a74cdd8d7e 0x24f46098cdd0b92) (w 0x1dd416f81dd1dba 0x1b6c3f286851082 0x2fc22c80d70b32 0x4443b641dd800a)) (q (w 0x83e1928327041e 0x12dc2f78fd9001d 0x1666233846512ca 0xf400785bd100d) (w 0x1ae435f86d11762 0x1af22dec6410c7e 0x33c07f8fdf0da2 0x16f44a785b7097e))) (q (q (w 0x3c4c42040cf8c7e 0x33c76e85bd8d0a 0x117c2cc846708ca 0x166c00280bf03ba) (w 0xa1c43741dd81ae 0x383c74a88b08b33 0x201e18486da8edb 0x22bc7078e351161)) (q (w 0xc1c36d494d878a 0x34ae01c8fe299bb 0x1afa74ac93d1281 0x16469480dd13ea) (w 0x180448540dd900e 0x9fc4624d29920e 0x3f3e72a88da9e27 0x52c8038a6f0e91)))) (q (q (q (w 0x2f1c1a88e550b96 0x22bc45888ad114e 0x27f441f8b991146 0x1a1442389751082) (w 0x25940f18ff31c1e 0x12fa0f1c19d0982 0x210440a80dd129a 0x3b7474a40dd8d0a)) (q (w 0x78c5cc80dd129b 0x60c4af40dd88b2 0x22c400789931caa 0x1a144208815115e) (w 0x78c76e883283c7 0x17fc34288411732 0x14233846501ba 0x35c2cd81dd017e))) (q (q (w 0x2fe0a0887e800b 0x376484896b10fd 0x222a0eec43107c5 0x183459d41e395e6) (w 0xb843b843e38476 0x1dc612782c51ad6 0x22ca4afc4d51db5 0x1d440b24005800a)) (q (w 0x204e40988228ea3 0x259425b85ef1fb1 0x408c7b681fe896f 0x93c4b74a6f8306) (w 0x23a446185d106ae 0x25dc4474b3b91f2 0x41a24bbc8e3117a 0x1a044ba87850e4a))))) (q (q (q (q (w 0x3a7c4064e958e4e 0x239447a907306ae 0x2cec4924f6d8bfe 0x2cee5cc88d7123e) (w 0x232c45d8c271475 0x2a224bbc977049e 0x234446f88cf207e 0x2e6474a897711b2)) (q (w 0x40ac7b649779676 0x164465285ff12ee 0x1b8436a845f0b26 0x240a4bbc459000a) (w 0x22da544c8fb0c26 0x17447794b3b9e2a 0x234447d89031512 0x9643234a899202))) (q (q (w 0x3dca12cc3570ba2 0x23aa12cc2591746 0x21444db825902e2 0x16446088a8915ce) (w 0x164c7dc800512ee 0x2a1a0b8c00512ee 0x23a449285d106ae 0x16440b8891f11f2)) (q (w 0x7dc46c4171800a 0x191e723872484b3 0x1c1c0f74a8791a6 0x184c7798a8683df) (w 0x2e6422b81ef0ba2 0x12a4002859102e2 0x142c9897704b2 0x25dc00285931ffe)))) (q (q (q (w 0x25dc00285931f72 0x164c7804171915a 0x5c600281711496 0xa7a0abc157001d) (w 0x164c0fb41ef8a02 0xa7e7e58eea84b3 0x41941ab8c951fd1 0x175c71e461391da)) (q (w 0x233c1ab839c92ef 0x7cc41b439d91a2 0x268c4d0855b16be 0x140c3da87b313fa) (w 0x33d45b18b8d09fe 0x23c41ab8373088a 0x1ece48785431266 0x2c6a3dacbc5111d))) (q (q (w 0x2cda405caf31016 0x3aea41bc70720fa 0x2a1e36c86d51a56 0x17f23d9c7b31201) (w 0xe48104a89881a 0x215c4018b7296c7 0x251a5b9c5d71ad6 0x1bc44d58df9183e)) (q (w 0x1ca412b8255110e 0x2e3658885430fc2 0x422c1a888a9130e 0x200c3fc89e50ab6) (w 0x35ac42b885910b6 0x228c2eb85430b2e 0x23f2608c8a71162 0x2dcc45346138c26))))))) (q (q (q (q (q (q (w 0x1ecc0b88613073a 0x3044002439d82e2 0x117c0b8839d116a 0xdcc65a8a2482e3) (w 0x5c622c8170873b 0x1b5475e83091ff1 0x2f243da46138db2 0x5c60b888ac8f67)) (q (w 0x2bca3dac5cb1811 0x3f441b64b738b96 0x2f262808cf486db 0x22c2604cd1f08dd) (w 0x30460028f010b26 0x307e47a8cb51ead 0x307c4548bc91149 0x22b445b8bc98c12))) (q (q (w 0x1478085971822 0x2446e34c1188be 0x307e10486ba8123 0x1b6435c89f506d9) (w 0x2c42524c278dba 0x1a5c7fb4c958d3a 0x484233806b192a 0x1394788830b1dae)) (q (w 0x19bc4bf80210cca 0x1b7436c82310b22 0x5c40028c111712 0x329657988868ccb) (w 0x5b42b68b11104e 0x172c4574cb59c26 0x117c4568cb51a3f 0x184c45884671732)))) (q (q (q (w 0x1b74332859d18ca 0x146088b890bfe 0x1a5c1dd4cb582e2 0x309c2328fc1196a) (w 0x184c75d84310856 0xc246328999003a 0x1b74332859d0db2 0x30440b880051712)) (q (w 0x384e15f87c0996b 0x32d454384e5046e 0x5c460886dd0cca 0x16dc25f4e3d800a) (w 0x391e36e8b890d72 0x8c418581271c7a 0x32d454386d91712 0x1460886650dba))) (q (q (w 0x2e84452466582e2 0x30225d0c8ad114e 0x8c47fc4cb586ae 0x38f45378e289c7b) (w 0xc245c4823112ca 0x140b886dd0db2 0x82c06785f894df 0x1af423384651762)) (q (w 0x1b745c48a6f0d72 0x142c9845f02e2 0x22a45c788a4819f 0x130445688b1114e) (w 0x2a1c18581271c8e 0x165c2c9845f019e 0x1b7436c82310cca 0x5c40028c111712))))) (q (q (q (q (w 0xb147b9400588b2 0x23d40f78876819f 0x5c64808903111e 0x352a0f7c5011dd5) (w 0x23344ec8543049e 0x22e47828a488ccb 0x249a537c8e111be 0xa7e46b8925053e)) (q (w 0x23d2493ca6f11a5 0x29be480890303de 0x351a608c5431969 0x2b3265ac8bf1e0a) (w 0x217443c870304fa 0x32d477589d90a02 0x3f944414cb585ce 0x32d4465890f1f9a))) (q (q (w 0x1996332893a996b 0x22d2537ca6f11a1 0x22dc0f7c8a903de 0x29bc65a86649a8f) (w 0x1a7a332ca6f124e 0x32d624d8927851e 0x1eec2ad85ff1e0d 0x1c9c4b6835716be)) (q (w 0xcc12247bb8a86 0x50429f8329088e 0x128c0b88877033a 0x1f84173902f072e) (w 0x1c0c43487f910ca 0x40ac2808c1710d6 0x1f3c38b87771206 0x81c0174171804e)))) (q (q (q (w 0x3bb42f18170848b 0xb1428084db09b2 0x5c646888f514de 0x5c426a8d471145) (w 0x194400288b70d3e 0x413414f4171916a 0x228c06788a4853f 0x14453869f092e)) (q (w 0x1992067c8b502e2 0x1354780828b051e 0x194414f88b5114e 0x1a7a067c45f019e) (w 0x3bf445a41718946 0xca422f829e8653 0x3b746a540cf819e 0x292c5cc8ae71e22))) (q (q (w 0x33c37086d920f6 0x93c55589c4853f 0x25ac4e28eb88ccb 0x1a044ba87850f76) (w 0x243c465824f0e4e 0x237c492890120d6 0xb7c5258b99053e 0x1422f869b04f2)) (q (w 0x1b8436c907b1312 0x352c82340cf819e 0x251a3bbc4d5053f 0x504378853b0a06) (w 0xf8c4d5886f06a2 0x22a434f84a315de 0x95412b88b11d9a 0x1ddc45184d5058a)))))) (q (q (q (q (q (w 0x2c443f087d51006 0x411c42d87f910ae 0x33c00288a709aa 0x3b323bbc8ad0a86) (w 0x25dc2f447bb9006 0x13543dd88571162 0x140678b1d114e 0x2e322f4c8ad0eee)) (q (w 0xd641a889e50516 0x392c40187f91dba 0x215c42d895f07c6 0x22a451885d7058a) (w 0x150c26a88b11146 0x17a4456845f114e 0xee2067c8b5019e 0x2ae21f1c3690876))) (q (q (w 0x1dec2f4c24f04fa 0x1eee17088708eef 0x1a6a4bbcd2b0db5 0x445724a6f851e) (w 0x11bc05284830692 0x1e0c4dd87390e8e 0x1e413e85e90efa 0x9f44374ab98282)) (q (w 0x351e2a58b08971b 0x32a5eccbd911e9 0x3c0c6a04d4b8e7a 0x350676e8b991142) (w 0x3b744568e951151 0x350414784a31732 0x2e2436c82df0bfe 0x1b7434c869b04f2)))) (q (q (q (w 0x33c0cc866f000a 0x1b7436c907b1e22 0x1b745438d41819e 0x2ae44374a87819e) (w 0x228c45488a71142 0xa3c3e04e3d894a 0x114411b82bf1c7a 0x391c26084e309ca)) (q (w 0x2a1c31f830b024e 0x1a6c5c486d90462 0x1b7434c8d4108be 0x309a3e0c0cf000a) (w 0xef45c484311fe2 0x117c75d84a50856 0x3de462e86991a82 0xc244cc80050d36))) (q (q (w 0x1b7436c8b890f82 0x1b743e08613019e 0x14045ae4613819e 0x234c47088731172) (w 0x22dc28087dc8f83 0xafc454886f1142 0x21ce27289fb0d76 0x10b421281b50779)) (q (w 0x12fc5cd84a514ea 0x3fc34d869906ca 0x1af44fd85f108ca 0x1b8c43986e30d72) (w 0x184c00287c120ea 0x113a0dac0cf1dba 0x6d21b2c67d1806 0x2f840fb41b588be))))) (q (q (q (q (w 0x1aec101836490e7 0x138c272896513f6 0xec2128f8e94eb 0x12fc5cd828f03ba) (w 0x17c423280ff0d36 0x1b8c35c86bd13f6 0x14041768ec083bb 0x235c46988e11172)) (q (w 0x1a8413c8edd10e6 0x29d44fc8b990946 0x184c00281b503ba 0x3c020dac0cf0dc6) (w 0x1b8c0da81dd9c72 0x66a0dac613019e 0xa441db81b9096e 0x19f4103869b0d32))) (q (q (w 0x29d410186750c5a 0x39ac2f386bb12ca 0x128c34c419b8dc6 0x1b8c7358a750336) (w 0x1437181b503ba 0x38fa067c613019e 0x10042fc419b8b96 0x3f1c3ee88c6836b)) (q (w 0x22f20eec90b1102 0x17c647a88770bd2 0x37822fcd0391185 0x2e64419462d86d2) (w 0x5c614781708d43 0x1ca2439c613116d 0x3f5c4328a75a11a 0x1f0676e87c120ea)))) (q (q (q (w 0x1f840b69089196d 0x140417388651d22 0x228c30488a9210e 0x22b44588f010516) (w 0x21cc30980cf0f82 0x1f040b88f008f83 0x22b20b8c613000a 0x21cc0b888b11792)) (q (w 0x3752067c45f019e 0x2f3a0b8c97f1e22 0x187c36546138a02 0x13fc1e847c185de) (w 0xcee3a3833b08fa 0x15b21e8c60b128d 0x15b2439c60d1b82 0x14ea0bcc60d02f2))) (q (q (w 0x2d762818a878272 0x3a740c183070375 0x300e21e85369793 0x27c6172813913e1) (w 0x7cc54d85330cc5 0x14cc1954c2783d6 0xb8c11d86611a83 0x11b428186e9197a)) (q (w 0x2d9442089bb195a 0x1fe441f8a3f108e 0x1a1442587031092 0x1bb2000c5db0002) (w 0x1c4454a894702f2 0x1ba61058e2488db 0x35f2246c48d1c2d 0xec7914cbd87d2)))))))) (q (q (q (q (q (q (q (w 0x370614a90749afb 0x3d12503c641140d 0x130c5754de18b0e 0x5e62a7817895d7) (w 0x3d6270bc0371e41 0x49407e4e2583b6 0x144e28989dc81fb 0x28a2070cf4b01c1)) (q (w 0x1b0455449dd8946 0x1ebe54787ae9453 0x171c7e984011e49 0x28242c1803d0452) (w 0x356450a86d50a46 0x385a554c6391bc6 0x240484de3825e 0x385e1428e2a8123))) (q (q (w 0x3f5a070c00901c1 0x128c5d64e2b8d82 0x164c5374e3d8b22 0x165c71b4a6f8dc6) (w 0x391e30088fa9c6f 0x35fa74ac6010335 0x101c33a4d7f8dc2 0x2a3c47844078cf6)) (q (w 0x12d625a8df28ceb 0xf3275cc2891f41 0xa7a1e6ce35155e 0x35fc26a8f111dba) (w 0x35fa14fc03d116a 0x147414f4ecd860e 0x221a14fc0cf0a3e 0x3b04437827b14de)))) (q (q (q (w 0xb7c76e88a1160e 0x22a401e8d7f1d9a 0x13d428e851f053e 0x13540f7429f819e) (w 0x1ca20f7c8b7116a 0x7dc4328e391dba 0x7bc37188b71dca 0x7be06784f5053e)) (q (w 0xa7e3818ed110f1 0x26ac3d78a970bed 0x1d844ba87470f2e 0x9ec3c087830efe) (w 0xf22fbc243138a 0xa2c3c0c6d31d8a 0x1cac03147839c6e 0x328429d86ed0282))) (q (q (w 0x11c4705825704aa 0x1f8439487f915de 0x276442b885b0faa 0x22a406784f509aa) (w 0x2c2c2f447af916a 0x33d44524b0795ea 0x221c583886f17c2 0xf4450820d0bee)) (q (w 0x32846fc45f79162 0x1fe4557855d04ae 0x209c41688030e52 0x18045ab8af306ee) (w 0x17dc4544cf58b96 0x1e0c67a88868bef 0xf475e88af1c22 0x147c36e85f71162))))) (q (q (q (q (w 0x1ebc45484f50a3a 0x3b922fbc1ef019e 0x13d445b8edd18a6 0x1e0e06788a70bee) (w 0x1bc13a816d1d21 0x3b9443287e1196e 0xa2c27a88b705ce 0x33c4588529175e)) (q (w 0x17dc0fb81ef0bee 0x228c45387831152 0x22cc4568543115a 0x7be1278c54819f) (w 0x289c13ac6e50db1 0x1b8483d8f3f0dc2 0x14a634180cf144e 0x17de25185910d3d))) (q (q (w 0x17fc5e04783851a 0x1ebe36486c505be 0x3c525d7cbc11c4d 0x2b1416f85ff166a) (w 0x22d445b8f051432 0x33c45688a9114e 0x14a629486510d06 0x2b161388ec304ed)) (q (w 0x333a59acc0f056d 0x27b427184e51ebe 0x33c2948c538dc6 0x13cc54445298d06) (w 0x1c6c6718a949513 0x38543e08dff18ab 0xde43fa882710ca 0xd6a3e0c54316ae)))) (q (q (q (w 0x1c942b58c4706ee 0x265471447258a86 0x171a667c3dd0c7e 0x19040ec8a0707be) (w 0x128c2cb8926940f 0x36482f8e2899c7 0x281c06d8da299eb 0x281e1828cf481b7)) (q (w 0x3ff47078cc50591 0x331645884d5115e 0x36c6678a070079 0x84c45b8cc5140f) (w 0x22a445388b51162 0x14a434180cf115a 0x33166ec86b88427 0x3eba667c23b0cb9))) (q (q (w 0x37ec5e3835100ba 0x2c442ad8df715ea 0x1e440187370fc2 0x18405184709b47) (w 0x28e0a08b5d1852 0x135c65182eb1851 0x90411d843d0146 0x209c3b68c470cb6)) (q (w 0x5046d187970fea 0x1a6c450886f04f2 0x2e642cb8e3717c2 0x28ec45288b1115e) (w 0x361a051c8ad1c1e 0x68c0d087c50276 0x2abc3d08bc710de 0x2c443818c650aba)))))) (q (q (q (q (q (w 0x20bc45088030e6e 0x3294121880b104e 0x28ec45280a3110e 0x22b445488a71162) (w 0x14a414a88af1c1e 0xebc5cc85c90d46 0x1a0c06786dd198a 0xdcc5b840a38426)) (q (w 0x1b2c18e86608343 0xc7609c853e8427 0x209c3fa82130a7d 0x4f429d421390ca) (w 0x341c72f9080827b 0x9cc443881d2126 0x5b44bc88a115c2 0x2c4465b8a1f00de))) (q (q (w 0xebe1bb83790fc2 0xebc3fa8ca10f81 0x22dc666850116ae 0x22a4453908d1162) (w 0x28e29480a3115a 0xebe28f83050db1 0x1532294c2e91a85 0x3834330454d86ee)) (q (w 0x8ec19547c1888a 0xafc6dc4cc585d2 0x1e5c26085350d7e 0x77a6d1c5c90fea) (w 0x38c43114db99a7a 0x14d432f86be8c47 0x1304192832b057e 0x376612183668cbf)))) (q (q (q (w 0x223a6fbc4d515f9 0x23f448188fb0f6a 0x37fe81a89329bf7 0x3a72705c2530de9) (w 0x2fc72b4e318602 0x370e6e187c49caf 0x367259ecb3d04c1 0x1ca4237825304a2)) (q (w 0xb7c7974d9d8faa 0x3b062cb86989cbf 0x2345364ec3892e 0x3bae10582dc94db) (w 0x5aa776c2250379 0x81c0b542098412 0x28e22f80a2840f 0x23144638dd91111))) (q (q (w 0x23142e588c69bb3 0x3bf668f88b09de7 0x3c0e35f840f1ebd 0x2252782c27b110d) (w 0x2b22783c92116e6 0xbf47624ac99fde 0x172435a8ef49d8b 0x3c1e783891e9deb)) (q (w 0x172c74a8af31119 0x3c861458d509e2b 0x22f2048c0910205 0x2492791c87704fa) (w 0x165c65a4f2fa0ba 0x3d16567886e9e7f 0xf041df840308a1 0x100e65f853a877f))))) (q (q (q (q (w 0x1a9a7a5c6e31c71 0x3d6626a8f579576 0x215a7b6c7cf088d 0x1fe4201480f901e) (w 0x2a427d7c8691ee7 0x3ee635586a90ba2 0x19f433982250495 0x16ee2dd82ba844b)) (q (w 0x6f25bdcb7b1249 0x35427e5c247030e 0xa42fe4d51892e 0xca445645fd8056) (w 0x23c474a892c8653 0x229c4568ba71266 0x19d44924e959732 0x3f5e5ac88ac8ceb))) (q (q (w 0x3f6623381d51c4d 0x80c15a4fe3857a 0x1b227f2c24b03f2 0x32944584bd797ae) (w 0x22743da892c9fdf 0x16b27f8c93b1266 0x3bac15a4ff38a96 0x3b161458ec49fef)) (q (w 0xf27fccdef04e1 0x10d42bf4fff9d8a 0x41c44b250078afa 0x10c4216857aa043) (w 0xe444c8800ea06b 0x15fc72c857aa073 0x41765b888eaa09b 0x38fa6b7ca411add)))) (q (q (q (w 0x22f445d88c50a8a 0x41c61458bbea0d7 0x12fa83ac5ef0d7d 0x17b41ec86bf13c2) (w 0xeac0de45a78b4e 0x14046b741bd8d3e 0x278645488b70757 0x23d448183ab1179)) (q (w 0x27864f088a08757 0x6141b4857d0bfe 0x119c232800f1322 0x35be05190710b1a) (w 0x22a48358d151491 0x3fac45788b71162 0x40740ad83b09a2b 0x82478143b18b06))) (q (q (w 0x19347f1902d097a 0xe441b1800f0762 0x119c6b7845308ca 0xed283dc0a30b4e) (w 0x63e2be818f02b6 0x40b415a82d102d5 0x3c0c7864d1fb2 0x169c83d858b08ca)) (q (w 0x40846b780a308ce 0x169e31e803c876b 0x2f026b7c391203a 0x33d4232800f0b4e) (w 0x9122d3c4670146 0x34c25e82b5081e 0x19347f18fd9205a 0x28c00783630762))))))) (q (q (q (q (q (q (w 0x169c2fa846708ca 0xe42122c453076a 0x916122907b88ca 0x15fc2bd822f0c99) (w 0x34c83c82b4a0fb 0x19348168fe31fb2 0x41f41c1800f031e 0x28c2d382450b16)) (q (w 0xf2122c3b508ce 0x28c2d3ccf51ad2 0x12e44c2864c99eb 0x28c232800f0762) (w 0x2a242338cf520f6 0x19324c2c3b5048a 0x3c0c784b91b2e 0x162c2d3907d0706))) (q (q (w 0x28c1228a89130a 0x2eba122c3b508ce 0x324a1dac4670c76 0x22c445288af16ca) (w 0x228417686c710ce 0x9bc21890548b4f 0x26160c88adb177a 0x22dc30185cb0b4d)) (q (w 0x2614544c8af1162 0x119c05183b5001e 0xac473e4baf848a 0x3fac2d342b185a2) (w 0x401c0c888b70b92 0x22fc2808dd88b4f 0x22947f5819a9927 0x345433f88b1114e)))) (q (q (q (w 0x1af4349826f115e 0x169c2c685770562 0x10b478184bf0b92 0x3c1b18baf1f06) (w 0x28c12283b508ce 0xbb480d86c68563 0x3cec41b88a706ae 0x3fac2d3cfc91926)) (q (w 0x3a6c0518991130a 0x1b0c1ab8dfa906f 0x405c51485a70e0e 0x21440c28191136e) (w 0xafc83c8fb9067a 0x34c01781cf056a 0x3e0c216840f097e 0xd8c233800f106e))) (q (q (w 0x3cec2fa8fc908ca 0x28c12283b51d36 0x2cd2158c4650562 0xac615890210972) (w 0x22bc4588be5110d 0x264479b8349116e 0xe1c2338465001e 0x162c539842b0c76)) (q (w 0x28c01d80390562 0x23aa122c45f048a 0xac647288ed158e 0x4c219ed05d1251) (w 0x2e6a1dac099028e 0xadc16e802b0216 0xf431380d91a7a 0x16147148a7b031e))))) (q (q (q (q (w 0x11f22d3cc530146 0x3f3448788cb1b66 0x23d452488bc906f 0x11bc1ab88e4930b) (w 0x26dc4c284d50df6 0x3ee442b88510faa 0xd5c1d246fb906e 0x240c479893b09aa)) (q (w 0x3f945dc85c90df6 0x2f7c15f83690b0a 0x3c5e081850322 0x401c539857b0716) (w 0x169c01c803b0c62 0x314c23380a30b0a 0x253a122c45f048a 0x76c35f82bb01a6))) (q (q (w 0x1b1a1d2cf33096e 0x172c2a285ab2106 0x22dc45888af0c06 0x3d7c27184bf078a) (w 0xe9416f815b0576 0x19322d3c2451c52 0x3642d346318462 0xe94318857d1412)) (q (w 0x169e12280a31c52 0xe942d3858b1511 0x9140518e291f2e 0x28244cc857c874b) (w 0x3bbc45a45a7a09a 0x98433f88b1114e 0x1b1c432877f1142 0x26440b68f37116e)))) (q (q (q (w 0xda44f046fb8afe 0x389416c85ff0df6 0x1a6c13c845f1d8e 0x171237dc6e70146) (w 0xaec37d8fd10dd2 0x3647cb82df03b6 0x227a37dc0a30b4e 0x1c0c72b8d0d1912)) (q (w 0x774428885d136e 0x3f247f882bf0d52 0x6140ad84a30576 0x18c483e857d0722) (w 0x1a6434d82790df6 0x169c06c86e708be 0x341d282df0146 0x7761228e291f2e))) (q (q (w 0x38942ba820702b9 0x117c6b780d90576 0x38a4006800903b6 0x28c0ee858b0b1a) (w 0xd5c68890188df7 0x3f1c38388030faa 0xafc7dc8bd710ae 0x160c06c815b0576)) (q (w 0x117c1c88dfb203a 0x18c47e48e9b1e76 0x3400482df0df6 0x162c2c682451c52) (w 0x7761d280a303ba 0x3d7c0e7c1cf0575 0x2b6a1d2c4e312ca 0x12fa318c431085a)))))) (q (q (q (q (q (w 0x82435f43a5874a 0xacc15784b902ba 0x401c2c68631074a 0xec01c83130322) (w 0x91471480a303ba 0x12e631d89948413 0x26dc23783570561 0x1a9c42b88510faa)) (q (w 0x3a6c6fd8f3b09aa 0x162c22f84b91f92 0x64431890070b1a 0x91416f80a30626) (w 0x38a40ee803b0072 0xf7425c41dd8412 0x22d44e98bd68413 0xafc22f82b1916e))) (q (q (w 0x170406985c90576 0xb7c31381db1842 0x77462980a3048a 0xac60644b99c52) (w 0x1c1e6078b9b0df7 0x22dc41b8f590755 0x22dc363886313a2 0x15fc2be83690bfe)) (q (w 0xb7c38382bb02b6 0x169c22f80d90972 0x77462980a30b0a 0xeae71482451f2e) (w 0xeac01c8f55200d 0x16141228e2914f6 0x22920eec0a303ba 0x64473142459a22)))) (q (q (q (w 0xec01c8e290976 0xcfe0ee80a3067e 0xeae113822b0af9 0x308a25ccdb90579) (w 0x169c118858b0722 0x227e01e81d5057a 0xec219ec33d11f5 0x417c326818f1aae)) (q (w 0x12ec44f8037025e 0x119c714800d08be 0xcfe0ee80a3067e 0xec621984370af5) (w 0x22d244fca471141 0x3ee441b49998d4e 0x20de362886313a2 0x20dc497898d1275))) (q (q (w 0x56c2ff857f06d2 0x63c5de82bf0382 0x4b42f582bd20be 0xf428d80d9025e) (w 0x314c1d88e2914f6 0x13d4051833f0b0a 0x2ce436241dd83ba 0x146e01b84b8867f)) (q (w 0xe2e321838b0af5 0xe2c2d38f1d0079 0x101422845eb801e 0x7742f580a2906f) (w 0x274e2528b7c8bd7 0x34c5f181430165 0x12fc60782ba93c3 0x50c34a80b09453))))) (q (q (q (q (w 0x28a40698be313c2 0x2e2481a8a1313a6 0x614539802102b6 0x15ec1c7809d200e) (w 0xf405181dd0c86 0x3f5443a45eb8bd6 0x1a9c5c2885d111a 0x27865e18b8693a7)) (q (w 0x66a514c3031e39 0x13544e9419b8a8a 0x40c45a88b1114e 0x2744e9cfc90042) (w 0x1a4434982df08be 0x284c1048b890db6 0x162c714803d0c86 0x28a423385eb0b1a))) (q (q (w 0x3d82104c1dd0146 0x63a2f5c03d0606 0x38a401e89810c8a 0x774104851d0146) (w 0x34446998b86831f 0x216455b4a7b8b96 0x21da544c24512da 0x2cd644788e31d1a)) (q (w 0x22c445a88af1512 0x1b7434886930206 0xf418180db1ec2 0x1634010851d09ea) (w 0x274051818f0b16 0x2760ee82090a32 0xe440c7c6451845 0x272104c00d007a)))) (q (q (q (w 0x1a4c36b409d88ce 0x6447bf8ea90afa 0x28c04e8e290602 0x289c749409d83ba) (w 0x2760ee809d0dc2 0x2f5436e8707056d 0x147c18280d9075e 0x28c0ee809d0072)) (q (w 0x2a2631e85c6813b 0x233c46c83571f61 0x3ac45df4b3991a2 0x41325bec18b0516) (w 0x18ec4154baf8722 0x18f631e81889057 0x16725dcc51d1425 0xa4434e869b093a))) (q (q (w 0x2f5e24e8ec0977f 0x1dee4b5877b1599 0x28825f1c4a11abd 0x18fc4c04be592ea) (w 0x303e76a82d6981b 0x3b42629cb410a7d 0x231c48588db0eee 0x39647764c899102)) (q (w 0x200c4f24c93807a 0x147428f878099eb 0x34568468e4a8f03 0x9da699c6dd1169) (w 0x2c644524d3d9bde 0x3d826afc8b11aaf 0xc1c8054d6f860e 0x20944e88ffc9b2f))))))))) (q (q (q (q (q (q (q (q (w 0x18bc4c44db3994a 0x322664489329b73 0x25da634c6e118d1 0x2bcc67b49778c86) (w 0x1ddc7b34cf78cb6 0x227446f888305c2 0x31f23bbc8cb121e 0x21645b28819131e)) (q (w 0xebc2f54dd9a012 0x3b547fe43af9772 0x27cc61c88b28bd7 0x30e655e88a49773) (w 0x2ee61218bb9104e 0x37ee49585d1126d 0x344e2e58d130d09 0x1fa645d87e91119))) (q (q (w 0x19e2712c6450311 0x38d4496467993a2 0x263c5d14e639266 0x274440a8e63182a) (w 0x398e3228b929747 0x1baa749cb651949 0x8a46ac4e9b8c5e 0x1702422ca89108a)) (q (w 0x28241138d590cda 0x21141ef83911c02 0x204c32d48458c72 0x28ae4ba8a2a9027) (w 0x34720dac20b0369 0x82e35c86bd13ea 0x225a68ecf631249 0x247c48488eb2066)))) (q (q (q (w 0x3b0609c8e0c9d63 0x23aa768c0210161 0x404a76ac90916be 0x3b5448f4eed980e) (w 0x2bde57b86849dab 0xf468e8ebd1185 0xb1a68ec92111ae 0x18044ae865d03d6)) (q (w 0xfd41f785369ddf 0x6262c7818887eb 0x22ca799cb3f1169 0x303c45a4f3b927a) (w 0x2e4e3208b92981f 0x8ca69fc01b1a7d 0x6c7e54233848e 0xc1c0c642478512))) (q (q (w 0x3d662c380d69eab 0xd527b1c3050db5 0x62c7a34fb183be 0xec2d38bd49f73) (w 0x1a1c4594fcb806e 0x12ee25d8fe29f9b 0x12ea7ead06f11f9 0x2e1c44344bb8606)) (q (w 0x3f8e23e88a89fb3 0x31fa6d6c58f1b59 0x365c76e4fe58c0a 0x1514240883300de) (w 0x28fc42088af1152 0x146427a8685107e 0x1bb225dc8b30976 0x383474c8a9500fa))))) (q (q (q (q (w 0x32841bc84810482 0x15b4623854d1c5a 0x347c45688a90eda 0x2e6445388af1c1e) (w 0x25d45b2884113fa 0x1fe441f8a3f108e 0x22c43b6c6851092 0x12ec22c84f51b2f)) (q (w 0x9dc4644ff18a32 0x2574037816d12f2 0xde43ef880d0902 0x18042a58b5706ee) (w 0x3fc67f888b292f3 0x2e1c0b1807d1851 0xd446d6888b1bf2 0x34445528aaf119e))) (q (q (w 0x36b61068fcf0b96 0xdbc55e8ec10a7d 0x9043a84fcf888a 0x2bcc32e8e990f4e) (w 0x2a94300895d0e4a 0x23f447c85cb1caa 0x2d9442089fd11f6 0x1c96342884712ea)) (q (w 0x1d468158b45121d 0x29ea712c58d1c49 0x3ff64458a7b888a 0x151476e85cb173d) (w 0x90c44e5009914a 0x21644128d6b157a 0x3ff4688896d13fa 0x40227fec8a51f92)))) (q (q (q (w 0x38947fe86dd1ade 0x1e1452c85809ffb 0x3c145cb868106d2 0x2284454854505c2) (w 0x228c7128ef11dba 0x191427a8ffd0b16 0x98452d847c94b3 0x2b5252dc77f0fc2)) (q (w 0x28c28c809d14b2 0x22c44578ff108b2 0x23ec6c0890094b3 0x29a45734e2591fe) (w 0x28fc23e8cfe9fe3 0x3ff6420883f13a2 0x41fc8158b492091 0x20f2239c473127a))) (q (q (w 0x19d44e14187830e 0x274451f8ae91596 0x61c4dc8841107e 0x18dc254847308ce) (w 0x13d428c8303114e 0x29647a184bb1732 0x37ca0c3c8b308b2 0x147436f84070446)) (q (w 0x296425d80d70c6e 0x22d426a906681af 0x61c06788a701ae 0x35e28c84bb08b2) (w 0x22d20c3ca6919fd 0x254a239ca591e86 0xfd420a84470226 0x135457785370a76)))))) (q (q (q (q (q (w 0x1fe423e848108e6 0x20fc42489bb147e 0x35c1cb820d1082 0x13d452c8651114e) (w 0x1e040e6447388b2 0x26e43448279127a 0x11ce52c851f08e6 0x22a233ad04920ed)) (q (w 0x2f32239c51908e6 0x11f429b8b5d06f2 0x1f543f087f91896 0x135455b885710b6) (w 0x243449188ff126e 0x13d47a184731256 0x296422c8651041a 0x35c1cb85190976))) (q (q (w 0x3ca478788a081af 0x120403789571146 0x28fc23e837706f2 0x147c28e883f115a) (w 0x12ec06b80cf0dbe 0x116427a8a590a32 0x1b7c72d893d0d12 0x35c0678a590c6e)) (q (w 0x11ce25d851908b2 0x274445a84d5208d 0x1e0472d483d9082 0x26e43448279127a) (w 0x296431b88a7107a 0x12ec28c80d7019e 0x1c8206bc45908e6 0x11ce26a8ca116ba)))) (q (q (q (w 0x35e28c80d71151 0x160420383a714ed 0x161411682231406 0x35c0518d7f0dc2) (w 0x147422c8a590c6e 0xd446fc8e4e81af 0x1c8681288da8977 0x24c472189d112f1)) (q (w 0x24ac49b88ff121a 0xda46118e288f03 0x28fc32084f508fa 0x146445480d7107e) (w 0x12d241ec8b30d0a 0x1a1225ac6410dbe 0x350c71649539ffa 0x98c0bd807f0102))) (q (q (w 0x1a3c41f89571866 0x22f4535827f049e 0x153c128894092f3 0x9fc03f80811a86) (w 0x234c45c847d0902 0x28fc7f1454f91ae 0x33c4e1c685107e 0x13d428c80d701b6)) (q (w 0x32b45c84a5988b2 0xddc79488a09597 0x255c4568ae986f2 0x1a1441f8a3f0a9e) (w 0x83406b80db019e 0x22a422c84f50a32 0x228a52cca590a32 0x389a5a4c0d701b6))))) (q (q (q (q (w 0x3ae46524bcd807e 0xcac43786590cae 0x4e417280770a7e 0xb04196465780de) (w 0x5042698c9b1c1a 0x195c4a38b911602 0x195e650825b041a 0x308e13c8fa11875)) (q (w 0x2f3461186571161 0x1bc7aa88ad06f2 0x28fc4238b650902 0x1fe44258703107e) (w 0x22a418386851092 0x36c28c80cf1386 0x35c52c845909ea 0x12d456a883d1692))) (q (q (w 0x25e446844b581ae 0x11cc560465791ea 0x2d7429b83f51852 0x237c81f8ca115de) (w 0x407c4ec447391b6 0x296679489c39196 0x33fc1bc837708e6 0x26ec4e889570ff2)) (q (w 0x210441f88491ffa 0x3af468e86570d0a 0x83a32bc20d0dd6 0xa9c6198151191a) (w 0x28fc38181e9054a 0x212c4e8877512ae 0x93c0788841107e 0xb14535827f0d1a)))) (q (q (q (w 0x23d448088d1117a 0x1be41fa8f6c83d3 0xdcc5778b5d0a6e 0x3ff44dd87f906f2) (w 0x22e434688411092 0x83e46b88df207e 0x2dec560cd9b1185 0x27444ab8a589693)) (q (w 0xddc3428841107e 0x83c5a4895306f2 0x22fa107c651041a 0x83c4a9ccff1b36) (w 0x2b2a107c5a303d2 0xde4238848116ba 0x3ff44dd8a3f0ff2 0x2c04420883f1092))) (q (q (w 0x22d252cc685207e 0x296442089d119ae 0x83c12d8ad5115a 0x147428f86570952) (w 0x36c41e80cf096a 0x13d428c820d01ae 0x36c067868508b2 0x116428c883d01ae)) (q (w 0x35c06d80cf030e 0x116428c883d096a 0x171c2c58ee0830f 0x8b411485a71c02) (w 0x190428f851d0a32 0x18f2114c4590146 0x34cc6ac44b58b1a 0x61c11484590146))))))) (q (q (q (q (q (q (w 0x3be4467463d81ae 0x195e46d904d0b16 0x27443fa8c0308e5 0x11f43ef87e11376) (w 0x234c81f865706d2 0x33c479b447391b6 0x14dc1a487e90876 0x1fe43818aef1632)) (q (w 0x216c42e87d50fc2 0x12d426a89d910ae 0x195e16284590146 0x93c13d8a5b10ad) (w 0x231c44c902713b2 0x12d432086572096 0x2b5423984590146 0x8a46bf8d590dba))) (q (q (w 0x35c06d81870146 0x146428e851f041a 0x195e31e845909ea 0x242c44882c51d45) (w 0x11cc32b8cff117e 0x147428c84f50c7a 0x35fc06d820d0a3e 0x12d41148d590dba)) (q (w 0x35c0c384590146 0x1a4c7c0447395aa 0x356432081930afa 0x11cc22c80a30452) (w 0x35e206bc0d7030e 0x35c7a0418784fe 0x3c246d688d881af 0x211c5b2884113fa)))) (q (q (q (w 0x120442487f91942 0x20fc51f847d06d2 0x3fd4390827f0d12 0x28fc23e83691c02) (w 0x9fc3448841107e 0x28a445988a10c8a 0x3c74183822d16de 0x1c420c9cad501ae)) (q (w 0x8a64458c4b198e 0x6046638c9b069d 0x1c2c00b82291866 0xd44a3871f0eb2) (w 0x9fc03f807901da 0x211c3b088411376 0x212c381883f12ae 0xb0438840178d0a))) (q (q (w 0x251c6258d710453 0x1c0c00b88b9210a 0x1a14420884b1376 0xda41cb81891b16) (w 0x3c2c181490412 0xb7c2b2820d006e 0x11e4322822d060e 0x176c56e40178076)) (q (w 0x312c3798711184e 0x2d9442089bb11b6 0x1a244258703108e 0x1c4416083248313) (w 0x18c54544739c1a 0x146638a872f09a6 0xb0419281e50545 0x17a428c8a948547))))) (q (q (q (q (w 0x32c0c4824f0546 0x1c544a3871b0e86 0x1dd44ab870301da 0x210441f884b1376) (w 0x13fc281827f0d12 0x62607684728197 0x26ec3818c4b127a 0x251c34288411096)) (q (w 0xfc06588c71172 0xb7c10684a9002e 0x5e27f8503060e 0x26ec3818c4b0311) (w 0x22ca239c8411096 0x2b545b78193002e 0x35c78e8a2908ca 0x64e39288fe802f))) (q (q (w 0x14661bb83791d6d 0x6a228ecec71f25 0x153454c8833038e 0x211c40a89751656) (w 0x6a630086851082 0x25d44ab854d1e51 0x9fc3478847107e 0x17a631b897c8a3f)) (q (w 0x1b6a31ec4791b2d 0x1bce181865781ae 0x2d9472a8c2702c9 0x1a144258703108e) (w 0x25d47ed8b0d0e4b 0x1d3c4508685108e 0x22c4281893d006a 0x20fc51f88ad1356)))) (q (q (q (w 0x2e64342884712ea 0xefc78a8516806b 0x3f7c05680a90b36 0x3aa413b82bd012e) (w 0x15ac1b488af006a 0x8ac517863d115a 0x25d437985ff1cb2 0x2e64342884716ca)) (q (w 0x116410680370076 0xc0c06d8479002e 0x173c3e040a995aa 0x2a605488b2815b) (w 0x1be43e381a91145 0x26ac1068d970a06 0x25d45cc883f147e 0x22b423c8685108e))) (q (q (w 0x5c05480cf0952 0x11ca0d4c45908f2 0x6a445745cf85c2 0x2ba42a741a99162) (w 0x22822a7c47908fa 0x1a144a38c130b9e 0x13fc281893d1dba 0x28fc4ab88ad0a9e)) (q (w 0x251a2a7c685107e 0xd4419d41898312 0x94470d8d430677 0x9fc6098dbd0b9f) (w 0x26ec45c85431896 0x3ca400180ca8c7b 0x153a379c4ff05c2 0x33c0d4864119ba)))))) (q (q (q (q (q (w 0x5c56a80a901ae 0x153e106845908f2 0x259c379851908f9 0x236c463827f049e) (w 0x190466e854f1242 0x20fc4ab8a3f0352 0x83406b84a90d0a 0x11e422c80a9019e)) (q (w 0x3f9200bcad5002e 0x1d544a38181087a 0x2042a885530de2 0x259c131883300fe) (w 0x210413f82e1049e 0x20fc4ab884716ca 0x35c2f480168103 0x230c12786a0802f))) (q (q (w 0x15bc19d894a8153 0x140c2a1847b00fe 0x389414c88408353 0xb1413f868d049e) (w 0xa6648088d1117a 0x27445738fc51061 0x211219dc841107e 0xdc01d8fcb14e2)) (q (w 0x3b7a28ccf1d045a 0x23246fd854509aa 0x23fc46e892b126e 0xc1c28c833b0d0a) (w 0x35c78e8e631452 0x146622c801708f2 0x136c0f684130e1d 0x197432d854d09b2)))) (q (q (q (w 0x25d45a28bef0eb6 0x211c4e8881516ca 0x1a142e686011082 0x7b647d88f911fa) (w 0x24922a7c5031aed 0x2d0c49445518cea 0x27ba2a9ca91125a 0x390c48f45e98606)) (q (w 0x17a233ac921124a 0x2b722f4c01701ae 0x35c454a81f503e2 0x1c3e34288411376) (w 0xc0c06b86370db5 0x154656085508e87 0x7b22f4c7430bd1 0x240406b84a91726))) (q (q (w 0x7b622c8519002e 0x83c298c27f0a61 0x2b9c45e8a6b058a 0x27440f6863719ba) (w 0x240446886851082 0x11e422c80170952 0x7b628c80d70bd2 0x40fc300829b1325)) (q (w 0x3054353904b1522 0x2e647e48833116a 0x21044e88f2f102a 0x150c41847438d0a) (w 0x20fc42089d11e5e 0x2a4c39047598d0a 0x1d6434288410a86 0x3cbc3a1864119ba))))) (q (q (q (q (w 0x5c342884113a2 0x146406b85e908b2 0xcec342472183da 0x140c311851e8677) (w 0x188e46f88cb09fe 0x6a670d81a91a61 0x1c7c13f805f0f8e 0x1ac445c866b0df2)) (q (w 0x211c4ba89d113b2 0x13fc42487f912ae 0x1354238883f0a06 0x2bbc1a8835906ae) (w 0x19ae34288411376 0x168c1078b490c46 0x194431b8cdd0676 0x1b0425481ed0e42))) (q (q (w 0x11e422c8017041a 0x7b628c80d70bd2 0x1d6a107c0470545 0x1be440c87c7197a) (w 0x173427f850310b2 0x24c43c08c731c86 0x24dc49588ff08f2 0x1c7c6a18eac8547)) (q (w 0x9443f08d9d0a9e 0x2adc4af885704a6 0x24ac2a584d51bf6 0x18dc66e88c9126e) (w 0x23fc06d83030546 0x14640f68923019e 0x11642548479002e 0x117c454820d01ae)))) (q (q (q (w 0x21044fe8244802f 0x36e5b888a4819f 0x1a1442387b9114e 0x3c341dc41ed9162) (w 0x83616c8ec70a3a 0x231a151c7711141 0x82228cc9330ee2 0xec714857d0b16)) (q (w 0x11640518645006e 0x5c0518f1d045a 0x5e22f80d708b2 0x23fc47d906f1a25) (w 0x8b6779906a8413 0x16ba2f4c6430079 0x66c47745af8a8a 0x20542d746239256))) (q (q (w 0x22bc45986851082 0xaf41e281c11162 0x17a406c851b074a 0x1b6c2ff8b6f002e) (w 0x395419e45af81ae 0x22cc34288470f72 0xe94159815d02be 0x6142c18369085a)) (q (w 0x1194233803d001e 0x16bc18280171162 0x35c5b785a108b2 0x16860c29006867b) (w 0x1c86182803d1c52 0x172c6888bb91119 0x21044fe8721115e 0x5c2d788a70d0a)))))))) (q (q (q (q (q (q (w 0x2dbc45888b308b2 0xe8a19ec33d01ae 0x17a419e4015802a 0xcf62d78305002e) (w 0xe8e00b858f14e5 0xaea390c43b1fb1 0xf4e25e83d31ebe 0x56c1e987210871)) (q (w 0x211c5b28e290b06 0x22bc34285cb070e 0xcf41d180170dca 0x22cc06b85af060a) (w 0x361c11c8324867b 0xcf445843a39946 0x5c2f480d716de 0x16c219ec5af060a))) (q (q (w 0x210440a88af1dfa 0x82610486230d1e 0x20fc51f84831151 0x8341b488b30d12) (w 0x22c41e282090b1e 0x1bc04482790526 0x56c5de83a51d52 0x36415e84b90382)) (q (w 0xc042ff8643007a 0x116400b833d1b92 0x38a2104c0d716de 0x20219ec58f16d2) (w 0x377432e40819ada 0x22821d2c5cb1a26 0x228c68f88af0102 0x255c4238b651152)))) (q (q (q (w 0x1a2449e8edd107e 0x251a040c565127a 0xe943888607164e 0x211c5b289bb01da) (w 0x27f4557883f147e 0x1c0c72a8aa11082 0x6221d2c6891096 0x93c1708bf5164e)) (q (w 0x206104808087a7 0x71c6278ead0311 0x1fc2d685ab038a 0x1e14170826307a6) (w 0x1d1c3ec86810e06 0x93c39488170e8a 0x20604088b287a7 0x24a4463824f030d))) (q (q (w 0x2dbc040893111b6 0x3e72040c20901ae 0x4e419541878316 0x61c44383a50486) (w 0x1c0c42089fd048a 0x22bc45486891096 0x190c36d82df114e 0x91622c808101ae)) (q (w 0x32e21d2c18b1f3d 0x264c21e8cbd038a 0x205470c8d131c6a 0x22bc344810f1082) (w 0xc2436d85ff1146 0x5c2548245007a 0x826040820901ae 0xf461d83a510dd))))) (q (q (q (q (w 0x1a12122c6db0c86 0x30ec01e8187019e 0xc244578459114e 0x35c1048287048a) (w 0x14fa040c081002e 0x28fc28184810226 0x33e42487f9107e 0x2dbc45880811165)) (q (w 0x5f45e3408181ae 0x64e3288192830f 0x8263258f630079 0x1db2122c6011159) (w 0x172c32e823b006a 0x1a244238b650ca2 0x20422c8245127a 0x251c3a58724806b))) (q (q (w 0xdec3cf874e848b 0x395468883511dde 0x2cac3288fbb0b96 0x2d944ba82090822) (w 0x1a14420884713fa 0xd447a88bf120e 0x20422c801701ae 0x13fc4bc40358ca2)) (q (w 0x22f4300851f0066 0x235a019c8f911a2 0x2a634288410152 0x1d2c2e58eef1ca9) (w 0x25742a7817d128e 0x20fc51f89751356 0x1a144238b650a96 0x1bd43e183cc8413)))) (q (q (q (w 0x22e4419825704aa 0x152c2a689ab0412 0x25d451f80a90c02 0x211c41f89fd102a) (w 0xce01986851082 0x93c342854b1ae9 0xcc46988bf120e 0x20422c84a9006a)) (q (w 0x36f462585ce8067 0x26ec48f8b991066 0xd64a3871f0f0e 0x212448f84a90c1a) (w 0x20fc51f854f1082 0x2a622c88fb0d12 0x153c42480351081 0x2cf201ac83f147e))) (q (q (w 0x2a401a817d05d2 0x211c4ba891f0952 0x23ec344883f12ae 0xde4756403588b2) (w 0x20fc51f80350153 0x2314789891f0d12 0xce04080331212 0xce0198efb1161)) (q (w 0x9fc2a58edd1281 0x152c4a64035915a 0x20401980351186 0x2f7a019c8b3115e) (w 0x38a413b8327057e 0x4e4240806f023a 0x20fc51f83010a06 0xd6344884b0e06)))))) (q (q (q (q (w 0x91208ec52f1b45 0x347c57989871d32 0x25745b2884113fa 0x1204342884712ea) (w 0x9dc13c806f006a 0x10444ae816d1d52 0x25d441f8a3f0c96 0x22b42ff8685108e)) (q (w 0xc0432880d71b92 0x22bc0408033002e 0x201c01e40359152 0x1c7a1bdc64b048b) (w 0xf3423e86070a06 0x1bd43d587c706fa 0x9541a886f1000e 0x1a845528d1104ae))) (q (q (w 0xe9640a89fd123e 0x1c0c09c8b77019d 0x21044dd81891096 0xe921e6c84b0e06) (w 0x1a14420883f147e 0x116447c88d70952 0x194400b837b0822 0x19441bd43a581ae)) (q (w 0xa6c7d4817e897b 0x1d543e38a99038a 0x95c12a86f1000e 0x2c2412b82551a06) (w 0x25742a688a3038b 0x152c300884712ea 0x210440a884b0e06 0x96c2088685107e)))) (q (q (q (w 0x3a6437644ff8952 0x1204387811d00fa 0x140c4f88b5d019e 0x20fc51f89fd13e6) (w 0x26ec62588490ff2 0x6c0dd407d9082 0x12f427f88ae819f 0x20401a83a5002e)) (q (w 0x71208ec03301ae 0x152c3288fbb06a2 0x35cc77b41c59212 0xdec20881c4874b) (w 0x20544ba870312ba 0x211c41f884b13fa 0x241c46986851082 0x47447a89091a52))) (w 0x35c2548651006a 0x96c0408459002e 0x358066 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35808139463517375267700712712227445639378632876051),(2,1049465171914481850),(3,224854557343762),(10,812112847091835652280317968417),(11,17114554543),(19,224855228514332),(25,77078356169955272067563702),(26,631425893744273588777481347185),(35,1270064574820999191),(38,15384809751750262292499),(39,534854781291855223646099546248),(51,89620667891861),(52,14228324501),(62,4204034855785212043099118018679839529602703391),(64,77078356169955272872911062),(66,10256777044239291965461),(67,873798943896707223),(72,38219686411669016857175189368389943432),(77,1004420376862851223),(78,136903896236219),(81,136904634491092),(84,188023401275471),(86,911158025127209619862023553052),(95,128653061865505),(101,326701979249409722072242037836536011407378),(103,594281343970940056075242881177),(107,17114587355),(109,1477290636524298310),(110,6288126397753543026389018359554098),(112,9335034398176925941915),(117,1071985918628978861),(118,12545227168736659046429),(120,1697925783156621341),(122,807173478793334111298919129117),(124,126033911165968225795260436),(126,534854781365651207139991150728),(129,65289816507423682427240584),(143,1053912139914076254),(157,10330559518033947336712),(158,1585318752055173145),(171,106663836426386),(180,8560118009301235474568),(183,1396185707164540963),(184,1148557009375445175),(188,1612350795918204963),(195,1612349146650828847),(196,462837190424430465541280557782477234880542),(198,855784546259722390),(199,1148544911861473443),(201,74962034928277975013711956),(204,1148557009375551710),(205,508967238213738569),(208,12101573075742046724169),(210,10920747242002669969446),(212,97032619472051729555155187728840864654724766550907800025889470641533756882962),(215,1049443179064270998),(216,65289669010055928265121957),(218,1080994218401947837),(219,55617340003330373889319048),(221,72544109294885952004866184),(222,616564264678144460515865600166),(229,11806479219254102523949),(230,9445881516147971907742),(231,846779545894019226),(235,1058459173606678686),(238,1144051209248342203),(241,111228038350008171214241850),(244,41875022827822829876713800590072430676),(246,1080980472224227398),(247,572011035054530615),(251,17047027771),(253,1400997),(255,1153060605445644459),(256,4612095880082298961945),(259,12684951717),(260,4464621031426389368887),(261,9445872508402115772602),(262,5030631863050064946657644642877609),(263,435613607577498147358500571998905897811991),(265,15495837041198489124944),(267,1765472082059419678),(268,9445872506752915439803),(271,128452426897000134244384806),(274,77380144848956864553386152),(276,1769956439092584476),(278,594281948839750294999766253622),(281,72846562137745039782396073),(283,1153060608599883932),(286,11806479191216153272361),(287,13422469189),(290,9408911456362802110638),(291,72846340826355751168843929),(292,102262970982492),(300,1144051210724909115),(302,124834799207891880714362903),(314,9445881505703886545070),(332,5111781310318615019778340404494398),(335,130874115864363024458932279),(337,819723858906406938),(344,9372081014205542023228),(355,10773362440047520178213),(356,4612194985665601642526),(363,208919692550252),(364,14228742341),(365,9298230999066229555356),(379,210015244214303),(380,115463853326510728799469615),(381,93696436745360302324047897),(390,139650796044470),(391,8560329699376322068646),(392,1612349146919657510),(395,1459212463790161989),(398,193520355377183),(401,13577312604386650169377),(404,139654890127590),(411,12027736557651680100423),(412,11437553315291949621270),(413,9298212972023134994553),(414,1071983719605674153),(415,4686036005155095937084),(421,210472778962622732014591377426),(422,1477228511432826888),(423,56494056013015842981386567069385064466),(425,1531292598487588937),(426,1148521271623344298),(432,65289853509026811628535944),(434,77380144848956864285180080),(435,4685981960860928294960),(437,1540278906216013846),(438,67103500542403733286764700),(440,4685936919366223913033),(445,631421964218832994419017703598),(447,6653437517734143567478510691098649),(453,1148545463832142019),(462,572019281995948105),(465,53171635043329105730034357416606638108),(466,792315780285699283117016465452),(469,127558852403371),(471,1153061707843330235),(472,127558852796623),(474,4503224827778176739569775680880786),(479,72544109439018734414512264),(486,513164586913778558104196448701839416164398),(488,14462756321575989264414),(489,10323059699548025200462655516726581275006125662238),(497,8560262138234816569415),(501,1558297154224234522),(506,193520355352645),(508,195719647174733),(513,193524247806044),(515,77380144857964063674138800),(523,1765463286167887918),(524,210015244394575),(543,1585318751585804361),(544,2804103279580172009500),(549,77380661380308926490812592),(564,119861130461347),(566,487303126865555190616936877163705083854866),(569,7971920415180018355259208259534878),(582,14966522007),(583,1148544913539522743),(602,1121525515335098537),(603,1139539913173852323),(604,8633932013241286017178),(605,7220847336251717979489314869051410),(623,208915598581789),(629,138553297944788),(631,14094393464882962882654),(633,138553297895597),(644,1540287703517159503),(647,1720444883556851791),(649,1860056472676393039),(651,8855473093253559672903),(652,76171181892593730672091162),(653,8633932013240480686234),(654,72544109421002686637588616),(655,36574064790957344246161463),(658,139652943790294),(660,255041944849086370295901831186),(664,4612231006213263294519),(678,1612349146651091011),(679,188022327271455),(680,76170960747876112050995285),(681,114857251103395488868417596),(682,1878069770264944690),(689,76775645036653097337471014),(716,10201538617),(720,1044962121035882659),(723,1044962120968954014),(733,103366643802266),(734,15436030002),(751,1657393389933281325),(754,752167665607172152),(756,1148549312122568862),(757,72544183090873843003138140),(760,93699647181460495489728571),(762,138554573168874),(763,1121528811856789657),(764,103371644043195086847918174),(765,138554371817629),(766,138554573168797),(777,1720444883825385559),(781,1751970081485447198),(786,38085258972482823352860702),(790,8560194581487600410695),(792,1040445327000658083),(793,132507192058014),(798,21545569655510067530637669816133920329422686893767440541794334),(803,4685968447312663076937),(804,11437553330685045260313),(811,140203706245310),(815,7464719092237684909621568034242608),(818,463924641648795689),(821,2074217049798108278396184636915930764763897902),(823,1148557009912471767),(824,138554371424377),(826,114857251103395490076344405),(828,1878139598783594588),(832,28991832114),(838,25233924151),(856,208915598639149),(882,1148531167496462510),(884,15906611389),(886,213859441066002),(887,8560226109437932273733),(888,216058464321554),(889,3456942207751496016468660470828419540457021486),(890,218257487577106),(891,220457182003228),(892,224855362748446),(893,16913113277),(894,572015983461122086),(895,202866204311632),(896,1589832798117109808),(897,3547457),(898,4686036004055584309303),(899,623992510151619887963372495002),(900,11806479187917081387033),(901,3252489),(902,3350793),(903,14315218390635298521149),(904,216059135492124),(905,217708402933788),(906,220457316237342),(907,222656205258780),(908,1121527164602491046),(909,213860246470686),(910,2878034374362090684444),(911,217708537167902),(913,130870278536229392593797158),(915,28454961202),(916,28253634610),(918,3219733),(920,3350805),(921,1040479),(923,3449113),(924,3514649),(925,3547417),(926,3186971),(927,3219739),(930,28723396658),(931,3514711),(933,3219749),(934,3252517),(936,114857250986289797285109846),(937,3186983),(939,3252519),(941,13355951675504417628234),(942,13245014472893621649444),(943,3449129),(944,3481897),(945,2695465),(946,13171484206175590072356),(947,3186987),(948,3219755),(952,563009331009085466),(953,3383643),(954,3416379),(955,623986464194189584131318317169),(956,3416411),(957,309511306245583695217347149849),(959,3449143),(961,1121528811856781465),(962,3547447),(963,3219787),(965,10441334570166161858626),(968,34156139324222143325405216),(972,3023169),(974,66524614721561),(976,1603340847884378153),(978,3252549),(980,3187015),(982,3252551),(983,14094370921041806483550),(985,579420017652666564848669851707),(986,572019282264178729),(987,3449161),(988,3481929),(989,819738699293483032),(991,3187019),(992,911158025127079014373318180892),(994,1441184869328953369),(1001,66526628192329),(1002,3449173),(1006,3468379733113864380441),(1008,3449175),(1010,1139541563380834523),(1012,792342078148995617089089142843),(1013,1121523314298650777),(1015,1121523315104096440),(1020,3514721),(1021,136901614051382),(1024,544994935116857380),(1025,3449189),(1026,441403346721996836),(1029,34156213174254881468768297),(1031,1715931938080702502),(1032,17047396447),(1033,1634868794525319248),(1034,3416427),(1036,3481963),(1037,13208364209366475874383),(1038,136901613240344),(1039,33854018603831621241389086),(1044,3023201),(1045,76171182131349939314876620),(1049,27985199154),(1050,14630756445),(1051,131956228104398),(1052,8043600154838470156311),(1053,100066833662009),(1057,4464621024278825476152),(1062,4686017981958144327735),(1063,131957099831405),(1065,563016481123041336),(1066,195720318378052),(1071,3137905),(1072,1720477324451766366),(1081,886461786363329532461824016431),(1103,210018935758942),(1171,1121523865060974745),(1180,1144050659156230239),(1182,12214804537),(1183,1044962120431902883),(1184,66527030607922),(1185,871611341558249403838341152840),(1186,1724940783850954777),(1187,215509513912350),(1188,2877989338365145890834),(1189,31132717844420014532444178),(1191,139104127639708),(1192,34156213174254881469030473),(1193,76170222797050573493313622),(1194,2941049),(1195,3383607),(1196,76171477256712379035877500),(1197,2804202360970796040210),(1199,563009333626576946),(1200,1071985916615409820),(1201,1139541013624758459),(1202,139103053766828),(1203,11437247068867953836070),(1204,3468402264857574424644),(1205,93694961032856553415655449),(1206,3481957),(1207,59380205125682),(1208,1603340847549161539),(1209,1148548761293119647),(1210,3481959),(1211,9408879931165477650614),(1213,66527030706212),(1214,1148557009375576286),(1215,1148557009375445199),(1216,140201558532283),(1217,140754468577483),(1218,14094276359194802118740),(1219,1914091971288031279),(1220,1148554810352320734),(1221,16040845503),(1222,563010433741979690),(1223,1630371791967707210),(1224,1121523314097201315),(1225,1630365194897940522),(1226,1071985917487964323),(1227,1148549312122773662),(1228,208924121595996),(1229,1342104578082299938),(1230,9298217480572712231082),(1231,195720318345252),(1232,1603335349118509092),(1233,3383655),(1234,1040449724912836774),(1235,572017632728244265),(1236,3137879),(1237,13209409044480025878607),(1238,544992184458739750),(1239,544996034964029478),(1240,127242910916704578211946521),(1241,208915598630972),(1242,3088753),(1243,3383679),(1244,25234309241),(1245,3416405),(1246,62266837902638546922160274),(1247,486442642000486473),(1248,6863008520379243937848),(1249,14020660519685803434038),(1250,1396172513293557801),(1251,27918278712),(1252,210015244476478),(1253,4058747620859629346866),(1254,1121523864994226360),(1255,544997681479884825),(1256,3416445),(1257,343044507442798220079178847944974550581310),(1258,563016480049299512),(1259,1153061708514517182),(1260,208915598639163),(1261,1697985717815205982),(1262,616564567426117206536262721685),(1263,227057674674255),(1264,1715933587683541033),(1265,186923084324937),(1266,1603350194404778020),(1267,140754467659837),(1268,1720568580225597519),(1269,210015244378174),(1270,1153060609002799291),(1272,544968544220545055),(1273,3449209),(1274,131957302050973),(1275,8523395679932774949014),(1276,1153058409979502793),(1277,139104396091548),(1278,3416421),(1279,572023680512278584),(1280,544987237797380152),(1281,1153058409979633880),(1282,3137877),(1283,140203504918715),(1284,113262516822174),(1285,3137889),(1286,4685981958111276793929),(1287,3137657),(1288,1071984270166909129),(1289,1153061707843354831),(1290,1153061707843297487),(1291,77380144830929271837483184),(1292,210015244443710),(1293,1148521271623344282),(1294,1071984270166646953),(1295,1612358493171146790),(1296,196819494158374),(1297,196819964190790),(1298,1612358493171146822),(1299,1148554810351902895),(1300,1148544913472184495),(1301,15680813455221985034440),(1302,1720444883556876367),(1304,208915598811228),(1305,2892117),(1306,1585329197550215200),(1307,1148547663123931343),(1308,9482770506747238752425),(1309,4058770141606545367113),(1310,1535789601649295433),(1311,3383639),(1312,210562785665094),(1313,69824827408446),(1314,572013783363952702),(1315,210015244501047),(1316,210015244443703),(1317,1148554810352296158),(1318,1121523864993988761),(1319,3137917),(1320,572025879401291831),(1321,1720477324451766382),(1322,66526628192324),(1323,1720444882482847799),(1326,1585317652476911648),(1327,1040432681274597526),(1328,130857387474983),(1329,1085495069049020623),(1330,69827109306430),(1331,3407993),(1332,3121273),(1333,954863182198333499),(1334,7932928714643200041113),(1335,1139547611097014425),(1337,8781695141206379839646),(1338,28254715954),(1339,77380144830941916288123055),(1340,121510263562434),(1341,508965587469803561),(1342,1153060609002741948),(1343,32342123319906909152313362),(1344,32342123319915156160659483),(1345,104576031423286146071224363),(1346,68727597785173),(1347,193520355475487),(1348,1058472919582498986),(1349,544986138151419924),(1350,208915598762076),(1351,1540287703718486089),(1352,1135035763185762397),(1353,68727597834325),(1354,213310356422684),(1355,1441182670775517215),(1357,1441182670104338464),(1358,3800421132487614603289),(1359,8539483772722273414750446920589334),(1360,1441185969377484837),(1361,351322555464122401),(1362,195720653922372),(1363,38387453335714659312222246),(1364,1153061708111864023),(1365,20871659570),(1366,208915598762044),(1367,195720251088973),(1368,13208332681418425950249),(1369,139104060145757),(1370,208915598770261),(1371,208915598762069),(1372,4706034071855447284954699705802777),(1373,15704498285),(1374,1657386792527667248),(1375,1657386792662171721),(1377,1396148323836420118),(1378,616563659809352239834249511062),(1379,1720444884228071511),(1380,572015983460925502),(1382,11806479191216354689049),(1383,11806488197316097802265),(1384,1148557009375559868),(1385,210015244476475),(1386,1794132),(1387,1585329197550215193),(1388,1044962120432017571),(1389,1071983718196240547),(1391,1121528813870317752),(1392,1121496923871953046),(1393,140754602934383),(1394,8560226109437798056007),(1395,14020660531782445645949),(1397,1585317102452645968),(1398,12987016785233059700809),(1399,186925366026308),(1400,186923151433801),(1401,1657386792662171689),(1402,1540282755446136857),(1403,544992186069606473),(1404,193520355475481),(1405,188572553150496),(1406,423388948346626073),(1407,10920981429183024775176),(1408,66526762467353),(1409,3468402264857574449222),(1410,3800452668132514504777),(1411,423386197688508441),(1412,27716763698),(1413,2810167),(1414,1612349146650828835),(1415,210562651430980),(1416,3449191),(1417,3137895),(1418,3137847),(1419,4685896363877215911974),(1420,1585329197550370889),(1421,13208364209366475661353),(1422,1121523864994128056),(1423,1720444884228038750),(1424,69827109437531),(1425,572025880273674325),(1426,140754602672239),(1427,188023938146383),(1428,1558330689530331227),(1429,1612350796187099206),(1430,3121505),(1431,563001636642324512),(1432,572023680713678942),(1433,563016481123303480),(1434,64080447893893137946099796),(1435,4686036005156035477596),(1436,70729982767765246873911346),(1437,139653682085999),(1439,563016481458847800),(1440,2892119),(1441,1711436585461579836),(1442,1711436585461702748),(1443,235851418828832),(1444,76170813092860932198965350),(1445,1040432681274646678),(1446,1148549310846885972),(1447,206716306710561),(1448,9445881516148173267102),(1449,193520221159449),(1450,1585329197415997465),(1451,4058747620860099223622),(1452,4058747620860099223625),(1453,6287846589754574833312759177207858),(1454,193520221216799),(1455,1612349146651091017),(1456,210015244632123),(1457,1144046262788341919),(1458,3481969),(1459,1589832798251327529),(1461,1744986),(1462,1544791303614152742),(1463,1148557009375518942),(1465,1657386792662163497),(1466,1153061708111864030),(1468,1657393389933281360),(1470,1121523866067722409),(1471,210569832153175),(1472,188574767890526),(1473,4612194985665668808784),(1474,563012082002993225),(1475,1657386792527724585),(1476,1148557009912447198),(1477,33852911673072115048087580),(1478,10201014327),(1479,4169428082003351871561),(1480,23576045938027306682605586),(1482,1744982),(1483,441404446367858738),(1484,15705358435),(1485,70730351792736862132076698),(1486,1153061706769293471),(1487,486442641530626098),(1488,1035944475950415964),(1489,126039814934830806989652042),(1490,9445854489053589078169),(1491,8855491124151455383677),(1492,1153061708514156719),(1493,71939646596765414036332702),(1494,1148554810352271576),(1495,70126220897294129324114078),(1496,13758865594),(1497,1585455091161882656),(1498,139103053717676),(1499,1076469725167837367),(1501,1720444882482815007),(1502,1040435979809480854),(1503,633900564601858811819560599704),(1504,1071985916682657955),(1505,3121521),(1506,4612194985665668538409),(1507,196819964190758),(1508,631421964144838831098360520840),(1509,1058450378654703779),(1511,1720444883825385566),(1512,1720444883825385563),(1513,140202632265839),(1514,1148547113099706558),(1515,1153058408100339881),(1516,7896161310237211942935),(1517,208915598770267),(1518,155585995964444),(1519,855787295844130979),(1520,1153058407294771353),(1521,1153058408100077721),(1522,233653133688870),(1523,1053958868621434964),(1524,11437233557518980358191),(1525,3121495),(1526,119860995530845),(1528,1540300897656692806),(1529,12987656376651138957344),(1530,11437481256048577101871),(1531,1067481766225600674),(1532,1071986469458534605),(1533,1139539911093215405),(1534,995399983871516829),(1535,1062978720179642575),(1536,1540348727217864777),(1538,9445818460807802511536),(1539,1080995317913796767),(1540,441403346721996850),(1541,1071983719337287846),(1542,1148549312391143611),(1543,1135009372893806700),(1544,463921344858890290),(1546,1711499815500619836),(1547,210015244501051),(1548,111230030598389572188110872),(1549,1085498367583789254),(1550,1058468521871622306),(1551,1153060605445644453),(1552,8892402629444485013660),(1554,131403384914083),(1555,111232981829712046639652901),(1556,4169328977519896150044),(1557,8560293671679284551816),(1558,1148540514956066990),(1559,140202699579566),(1560,1117012562744901725),(1561,11437260581316170539046),(1562,139652608213087),(1563,100066833408057),(1564,1657434621619306544),(1565,11275280441),(1566,32039412254177979615526942),(1567,69823694150352510267965598),(1568,7017946483096804039786753329315858),(1569,14631485535),(1570,27985240114),(1571,202317723713613),(1572,186923151433805),(1573,22817710157),(1574,179774580604946),(1575,3763473600595984924690),(1576,140754468700269),(1577,188572553052192),(1578,911158025127079014371506241564),(1579,1153058409308422345),(1580,153387106943006),(1581,1148549309102055482),(1582,1153058409375260825),(1583,193520355352608),(1584,8376907545761727842981900853141563),(1585,1153058409308397769),(1586,1153058407294886041),(1587,1144016572148334655),(1588,1148554810352263352),(1589,27505866598602031528951835),(1590,1153058408301519001),(1591,1153058408100192409),(1592,12986931216835709952021),(1594,1544796800904036425),(1595,995415378645057725),(1596,194069977014340),(1597,1058448727910678691),(1598,111230030895653536008077418),(1599,1657386792661942313),(1600,13208440772759499759657),(1601,1441214007192395801),(1602,2679109),(1603,968378385838825625),(1604,76171182036749605644992624),(1605,1585318751988457545),(1606,1540282755445907475),(1607,31132717844412317951049746),(1608,1153058409375523029),(1609,72241877939066984071413896),(1610,42540346715011034460966101583880421512),(1611,115465402853033813605998624),(1612,231453372358729),(1613,216060276678700),(1614,1085496718383702214),(1615,12101424440460393652249),(1616,193520355418141),(1618,1657417029433278572),(1619,1153058409308299417),(1620,128657222557782),(1621,1153058409308414153),(1623,1040449724778659998),(1624,1153058408234410137),(1625,6896229738623997239905925789351954),(1626,1121523864993865881),(1627,188025011888150),(1629,1085498367583903945),(1630,1486237360290619461),(1631,1245217),(1632,1794134),(1633,1878052727767515162),(1634,11806425144722022850592),(1636,131957099847791),(1637,126452360945775),(1638,131956831412335),(1639,1657386792662171695),(1640,1153058408100200601),(1641,1917027),(1642,1765463286570541102),(1644,114912791191752),(1645,1558297154224087069),(1647,1585329197550215197),(1648,1585329197550370893),(1649,136902687924377),(1650,14295777442),(1651,28253675570),(1652,2892123),(1653,229255355883570),(1654,14462634706242028232770),(1655,1121527164602867913),(1657,7969822189045649948808),(1658,1896084170183860260),(1659,13577704450542265024620),(1660,3121463),(1661,7139685507467339227586915228549141),(1662,1540282755446284355),(1664,1589804757349236768),(1666,1058450378587496602),(1667,1612349146650714147),(1668,1761370),(1669,737366),(1670,1720444884228071486),(1671,1441185968840581145),(1672,1603343596932210761),(1674,1035896641356005444),(1675,572019282264440900),(1676,1896072074280755273),(1677,117661368910023),(1679,15704399981),(1680,1715923141249425482),(1681,231453036691478),(1682,1720444884026613839),(1683,1085496718383702182),(1685,113812272791734),(1686,100065961246871),(1687,1148544913002586302),(1689,141304358969468),(1690,1711487719396319340),(1691,66527702081572),(1692,4464621031974131662896),(1693,4464621033075992297528),(1694,7896062248093343768728),(1695,4706088545755149215797724698714265),(1696,11806344093673095364656),(1698,70126184012817579273388168),(1699,227056332628018),(1700,14966595740),(1701,14351972229807048187922),(1702,14094366432287129591914),(1703,3136257265096450080786),(1704,1121514518205628585),(1705,2089303614319446347206424774500370),(1706,209463274078233),(1707,1585377027581263964),(1708,1153061708111863998),(1709,4169428083103199060041),(1710,10920981429183024775204),(1711,1585399023652290652),(1712,1153058408234295449),(1713,6789090952341407989793),(1714,1085496718316462281),(1715,1441211808303480877),(1716,1062978720179380399),(1717,208915598770235),(1719,1153061707843035311),(1721,1441185969377509405),(1724,66527634587698),(1725,68727597662268),(1726,932356736383549611),(1727,1148554810351927471),(1728,563016481055932472),(1729,1711436585125978189),(1730,463922444504735794),(1731,4575134837390646280220),(1732,115465181766875636000587867),(1734,544983388365717526),(1735,229256563843149),(1736,140203236450487),(1737,616566079247609626062098907298),(1738,9187564044323074261144),(1740,1540281106178695193),(1742,15533946492997753020471),(1743,1121523315305283753),(1744,20871700530),(1746,1144045709810909342),(1747,8707921675158453280930),(1748,13208364209366475989071),(1749,9482775010346799063275),(1751,1657386792661884976),(1752,1657386792661884969),(1753,594281947216099008607920423004),(1754,1531292598890307604),(1755,1711436583985127484),(1756,1148554810352263390),(1757,871611341558253907437834272800),(1759,170979897163798),(1760,139650191056955),(1761,1715904446598553625),(1762,4612172441276031369264),(1763,8486331036854419472534),(1764,1148548761762881719),(1765,1148550411768807614),(1766,131954214576300),(1767,210015244001311),(1768,1085497268340744399),(1769,188022595969046),(1770,1148557009375445182),(1771,1720444882751512638),(1772,4868357721267940192253305596641354),(1773,1153061708312830135),(1775,1540300897656692758),(1776,9408924972109151068318),(1777,1053964920901877919),(1778,1148536114761744543),(1779,1333096279047479334),(1780,104465886920727),(1781,188022595969094),(1782,1540287703517159497),(1783,117658147291287),(1784,25502392365),(1786,1333157302681051177),(1787,4612109404626821242905),(1788,2804202359321729925138),(1790,1585336893997506640),(1791,111230473644515311555035244),(1792,1148547113099509926),(1793,131954080358574),(1794,8121049138),(1795,1720444884026613847),(1796,995399983804268701),(1797,1787965339641208866),(1798,4169315483214023999516),(1799,131957100691567),(1800,72544183216984524885606494),(1801,8855473087211212554408),(1802,12987079847172446527565),(1803,544997684701659177),(1804,544997684500004920),(1805,1878219302101246003),(1806,8781695141206379913362),(1807,767598993546580010801077567526),(1808,572023680042491989),(1809,8458710629300250970653815149707285),(1810,76171477274741064618967096),(1812,1794210),(1813,14094393462682865885246),(1815,945889565199456730109604069442),(1816,9408681751889541669027),(1817,1062978718233223331),(1818,1630365194897940554),(1819,1153058407294886057),(1820,1153058409979240617),(1821,23576045938032805247467550),(1822,1148554810352017561),(1823,4169459615997574684745),(1824,1878069771674411100),(1825,1711436585461702741),(1826,210562785706009),(1827,8634031051746929598548),(1828,227055258755142),(1829,563012082405703748),(1830,25502392397),(1832,792358097817810361451045961784),(1833,945824577541351404649922805790),(1834,66528037658660),(1835,792354169325653168489388015672),(1836,131405465313438),(1837,1153061708312797359),(1838,210015244574767),(1839,7047228253789777281062),(1840,855786744746107034),(1842,1121523865061089433),(1843,14094852773211955453983),(1844,12618144960200965808201),(1845,1153060609002922204),(1846,210015244476471),(1847,15532653962653879164969),(1848,1751943139289276446),(1849,206720401080441),(1850,1747458785142210588),(1851,25233924137),(1852,208915598762075),(1853,210015244632155),(1854,774712605671735459),(1855,210015244501023),(1856,25636626463),(1857,4685968444563615367218),(1858,193521361985568),(1859,1441211807900737568),(1860,66526628192333),(1861,9187564043225441697945),(1862,508958439838654489),(1863,9482747969503688581270),(1864,4685981958111276548134),(1865,1914122208193396844),(1866,9298240005718480158920),(1867,963883583378350243),(1868,195720317820963),(1869,9482775010346799063271),(1870,855785096552456355),(1871,229254349103172),(1872,1071986469458370723),(1874,1914091971287842857),(1875,563016481123246136),(1876,1148520721666203814),(1877,1153058409375523015),(1879,60453006158586371015090230),(1880,7261682063566814304858785549402167),(1881,1080994766009639021),(1882,70125667485961969869537416),(1885,8855513644349823500479),(1886,1153061708111470767),(1887,1153061708111732943),(1888,4169315483214024024092),(1889,1153058408234557609),(1890,1121499123834806441),(1891,16107839691),(1892,1040435979876753583),(1893,195720318345284),(1894,1148554810351870127),(1895,16107151469),(1896,60453080139243292447654036),(1897,1441254147555000445),(1898,108207494967681382668419178),(1899,860289795624386711),(1900,8855473085561676562557),(1901,563009333626634290),(1902,12483739699),(1905,616566079173746092972782928038),(1906,210019204194398),(1907,8376949636931952490052127688450078),(1908,70730646904592900950057044),(1909,138554371448988),(1910,77077876491556762013655195),(1912,1071984270166646959),(1914,7342868654175400082033177663463522),(1916,508958441114083401),(1918,16108044397),(1919,139654084739197),(1920,17047175336),(1921,76473265944734366996922555),(1922,11274756151),(1923,111230030895670032574824550),(1925,1153061708514443471),(1928,140201558532279),(1929,1053942376483864633),(1931,104575551798932478599061555),(1932,12483272765),(1933,1153061708514123951),(1934,1148544913472209071),(1935,963877533245440151),(1936,1121515067961434281),(1937,954863186761908281),(1938,119860459299015),(1939,860289794953273506),(1941,103371053621283938575827002),(1942,209463139803209),(1944,1076460377775333538),(1945,1134973634134900792),(1946,1139541563380416668),(1947,75264155603631956639121576),(1948,968373986047230103),(1949,16644489273),(1950,77380661222659848177696918),(1951,1121514518205505689),(1954,11806600824140488728632),(1955,9408884439712907468966),(1956,132507192090782),(1957,1139547611097129129),(1958,1148544912465576102),(1959,9445881522748665798843),(1960,208915598811227),(1961,1148557009375371451),(1962,1148518522038804630),(1963,208922913775708),(1964,1117025214377189577),(1965,963870384338944063),(1966,264946674347497482404600463388),(1967,139101912670395),(1968,1153061707843092655),(1970,38386752350434308429111321),(1971,1441214007326613529),(1972,6490650872100227161862114742992924),(1973,1148544913472151727),(1975,409875400551432265),(1976,1148554810352115913),(1977,235855445475420),(1978,100065759666233),(1979,1121513418693992617),(1980,136901614297225),(1981,14698430626),(1982,544985588395606036),(1983,140203773452446),(1985,963885232645791938),(1986,229256563884123),(1987,1148547112495603902),(1988,1148544913472413879),(1989,14020363265613897629750),(1990,1761442),(1991,77380144857964063808143528),(1992,131407411994782),(1994,9408915964910835785879),(1995,113262516986039),(1996,9408668240539762811033),(1997,1148518521434792083),(1998,9408879922918737649830),(2001,1148531167496429742),(2002,14351828114618972332050),(2003,860287595661549730),(2005,9408897951063156121801),(2006,4612194984015260459076),(2007,210566678036572),(2008,631420149132809441467375648930),(2009,102815747006615),(2010,6288071919930440816244659912687672),(2011,572019282264367177),(2012,77077581330128137985908905),(2014,7600900822769125843102),(2015,572019281995685929),(2016,1139532216458059970),(2017,990912328102043799),(2018,138554169589859),(2019,1144046261109653599),(2020,138554573144173),(2022,25234964536),(2023,61151627494093708885569632131585990684),(2024,990912328102305951),(2025,129758144225455),(2026,1080980472223924305),(2027,8485997723747783204937),(2030,986394983572717723),(2032,14093884488297558556734),(2035,9372026982006338330733),(2036,208923316428892),(2037,139654084771951),(2038,594283158134536328401124917446),(2039,1657456615542866028),(2040,9298212972023134527609),(2041,13355938164705535516714),(2043,9298226470727456211100),(2044,7896062248644240433304),(2045,1153061707239121071),(2047,9187406393047214530718),(2048,122609372487854),(2049,113262516879511),(2050,71637046152936537535758494),(2051,127558852665510),(2054,195728774103108),(2055,25703686185),(2056,4464607518425329623081),(2058,837769594772381754),(2060,12544921005885680861252),(2062,71939609590682877617750162),(2065,779216205366214819),(2068,7220837434545272041214426063585308),(2071,103371644043211582743494740),(2072,103371643980144688172294198),(2074,127558852665547),(2075,103371791617131180762841143),(2076,616563962926336436769712840850),(2077,963872583362273338),(2078,1035930177400258623),(2079,1135023666812919866),(2080,106663500800151),(2081,900822188578897983),(2082,927842140230459543),(2083,208919692550236),(2087,16913170525),(2088,1148549312391266462),(2089,13208688504274579939426),(2091,207274854793308),(2092,12618608891987896352790),(2093,7748766872050261587590893558546460),(2095,1058450378587398298),(2096,12987543739375549136988),(2097,15385080012813586153514),(2098,1135039061720694877),(2100,93700237423229859704143944),(2101,579420018833514890744841470006),(2102,7969853728537095381128),(2104,1121523313560445097),(2105,886435798775245876927977603158),(2106,1139539913106489517),(2112,255041944849009797557095964695),(2116,101167352037399),(2117,1603350193397997645),(2118,1884259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea08ec97f1f45 0x71606b801702e2 0x2040e2897f1161 0x22cc01a803301ae) (w 0xcc37583ae8067 0x194422c833b006b 0x82446540818066 0x1a1442089d11c86)) (q (w 0x422c4c3871c838b 0x154c5ae82cd0596 0x26ac0e28a91125a 0x3f245cc81930cea) (w 0x21044e889fd0ca2 0x20fc51f884712ea 0x20434288490ff2 0x2422040c4590066))) (q (q (w 0x21044e880810ea2 0x20622c80330d0a 0x153c4c782170b65 0x1c4401387c7197a) (w 0x151442a82cb09b2 0x12a471285d1151a 0x104422c88fb1202 0x27f44e88815147e)) (q (w 0x1a340788841107e 0x240445e898104fe 0x18bc36d82df08b2 0x3784478419381ae) (w 0xe8c0b241c586ae 0x82638b874f04a2 0x8245f482cf0649 0x326c37b89470f1a)))) (q (q (q (w 0x29544bd885503e6 0x2abc20880ed038a 0x232c01e827f0a9e 0x255c4fe82df1f8a) (w 0x212c381883f147e 0x2adc34288411376 0x1b6c1828295002e 0x21044e880d70c5e)) (q (w 0x18a0e2c1930d0a 0x386c131896b00fe 0xd4437b87130e5e 0x27444dd8c4b0d62) (w 0x406423881f381da 0x2a4449688c51e26 0x26ec4ab8703038a 0x1a14420883f1096))) (q (q (w 0x35c31786db05be 0x116401980350326 0x64e4e88ab6806b 0x22fc484868d1082) (w 0xcc01a88f5121e 0x1164019833b08b2 0x1e1c02f81a8806b 0xba466a871d0e3e)) (q (w 0x255c42389751092 0x2a2c41f8a3f0a9e 0x274426a86b11896 0x21044dd8aef06a2) (w 0x33ec0f9827f0d12 0x64c62586b106ae 0x26ac26a8aef1516 0x255c423897513a2))))) (q (q (q (q (w 0x21243fc883f147e 0x21044dd884b0e06 0x12a445a827f0d12 0x231202fc5511732) (w 0x2b5402f88cb150a 0xd601a80330102 0x17e06c8305056d 0x17a01ac0351151)) (q (w 0x18d401e80d90e0e 0x372418086d90dd6 0x1164019801701ae 0xcc45a4035806a) (w 0x17c22c8ff080bf 0xce4598033006a 0xf201ac19b11e1 0x281c019405f802e))) (q (q (w 0x1c7c3c3863c8103 0x64e17082e9128e 0x5f42b486f308f9 0x21240c98c330a3e) (w 0x28fc054884112ae 0x6a613f8685107e 0x19820e2c7e51fa1 0x2fd419588990a66)) (q (w 0x163c0658be902e6 0x160c1b4839108fa 0x259c131816d00fe 0x66425488a3049e) (w 0x255c4238b6501ae 0x212c381883f147e 0x228a065c27f0d12 0x32c2be816d1866)))) (q (q (q (w 0x9fc344883f12ae 0x195c16f84651142 0x32e56a80330102 0x222c0088177034d) (w 0x3834467820d0a3a 0x236c05481a11896 0x6a4456417391ae 0x9fc07681730353)) (q (w 0x71408782df0b46 0x211c3dc8761000a 0x212c381883f147e 0xc2c34288411376) (w 0xcc06b8199002e 0x5ce25484590102 0x6241218175034d 0x147461b88890022))) (q (q (w 0x68462588bb041a 0x230c46388b90152 0x1ee451f870302e6 0x20fc42589bb0ec2) (w 0x11643428841108e 0x71408782df0332 0x1401980170616 0x32c1ca808101ae)) (q (w 0x4632b846515aa 0x2d342b583790a3d 0x17fc46888bd11f2 0x1a1442389750c72) (w 0x94c5ad40cb88b2 0x15345e381931296 0x212442088d70152 0x153c4ab884712ea)))))) (q (q (q (q (q (w 0x5ce342883f147e 0x20fc51f854f0351 0x1c420b9c68502e6 0x385c19685db027e) (w 0x52471441938486 0xa140c941a782fe 0x1c6c3ab870f034e 0x212c38189470e3e)) (q (w 0x26ec625810f118e 0x11c20c9c6851082 0x197c23690290002 0x2d944fe847301da) (w 0x153441f8a3f0152 0x312c2a1884712ea 0x1c0c2ed88411376 0x33c7ba40019096))) (q (q (w 0x5d4444800104f2 0xb8c4c381790422 0x150c45d816d0326 0x2a45af8bc7021e) (w 0x230c46388b9007a 0x17fc2d184a902e6 0x28fc4238975000a 0x2040658685107e)) (q (w 0x6640088639002e 0x2f52000c03301ae 0x5c12240119f46 0x4445640cb81ae) (w 0x3f0a067c0d7002e 0xee44524173896e 0x129c0b98ec705b2 0x3e6c13b800f0112)))) (q (q (q (w 0x11645af8bc702da 0xe5402f85ff0332 0x32c00280cf08ca 0x1a1442389750102) (w 0x35c00b80010022 0x400b8fa30066 0xe1c0f640019152 0x171c7938adb06d2)) (q (w 0x1b6c695819901d6 0x18fc06b808107ba 0x32e22c80330002 0x6241a8807d178d) (w 0x27f44c38ecb079a 0x212c381884712ea 0x1f642089bb1896 0x104403e85c9146d))) (q (q (w 0x1f631f86db05be 0x21bc00d8bc91c51 0x1f413c82871876 0x34ac84681a1114a) (w 0x22b442387b9000a 0x66431f86db0d0a 0x228c06b81991162 0x116406588a71152)) (q (w 0x601980810002 0x3804002c15b0329 0x162433683910b82 0x3e2a03ec6390b0e) (w 0x255c70f826109aa 0x1a24420883f13a2 0x2bba065cedd127a 0x26ec4ab870303e6))))) (q (q (q (q (w 0x210441f884b1516 0x40fc45c868d04fe 0x5b406540cf91be 0x1bac14c807d0afa) (w 0x18e436a82df08ca 0xcc00b80d717aa 0x1f622c80010102 0x22f453582c50a61)) (q (w 0x32e48081e911a2 0x1c3c6508b430cd5 0xba44a3871b0e22 0xd6435880a9019e) (w 0x29544e88a3f0ff2 0x150c420883f1092 0x22e401e868d021e 0x32ca067c8df207e))) (q (q (w 0x251c03f873f041e 0x3b4131817d02f6 0x153c12782e112ce 0x28fc38189c30152) (w 0x26ec4e8877512ae 0x1a24420883f1096 0x9fc53489c28153 0x2d2406580cf0152)) (q (w 0x18340c340a992a6 0x12a403e80a88197 0x20401985a3002e 0x1b6203ec4590002) (w 0x3e8c054c6db1b56 0x5c019807d0002 0x19c451b407d81ae 0x204019800100fa)))) (q (q (q (w 0x233a000c45f1166 0xce46c88db0336 0x225203ec7b901b5 0x1baa040c8e91b62) (w 0x36fc2f840cf8c6a 0x23d446888bd17b2 0x30241ac83d281b7 0x21fc44085450b96)) (q (w 0x22a2075c24f10f2 0x1a6c13c80eb1572 0x6d47e840ed872e 0x13040b9c6b90d7a) (w 0x159445188a101da 0x36c1d3810f16de 0x284c2328391194e 0x117c18485730d32))) (q (q (w 0x28c5c48639132e 0xda406b86dd0db2 0x36e22c8001013a 0x35c36e8a1300bd) (w 0x17e22c80010146 0x23f47ea88131c69 0x8fc237417991f6 0x259c3be89bb02f7)) (q (w 0x1a5c2bf816d1142 0x325413c82910166 0x3b7410584e500d6 0xcc01081210256) (w 0x36c4c888a7013a 0x17fc2338465001e 0x1b6402f830916de 0x35c5c486390dba))))))) (q (q (q (q (q (q (w 0x3cdc22c80010146 0x13042718fc108a2 0x119c007899102e6 0x284c36c8b6f08ca) (w 0x35c5c486390dba 0x36c22c80010146 0x1b6a019c45f00be 0x28c00b80d70bd2)) (q (w 0x233a02fc00108b2 0x1ae46d88df170a 0x12fc1b680fb01f9 0x13cc0f08e7c81b7) (w 0x1a4c010827301b6 0x18c480387190d22 0x119c01e800f0322 0xcc05180d708ca))) (q (q (w 0x5c02f830b0da2 0x36e22c8001013a 0x36c07dc58b14e5 0x116405180170da2) (w 0xf202fc05f0002 0x28c00b80d71426 0x17a06dc00108b2 0x274a02fc0db08be)) (q (w 0xe442bd86910d26 0x4ac23284672072 0x28c06b86db05be 0x17c01c803308b2) (w 0x37fa06dc0010dc2 0x3f245d188251bb2 0x23f47ea8b8281fb 0xd449641739202)))) (q (q (q (w 0x14647e4822d0ee2 0x41ac46340359f92 0x61e6d988b482fb 0x39f20c4c3430721) (w 0x3f240c341938aea 0x3c143be8c32830f 0x64c2bf816d0cf2 0xf1425f84f303c2)) (q (w 0xb8401a80fd0176 0x5cc03580a302fa 0x1ae2ff809d1f92 0x64456c869304dd) (w 0x5ce3d9890081fb 0x5f641284d51bfd 0x2ec25f83c51746 0x40fc8328173006a))) (q (q (w 0x40e407e806b0982 0x1194233800f0722 0x35c06d85ff0da2 0x116404e80a3002e) (w 0x1b847e4805f0072 0x3b6a01ac0330002 0x234445e824f0a8a 0x30ca035c90111f6)) (q (w 0x228c45080db9e0a 0x5ce33c877d01fb 0x22845738cf901b5 0x5b40b9903f116a) (w 0xcf416f83090afa 0xcc04e80d70db6 0x28c01a858b00be 0x257a06dc00108b2))))) (q (q (q (q (w 0x228a0b9c8df18b6 0x64e7e488b50546 0x4c401581071735 0x66601c8099076a) (w 0x19e40d0c8251949 0x2ec0cc8ce31162 0x17fc01a80d70326 0x17c23380db0da2)) (q (w 0x27401986e11f92 0x116482784590002 0x348c42b41938066 0x1bc45488b515ce) (w 0x64c56c8bbd06d2 0x162c06d86d11c52 0x116404e80a3006a 0x22c201ac0010066))) (q (q (w 0x38fc47840db830e 0x61e7e48fc51266 0x1194233903901b5 0xcc02f85ff0072) (w 0x35c01a86d50c5e 0x36e22c80010146 0x2e8c0bc903902f9 0x3f441e2846508ce)) (q (w 0x17fc01c80db0982 0x28c36a862f1f92 0x17c06b80350db2 0x1164000809d0066) (w 0x5cc07688a081b7 0x15944c88edd074e 0x1ac2c58ca718ae 0x3aa076c62f1f92)))) (q (q (q (w 0x1c0c0f188a1159a 0x2b9c42c885d16ca 0x159403580ed0eee 0x329c64483970bfe) (w 0x1a6c13c862f1f92 0x36c714904f0b16 0x1b6436a82df0612 0x27405180d7006a)) (q (w 0x17c087803308b2 0x28a01ac45f0002 0x17e22c809d12ee 0x56c2e085c9181d) (w 0x1a4c6c98021016e 0x38042bd858d0d22 0x3b5c18583910242 0x2f54232801700be))) (q (q (w 0xd431c86d5013a 0x116400080d70146 0x4014415405f8066 0x4418483dd17fe) (w 0x1dfc07e401197aa 0x1ac42b82d680d7 0x17042e4809d116a 0x5b47bd818502b6)) (q (w 0xb7c02f858b0afa 0xcc6dc801108ca 0x28c01a8bd50c72 0x404e801701ae) (w 0x1602000c45f08b2 0x191436a4011874e 0xce2ee8d82802f 0x2e1a01ac3010db1)))))) (q (q (q (q (q (w 0x215202fcb650876 0x1ae2e68aaf0976 0x225c44688031a21 0x35e6b58bc510ae) (w 0x36e4308a4f208d 0x9ec0bb875d1635 0x14dc1a4862c81d7 0x28fc3fc846f1bd6)) (q (w 0x210441f88491376 0x8e41718d0e81db 0x2fb4261891a81fb 0x130c27b80ec82e7) (w 0x11241de40ed8d0a 0x5ce0b9847082f3 0x14b20bec40d09d9 0x5e20c9c5270002))) (q (q (w 0x5e61ae803d0702 0xdf20ccce55115d 0x120423e8b910006 0x64a0d3c6f90f62) (w 0x16345be41a9825a 0x7162c6869a836b 0x24020f1c3ad0041 0x7a65f6891b0986)) (q (w 0x3a640f5819f0881 0x4f20cfc99f0cba 0x62c4d2413d8992 0x40e046810283db) (w 0x32420f9c5d91ce9 0x22da104c5930dc6 0x13ec460420d913e 0x84657c8878841f)))) (q (q (q (w 0x23c210bc2ed1181 0x20e4482422d86ae 0x319c6e09014848b 0xad40938da484f7) (w 0x151406e42998576 0xb5e64c88648547 0x141c54a8e711125 0xfcc74384fb0a0a)) (q (w 0x1a9c29d85410656 0x27443fc870309be 0xb66431886910d6 0x39b2185c2390655) (w 0x3d9447b42d785ae 0x22f443b890311a2 0x1c41988c4c8677 0x5bc1d08c9f06fe))) (q (q (w 0x1cdc3bf87b7014a 0x2bd219ec0130282 0x140452488650fc2 0x243c26389048687) (w 0x238441d877a86bb 0x233449d8911110a 0xc64364436d84f6 0x27448e437b8d56)) (q (w 0x8a6161822886ff 0xe0642889b710c1 0x13c205fc0bf0a75 0xb412543a38052) (w 0x93c1b643af889e 0x36ba1b6c8cd11c2 0x2d9457f83a10ad2 0x1fd43fb875f0f6e))))) (q (q (q (q (w 0x111400981410a82 0x446043b58486 0xee628084f7119a 0x1cbc03180450aa9) (w 0x7d407983f70dee 0x26ec6db86a708de 0x18542d543cd93a2 0x3cc42bf43d38792)) (q (w 0x3d9c3618db087bb 0x1ef43db8703104e 0xfde2228e8d193e 0x5f2227ce230d89) (w 0xebc7c7445193ea 0x93c46543af880e 0x11ba203ce1f11be 0x135449d4467845a))) (q (q (w 0x28e434f44739206 0x74c79a44a78d3a 0x2c3c73644b78052 0x12fe27b8afc897b) (w 0x142c5c044d98986 0x94429444e39bbe 0x1396132826704a6 0x2a9c432867f1cdd)) (q (w 0x2d5a276c1770d8e 0x253c35f44f189ea 0x13fe0fc81b889e7 0x15c2102c2050499) (w 0x107e516861d083e 0x15fa019c0330e21 0x2bc2281c30f068a 0x130c77c45199466)))) (q (q (q (w 0x1de44db8d888a3f 0xefa293c7f30fe2 0x28f423845299856 0x14be2228f6e8a5b) (w 0x22043d68aed06f9 0x32419a81410e82 0x12bc256853b082a 0x32842618aeb16ba)) (q (w 0x21fc57e88c4882b 0x15461ab88748a63 0x1b622a9c03b0625 0x155669586d7086e) (w 0x2e0a2b4ce4711f9 0x1b222b5c445098e 0x21422b8c6c5043a 0x3ee401e45738ee6))) (q (q (w 0x375a2d7c3070612 0x377a2d8c50b1482 0x35ea2e7cdd71352 0x5b455345d1898e) (w 0x6522eec5ff0afe 0xfc45c345e98b12 0x17846c786210d4e 0x251c37c87111042)) (q (w 0xe1c60d43f193a2 0x30dc0bb89ac8c43 0x349a311c8a1110e 0x2cca316c18b0b12) (w 0x16dc2bd463d899a 0x180e30189308b6f 0x16da233c4671201 0x408a2dbc4011e4a)))))))) (q (q (q (q (q (q (q (w 0x324a0b3c16709fe 0x2f6a27fc1bb006e 0x1b1a322c4c71a42 0xaea17ac61f05ea) (w 0x1741a5465783b6 0x36d4237835300c2 0xd2e27d8b3680bb 0x22aa1a9cc011149)) (q (w 0x19ae04e865f89f6 0x22da336cb551269 0xe6c23a466b8cd6 0x2cac056813b00c2) (w 0x1fdc39b8b1116ca 0x13f45c68b530fea 0x22ac45288af088a 0x228445688b110de))) (q (q (w 0x21bc5aa88a480c3 0x26ec3f980ad9162 0x310c7618d6100c2 0x1044321897f0c7e) (w 0x17fc1188305007a 0x19ac36a80350db2 0x13d404e84eb0982 0x3d846164061914e)) (q (w 0x28544c0813b8db2 0x4ee50a813a8737 0x21a423ac7f90159 0xe6c45b82ed0d92) (w 0xa3c03084c11d86 0x105423e466b838a 0x1fe42578211191a 0x218c43487e10ef2)))) (q (q (q (w 0x22dc4558a4710ca 0x29ca20ac09d052a 0x2dd425a8d59025e 0xef225ac58d0c72) (w 0x10a41c581ad14f2 0xf47ce8a130866 0x146a0d6c3050606 0x190c0c9812908d2)) (q (w 0x12d40d686d70db2 0xa3c33584a5082a 0x15942c681c50d32 0x229c030809d0982) (w 0x21bc57e88a8835b 0x22921c5c0610982 0x105645888ab0a3e 0x18404e838b1d86))) (q (q (w 0x2c64485438b914e 0x22946ad88a8896b 0x2f846b088ad1162 0x18426081ad0716) (w 0x2c1428c84b4835b 0x229c03084c1114a 0x241c29788e88717 0x2741c589131242)) (q (w 0x38dc450438b914e 0x1a6414784a48a33 0x14641c5858d038a 0x18420a41ad835a) (w 0x2740d688a71d86 0x22dc7d78a46835b 0x19bc6b08f4b1142 0x14667228e6c8717))))) (q (q (q (q (w 0x2742758a6f0359 0x19cc2268f5e8a37 0x147e2f386290d76 0x12b41f383c9088d) (w 0x64457870b0f9a 0x29429c83970a3e 0x1de439d87f5094a 0x1f7c3f387e1175a)) (q (w 0x1e46cc8141116e 0x130443788ab0686 0x2742758b8d0ca2 0x67428d88a11152) (w 0x6b41c585931e96 0x27426084eb00c2 0x324209878a80c3 0x38540d6cb5d0a6e))) (q (q (w 0x381a209c4af095a 0x282c25a451b8c12 0x184c4d48e68896b 0x12d625a88e48a3f) (w 0x22ac0a085270a75 0x2bc4476452f90de 0x248477c88e88a73 0x229467184028cd7)) (q (w 0x22dc27d85271632 0x1b7435b88b11156 0x130427580610dc6 0x176c0cf4061813a) (w 0x264c541899a833f 0x1f0c1e785cb06ce 0x12c20d86f50ed6 0x1de440a84af095a)))) (q (q (q (w 0x1ca4362815310c6 0x2c4450f8609144a 0x149e2a1835106b2 0x27b2338cc751bd9) (w 0x19d67af86e309ce 0x20e233cc2fd1a09 0x1a3623e848309ee 0x4002350c76513c9)) (q (w 0x1ade36a86d71752 0x17042e3840107c1 0x1bce230845f0803 0x171237bc63b1815) (w 0x30ca383c5c10862 0x1c12385c24f1556 0x22a4453850b099a 0x1c1645588b71142))) (q (q (w 0xca2a9c0390aa5 0x1e5c42b81cb09be 0x182c40d865a8067 0x387421a864c8397) (w 0x192326c00915b2 0x19605280a70082 0xc3a387cb2d15d9 0x3e0c50b430f801a)) (q (w 0x34045aa471d8722 0x1c962c68cb48e43 0x301c397c4370325 0x1d0636e86d90dae) (w 0x273a3a1c06f09c5 0x92c33b474f85be 0x1ae463b86ba8ea3 0x1d6609781928eaf)))))) (q (q (q (q (q (w 0xefc24880391e71 0x445b45298a52 0x22a462185010ebb 0x1dae5ce803c8ecb) (w 0x1aea3b6cebf1d7a 0x2bb20bec6bd02fa 0x9f4390477196ce 0x1c045aa47218282)) (q (w 0xf761ee857a8e03 0x3eb22a8c55110ed 0x224c44e889706ae 0x1dde44c888d111e) (w 0x1dee4528d11114d 0xa423c0c2431871 0x12447ca8f7f0116 0xe2437386cf0d3e))) (q (q (w 0x1e2e24b8cab0b16 0x22a4450850b160d 0x22dc43788ab1146 0x89403082d48f1b) (w 0x42c01684e7080a 0x2b6414842258dc6 0x1d5c0518e291322 0xd94251849d074e)) (q (w 0x89401782030cfa 0x1aec085869b0d32 0x29d2101c6e30d72 0x3b4425242259dba) (w 0xbce1798fe086cb 0x19f638e846907b9 0x19f4006834507b9 0xa4434c849b194e)))) (q (q (q (w 0x80c2f98bb512ca 0x2be233ec6e30d36 0x1c7627d835718f2 0x22dc45588a710de) (w 0x1ece24b879f914a 0xbfc13486330af9 0x19bc3d947bd856e 0x46008867a8f67)) (q (w 0x15fa3e1c3690afd 0x306c319813104d6 0x23e047800e84d7 0x15e40f0813102ba) (w 0xe9c33d8a770c66 0x1b5a0f0c26b0706 0x112c01e826b825e 0xe9e78d862f16de))) (q (q (w 0x1fe410887c308f9 0x1b3443288690fc2 0xb7c13480110bfe 0x149445b81e1094a) (w 0x130425283a7186a 0x5ac34c8107176a 0x1a6c33e87bd18ba 0x1ba44fd81010dc6)) (q (w 0x80c2f385f312ca 0x130433e8c5d0f66 0x80c2f98bb512ca 0x3c02008c6e30d32) (w 0x125c61a88b70a5e 0x1ba42608c5d0f3e 0x1a642f98bb512ca 0xa420f0c2030dc6))))) (q (q (q (q (w 0x1b8c34c869b0946 0x13042e481e11742 0x80c00885f3176a 0x14be602897e8897) (w 0x17245da84c11741 0x15fe00882030be6 0x1ffc1b486ef10a9 0x22bc4558c6116ae)) (q (w 0x228c33dc01d1152 0x17fc33388ad0cfb 0xc246ea86d709ea 0x13042e482911436) (w 0x27ec08089650dd2 0x1bbe2f985e71732 0xf40c986371311 0x15fc71e86ef0c6f))) (q (q (w 0x44225866f0a5e 0x46371869b0406 0x112e36b812f0da9 0x2b0c2d68a830489) (w 0x1d942bfcf2b206e 0x1f7c40c87ed1142 0x20cc39387290efa 0x112c2ff862f1732)) (q (w 0x1724337852f0c6e 0x3b7453782790982 0x184371869b0516 0x17cc4b28bb50022) (w 0x22da377c2030bce 0x1bbc3c6838b0cbe 0x4453780610516 0x259426086e30d36)))) (q (q (q (w 0x4610185f3176a 0x126c34d81e10521 0xe2a0f0c6e30d32 0x130445b81e10cbe) (w 0x1b8c10185f312ca 0x8847048f0083c3 0x444fd824b0446 0x1e32110c2030be6)) (q (w 0x8840308e3914de 0x2ed44b286e303c2 0x15520f0c2030be6 0x64c12580611c72) (w 0x1b5c36a844b0446 0x4433481e10cde 0x80c2f986e3176a 0x98c23d857e8023))) (q (q (w 0x1fb445488a10d1a 0x1d1c3c28729102e 0x78676e86810e8a 0x784110c4c31155) (w 0x22a457a88a083c3 0xb7c3dd8dd509ea 0x1d1c45185f103c2 0x2e6434087450f0a)) (q (w 0x18dc22585ff0c5e 0x437185551dba 0x70c54041e18cde 0x37412281510b56) (w 0x1e1456182a7054a 0x1a043858789102e 0x2c1c43741c38e52 0x70a1c5c8a91886))))))) (q (q (q (q (q (q (w 0xee45cb41c39dba 0x230c45f88bb06e6 0x228c17081c288f7 0x17fc3178b9908f6) (w 0x18dc0f0844b1ee2 0x1724000866f0aaa 0x80c35e82bf0bce 0x444f68e391dba)) (q (w 0x1b8c34d827914de 0xc3c17985f88387 0x1d1c0b688b701ba 0x1d1438588650f0a) (w 0x2eba06ec7290d02 0x37445141e18b42 0x4c40f08b9908f6 0x116c22e800f0132))) (q (q (w 0x11641048c350a4a 0x29bc76e810501fe 0xc342f3869b04f2 0x27b471c81c304f6) (w 0x27ec37180110d7a 0x8fc2b040998406 0xcec5cf88a481bb 0x592082cedd0146)) (q (w 0x12a419d80dd03ce 0x1d5439f874b008e 0xa940a882150302 0x228c1318261054e) (w 0x1e243c2896d1142 0x3b7439486810e4e 0x334c082856504f6 0xafc07185c90132)))) (q (q (q (w 0x1a6c13c8a6f033a 0x27b471c81c30bce 0x27ec37180110d7a 0xa8c58440478406) (w 0x21e204ccedd12ae 0x334c56781ef0a02 0x228404c87931146 0xafc0238497116e)) (q (w 0x1a6c13c8a6f0d32 0x38e40e1827b0bce 0x1b8c00886bd13da 0x3d1445140478406) (w 0x9e443580998e06 0x4166eb88a881bb 0x37436441819156 0xeba06ec6c1186a))) (q (q (w 0x3c6c3178b6f0762 0x70e5cc8545125e 0xebc2ff862f1fad 0x229478d824b0a5e) (w 0x116445b88a91886 0x12542f985e70386 0x1a642508291093a 0x11c371869b0406)) (q (w 0x78617388a28387 0x125425081c301ba 0x1af415f89ed08b2 0x1b8c34c869b0022) (w 0x374252869881bb 0x2e7c4c241c38dc6 0x334c452883310c6 0x17240e1828d1dba))))) (q (q (q (q (w 0x80c2f380dd13da 0x70e371869b0022 0xd5c80680991011 0x70c24d88a5114e) (w 0xafc4f685e70b92 0x1a6410180110d7a 0x374371869b04f2 0x129433788b68133)) (q (w 0x41a451d8fb48387 0x1df417088ad20e6 0x20cc23d8b3912ea 0x17fc3178b990e4e) (w 0x1b8c2aa86370896 0x126c14688b71dba 0x179c2e480990386 0x11c101801113da))) (q (q (w 0x1b8c34c869b04f2 0x130c33d409981ba 0x2e6445588a7115a 0x235c261867c8387) (w 0x2e640e188d111aa 0x17fc3338dd509ea 0xe9c31b844b0612 0x478d824b0a5e)) (q (w 0x17cc2f385c9116e 0xa4424b80dd13da 0x80c34c80990946 0x11c37180110d36) (w 0x3763608f008133 0x444f680470132 0x130c25e40118dc6 0x1b8c33a8a7c808f)))) (q (q (q (w 0x161422c80a28133 0x361445441c38022 0x16444528edd115a 0x22b20f7c0110b0a) (w 0x28fc1a980110b0a 0x16441ab846f0fa2 0x7bc4f684c10022 0x442c888a50dc6)) (q (w 0xdcc5f287e283df 0x23e445e902f02ee 0x7bc47a88e3111e 0x442c285910b26) (w 0x150c76e872683df 0x2ac4443420392ea 0x26410183730a86 0x2284008859303de))) (q (q (w 0x22a40088585115a 0x23a46d090688407 0x7bc04c8edd0406 0x442c885850b26) (w 0x22ac73688a083df 0x70c3bf8865116e 0x11a101c1ef0cde 0x228c04c88a706ae)) (q (w 0x221c45588a1138a 0x164445281c3116e 0x19bc10180110b26 0x442c288ad03de) (w 0x241c37e890883df 0x7bc27d88b68407 0x221a104c1c31156 0x28841cf89a10346)))))) (q (q (q (q (q (w 0x27f41b983570a86 0x1f8c4ba87b90fbe 0x142c45681a3951e 0x442c285931152) (w 0x8fe0e188ab116e 0x22dc43784c30e39 0x1b8c104823f1962 0x164445281c31156)) (q (w 0x164445242098022 0x4b45a8423f8022 0xd4146830104e2 0xa96170870a8547) (w 0x2e6445489cb1159 0x13d44c48a4b0bfe 0x442c281ef1dba 0x4746e542f38cde))) (q (q (w 0x68a08ecb5909ea 0x4742ff86d509ea 0x1d5a08ecf1b115a 0x179c31485bf07fe) (w 0x16143718b991cd6 0x22a20d1c1c30022 0x2ec43ab411d823a 0x68c08e430d8d76)) (q (w 0x16142c986e305e6 0x476337846b0022 0x18da179c23f0412 0x13d46e5897f060a) (w 0x1b8c17982a303de 0xa8e104866f0022 0x13d436b85ff1fad 0x1a7414880350602)))) (q (q (q (w 0x1b8c25281a31152 0x442c885850b26 0x8fc104866f08d6 0x82411f811d0546) (w 0x68e60888a4823b 0x229a04cc099114d 0x13dc0f74209823a 0x115c45481c31156)) (q (w 0x2db454741c38412 0x96400841ef86e6 0x37545cc84f08413 0x112c18485ff0c52) (w 0x1046a9425986e6 0x5041a680a7014a 0x288444380130506 0x25d439d886f06e6))) (q (q (w 0x2a3c3f187e70f72 0x18dc208897f09ea 0x70c637820904b2 0x161411f88a90dc6) (w 0x161445680110b26 0x228c08e88a70022 0x229a008c11d0132 0x4408e809988ae)) (q (w 0x30742198ada8023 0x2dd409781930aaa 0x3d7208ecd590c72 0x88405641c38792) (w 0x8fe36e839a8413 0x96676186dd116d 0x22c2151ca3316a9 0x3aac4c842f38ef6))))) (q (q (q (q (w 0x15aa187cf8d0b1a 0xc3219dc8b51f92 0xcec1a6c20b08a2 0x115c45588b1114a) (w 0x1b546dc85ff08be 0x1a742428aa90736 0x2854788830f0522 0x1a44243857a861f)) (q (w 0xe7e23a885a8677 0x25424843a7a08e 0xe9c4c08305071e 0x1b4c3708463116a) (w 0x117c22b86dd03d2 0xcee18786d10676 0x1176788838f15b5 0x3e3418786d10676))) (q (q (w 0x229c2f58186861f 0x61c06682bc830f 0x6e420781fb005e 0x265c12683e50bea) (w 0x1c6478e8bd50bfe 0x2df40b383630916 0x3e342c68991030a 0x34bc229801f08c2)) (q (w 0x1b7427581e90dc2 0xc3c09d845708be 0x2d94579853882cf 0x1a9c42b88590faa) (w 0x17fc3bb8fc9114e 0x22d40f486db17aa 0x148c367901c830f 0x6e623184610916)))) (q (q (q (w 0x1b7422b845f030d 0x34bc0dc81670dc2 0x124209dc30f0276 0xe4c72c80931d1e) (w 0x18fc74a416788c2 0x4ec36e86db02ce 0x59e36c86e108ae 0x2e9c0c3c63f20a1)) (q (w 0x1b840b38de5116a 0x115c36c86db0dba 0x12344de41678276 0x11840b385230a42) (w 0x75c379416788c6 0x1b3c74a81b99f1a 0x115c09d85230dba 0x30940d9829083af))) (q (q (w 0x75c36b86990d3a 0x1214291803d1afe 0x3a520d9c1671f1a 0x75e36e86e10c82) (w 0x221c43783b51149 0x22b40f4883b1162 0x171401683e083f7 0x56c0df8205049a)) (q (w 0x192c0fd84ff02ae 0x7c34a869103ae 0x22d20abc6e10dba 0x34b4603905f074e) (w 0x7a40ab8491012a 0x1b6436d86dd0dc2 0x11847c683930366 0x4ec22b845f08c6))))))))) (q (q (q (q (q (q (q (q (w 0x351c457409582ce 0x3b7445a904710a2 0x2e9c233415783d2 0x23c20b3c1e90faa) (w 0x6ce499888316aa 0x6fe0f487f50159 0x3e1c36e86e102ce 0x117c04a85210db2)) (q (w 0x17204ac13b08ae 0x229445a87210596 0x22c443788ab114e 0x59e3ea81e91142) (w 0x22d478c8b2d1b6d 0x7a445588a7015a 0x5240b381d78602 0x6fc37086dd05be))) (q (q (w 0x6fa0fdc6dd0dc2 0xb7c7c6814902ce 0x2540eb845708be 0x3c2a0b3c45f08ae) (w 0x365434e41bf8a42 0x55c45641d78d32 0x26040eb84851496 0x7ec0b381bf1e22)) (q (w 0x117c22b813b012a 0x1fc410441579f1a 0x22820b3cedd1612 0x150c0b341d7971a) (w 0x55c00888a7115a 0x4ee22b813b08be 0x22c4452819b115d 0x148436a85ff0132)))) (q (q (q (w 0x7ec09d89811d7e 0x117c0088f8d012a 0x82a09dc15708ae 0x1db41a6416788a2) (w 0x4409d83010337 0x115c04a81fb02ae 0x221a04acf8d08be 0x22c209dc86f0506)) (q (w 0x307a0fdc8af0f6a 0x172104c16b040e 0x1fcc3ea89d10d62 0x22d427d8af90fea) (w 0x22ac45388a5116e 0x52400881e910de 0x25422b8f8d08be 0x22dc27d8414861f))) (q (q (w 0x115c22f88ab114e 0x40a04ac30f012a 0x126c22b8463051a 0x333417684ec8207) (w 0xc3e2b28887116e 0xa340818a6d0041 0x2292081c0951f1a 0x3be216bc8ab05ae)) (q (w 0x83e16b88bb041e 0x231c29c8a051cd9 0x22dc110820f122e 0x117c36e81030ca2) (w 0x37a107c457114e 0xd5415e82d300aa 0x301c3258f3d0456 0xc0401a86d7086e))))) (q (q (q (q (w 0x14fc5a08af480ab 0x284c00b86e485af 0xa3c0e240178db2 0xd8e68c82128677) (w 0x15ea1c9c0111161 0x774780438d871a 0xf9622c8001074f 0x35321fbc35707ed)) (q (w 0x3edc48544159a1a 0x20ca228c8e51212 0x1054431845399a6 0x77445882e708be) (w 0x228c000801108b2 0x1056000845903ba 0x1d7420a8b7d1db9 0x40ee83e50b1a))) (q (q (w 0x3b921f2c4590146 0x214445489b70a02 0x40ee88b515ce 0x77622f83e50eba) (w 0x367a20ac6e70389 0x772231c4a1051e 0xee445f446788b2 0x21bc1a188a88773)) (q (w 0x22da23dc8b708eb 0x11ec450448585da 0x121e250892688f7 0x336a245c13f0a7d) (w 0x1c6c013899b09fa 0x9e3d187a70ece 0x3e3225ec4c3137d 0x169a275c38915b2)))) (q (q (q (w 0x297c7c644ed825e 0x2842278c28d011a 0x13fe2c583890bba 0x32ac50886dd0f15) (w 0x1b7434c452f8b16 0x64c21789948ac3 0x4742258303187e 0x15fe31c8d5916ea)) (q (w 0x8de35e84e9046d 0xb444b18bb50d71 0x131c1a545a1846e 0x1776250869e8697) (w 0x2422f5c001122d 0x246046828d0042 0x3be07780f70a75 0xdf22f8c05b1ac5))) (q (q (w 0x17ac7e345f38f52 0x29ca2f5c47909ee 0x2c22fac03d0c76 0x142c7ad41098212) (w 0x234410088768a17 0x233a100c90111ee 0x2bf445d46418fd2 0x21d2325c8e510ea)) (q (w 0x40c42408a8f00f2 0x50444145f98bf2 0x199e5e18abc8cbf 0x43213acc2f04e9) (w 0x121445046698242 0x19d626384be8cdf 0x2bb429f84c70cbd 0x243a33dc4f7088a)))))) (q (q (q (q (q (w 0x2afa33ec91b09ee 0x130c543468190be 0x148c29081b88d1b 0x126424845218922) (w 0xa0c1da46b1870a 0x25e0048096876b 0x37a004c00901bd 0xfc007400b8016)) (q (w 0x15e02b800e807f 0x3a028c051001d 0x164007405380a6 0x35606a800e80b3) (w 0x3392007c0d1001d 0x18e42df40d188b6 0x1b8e31c8a7281bf 0x3bb21e9c54b07a5))) (q (q (w 0x150c40546e58252 0x1c2e00887408ddf 0x17e20e5c5430395 0x1a8c57345f988f2) (w 0x5ce23581728e33 0x22aa02ac00100a9 0x13c4048471d8002 0x67e012819e8123)) (q (w 0x1b5a390c19101a1 0x7cc5c3473b8dba 0x2a5c6b983a50e36 0xf346da47418486) (w 0x373c29d43cd9376 0xbbc36347458a0e 0x363c82d474b8c22 0x2e1c3848f688eab)))) (q (q (q (w 0x3a223bbcb650e06 0x130c5c7477b87f2 0xd5c151846e8efb 0x1f54293846e8547) (w 0x13ec261851b10ca 0x129e14584a68a4f 0x1e2627b8afb1bd9 0x1e223c5c6e11c71)) (q (w 0x126c0484789898e 0x1e3638d81f28123 0x14fc7e786110272 0x1404289847d0426) (w 0x1e32289ca3f088a 0x38343e086630c22 0x141c18e478d888a 0x3a1c3528d86863b))) (q (q (w 0x90c0a087030f8a 0x4ac04b46a58506 0xbac09b832a8f27 0x1d662178758826f) (w 0x1faa08ecaa90239 0x144473f479f851a 0x28b430e8da88a23 0x4104092800a8f47)) (q (w 0x1ea409280088f53 0x93c1408d788f53 0x1ece50786128503 0x3e3228ac5151ccd) (w 0x13341e647b5927e 0x1ee658a8a56879b 0x19cc18484290079 0x35bc3178db913ae))))) (q (q (q (q (w 0x2eaa339c5850dc2 0x62c2c046338c66 0x128450147bb8b12 0x2a5414e8fa48f7b) (w 0x20cc25781130092 0x1de424080ef0a76 0x28fc3fc86ab03ea 0x210441f884913a2)) (q (w 0x9d2089c4f7098e 0x1b845138275837e 0x15c02980b4853b 0xb3426d89d48f87) (w 0x143403b848089b7 0x22dc3238b9480ef 0x2e644528b3b115a 0x31bc74585f70dc2))) (q (q (w 0x3b6a286c8a1051a 0x16a626386450b52 0x17de579885f1c0d 0x3e5c01e8fb31779) (w 0x34471981db0c62 0x163450e46319ad2 0xa960bb82a48c8f 0x152e457854b1c21)) (q (w 0x400a02ec4cd00b9 0x3bf437742318462 0x18341e847cd910e 0x2284782830e87a3) (w 0x27416c430f915a 0x229c0fb84d51146 0x22d424a81410d8e 0x1b04337801115be)))) (q (q (q (w 0xa4443788a11e0a 0xc3e360830e8fb3 0x221c45689a71141 0x22c44a286c68fcb) (w 0x19bc44387e50fb2 0x1b1a3ecc86f0d82 0x1f96360866f201e 0x21bc4528a9d1729)) (q (w 0x1f9e4508887115a 0x21740b189870eed 0x3d4435085d710b2 0x436e88ab116a) (w 0x22c41218fbf116e 0x5dc34f869d0b22 0x3c143f3849d0d43 0x2284456829110de))) (q (q (w 0x13644374777910e 0x28c45588a71142 0x125c35044d98eee 0x3c1444384d91152) (w 0x22b4148886f1142 0x44769840689b3 0x22c414e89570e06 0xed445b87d10fb6)) (q (w 0x22a4261804708de 0x13644528a9d06ae 0x22b40bb886f1e0a 0x22ac45388871142) (w 0x39b21dac7770146 0x37dc69942d985b2 0x22a41a18765116e 0x1a7c34d88a7092e))))))) (q (q (q (q (q (q (w 0x22da203c58b0fde 0x136643788a10686 0xb5e0a0844505ad 0x31a445588b109ee) (w 0x101c45284d90002 0x1c0226cc8a110de 0x1b7445a85d7098e 0x22c400088ab0d3a)) (q (w 0x97c7b346a198d2 0x1d7c38180a515fe 0x2b43fa87fd0e6e 0x1a8424a88a70986) (w 0x22ac45881410486 0x2294009800118d2 0x219212fc86f080e 0x15947368445067a))) (q (q (w 0xcf63078407114a 0x2fb4453814105b1 0x4456f88b5092a 0x21bc254833d1162) (w 0x97c45b87d90cde 0x221c78284d91152 0x342414883b51142 0xa441da84d91152)) (q (w 0x32ec4e788b084bf 0x156c6b981f285b3 0x22947ac88b10486 0x1bc42c0833106d6) (w 0x120c4a3871b06d2 0x28fc4ef87031776 0x20fc42589fd136e 0x5b410d8e771082)))) (q (q (q (w 0x5bc133867f04a6 0x1f942ff866f0c92 0x1e44598001116e 0x39da0b7c8a110de) (w 0x342c0b787851096 0x228478288871156 0x228a0b7c25f1166 0x2aa435b88af0502)) (q (w 0x86e31786df142a 0x22dc443900f1cd9 0x2284443821b0503 0x86e0b7825f1166) (w 0x22cc0b782811141 0x1324352433d84be 0x22c43c080ad1d0a 0x6621b5c86f0282))) (q (q (w 0x6940f8816d1c02 0x3a145c341998712 0x229a0d2cd871852 0x3cc26484571516) (w 0x1f141b58199034a 0x2d943b087f90e06 0xb8442388491096 0x273c4dc82eb05d2)) (q (w 0x22c4121833d0282 0x228478288870436 0x5bc12f88b310de 0x21244dc41998d46) (w 0x22a403c8dd30e8e 0x22cc43788a10332 0x36620ccc16f04be 0x2c020d2c83f147e))))) (q (q (q (q (w 0x229210dc4f5098e 0x52416c88a700ba 0x8f437b819508ae 0x2f544b982df007a) (w 0x221c73c88af0c72 0x28a443788a11e0a 0x1c0c42089d11376 0x694454821b1096)) (q (w 0x22d445088871cee 0x97c459816f0332 0x212c3818ed310de 0x22cc0cc88b51cee) (w 0x22da02ec88704be 0x26dc02e81999cda 0x221c0b78e77107e 0x17612f88b31142))) (q (q (w 0x19fc10d8bd31635 0x99c13282df090a 0x2a4457416f82ee 0x121436d85ff0622) (w 0x28418540a985be 0x8f42668db5069e 0x15bc58d84210132 0x3c4130867f04a2)) (q (w 0x26ec35181770152 0x1c442587031082 0x20fc4ab816f00ea 0x86c459884712ea) (w 0x1dc27240719166 0x1c445480791b1a 0x28fc4ab88b302ee 0x1d41f84071907e)))) (q (q (q (w 0x3974078823d04ce 0x19bc3f28c81083e 0x1c44558001116e 0x25d44db89570e06) (w 0x211c41f884b16ca 0x21bc7828e731082 0x17445688a102ee 0x1c6443825f1166)) (q (w 0x255c13380791981 0x5dc4378e73107e 0x221c000866f1142 0x97c45988a11e0a) (w 0x228203ac05d115a 0x1d3c45840a1a022 0x2c0427a897d0db6 0x17fc45988870986))) (q (q (w 0x1b5c1818c2e8153 0xda431140f18daa 0xdac249859b0a52 0x228c45480f10dbe) (w 0x28fc3fc89c51b32 0x21244258b6512ae 0x229c3458847107e 0x3c1405085ff0152)) (q (w 0x22b400e886f1142 0x221c12f88b300ba 0x1d44558071116a 0x22cc03a88ab0502) (w 0x374a038c8a104be 0x287a03ac4f718e2 0x3492050c51b1626 0x2a6288871b0c36)))))) (q (q (q (q (q (w 0x3d42078c66d11e5 0x171a0b7c7f313a2 0x3e5c358898b085e 0x2346438dc703b6) (w 0x6960008fea82ef 0x23aa10dc58b1c1d 0x278211ec8e90c02 0x2d12130cf51088a)) (q (w 0x22d445282678cce 0x20d445a42818486 0x86c45888870502 0xb667078fc90b1a) (w 0x23ac44b82611229 0x86c16c8929125a 0x6947078fc90b1a 0x1b741f2834c834b))) (q (q (w 0x21bc121870084c3 0x22944438efd1162 0x1cec180820b0982 0x6942ff821b0dba) (w 0x24840f7890a8437 0x163470741ef91da 0x3dbc47c421b8436 0xb662228913120e)) (q (w 0x15a448a877d1211 0xf9411e82d90c02 0x3dbc453423d834a 0x23da16cc8a5088a) (w 0x2454473889314f6 0x23d42e584bc85d7 0xb6447289091952 0x31bc11e858d05d6)))) (q (q (q (w 0x30bc10d8c651162 0x1b745c483e51cb6 0x86e2ff88b7034a 0x22846cc8b0b12d5) (w 0x97a11ec8ab10de 0xc9210dc21b0b1a 0x1fe43818b1913ce 0x90c5c3882d105e)) (q (w 0x12f44538cd104f2 0x15142e584450dba 0xb7c5c484f5110e 0x86c45785ff0e76) (w 0x1c740d288b70b1a 0x162c45288b1116e 0x86e2618538834b 0x69666481a51c1d))) (q (q (w 0x194c4d888571569 0x97e2808dfd0a76 0x1e5c0198137128d 0x86a019c2830486) (w 0x2fca09bc8570faa 0x2b216cc2df0ff2 0x39043f940ad9422 0x27c4578e0f015a)) (q (w 0x131c45881a50bfe 0x33bc1408886815b 0x21bc457884f0e4a 0x131c45885ff1c1e) (w 0x20d414040ad815a 0x383c67780ad1126 0x1734000828f0bfe 0x22dc45a88af1162))))) (q (q (q (q (w 0x158445b40ad9992 0x694664849b015a 0xe843b18afe815b 0x8fc24a82608503) (w 0x6947078feb0ac2 0x2d1459680f084c3 0x1b9c6558c9108e6 0x22c466488851276)) (q (w 0x2b44578e0f034a 0x21644cc40f184c2 0x6ca175c1e912da 0x1f543f988570d4e) (w 0x33bc0ab41b39376 0x17fc056826101e2 0xbcc45740ad9c1e 0x436e8fc905d6))) (q (q (w 0x1a6c34f84971fd6 0x2b60d280ad139a 0x1772078c4331711 0x5b41404157851a) (w 0xa0c2bd857d06d2 0x383c0d285ff0026 0x191c44388b1088a 0x1602130c5ff1c1e)) (q (w 0x1a6c01e82690866 0x1cec36e8307025e 0x3a943fb42819712 0x21ec441867b0b9a) (w 0x98443f886d10f2 0x405688b1088a 0x3fac14081570c8e 0x9862ff81a51c1e)))) (q (q (q (w 0x1c24165811b0385 0x1ab425784ad1a1e 0x1ff44e887790e06 0x1734263853b0fe6) (w 0x504121828309ee 0x223447388f10c0e 0x984475887511ca 0x17fc0ab86470502)) (q (w 0x2b470788b1034a 0x1aa0e1cfeb0002 0x11c42578ca10086 0x200c3ea87730ff2) (w 0x390c42b885110b6 0x223447388f109ee 0x1ae47588e311ca 0x2e1a130c5cd04cd))) (q (q (w 0x1de45b284ad0b4a 0x19f457687f30fee 0x90c130890f1236 0x1c3c7214261888a) (w 0x223c4488893113a 0x24b2130c1e904c2 0x1ac13088fb170a 0x3fac00088b103d2)) (q (w 0x383c05681c30c8e 0x6942ff82810bfe 0x21e2035cfeb1c1e 0x64a0e1c8e515ae) (w 0x2e2439d812f0762 0x2244231887884c3 0x2d943fc8b8716aa 0x17345a2885910b6)))))))) (q (q (q (q (q (q (w 0x2394487835d088a 0x5bc57642679212 0x445584c702df 0x11f2140c8b11fd6) (w 0x94c12887e1189e 0x2f6c2d4864510ae 0x239c2e682eb89ee 0x159414088eb1176)) (q (w 0x383c7f5806b0002 0x3fac13088b51162 0x17fc0d28e0f015a 0xa065c288f480d7) (w 0x23941ae890f04ce 0x3fac130800100d6 0x6944588e0f015a 0xa04487406b8bfe))) (q (q (w 0x13b439d426791ca 0x9847f542819712 0x69470780ad116a 0x320c5c842618bfe) (w 0x18143f0870308fe 0x22bc42b885d0c0e 0x3c640688bed208e 0x644087803f1bc6)) (q (w 0x3bc453983690706 0x96c2ff857b0afa 0x98445886db09ea 0x383c03585ff034a) (w 0x216402f843885e7 0x1a6c38c851d0da6 0x3d1c7e482690fde 0xc1c184803d070e)))) (q (q (q (w 0x1e7c00e82f30602 0x1ac70781a50bfe 0x22dc13088b10d46 0x17e664875d1992) (w 0x128c175837f06d9 0x3f9c3738c630d32 0x33240d2892f119a 0xe5c0568e0f0aca)) (q (w 0xbce13086a300d6 0xee44388d551689 0xbac43d4307918a 0xc2e2988afd0b9a) (w 0xb7c3038a9f0065 0x245443d824511ee 0x13d421184f70db6 0x15942ff83070616))) (q (q (w 0x383c0d2800117da 0x22c40358397015a 0x17c41d82f304c2 0x216c16c8a9e8067) (w 0x12fc48a8b4510ae 0x1e600080790282 0x383c01982910fdd 0x22ba019c05f00d6)) (q (w 0x1fac3fd88ab05d6 0x1ac13083970aca 0xbcc00080331c1e 0x9843518fc900be) (w 0x16bc8384033910e 0x1e613e807880bf 0xc1c18584f710f6 0x17fc3f78bed19c6))))) (q (q (q (q (w 0xe5c05685651162 0xcc02f800104c2 0x9160d28e0f00d6 0x17fc437883500f1) (w 0x91414788b10002 0x69470782610066 0x2304263830680f3 0x17c122828f00f2)) (q (w 0x383c45881a50002 0xcc130806b015a 0x2b44548cc9116e 0x1ae7cb82b48067) (w 0x1aa03cc1fb110d 0x10c41f040ad8df6 0x220d2c5c10b8a 0x1c1c0564245824e))) (q (q (w 0x116c06881db034a 0x50414180a4815b 0x98667a8856814b 0x1dc6e980fd2101) (w 0x1ff43f087031bd6 0x9847a842d98fea 0x14dc1f1847c84c3 0x85a175c46f0692)) (q (w 0x85e36286c70a16 0x692179c3811fd1 0x41141384307801a 0x86435c430b9d92) (w 0x16cc30381c88433 0x1dbc37a83331c6a 0xc462a287170e26 0xcf62a482551611)))) (q (q (q (w 0xd6a1a7c4fd0d19 0x198a1aec37d190a 0xf3a1b5c685136a 0x13e429b436d8666) (w 0xb144ea437f887a 0xe861d884ec8703 0x6521dac4f50965 0x151c41943e19d2e)) (q (w 0xfc61a4847687c7 0x160a203cdbb0a75 0x2aec429441f9f22 0x108e007802e8843) (w 0xa02239c4dd1891 0x22a2078c57b01e2 0x6147c684c7097e 0x21bc2c686390afa))) (q (q (w 0x2f6c2e480de8503 0x27443bc84ad078a 0x131c0a0853b0fe6 0x6147c682810772) (w 0x163431c86470afa 0x22d400088ab10de 0xa062c6863901e2 0x19f4480822d12d1)) (q (w 0x239a116c1e9121e 0x27443fa8b191ea2 0xee623e87df0fc2 0x11fe1ab84f711cd) (w 0x11fc237807d0fad 0x15ec1b480010772 0x5bc471407d8c72 0x99c000807d11ee)))))) (q (q (w 0x18e42bd8369045a 0x3c43f5800103d2 0x15f40c28f8d08c6 0x18e41478c691162) (w 0x294a03ec2810b1a 0x232a0b7c217013a 0xee4133422d9d5e 0x3341eb802e8503)) (q (w 0xa3e0ed81d301aa 0x275a23fc4c311e9 0x88e2c38a770446 0xb6a249c2511c15) (w 0x29b216dc96103b6 0x3c6c61744bd8512 0x1b547e98c2e897f 0x4cd8dae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(2,819750801170038951),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(8,16980582641),(10,812112847091835652280317968417),(11,1153061707843354811),(19,57495702826147462303524934391653818402),(25,136905305702511),(26,1153061707239088311),(31,13020446739),(35,572007186159927351),(38,15384809751750262292499),(39,534854781291855223646099546248),(40,106663500800149),(41,13020446869),(42,633902378470248627224138178743),(43,13020446871),(44,13020446875),(46,127005808197784),(47,77078208523943437877567657),(48,1121517817478733993),(50,693329840980671586912967008264),(51,89620667891861),(52,14228324501),(53,927844889882189994),(56,12215189656),(58,106398090113414984043274261),(59,1540281106178498585),(60,1080992564704698430),(62,1148554809949610153),(64,111229661807632082501746790),(66,10256777044239291965461),(67,873798943896707223),(71,873798943896756375),(72,75263565325835445680275609),(74,136903627702424),(75,963859941059395735),(76,1761364),(77,1004420376862851223),(78,136903896236219),(80,4685981958111075426342),(81,136904634491092),(82,1261030437330010120),(84,14353287334229856444462),(86,76171034557390202410066103),(95,12987561753774327054428),(101,1612350795918270511),(103,9482775010346799063247),(104,1745058),(106,873801142920011931),(107,4746579074049701650113707457028155),(109,6863008520379512373340),(110,12483625087),(111,1148547663124029642),(112,9335034398176925941915),(117,33249260510064489745686564),(118,70125113741322199256195157),(119,193520355221533),(120,9408979025202767528167),(122,807173478793334111298919129117),(124,126033911165968225795260436),(125,9187550532425754198174),(126,1441184319506030617),(129,136903627702455),(130,1720492713923272766),(132,66799940656189649328455816),(137,113945870675643468664725580),(142,1153061708111863994),(143,1053912139914076254),(155,14057499958035926966357),(157,11275534393),(158,1585318751988064281),(171,1121523864859762841),(179,633901773527709963193415270586),(180,8560118009301235474568),(183,115461603215632674245828718),(184,1148557009375445175),(185,1531362426401497108),(187,4766935774263393062232304699900057),(188,70125261608049452212535432),(189,186930399248469),(190,9445872496306011209884),(192,1720494918785294398),(195,140203773485214),(196,963883583579685063),(198,855784546259722390),(199,1148544911861473443),(201,122609909481630),(204,210023767302199),(205,5192928284428276682154301262872759),(207,911231467481445197567542747164),(208,1873589811547062380),(209,900776556497641522),(210,8707921668563799654570),(211,56826565858343750437265468673963048984),(212,122609909481623),(214,3925075450285259298399631540656125106509275154),(215,1049443179064270998),(216,65289669010055928265121957),(217,103070224362134158690844764),(218,136904701305001),(219,55617340003330373889319048),(220,1071985918360535198),(221,72544109294885952004866184),(222,616564264678144460515865600166),(223,1153061708514386127),(225,106393368233354411004117078),(226,1153058409308160169),(229,13578415989046484197455),(230,9445881516147971907742),(231,846779545894019226),(235,12215058489),(238,136904902926548),(240,12483289151),(241,128106460676233),(244,138553096568925),(246,1040449724912951465),(247,594280739987717618181516017702),(249,213312839983132),(251,17047027771),(253,1080992561952702505),(255,1153060605445644459),(256,623987674079257896191242256440),(257,70730646913569858668642342),(258,131957301584046),(259,12684951717),(260,140754468274341),(261,9445872508402115772602),(262,210023768047710),(263,9482766001496061968497),(264,12987471681780974321750),(265,15495837041198489124944),(267,14094294374692823228526),(268,1153060608600146107),(269,12544866943991743733845),(271,128452426897000134244384806),(272,14630494293),(273,77380661380308376802107567),(274,231462634209462),(276,216059135631419),(278,76169706153068382590246966),(280,131405465510039),(281,72846562137745039782396073),(283,1153060608600088764),(286,65893172468435096575606834),(287,9408979025202297626811),(290,981889733067243675),(291,72846340826355751168843929),(292,102262970982492),(300,9335174015815238623358),(302,124834799207891880714362903),(303,7139722655038467802887218910634009),(304,563012082741239844),(307,76170222797058265443958870),(309,1153061708313125023),(314,9445881516149850988718),(317,139650460467263),(320,41875103962420863322465317468653715526),(327,8670884048183659585691),(332,9372022453122037629098),(334,1148554810352132283),(335,130874115864363024458932279),(337,508957341132595225),(338,3800470664387001507881),(344,9372081014205542023228),(355,10773362440047520178213),(356,4612194985665601642526),(363,4169387546856986697753),(364,874016800933032817801094774809),(365,9298230999066229366940),(373,58492969240490099660547451086661410901),(377,72542412185398129994743900),(378,1720444883556589615),(379,210015244214303),(380,115463853326510728799469615),(381,93696436745360302324047897),(387,8707921668563799457955),(389,8523323608043005337753),(390,9445872506202018709690),(391,1080990366621302911),(392,492747644837724536366595159594154544300050),(395,1459212463790161989),(398,193522569969695),(401,13577312604386650169377),(404,139654890127590),(411,12027736557651680100423),(412,11437553315291949621270),(413,1153058409308037273),(414,27716444195),(415,4686036005155095937084),(417,69824827285529),(421,572025879535648859),(422,77380587588830132275151034),(423,193520154091551),(425,1540348733727498334),(426,1148521271623344298),(430,252565158334463871949644275778),(432,65289853509026811628535944),(433,314470926191638321759169151049),(434,4401812786409674590713741585858708),(435,4685981960860928294960),(437,544997684567212080),(438,12175328513094859710533),(440,4685936919366223913033),(445,115466435870718983905443873),(447,1585329197416144975),(448,563016480049291320),(453,981902376711970871),(454,1071984270166909123),(457,16980582512),(461,1153061707843297467),(462,572019281995948105),(463,1716003412846510172),(464,127558852796607),(465,1135028616763637933),(466,792315780285699283117016465452),(467,1144051209248342184),(469,127558852403371),(471,633898146676441609618545033384),(472,127558852796623),(474,1558368072724201498),(476,539802308031601508183255474246),(479,72544109439018734414512264),(486,1878069770197835800),(488,1765473183786131486),(489,13355929156956256428111),(494,8560329690579020873890),(496,529900603873446856936226357415),(497,27984945202),(498,139104932937947),(501,1558297154224234522),(504,990910679572709445),(506,193520355352645),(507,4685981948214262439961),(508,195719647174733),(512,8781708644858772078762),(513,193524247806044),(515,106397868842558641094066208),(521,263429277475483073656667602110322510208310028091490322),(522,76776087826070366322098345),(523,1765463286167887918),(524,210015244394575),(527,1058472919313989790),(528,1053911040402096184),(529,7527145383217088184475),(543,1585318751585804361),(544,2804103279580172009500),(549,140754603065503),(551,1032557449865676730022895304725),(552,72544183216984526496120917),(553,27986313266),(558,77077802691061419875950755),(561,1121523315103834265),(563,16712024283),(564,119861130461347),(566,487303126865555190616936877163705083854866),(569,186925366026317),(570,117657945759799),(573,139652339515544),(575,963886874731700310),(578,17046167607),(579,1121523864859648153),(581,193520355377181),(582,14966522007),(583,1148544913539522743),(585,218257487749171),(595,9372081033454244257961),(602,115763502629136401791942742),(603,1139541563380555949),(604,8633932013241286017178),(605,7220847336251717979489314869051410),(606,968374536541331609),(607,9445881516150388089015),(614,9445881514501993226455),(621,68727597367325),(623,208915598581789),(625,572017631923200022),(629,1044962121573015735),(631,14094393464882962882654),(632,1121523315238166681),(633,1139539913106489500),(639,5050891984594594748645059640877106),(641,1044962121505898662),(644,1540287703517159503),(646,9187564044874708885558),(647,1720444883556851791),(648,210015244476447),(649,69792847325104650539482879886604443676),(650,1720563082667417631),(651,8855473093253559672903),(652,4685896383670841171993),(655,4685954936513311203401),(656,77077802709076369751982230),(658,139652943790294),(659,4685981958111075426389),(660,4868352774344556582668953011290248),(662,4169387549606571221012),(663,77078208559972235836203176),(664,70728875746904060782674007),(677,8855491115354556260446),(678,1612349146651091011),(679,188022327271455),(680,954873082366435352),(681,139651869827254),(682,1153061706232447158),(688,1148557009912398040),(689,76775645036653097337471014),(693,4612194985665668800585),(696,210015244501039),(697,3121499),(703,77380661353286779440382120),(716,10201538617),(720,1153060608600088763),(723,1044962120968954014),(728,572007186294161470),(731,8744815164409612288203),(733,103366643802266),(734,15436030002),(743,572007186294095894),(744,68727597654076),(751,1657393389933281325),(754,752167665607172152),(756,72846377854951337586122914),(757,131948912304215),(760,6789090952340601839637),(761,14352026299393808851010),(762,8671014676764122529950),(763,38387564232380473401860137),(764,103371643980144692064665687),(765,138554371817629),(766,138554573168797),(769,9150665994297548857451),(777,1720444883825385559),(784,1085498367583838409),(786,38085258972482823352860702),(790,1085496718316200105),(792,8707921675711229157559),(793,72846340961476385917362334),(795,9408961006404600709278),(798,4612231013362035236920),(800,792342078296632650312870068284),(802,563009333358190666),(803,1121527164602605737),(805,64684910866750846041555016),(806,5152326321277102047362588482060451),(811,1058449279075770522),(815,138548666662945),(818,463924641648795689),(820,66497967581804913314971796),(821,72544035579927663752216661),(823,17047142463),(824,34155954856781406968406089),(825,9408961006406077309111),(826,562999987039297561),(828,1058448729051619482),(830,1135026967227105375),(832,1724940787072729161),(856,8191322756459869184150),(881,77077692015109374010048670),(882,9408920470160737034395),(884,15906611389),(886,213859441066002),(887,4169459615997909983273),(888,216058464321554),(889,1071985918360535210),(890,218257487577106),(892,224855362748446),(893,16913113277),(894,572015983461122086),(895,202866204311632),(897,3547457),(898,76774833289831970663014508),(899,129758144356522),(900,11806479187917081387033),(901,77078356174458872433131710),(902,3350793),(904,216059135492124),(905,217708402933788),(906,220457316237342),(907,222656205258780),(909,213860246470686),(910,2089050),(911,217708537167902),(912,127007888695463),(913,130870278536229392593797158),(914,1121523315238051993),(915,28454961202),(916,28253634610),(918,3219733),(919,131406606549150),(920,3350805),(921,1040479),(923,3449113),(924,3514649),(925,1148557009912447166),(926,3186971),(927,3219739),(928,61150978456977323907737712248190500905),(929,680113370104029271),(930,1720568580225597471),(933,210015244656687),(934,3252517),(936,596759038729728515202618851496),(937,3186983),(938,69293758047160790948467864244087668764),(939,9445872506202018709708),(940,122609909457087),(941,13355951675504417628234),(943,3449129),(944,3481897),(946,1753183),(947,3186987),(948,3219755),(949,9445881501855595815086),(950,1153061708111732919),(952,34156213102190689623023657),(953,3383643),(954,3416379),(956,3416411),(957,1603347994374742093),(958,4169428081453596057673),(959,3449143),(961,1121528811856781465),(963,3219787),(964,4612149939222625198112),(965,1148554810351870121),(966,911162256478128130017686962204),(968,34156139324222143325405216),(969,963875334557728919),(972,3023169),(974,66524614721561),(975,1121523314298642585),(976,1603340847884378153),(977,14094924830806597451855),(978,3252549),(980,119857237680279),(982,3252551),(983,14094370921041806483550),(985,572023680311025751),(986,1044962121572991145),(987,3449161),(988,1400689308939542583),(989,8892402627246200119465),(990,9445854494553160720537),(991,3187019),(992,911158025127079014373318180892),(993,7969867239336178819208),(994,1441184869328953369),(998,72544183009771113740558391),(1001,66526628192329),(1002,3449173),(1006,3468379733113864380441),(1008,3449175),(1020,3514721),(1024,544994935116857380),(1025,3449189),(1026,441403346721996836),(1031,1715931938080702502),(1032,17047396447),(1034,3416427),(1036,3481963),(1038,136901613240344),(1039,33854018603831621241389086),(1044,3023201),(1049,27985199154),(1051,131956228104398),(1053,100066833662009),(1057,4464621024278825476152),(1062,4686017981958144327735),(1065,563016481123041336),(1066,195720318378052),(1072,1720477324451766366),(1081,886461786363329532461824016431),(1180,1144050659156230239),(1184,66527030607922),(1185,871611341558249403838341152840),(1187,215509513912350),(1188,2877989338365145890834),(1189,31132717844420014532444178),(1191,139104127639708),(1192,34156213174254881469030473),(1194,2941049),(1195,3383607),(1196,76171477256712379035877500),(1197,2804202360970796040210),(1201,1139541013624758459),(1206,3481957),(1207,59380205125682),(1208,1603340847549161539),(1209,1148548761293119647),(1210,3481959),(1214,1148557009375576286),(1215,1148557009375445199),(1216,140201558532283),(1217,140754468577483),(1219,1914091971288031279),(1220,1148554810352320734),(1221,16040845503),(1222,563010433741979690),(1224,1121523314097201315),(1225,1630365194897940522),(1230,9298217480572712231082),(1233,3383655),(1239,544996034964029478),(1240,127242910916704578211946521),(1241,208915598630972),(1243,3383679),(1245,3416405),(1248,6863008520379243937848),(1251,27918278712),(1252,210015244476478),(1256,3416445),(1258,563016480049299512),(1259,1153061708514517182),(1260,208915598639163),(1261,1697985717815205982),(1262,616564567426117206536262721685),(1263,227057674674255),(1265,186923084324937),(1268,1720568580225597519),(1269,210015244378174),(1272,544968544220545055),(1273,3449209),(1274,131957302050973),(1275,8523395679932774949014),(1276,1153058409979502793),(1278,3416421),(1279,572023680512278584),(1280,544987237797380152),(1281,1153058409979633880),(1284,113262516822174),(1286,4685981958111276793929),(1287,3137657),(1289,1153061707843354831),(1292,210015244443710),(1293,1148521271623344282),(1297,196819964190790),(1298,1612358493171146822),(1300,1148544913472184495),(1301,15680813455221985034440),(1304,208915598811228),(1306,1585329197550215200),(1311,3383639),(1313,69824827408446),(1314,572013783363952702),(1315,210015244501047),(1316,210015244443703),(1317,1148554810352296158),(1318,1121523864993988761),(1320,572025879401291831),(1321,1720477324451766382),(1326,1585317652476911648),(1328,130857387474983),(1329,1085495069049020623),(1330,69827109306430),(1331,3407993),(1333,954863182198333499),(1337,8781695141206379839646),(1340,121510263562434),(1342,1153060609002741948),(1343,32342123319906909152313362),(1345,104576031423286146071224363),(1348,1058472919582498986),(1349,544986138151419924),(1350,208915598762076),(1351,1540287703718486089),(1353,68727597834325),(1354,213310356422684),(1357,1441182670104338464),(1360,1441185969377484837),(1361,351322555464122401),(1362,195720653922372),(1364,1153061708111864023),(1366,208915598762044),(1369,139104060145757),(1373,15704498285),(1374,1657386792527667248),(1375,1657386792662171721),(1378,616563659809352239834249511062),(1379,1720444884228071511),(1380,572015983460925502),(1383,11806488197316097802265),(1384,1148557009375559868),(1385,210015244476475),(1389,1071983718196240547),(1392,1121496923871953046),(1393,140754602934383),(1394,8560226109437798056007),(1397,1585317102452645968),(1398,12987016785233059700809),(1400,186923151433801),(1401,1657386792662171689),(1403,544992186069606473),(1404,193520355475481),(1406,423388948346626073),(1408,66526762467353),(1409,3468402264857574449222),(1412,27716763698),(1414,1612349146650828835),(1416,3449191),(1419,4685896363877215911974),(1420,1585329197550370889),(1422,1121523864994128056),(1423,1720444884228038750),(1424,69827109437531),(1425,572025880273674325),(1426,140754602672239),(1427,188023938146383),(1428,1558330689530331227),(1429,1612350796187099206),(1431,563001636642324512),(1432,572023680713678942),(1433,563016481123303480),(1434,64080447893893137946099796),(1437,139653682085999),(1439,563016481458847800),(1443,235851418828832),(1445,1040432681274646678),(1447,206716306710561),(1456,210015244632123),(1457,1144046262788341919),(1458,3481969),(1461,1744986),(1463,1148557009375518942),(1465,1657386792662163497),(1466,1153061708111864030),(1468,1657393389933281360),(1471,210569832153175),(1473,4612194985665668808784),(1474,563012082002993225),(1475,1657386792527724585),(1476,1148557009912447198),(1477,33852911673072115048087580),(1478,10201014327),(1480,23576045938027306682605586),(1482,1744982),(1484,15705358435),(1488,1035944475950415964),(1490,9445854489053589078169),(1491,8855491124151455383677),(1492,1153061708514156719),(1494,1148554810352271576),(1497,1585455091161882656),(1498,139103053717676),(1499,1076469725167837367),(1502,1040435979809480854),(1503,633900564601858811819560599704),(1504,1071985916682657955),(1505,3121521),(1506,4612194985665668538409),(1509,1058450378654703779),(1511,1720444883825385566),(1512,1720444883825385563),(1514,1148547113099706558),(1515,1153058408100339881),(1517,208915598770267),(1518,155585995964444),(1519,855787295844130979),(1521,1153058408100077721),(1523,1053958868621434964),(1525,3121495),(1528,1540300897656692806),(1530,11437481256048577101871),(1531,1067481766225600674),(1532,1071986469458534605),(1533,1139539911093215405),(1534,995399983871516829),(1539,1080995317913796767),(1540,441403346721996850),(1542,1148549312391143611),(1544,463921344858890290),(1546,1711499815500619836),(1547,210015244501051),(1548,111230030598389572188110872),(1549,1085498367583789254),(1552,8892402629444485013660),(1555,111232981829712046639652901),(1557,8560293671679284551816),(1559,140202699579566),(1560,1117012562744901725),(1562,139652608213087),(1563,100066833408057),(1565,11275280441),(1566,32039412254177979615526942),(1568,7017946483096804039786753329315858),(1570,27985240114),(1571,202317723713613),(1575,3763473600595984924690),(1576,140754468700269),(1577,188572553052192),(1578,911158025127079014371506241564),(1580,153387106943006),(1582,1153058409375260825),(1583,193520355352608),(1584,8376907545761727842981900853141563),(1585,1153058409308397769),(1586,1153058407294886041),(1588,1148554810352263352),(1589,27505866598602031528951835),(1590,1153058408301519001),(1591,1153058408100192409),(1597,1058448727910678691),(1598,111230030895653536008077418),(1599,1657386792661942313),(1601,1441214007192395801),(1603,968378385838825625),(1605,1585318751988457545),(1606,1540282755445907475),(1607,31132717844412317951049746),(1608,1153058409375523029),(1611,115465402853033813605998624),(1613,216060276678700),(1614,1085496718383702214),(1616,193520355418141),(1619,1153058409308299417),(1621,1153058409308414153),(1623,1040449724778659998),(1624,1153058408234410137),(1626,1121523864993865881),(1627,188025011888150),(1631,1245217),(1633,1878052727767515162),(1634,11806425144722022850592),(1637,126452360945775),(1638,131956831412335),(1639,1657386792662171695),(1640,1153058408100200601),(1641,1917027),(1644,114912791191752),(1645,1558297154224087069),(1647,1585329197550215197),(1648,1585329197550370893),(1649,136902687924377),(1651,28253675570),(1652,2892123),(1653,229255355883570),(1654,14462634706242028232770),(1655,1121527164602867913),(1657,7969822189045649948808),(1659,13577704450542265024620),(1662,1540282755446284355),(1667,1612349146650714147),(1668,1761370),(1671,1441185968840581145),(1674,1035896641356005444),(1675,572019282264440900),(1676,1896072074280755273),(1677,117661368910023),(1679,15704399981),(1685,113812272791734),(1690,1711487719396319340),(1691,66527702081572),(1692,4464621031974131662896),(1693,4464621033075992297528),(1694,7896062248093343768728),(1695,4706088545755149215797724698714265),(1696,11806344093673095364656),(1698,70126184012817579273388168),(1700,14966595740),(1701,14351972229807048187922),(1703,3136257265096450080786),(1704,1121514518205628585),(1707,1585377027581263964),(1708,1153061708111863998),(1710,10920981429183024775204),(1711,1585399023652290652),(1712,1153058408234295449),(1714,1085496718316462281),(1715,1441211808303480877),(1716,1062978720179380399),(1721,1441185969377509405),(1726,932356736383549611),(1728,563016481055932472),(1731,4575134837390646280220),(1736,140203236450487),(1737,616566079247609626062098907298),(1740,1540281106178695193),(1742,15533946492997753020471),(1746,1144045709810909342),(1747,8707921675158453280930),(1752,1657386792661884969),(1755,1711436583985127484),(1756,1148554810352263390),(1761,1715904446598553625),(1762,4612172441276031369264),(1763,8486331036854419472534),(1764,1148548761762881719),(1766,131954214576300),(1768,1085497268340744399),(1769,188022595969046),(1771,1720444882751512638),(1773,1153061708312830135),(1777,1053964920901877919),(1779,1333096279047479334),(1780,104465886920727),(1781,188022595969094),(1782,1540287703517159497),(1783,117658147291287),(1784,25502392365),(1786,1333157302681051177),(1787,4612109404626821242905),(1788,2804202359321729925138),(1790,1585336893997506640),(1792,1148547113099509926),(1793,131954080358574),(1794,8121049138),(1795,1720444884026613847),(1796,995399983804268701),(1798,4169315483214023999516),(1799,131957100691567),(1801,8855473087211212554408),(1804,544997684500004920),(1808,572023680042491989),(1812,1794210),(1813,14094393462682865885246),(1815,945889565199456730109604069442),(1816,9408681751889541669027),(1817,1062978718233223331),(1818,1630365194897940554),(1819,1153058407294886057),(1820,1153058409979240617),(1821,23576045938032805247467550),(1822,1148554810352017561),(1828,227055258755142),(1829,563012082405703748),(1830,25502392397),(1832,792358097817810361451045961784),(1833,945824577541351404649922805790),(1835,792354169325653168489388015672),(1836,131405465313438),(1839,7047228253789777281062),(1840,855786744746107034),(1842,1121523865061089433),(1845,1153060609002922204),(1846,210015244476471),(1852,208915598762075),(1853,210015244632155),(1854,774712605671735459),(1856,25636626463),(1857,4685968444563615367218),(1864,4685981958111276548134),(1865,1914122208193396844),(1868,195720317820963),(1869,9482775010346799063271),(1870,855785096552456355),(1871,229254349103172),(1872,1071986469458370723),(1875,563016481123246136),(1876,1148520721666203814),(1880,7261682063566814304858785549402167),(1881,1080994766009639021),(1882,70125667485961969869537416),(1885,8855513644349823500479),(1888,4169315483214024024092),(1890,1121499123834806441),(1893,195720318345284),(1894,1148554810351870127),(1895,16107151469),(1897,1441254147555000445),(1898,108207494967681382668419178),(1899,860289795624386711),(1900,8855473085561676562557),(1901,563009333626634290),(1902,12483739699),(1905,616566079173746092972782928038),(1906,210019204194398),(1907,8376949636931952490052127688450078),(1908,70730646904592900950057044),(1909,138554371448988),(1912,1071984270166646959),(1914,7342868654175400082033177663463522),(1916,508958441114083401),(1918,16108044397),(1919,139654084739197),(1920,17047175336),(1921,76473265944734366996922555),(1922,11274756151),(1923,111230030895670032574824550),(1928,140201558532279),(1931,104575551798932478599061555),(1932,12483272765),(1935,963877533245440151),(1936,1121515067961434281),(1937,954863186761908281),(1938,119860459299015),(1942,209463139803209),(1945,1134973634134900792),(1946,1139541563380416668),(1947,75264155603631956639121576),(1949,16644489273),(1951,1121514518205505689),(1956,132507192090782),(1958,1148544912465576102),(1959,9445881522748665798843),(1960,208915598811227),(1961,1148557009375371451),(1962,1148518522038804630),(1963,208922913775708),(1967,139101912670395),(1971,1441214007326613529),(1973,1148544913472151727),(1975,409875400551432265),(1976,1148554810352115913),(1977,235855445475420),(1979,1121513418693992617),(1980,136901614297225),(1982,544985588395606036),(1983,140203773452446),(1986,229256563884123),(1988,1148544913472413879),(1990,1761442),(1991,77380144857964063808143528),(1992,131407411994782),(1995,113262516986039),(1996,9408668240539762811033),(2003,860287595661549730),(2005,9408897951063156121801),(2008,631420149132809441467375648930),(2009,102815747006615),(2014,7600900822769125843102),(2018,138554169589859),(2020,138554573144173),(2022,25234964536),(2023,61151627494093708885569632131585990684),(2025,129758144225455),(2030,986394983572717723),(2036,208923316428892),(2038,594283158134536328401124917446),(2039,1657456615542866028),(2041,13355938164705535516714),(2043,9298226470727456211100),(2044,7896062248644240433304),(2045,1153061707239121071),(2047,9187406393047214530718),(2051,127558852665510),(2071,103371644043211582743494740),(2074,127558852665547),(2077,963872583362273338),(2078,1035930177400258623),(2081,900822188578897983),(2083,208919692550236),(2089,13208688504274579939426),(2091,207274854793308),(2092,12618608891987896352790),(2095,1058450378587398298),(2096,12987543739375549136988),(2097,15385080012813586153514),(2102,7969853728537095381128),(2106,1139539913106489517),(2116,101167352037399),(2118,1884259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c26cc3890f69 0x139655d8bda89bb 0x13b646e8a0111a5 0x142e2e3842f0801) (w 0x237444d86651191 0x9cc3c9826e8a37 0x150c28d89228a3b 0xffc183451b9246)) (q (w 0x30dc1c045399c66 0xb1e163855e8703 0x151e00885431241 0xbaa2a4caed1149) (w 0x97424142eb8ff2 0x4e46a58a9484bb 0x448c4483827e 0x15a6486893909ee))) (q (q (w 0x397a2b7c60d199d 0x1606139827102da 0x24aa2cdcaad126d 0x292445445a98c06) (w 0x173633786c88b5f 0x22da2d4c0330b51 0x3b0455e45dd9dca 0x180e41387f5146a)) (q (w 0x231a302c243110d 0x220448589170cea 0x22dc263871c8c1b 0x140a1a1c34315fa) (w 0x140e06884570322 0x2282114c229128d 0x3fec36c438b8716 0x228230dc193007a)))) (q (q (q (w 0x1bfc55f447588ea 0x34f450d4623888a 0xb41d146498602 0xec31a87508747) (w 0x199e3408bd08ccb 0x4430d8ebb0895 0x3b52225c70b0dba 0x3184411461b8b96)) (q (w 0x19d64148abe8cdb 0x26241d784291f1d 0x17ac0f743af8dc2 0x29404280a683df) (w 0x4f2042c1410506 0x972052ccdb19d2 0x87a053c9a3147e 0x64a09ec15302aa))) (q (q (w 0x2a3a0aac03b006e 0xe846ac421f98a6 0x1b5c3ac85be84bb 0x97612e8b748743) (w 0x73409681291589 0x2cba0e6c3011d9a 0x1f8417545eb8282 0x215c42d82eb8faa)) (q (w 0x1a060ed8e7c8cf7 0x18c406885ef0322 0x1a3630789468d17 0x1a662eb82431b89) (w 0x105a34fcdc30d51 0x343c1658711043a 0xa0c57c869f0e12 0x1aec4fa817c8507))))) (q (q (q (q (w 0x31942ce8c5c882f 0x18bc1118f8e8d3f 0x48c05b42238b0e 0x48e61581a90326) (w 0x311c32e8027062d 0x9e300875b1fe6 0x73a028c00b00a1 0x2ed42708f5f01c2)) (q (w 0x5c61a40e189ce 0x3f462c8084839f 0x1c7445b40138026 0x3f628084f7010b) (w 0x12e2270c0ff0f51 0x1b6a280c037060a 0x2f1444346a182aa 0x1ab637089d68d4b))) (q (q (w 0x6fc29184890c65 0x18bc50186ad1312 0xeba244c6e10b0a 0xebe3178db902aa) (w 0xb663f8833d05b1 0x1004002c2270009 0x15f42bd83870706 0x33b21c3c0010c72)) (q (w 0x2c340e585238de2 0x18ce40688251446 0x100235bc4a31cc9 0x1ee419c46d58aa6) (w 0x71431686e68673 0x776051828b03ba 0x1bde2888571128d 0x133c23880e7095d)))) (q (q (q (w 0x218c3bc88650faa 0x1c062ff857a8dff 0x21a2384c0d5056d 0x113a175c86505d6) (w 0x2194237847106a2 0x113e3ef87e11376 0x1c3e04e81dd01b9 0x82a38cc6e71955)) (q (w 0x30423a3c59d023a 0x3b7445288a70986 0x130c151474f852a 0x22c443788a5114e) (w 0x1d6e06f8aba8eb3 0xe1a3aec585075d 0x1464450438780fa 0x135428cc4fb10de))) (q (q (w 0x327455d87048ec7 0x22ac2278bf106d2 0x135445480db013a 0x1c123b7c8b708d6) (w 0xbcc04e88b10bae 0x11ac26a87650ede 0xd2a179c58b116e 0x327445585ff1576)) (q (w 0xe2438c845f19de 0x162c45b86a305e6 0xf147198f8c85e7 0x1a9c7ab84ad0b92) (w 0x1b1443189d10ef2 0x43c4a3434b89f6 0xadc2dd87110626 0x7d415f80bb01d2)))))) (q (q (q (q (q (w 0x1a9c6db8e4d095e 0x135443189d10ef2 0x13ec06d85cd09f6 0xd2c30f861d09aa) (w 0x13ec26a88ad01b6 0x22dc23580a31156 0x28c3b188aa81b7 0x3a617988b708d6)) (q (w 0x22a206dc2f301b5 0x3a4251820d05d6 0x28c45584fb09aa 0x3bfc2c888b708d6) (w 0x5ea06dc0db05e6 0x3a626a88650faa 0x11ac355809d1e31 0x7d673688ba821f))) (q (q (w 0x1fcc42b837b0a75 0x7d457889bb0faa 0x3a445b84d509f6 0x22ac796810e83eb) (w 0x229426a80db03ea 0x3d4410d40db81b6 0x219443187d513a2 0x10c07380c8821f)) (q (w 0x22c427d8d5683eb 0x3544081420d9156 0x3fa2175c0db0516 0x2c7c45642f389aa) (w 0x28c45588b109f6 0x21444db88b708d6 0x83445b431385e6 0xc4c38c83a7041b)))) (q (q (q (w 0xbac179885b0ff2 0xbae26a846b0d46 0xbce037844f196d 0xc4e351828b0829) (w 0x39c0218ac70359 0x12bc10883f50666 0x1fe40b9846f095a 0x216c3ea89b70ee6)) (q (w 0xa54518885710a2 0x1c3c06e88ab1162 0xc4c35186e718ba 0x22dc06d82eb0eca) (w 0x69a073c46b09aa 0x1fe428a8b1904be 0x214442d89df0fc2 0x99c362857110ae))) (q (q (w 0x159412d88b11462 0x37404e88ab021e 0x36c35184d50626 0x162c175876508d6) (w 0x37677f80e7116e 0x27445181dd03ed 0x39e06d846b0d46 0x3a43fc86b70805)) (q (w 0x1354362810f90d2 0x43a0b9c8b709f6 0x43e45b84fb09aa 0x321c13882f31151) (w 0x13ec12d886f103a 0x27445468ee6834f 0x69c57c87f30fe2 0x22ac27d80dd0ca2))))) (q (q (q (q (w 0x36c26a88b701ce 0x1b2428882df0aca 0x13ec06e8585021e 0x36c45b80e71156) (w 0x22943c1886e834f 0x1f543fc8af115f2 0x1bda0eec85710b6 0x13ec0b9810f0c3a)) (q (w 0xdc437b410f916e 0x43c2c888a501d2 0x137c7268df10e22 0x135484688ad03ba) (w 0x22ac27d80dd01b6 0x36e0d388b701ce 0x2be4650804300c5 0x1dcc3fc8471095e))) (q (q (w 0x215c428885b0faa 0x1b840e6803481bb 0x135465f8b2e81cf 0x13e4009886e81d3) (w 0x1fe438180e9069e 0x215c42d885d0e6e 0x229478c84d5208e 0x2f41884013910e)) (q (w 0x13f42578a830186 0x225c7f982c9029a 0x392c0f58af3112a 0x1dcc221865d0aba) (w 0x2e0c4018b651032 0x2aec42b885910a2 0x13540198b991eae 0x36c37080011156)))) (q (q (q (w 0x14843678490817b 0x5dc4ee80b503c6 0x126c0468ce3017a 0x1b84458828d149a) (w 0x3e3205ac0db1962 0x2d404880bd897a 0x11ac5d3409188d6 0x2d606d876d092e)) (q (w 0x2d476681bf0ed5 0xe7c7f440b581b6 0x1b84048849709aa 0x1d6205ac0db016a) (w 0x24400088ab08d6 0x3b3c5ed410f81b6 0x1504141865c829b 0x50412185d708e6))) (q (q (w 0x22c426a886f110e 0x1f545b287f90e06 0x215c42c885b10ba 0x36c00088ab029a) (w 0x2440878f2102e7 0x4c451410f816a 0x1e2c5d680e70b22 0x11e404880b5021e)) (q (w 0x96c06d80011156 0x1d9463680e88027 0x4c06d86e11e32 0x4f2048c0db01ce) (w 0x7d41e7860705c6 0x1cf43df871b0dda 0xccc06e8e0d0e56 0xdfc1fa80e50222))))))) (q (q (q (q (q (q (w 0x2164597847108de 0x216c3fc88570faa 0x1dcc257804b095a 0x2c2426a8db710a2) (w 0x4c3b28db710a2 0x423406d80011156 0x3d4205ac0911162 0x12bc3b988b110a2)) (q (w 0xafc78c8a1b0176 0x1d9400088ab09aa 0x2d406d80130122 0x22c407390468123) (w 0x2bc43ea88571ea2 0x36c00088ab09aa 0x2d604884a3114a 0x38dc34d859102e5))) (q (q (w 0x2d42358091094a 0x7744ec40dd8026 0x13540b980e71146 0x36c00980b50eca) (w 0x286a06ec0dd0516 0x411c15f83011ff2 0x445584d51b6e 0x1a5406d8013016a)) (q (w 0x261a048c09101ba 0x12045c8887d0bae 0xdfc02181111362 0x12bc29d82111162) (w 0x1f843b987f908e2 0x2164428885b0faa 0x374370809110ae 0x13540098765016a)))) (q (q (q (w 0x96c06d80011156 0x162c02f8f368027 0x26c423e887506d2 0x1f5423783490fc2) (w 0x36c42b8013088a 0x84429b843b0a76 0x135442d87f90eca 0x1e2c11184a480bf)) (q (w 0x22c43708585175a 0x10ec00980db00be 0x1d9442d87f90a6e 0x19ca02fc4d508d6) (w 0x22aa048c6a70b92 0x17c0488001029a 0x17e26a80db0026 0x18e45ea845d1f19))) (q (q (w 0x4c7c4805e8123 0x36c02f848f01b6 0x1b6c06d405f8026 0xc2407d88a4816b) (w 0x13c43b284d51632 0x36c37088b10026 0x2aec67b40dd80be 0x216c3fc80dc81cb)) (q (w 0x3dac26a86e11fd2 0x284c06d80b50026 0x4c06d80b51e22 0x190c788830a816b) (w 0x17c14680db016a 0x15d47cc40b58026 0xa34367872f18ba 0x2d436b80dd89e2))))) (q (q (q (q (w 0x3a606d801300be 0x14ec02d81330171 0x216c3ea87f908e2 0x3acc3488d3510ae) (w 0xc2c219842f0af6 0xa3400084d50042 0x1b8405a80dd0eca 0x11ac3cf80db01d2)) (q (w 0x191c009805f09e2 0x4c02f80b501ba 0xcc06b40b981b6 0x2aec63481c51162) (w 0x1b4c4518ba5023a 0xa3405a80b90602 0x4e06d801300be 0x2aa455d80330d49))) (q (q (w 0x4bc4518d2b0326 0x168c0d6405f9162 0x328402183e90066 0x11c42378cf7095e) (w 0x1f545b287730ff2 0x2164428885b066a 0x11ac69a864510ae 0x36c00088ab09aa)) (q (w 0x2d42e4875a816b 0xf421782670772 0x17c14a83030736 0x426a846b0d46) (w 0xcec653801301b6 0x17e458812f09ea 0x16145d6849b075d 0xcec65380db00be)))) (q (q (q (w 0x2d945ba80e480bf 0x2b8c26a8fe910b2 0xcec02f8db91162 0x39202fc0db194e) (w 0x2d60198f571786 0x175c67b40b98b1a 0xf6c0ed87c281af 0x195a06ec0df0b82)) (q (w 0x2dc7c687a905b6 0x3742fe8143009e 0x13e0008a29007a 0x228c1628af10c81) (w 0x21743ea8703009e 0x41b405c814d10ae 0x163434986910042 0x445584d50d46))) (q (q (w 0x22c436986d10026 0x13e06d805f0dc2 0x11a40ad838f0de5 0x42bd857d1f4e) (w 0x2aec2b588a481bb 0x11ac06e80b481cb 0x22c4368801309aa 0x13c06d805f0dc2)) (q (w 0x11ac3518280816b 0x32d43b2857b06d2 0x426a804f016a 0x17c37088b10da2) (w 0x11a47d3404f81b6 0x33bc67180b58afa 0x17c368804f0b16 0x4c06d800108d6)))))) (q (q (q (q (q (w 0x407288aa809f 0x17e328803301b6 0x142a06ec6a107c1 0x3741c68c2f0756) (w 0x2f542bd857d0762 0x402f807d0c72 0x17e06d804f0026 0x13d442d87f91aad)) (q (w 0x17c05c8bd5029a 0x36c00088ab09aa 0x22c202fc651009e 0x13c06d805f0d5a) (w 0x15f42348194809f 0x3d5a02fc0010d42 0xe1c26a88a90cf6 0x13c2c584a30026))) (q (q (w 0x14ba05cc76501b6 0x128c5d680b909ba 0x13e06d804f0b16 0x125c1c486e10a51) (w 0x33da05cc58b1956 0x216410d80dd96ca 0x135455d8f570366 0x1542072c0330d46)) (q (w 0xd3c3128cc50282 0x1c0c23780d706fe 0x21743ea8b650ff2 0x53442b885910b6) (w 0x20ec23584d5045a 0x53206bc5a30d46 0x22ac36080d7026e 0x2e424485650002)))) (q (q (q (w 0x36c009804f003a 0x4455848901ca 0x4c027801d0172 0x163426c40b981b6) (w 0x22ac244875881af 0x11ac06d80d70002 0x216a05cc0b9009e 0x1d9426a8f571ee6)) (q (w 0x36c03e804f0172 0x18e405a805e81af 0x12ec436405f8002 0x328402183f50a62) (w 0x11bc257821115f2 0x1f543b987f908e2 0x215c428885b1006 0x22ac26a805f1eae))) (q (q (w 0x1d9400980db0002 0x35c027846b0172 0x192c5c2860c8087 0x135402185850b16) (w 0x1d9400980db0002 0x22a2021c04f0172 0x21bc00988a11bee 0xf343ef404f8eca)) (q (w 0x22b471e88a51bda 0x36c00088ab1152 0x13c458809f0086 0x106c2a7871e809f) (w 0x1f846ce8987014e 0x215c42c88510c8a 0x22b48468f510bae 0x1d9402788a91142))))) (q (q (q (q (w 0x36c00088ab09aa 0x1912027c0430026 0x251c30084fd079e 0x1bc40e586330f8e) (w 0x94c1a88359000e 0x53c5888b65130e 0x21644e88edb1c96 0x2e142eb826110ae)) (q (w 0x68a02fc4d51ea2 0x1b8414e89f91dba 0x22b4846805f1162 0x445584d51142) (w 0x11e4021801301b6 0x2ea413a4013809e 0x155413586368087 0x2b9423e404f8dc2))) (q (q (w 0x17e29b82110876 0x76c053c2450575 0x10413140b59796 0x35e81a81888173) (w 0x76c5e586fb060d 0x359c5508d3681b7 0x20fc4db874481cb 0x12b2074c8490ff2)) (q (w 0xcb207dc3c70996 0x3c42087c325022a 0x18bc4eb87bb0866 0x398413b411196de) (w 0xab435d41159bc6 0x179c4bf842f0b86 0xc14181803d0c6a 0x4de1e98026825f)))) (q (q (q (w 0x3b7209ec593090d 0x39620a1c6df1e9e 0x17142e08b630862 0x155c2498b08829b) (w 0x4a408a417386a2 0xc0431a872f0352 0x5de27082b4822b 0x19e415a84e104ed)) (q (w 0x1ea20c4c22b045e 0x68e15a82bd05a6 0x69e2a187a30ea9 0xf41ea8d7d0845) (w 0x6ce0ec81d3051e 0x1ac0dfc4e10579 0x7365b28b7280d7 0x14aa0e9c1290a01))) (q (q (w 0x220eec43716c6 0x13a407041e381fe 0x21241908b4681c3 0x7ae22286851a72) (w 0x86e7c681db0e0d 0x18a436f812f0dad 0xaac0a886ec825f 0x176c09f848303e6)) (q (w 0x11405c41518bb2 0x88e3038cce8173 0x8b600088110139 0x22ac26180990ec9) (w 0x130c453422d845a 0x2bc1b0859c845f 0x334425084770ac2 0x445df86dd0022)))))))) (q (q (q (q (q (q (q (w 0x19c06840af8dba 0x21f43ee890680cf 0x2bc5eb8be30a96 0x102c1178457045a) (w 0xafc7af82df086a 0x1b6475d842b1142 0x1ae401a86bd002e 0x130436e8b890432)) (q (w 0x37443340af8022 0x57c0db80d081bb 0x6d41458b990aba 0x2194401801f01ba) (w 0x2d94019865d046a 0x381c454415f90ce 0x1420dbc033116e 0xd2415d8477048a))) (q (q (w 0x3bd468b81c105fe 0x118c2508b990b5a 0x444fa8033116e 0x57c22b8c350d6a) (w 0x37440a8b6518fa 0x115c0db886310ce 0x14600880330952 0x19c34883f11a2d)) (q (w 0xa2c45b801f02d2 0xf141a4840e80cf 0x118c5cc85ab1a2e 0x30d4701843b00ce) (w 0x115c7628c7d0cb6 0x219c06e881516ca 0x4401988b710c6 0x1afc1698f5f05a2)))) (q (q (q (w 0x19c22b81b680cf 0x22c4254801100a2 0x6d434540518022 0x219468c88a880cf) (w 0x333445288ad0d8a 0x12a40338457186a 0x2be05788b70022 0x15600886dd00a9)) (q (w 0xad20afc0e101a1 0x3ddc44b40a7814e 0x16b44948af318fa 0x1afc2e480a70382) (w 0x29e008803307ca 0xa3472b89930725 0xab413782790516 0x1c0c01981c102b6))) (q (q (w 0x34405382bf10d6 0x20544338b6502be 0x4445b84ef10c6 0x2e641f28055186a) (w 0x1f54261817a82bf 0x22ac2288e0710ca 0x4c45a80110066 0x5ec278875882f7)) (q (w 0x4c45a80111156 0x162c275417b88d6 0x11bc1a4805e845b 0x21a43ea87e10ff2) (w 0x17e2618e0710ca 0xcc00e82359152 0x97e00988b50022 0x98e03784e31151))))) (q (q (q (q (w 0x30d412f828b1696 0x5ec3cf858b045a 0x22d400880331156 0x149c108417b8026) (w 0xa2c6718597163a 0x97e45b84c309f6 0x21a43fc88b1041a 0xcc45684c30d8a)) (q (w 0x22dc45584fb0022 0x2d9474c8136841b 0x9044018779102a 0x21944318867130e) (w 0x199c37e83671a2e 0x23ec47c8be7179e 0x22dc27d820d11fa 0x4de00880331156))) (q (q (w 0x229a106c50f0ded 0x9ae45a82678026 0x9d636e821900a9 0x130c4588e910cd5) (w 0x2b84138816d05be 0x12d2140c8ab0516 0xa0e2618e2b0b9e 0x283430484e311c9)) (q (w 0x7bc485428f8986 0x9bc0b6828f0a8e 0x130c335828305be 0xa0403780111156) (w 0xa2c7908103186a 0x229c04e88b70022 0x9ac03081b504ea 0x2fec126816883df)))) (q (q (q (w 0xa0405581bb04da 0x44762828b094a 0x7bc34888a7116e 0x27461a81370432) (w 0x9ac03081b504ea 0xf541d98f028157 0x3d7c70181690892 0x4320ddc6bf05a2)) (q (w 0x11c4257805b0176 0x6ec4a789630442 0x219443187d50ef2 0xbfc7158fff028a) (w 0x3b14145827105be 0x22ac45388b70022 0x4dc10c81ef0d22 0x6d413a809d186a))) (q (q (w 0x9ac0558ce300c2 0x241c3fc825e8443 0x38ac2e788691216 0xf5c047425f916e) (w 0xedc0dd8f03007a 0x5a47af89630766 0x3a745fd82b7049a 0xa2c455825f05be)) (q (w 0x1a4445380111d8a 0x9d409b821903de 0x1bc03081b5013a 0x2ac67182211bde) (w 0x380c0b4408f84d6 0x8140b440ab85a2 0x2ac27986bf0052 0x23c6a88cb5003e)))))) (q (q (q (q (q (w 0x4dc10c81ef0d22 0x4403081b504ea 0x2741458ec504d6 0x12440ee850a803f) (w 0x3e5c1aa826d070a 0x11840ed8c7b1796 0x17bc4b1816b1f1a 0x62413a864e811f)) (q (w 0x76c7508f970a72 0x23c008821b1f1a 0x8b4008801f013a 0x148a047c103092e) (w 0x12c511841b066a 0x1ca43bc84af095a 0x1b1443288631622 0x52445384c3115a))) (q (q (w 0x15445b84fb1f1a 0x8b404780331732 0x2744558103072e 0x1c8a047c4790022) (w 0x1c061894702ea 0xfb41e787c70f0e 0x2ae1218d0715e6 0x2ac09bc5271121)) (q (w 0xaea055cb11114e 0x17da0b4c70712c6 0x130423f86bf0b92 0x70415680ab095a) (w 0xb7c2d180bb02d2 0x229c09b86090822 0x17dc3df81f28157 0xfac267847f079e)))) (q (q (q (w 0x4dc05584af0966 0x2d9482c8609114e 0x22c420887e10ef2 0x2194431886710d6) (w 0xbfc17e8e2b007a 0x4400f85a305be 0x11a402b832f00de 0x1b7445b808f186a)) (q (w 0x65a09bc09d1156 0x2740d1826f03b2 0x1a7c78f4175803e 0x4400f82ff026e) (w 0x274047846900ae 0x86401c8836826f 0x3de43498f1f0776 0x4dc0ba828d0d2e))) (q (q (w 0x167402b83450682 0x23c2348011003e 0x7647044137813a 0x9dc6d38197129e) (w 0xddc05588b08347 0x22b4257821117e2 0x1f843bc8b650ff2 0x218c433886910d6)) (q (w 0x22dc61a8e2b10ca 0xbfc17e8301007a 0x86426081a305be 0x4dc6e3828d0d26) (w 0x27404788ab08d2 0x16fa055c011003e 0x4ac2ff82b712c6 0x22a46f78f1f09c6))))) (q (q (q (q (w 0x17b47f6413780de 0x3e4413685bf0616 0xd1c09b8089083e 0x43209bc057068a) (w 0xd1c25680590982 0xb4c22a8439078a 0x2fe401741a38056 0x218c3bc81a3129e)) (q (w 0x22a403481451bae 0xbfc50484b719e6 0x9c42ba857705be 0x30d4292813704e6) (w 0x1b743498691116e 0x27423480111156 0x1a600f858b0042 0x18ec6eb8b7f0b05))) (q (q (w 0x9a401e88b7186a 0xb7c17f82fd0602 0x16fa0a2c09d1156 0x68e7af89631306) (w 0x138a0ddcbfd02f9 0x68c2ff85751bd2 0x5146ac88b70376 0x22ac25288a90d3a)) (q (w 0x1a410c858b013a 0x68a0a2c08f0156 0x86413781bb0aea 0x5f4083810883bb) (w 0x149431d81370346 0xbf4180803d116e 0x51414681dd05fe 0x11a401080690432)))) (q (q (q (w 0x7c45580ab0b16 0x1a604e808f0022 0x239412184450f21 0x4cc2d8847f1122) (w 0xacc029810d1162 0x17244a789630d66 0x171c1b483450d36 0x40d42bd82690b7e)) (q (w 0x22dc61a863b200e 0xbf418085a70bea 0x7c45582df05fe 0x23c23480690022) (w 0x3be447240ab813a 0x41e48588f508fe 0x2fc436283690e01 0x1fd43f887e1136e))) (q (q (w 0x43609b82708213 0xa3445884c31669 0x41c0848d5f021a 0x22ac3608c350a4a) (w 0x2742348011003e 0x3c631c80f08213 0xadc09882d3028d 0x29cc1c180d500ae)) (q (w 0x3cda06acef10af6 0x6ec7af84050812 0x15e41df86950432 0x74008827104ee) (w 0x1e7c06a863b003e 0x3c429288b70212 0x27404784690156 0x3542ff826300d2))))))) (q (q (q (q (q (q (w 0x22dc29281090f3e 0x22ac23480ab01e2 0x2ae034809d011e 0x35145b186950069) (w 0x15c246834102f2 0x417c15b81751ebe 0x2ac04780111bde 0x7c03486b7003a)) (q (w 0x35613b809d0312 0x862078c2fd0311 0x15c53c8dc70d2a 0x10ac1e083bd0682) (w 0x35417f8bb7007a 0x65c03486b7003a 0x23c23480ab01e2 0x20206ac01f013a))) (q (q (w 0x2d9428b902f0a4e 0x219443385b10fc2 0x22dc61a86cb020e 0x27445582df0602) (w 0x3c7a040c011003e 0x12942b0805716c6 0x20413b826f051a 0x17fc078819701aa)) (q (w 0x2ac0348011003e 0x15e04e808f08d2 0x5b445880a11159 0x41c271806f04ee) (w 0x22dc61a8ccd1156 0x356008809d0e76 0x41c2d88ccb0a2d 0xc0404088b7186a)))) (q (q (q (w 0x27445580d505be 0x182445840818022 0x17c261821081ab 0x1fe445680d5114e) (w 0x22dc61a86c910d2 0x4445582df0602 0x17e00f801d013a 0x744538ccd0469)) (q (w 0x17c39d88b7186a 0x2ac02b80810d6e 0x4400f88ab00d2 0x11a200ec09d011e) (w 0x1b7401a401f813a 0x17e0bd88b680af 0x1b5c02b81d30e5d 0x7c02f86dd0602))) (q (q (w 0x17e00e808f013a 0x22dc45685271151 0x274455805f00aa 0x229c047801d0726) (w 0xc0435680e6803b 0x7600e826a80ab 0x17e7038e9310cd 0x17f40688eeb0169)) (q (w 0x22a402f85a90c62 0x1a8c455801d0d06 0x18c455d405f8ca2 0x17a034c01d0b92) (w 0x17e034801d08ae 0x20601980dd036d 0x6d445b805f1161 0x23e22b801c80bf))))) (q (q (q (q (w 0x23c3b284c70805 0x7402f858502ae 0x1a45ed885b0ff2 0x1ebc068405f9156) (w 0x115c00e88b70eca 0x17245ed8851136e 0x74056801d1156 0x2f3c83040698d46)) (q (w 0x214442d89b70ff2 0x22ac26388b7151a 0x3e143f984c7017e 0x143427d88ab1576) (w 0x22ac00e825b00d2 0x1a8c19488b700be 0x2d94783405f80be 0x158c10188670142))) (q (q (w 0x4445b803309de 0x16044564069916a 0x12cc1e285c70bfe 0x195c13682690176) (w 0x218c4b187791796 0x115c03487af029a 0x6440ad81831022 0x22ac45b801d02da)) (q (w 0x1a602f88b50022 0x4435f89f5014d 0x23e5cc801d01c2 0x28600e845702bd) (w 0x28415e82df03f5 0x20545b2808f05a6 0x22dc277886310ce 0x28602f88b50022)))) (q (q (q (w 0x28432b820718f5 0x1ebc27740a180d2 0xabc3d48276814f 0x17bc34040ab85a6) (w 0x7407086bf011e 0x219c5b28863102a 0x2ac0508886811f 0x22dc00880a7011e)) (q (w 0x23e034805f116a 0x31ec103907502d5 0x22ac27d808e8143 0x186c028408f916e) (w 0x22d4008801d0066 0x2bc594816880a3 0x2c443bc805103b6 0x31bc458886510c6))) (q (q (w 0x9bc28e80a71f2e 0x3ddc1458c350a4a 0x22ac45b808f08ae 0x17c45a80e10022) (w 0x9ca028c069003a 0x22dc28186930e86 0x1ac0c6408f9152 0x193480382fd0756)) (q (w 0x19c03480110b16 0x7402f88b500a2 0x2040478c50814f 0x6d405388b10022) (w 0x144033803308ae 0x22d407080111156 0x344034801d00be 0x2ef46f14051803a)))))) (q (q (q (q (q (w 0x115c321872f0352 0x1cec02b82750b42 0x15e180801d0dba 0x1e5440c89931cad) (w 0x2aec60a8f8510b2 0x1ac32481c1057e 0x3d344588279051a 0x2ef40c884571d52)) (q (w 0x22ac45a8301003a 0x17e02880550066 0x19e0ad81bf17bd 0x1a6603812d1b91) (w 0xa340348457012d 0xc0400e80671d52 0x22034c05100aa 0x2f7c56280ff0dca))) (q (q (w 0x17c03482771eaa 0x14402b80550602 0x72034c01d01a2 0x3bac06d408181a2) (w 0x23e5e5905f01fe 0xc0402b80690102 0x76c4ce405780a2 0x42c16e40699796)) (q (w 0x1b9408080088103 0x1a402f80811436 0xc0400e80e10746 0x34402b805100aa) (w 0x38c40684009803a 0x144004828b003a 0xa407f8fb08013 0x7422c800880a3)))) (q (q (q (w 0x760c38da48013 0x21ba02ac6dd0b41 0x15e45487650686 0x17e0ed86e90a71) (w 0x18fc2858a4b0bf9 0xb7c77582b11302 0x115c0ed800d08b2 0x195c4b185c9057e)) (q (w 0x12740d8406981a2 0x16341c881bd18f6 0x115c0068991030a 0x22946d888868103) (w 0x2842bc8f37012f 0x1b344338b650102 0x30d44588dcd0c9e 0x260437d88b70022))) (q (q (w 0xb41fe83fb0bfe 0x38cc7508fd30e0e 0x115c02f8069060e 0x116406881db0cae) (w 0x1542fe405f85be 0x100428585531496 0x6940938009003a 0x116422d82450056)) (q (w 0xae068805f0566 0x17e20683ff0b85 0x1a60158bc101a1 0x23a040cabf1161) (w 0x23e01580d108b2 0x85c1e28cc310c5 0x253c45b88111c66 0x3fc05d808f00aa))))) (q (q (q (q (w 0x22ac0688bcb20be 0x1a42ff845708b2 0x83a015c0090056 0x15624d84910712) (w 0x15404a849713ed 0x3f4c4c582310c9e 0x22c425980bb20be 0x443d788630ef2)) (q (w 0xf143838ea108d2 0x1ae436e88b71c66 0x27445581db0a72 0x1b7445b84fb0056) (w 0x76c45585390d72 0x1b5202ac02b013a 0x33410c86dd003a 0x253c5e586570202))) (q (q (w 0x340ed805512c6 0x36015809d0012 0x291a00ecd930af5 0x171a02ac77910c6) (w 0xac04e8401068e 0x41c17685b080d3 0x228400e83690706 0x22b429388b0811f)) (q (w 0x30d404788a71152 0x3e34047c8b71156 0x1b74008809d0012 0xadc0298668812b) (w 0x76401e80cd012a 0x258c006802b00d2 0xada029c6b3129e 0xec2a9808f001e)))) (q (q (q (w 0xac04e800900a6 0x253c7c686dd0022 0xa62007c00d12c6 0x258c004800f0b72) (w 0x3e9c15c400f8dba 0x3b8c1ca4005800a 0x14c00e830e80a7 0x2445b8553011e)) (q (w 0xfa40d6401d813a 0x1d040b188050666 0x22a44438f050ade 0x209c25784ad114e) (w 0x150c3cb87ed0fea 0x221c3d08d4e80a7 0x1ca47658251114e 0x14e2a180531006))) (q (q (w 0x22ac2d18295007e 0xb7c45880e30b92 0x13d445689810822 0x16e400e857f1712) (w 0x2740dd85bb0576 0x3e340308101000a 0x13040068963129e 0xac008800f0432)) (q (w 0x30f201fc0091142 0x12bc25680c307d2 0x1c9c4b787ed130e 0x14c2a182530e52) (w 0xa54456803f065e 0x172445585a31142 0x13d416f88b101c6 0x15fc4c084111712))))))))) (q (q (q (q (q (q (q (q (w 0x3e3415d85b9003a 0x1404e81bb0b76 0x253c26080090202 0x184008800d12c6) (w 0x16015800f0432 0x2e2436e8c0d0db1 0xac04e84f5186a 0x20342ac8e9e801f)) (q (w 0x90c82986ef01d6 0xab402f401d910e 0x423400e85ff164a 0x1b7410c86bb0eae) (w 0x229c458830f116e 0x4400488a10aca 0xfe015809d000a 0x68c45285ff0ee1))) (q (q (w 0x27445586bb194e 0x14e00888b10056 0xcc43bc87f90825 0x218c43486ff00fe) (w 0x6042d885cf008e 0x14c36e88b7090a 0x22b4458805d110e 0x228414a88a71152)) (q (w 0x4445585a30012 0x3c015809d000a 0x154256403f807e 0x2292023c8a1078a) (w 0x146458c805399c6 0x2443487f91162 0x16fa02ac09d1156 0x1540b785ff008e)))) (q (q (q (w 0x18410c86dd116e 0x444558009007e 0x3c015809d000a 0x1411788aa800b) (w 0x3e32002c02b013a 0x229a002c005001a 0x1445a80130056 0x35a42db8a88800b)) (q (w 0x13ec02a400d83b2 0xbb436388ab0986 0x1401980091142 0x27400988b50022) (w 0xae45b88a7001f 0x22dc00282ed00f1 0x4401580091142 0xae4538013116a))) (q (q (w 0x1a6c34e858b06c9 0x3524148809b00da 0x11e261852c807f 0x12043f18b65012d) (w 0x15627a806f1152 0xf7202fc4c31605 0x1a5c454805f06d2 0x16c02a80b30162)) (q (w 0x329c01088a5008e 0xb4c6a4803f1162 0x2744558009082e 0x7c00280110066) (w 0x1b7400b84f5047e 0xac4538013116a 0x130c57e886e803f 0x2445088a91156))))) (q (q (q (q (w 0x13d400f833b013a 0xac11f86dd002e 0x5e4538013116a 0x19d200fc4f5039d) (w 0x242c47281c30b96 0xb5c43740219212 0x7c01088b1114a 0x118c00488a118c6)) (q (w 0x44019801708ae 0x21fa010c00507ca 0xae6cc87290a8a 0xfe00486dd08f5) (w 0x5c23184570042 0xae3f0802a8043 0x2445080571169 0x115c00b84630042))) (q (q (w 0x115c00b4021802e 0x15655d8f84808f 0x844588f850341 0x22ac45a80050066) (w 0x229202bc01708b2 0x2d947f7405f8102 0x22dc61a86c510ce 0xf9402380330042)) (q (w 0xc92030c00500ae 0x1bd438f823b05d2 0x334406882790292 0x1fc1b782bf00ba) (w 0x120423e854f0d7a 0x1f8438184c119fa 0x22c4413882f0c46 0x7c45488a500be)))) (q (q (q (w 0xf9403086dd18c6 0x2284019804700ae 0x8400b80050012 0x11e26388b4803f) (w 0x66202bc01f0022 0x2445084a1175a 0x21444db8585002e 0x4445a80570d4e)) (q (w 0x2402e401f803e 0x5c5b5801f0042 0x22d40088efc802f 0x5e00280171576) (w 0x1d62007c00f116d 0x1b0436e82591ac2 0x4404e88ab001e 0x115c4538013116a))) (q (q (w 0x22843e688ac803f 0x5c00288b10066 0x15e00f80218012 0xa7445b801f1dd1) (w 0x22d400980170012 0x115c00280570022 0x22b202bc8a9003f 0x1477e405d802e)) (q (w 0x1f8c5eb8a2a80bf 0x228404f8d99007e 0x119c4558009003e 0x21d2030c005002e) (w 0x14c00f803f17ae 0x5c5cc895100c2 0x22c402f803300ba 0x22ba010c0050042)))))) (q (q (q (q (q (w 0x2c342ef81cb004e 0x20644c387731d96 0x200c5888d1916ca 0x2f6c42b885910a2) (w 0x228401088b50eca 0xcc2358009003e 0x119c458805f1156 0x7c454805d000a)) (q (w 0x21945888eb08043 0x22dc1768a491592 0x2e6400f80091142 0xdcc1cb8005002e) (w 0x1f7c6f6402780ba 0x9c00088ab00aa 0x4445a800500ba 0x3dc445240278042))) (q (q (w 0x22dc5288b6a807f 0x244508027007e 0x4445a80051576 0x2423a40278042) (w 0xfe010813d003e 0x3dc45ed8beb0bf1 0xfc45b80011156 0x1455d80170012)) (q (w 0x7c00888b50eca 0x15c0108027027a 0x130c00e88ac8043 0x22d400880331162) (w 0x2e6400488a10026 0x2744558005002e 0x7601088a70042 0x21ba013c021114d)))) (q (q (q (w 0x22a45d087dd19c6 0x105c15f822f0eca 0x3c38586dd05be 0x7c00b80091142) (w 0x8404e801d1156 0x9c00988b50022 0x22d40088efd000a 0x1600280270026)) (q (w 0x263858d2b0895 0x292c3148457009d 0x14004400f800a 0x22d400980988013) (w 0x1418640178022 0x1ae42e48c18803b 0x87c2608b650282 0x37b422286710fc6))) (q (q (w 0x1b74452865109ee 0x21d200fc0011156 0xb1426386710bd6 0x14451801f116a) (w 0x7e00088ab09ee 0x5043c483931169 0x229443780011156 0x7e45688a9003e)) (q (w 0x802010c0051e01 0x4c00288a314d6 0x10f41144027916a 0x14fc62f8cc5159e) (w 0x1dfc3fc870305f6 0x291c432886910d6 0x2b3a01fc27d0282 0x9f40a08cc50452))))) (q (q (q (q (w 0x14e09f8ec0809f 0x15626386711161 0x22d401380131e45 0xd440658c3c804f) (w 0x150c3938c0912ea 0x22c41bf83e7018a 0x1fd425684af0a6e 0x22841278ce70fda)) (q (w 0x15e26180051146 0x3f24009856b11c5 0x9aa02ec033116a 0x31bc00f405f8022) (w 0x1abc112885680c3 0x5c030800f1576 0x1478c8bad0b26 0x131c370805f1ee2))) (q (q (w 0x4445a80011156 0x7c71c838a801f 0x1b8400784950942 0x1445180011ee2) (w 0x5e010800f80be 0x229445482e71489 0x129c7bb8495115a 0x7e45b80051146)) (q (w 0x7c030c45708e9 0x3c45b8017027a 0x22da007c01100be 0x6d4007846300c2) (w 0x22d400988a7001e 0x1445181f70022 0x2174015829e802f 0x3b7455d86af10ae)))) (q (q (q (w 0x1478c88a31142 0x97400088ab098e 0x5c3708c910f7a 0x4445a800f0b0a) (w 0x7c3c5875c803f 0x1b842c28f711922 0x4c453800f002e 0x1a92007c011116a)) (q (w 0x228c45a88b11f92 0x460078033000a 0x2ed40ae81fd03fd 0x47400887470412) (w 0x344390851d0d26 0x46281800f000a 0x22a442d87f90a91 0x1b7445a84c71fd2))) (q (q (w 0x3c0088c6f1162 0x21ba008c0011156 0x1c0c78c88871906 0x140078fe910ba) (w 0x1b7445a88b1098e 0x22ac008879f18c6 0x46010800f0002 0x22d436e82370e15)) (q (w 0x1f1416f82bf058a 0x90c00288a31ece 0x11b46478de6802f 0x120462f837700e6) (w 0x1fe428480771bd6 0x1e6c3af87e11622 0x29484680170f2e 0x1445180011156))))))) (q (q (q (q (q (q (w 0x4445680fd0276 0x50400788b1110e 0x5e01088a910de 0x37e200fcc6b0965) (w 0x345413083e90666 0x12b406384c7110e 0x21443b98cdb095e 0x131c00288a313b2)) (q (w 0x22d43b2800f1162 0x445586dd115a 0x4400b8c6f0042 0x440da88ac8023) (w 0x1b745f1886e802f 0x15410f88b50282 0x22a43b280011156 0xae00788b1088a))) (q (q (w 0xac45b8ccd06c5 0x22c43b288a5088a 0x3ddc0da80171152 0x2d2a008c00f0022) (w 0x130c20140178516 0x28c1a988ab19c6 0x32dc0378017115a 0x219443487e10ff2)) (q (w 0x228c45b8c1703ee 0x22a400888a7000a 0x7145d040178eca 0x2be202ac28b1c6e) (w 0x2294632886f05b2 0x3c45888ad0efa 0x1445188a90eca 0x742e48055110e)))) (q (q (q (w 0x1b7400088ab0986 0x229c00988b5002e 0x7343fb405f8022 0x22943cf886f15f2) (w 0x47401988af0ee2 0x172402a888700be 0x22ac36e84c3003a 0x4c45a80170002)) (q (w 0x229c45488b10eca 0x46008800f000a 0x22bc77e866d16e5 0x229c22b8010802f) (w 0x1d641fb808480ab 0x22c4452888710de 0x8b40da84f1001e 0x17e008805508d6))) (q (q (w 0x66a030c1030021 0x4400780050dba 0x17c0518013116a 0x3c840fb805508d6) (w 0x228c0088061092e 0x150c7414011800a 0x22ac27d88ad0c12 0x22dc13d8edd0146)) (q (w 0x3c00288b10022 0x9ec76e84fe80ab 0x22dc0fb8f3f03ae 0x4400288a31142) (w 0x3b4a02ac45700aa 0x1c0c2cb8011090e 0x445589b310ba 0x1b0412c88b51e32))))) (q (q (q (q (w 0x4c453800500aa 0x1543608259116a 0x221c84682a48027 0x3c1400288a3115a) (w 0x1b7465580111142 0x4c02a8267116a 0x3c76c401388ae 0x1a6202ac011000a)) (q (w 0x1445182e11e32 0xd3202fc0111142 0x3c00280618dba 0x9a034c00108ae) (w 0x403e80690e4a 0x13a013c4570022 0x1414283878d0f32 0xa8c01f84d709a6))) (q (q (w 0x22c445388a510de 0x9c45b8725001e 0x228476e801308ae 0x9e00288a30022) (w 0x3c002806100b9 0x445584570026 0x2aa436e826a807f 0x22c40108457007e)) (q (w 0x9e456800f004e 0x28c45580130e9d 0x228c22b80270aca 0x15a009c0050022) (w 0x168c45488a701fa 0x3c2b2826b0012 0x445580130022 0x15fc0b340278042)))) (q (q (q (w 0x3c00286dd003a 0x8400080130022 0x22b200ec267116a 0x8da00ec01d004e) (w 0x7436e80091c26 0x1594002800f0026 0x15445a40098022 0x2645685650012)) (q (w 0x82c66984c1002d 0x22d436e857f0066 0x3c143b2888700be 0x445888ab1142) (w 0x4c00288a30022 0x260108009001e 0x290c21f81511f9d 0x22b423188a70986))) (q (q (w 0x2c6467e8cdf0a7e 0x2d943fc8445073a 0x1fc45287e10eea 0x2194431886710d2) (w 0x3b9458b833919c6 0xb840048edd08ea 0x3c45880051146 0x228400988a90eca)) (q (w 0xac45640178022 0x767b788a708c6 0x8f467188a5088a 0x5c45b80011156) (w 0x228c17080091dba 0x22a400888a1000a 0x5e00788b10026 0x22a4000801d1155)))))) (q (q (q (q (q (w 0x338c45284450026 0x7600788b10012 0xd5c21f85db0029 0x118c29f88a70646) (w 0x22b43db8b650ff2 0xe74432886710d2 0x111400e88b70bba 0x145c68ce3114a)) (q (w 0x3c4588009033a 0x228400988a90eca 0x22cc002c0170022 0x242cc86888013) (w 0x18bc3dd400fa0ae 0x1c3400c80648023 0x111c3e587cf0e5a 0xda40088925151e))) (q (q (w 0x1fe45d98deb0a7e 0x13142618a3f0e72 0x2c0441f88490992 0x22ac32f867d0d12) (w 0x220c143890f0002 0x1449b819d0ca2 0x76417e82328023 0x17040d985be8027)) (q (w 0x9dc13c85e4802b 0x142ff893704e2 0xad40f182bc802f 0x1ea200ecfb30033) (w 0x8625c81df0052 0x22013c4290ced 0x3f2445a88a70c7a 0x2c0e98dc90c5e)))) (q (q (q (w 0x9e400088ab0052 0xa61808bbd04e2 0x74c6e48e9b0069 0x77c15a80ff0016) (w 0x12e406880590052 0x141808001177a 0x15b427289248053 0x210442389d112ea)) (q (w 0x166a015cb990d0e 0xac4958923101e 0xafc0948dc90bfe 0x56c5ef8019057a) (w 0x22ac01481971732 0x9e413b816d0002 0x66002830104e2 0x2492014cbf71fed))) (q (q (w 0x27cc7e64017802e 0x5c55d8bdb10ae 0x9e400088ab1b92 0xc0413882770316) (w 0x17ec0144017800a 0x45401381928053 0x6bc00b8de3185e 0x9dc0c180290356)) (q (w 0x2a00bc30104e2 0x5c372805900a2 0x640c581830972 0x5e180800104ee) (w 0x6625c802102ed 0x494010c0cf1f79 0x4033801d02b2 0xa2424680351b92))))) (q (q (q (q (w 0x9e00283011d3a 0x418a010c0050041 0x214c420892d1f8a 0x263449540298d0e) (w 0xa2015c005126e 0xac21080111f92 0x56415f80210126 0x4033801d0382)) (q (w 0xd46e485ff04f2 0xc0474e8289091a 0x440138a1a8023 0x20542d688ae8023) (w 0x22cc5cc86871082 0x142ff86351f92 0x28fc27a84808043 0x1a1c010883f1b92))) (q (q (w 0x3ef42348b951e9a 0x1bc1498089011a 0x7400881c102b2 0x640338ea904f2) (w 0x140008301002e 0x3722008c0051166 0xc04035822b02aa 0x3e3400880010076)) (q (w 0xc04000806b03aa 0x2a00bc0110076 0xad415e805901fe 0x5c13b8f55044e) (w 0xc040008011006e 0x4600286ea8017 0x13d46178481121d 0x24dc61884ac802f)))) (q (q (q (w 0x1400088ab0ad2 0x762ca8d3e8033 0xe82010c5e10225 0x7f479a4027899a) (w 0x4bc314810b05aa 0x179c56886df1cd6 0x12c41e285c68053 0xf2015c2bb0176)) (q (w 0x2102006c00d14c6 0x22d2019c6851f0a 0x445580330052 0x3a019c0090b92) (w 0x1a14004403583d2 0x13e78c89b2807f 0x22d4342884113a2 0xa445980011156))) (q (q (w 0x13c4554051800a 0x15ea027c9d10002 0xafc2e8405581ae 0x346c70081951436) (w 0x445580550b12 0x3a8400a8d6901be 0x15e019862900a2 0x260479286fb0e11)) (q (w 0x161c60d86e30706 0x37c01480010c42 0x1446b486291d42 0x2f7406440598066) (w 0x322c2648119191a 0x12b42598de7002e 0x1de43b08a3f0ff2 0x2104423883f1092)))))))) (q (q (q (q (w 0x23c444e8685050a 0x22ac02b890f0cfa 0xa541e280290002 0x16240ca8dc902da) (w 0x38046b48ea100aa 0xcc06f80591a36 0x1aaa00bc62900a2 0x24dc61880190ae6)) (q (w 0x65450d82bf002e 0x15468d85891c02 0xf14014800100b2 0x3a8400a8d6901be) (w 0x14019862900a2 0x37242f48e00802b 0x25cc6178caf001a 0x1447508d69002a))) (q (q (w 0x3601986290002 0x148422b84990069 0x30bc36d80011dae 0x7a4358800e802b) (w 0x436d8f1108ae 0x5c046800e802f 0x3a8400a845703d2 0xa4000859f1f1a)) (q (w 0x18a4617800d0066 0x1094332400f800a 0x3e3438385bf03a2 0x1b6c78880330c52) (w 0x336433b40178c52 0x7442df824b002a 0x5c69586f31f1a 0x30bc36d80330052)))) (q (q (q (w 0x3e32007c00f0c52 0x18a4019800f1d42 0x19dc0fc8664801f 0x10b4213859f0b86) (w 0x340198629070a 0xcc2df4015800a 0xfec3a840178c52 0x400b8f25005a)) (q (w 0x5e314800f0066 0x661c08a8b11a1 0x16c00c80050a35 0xd405b80b304f2) (w 0xea41d6845703d2 0x4844ac80170b3e 0x260401e8f110256 0x30bc36d800f002a))) (w 0x3401486290002 0xf800a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(2,249),(3,224854557343762),(4,120),(5,1148556459149582519),(6,140203907703015),(7,9408924974309113708712),(8,17249042672),(9,72846562340409222574235817),(14,4888630232188014249613249960288409),(15,7017946483096730252812107825643554),(16,13909408041460384358487),(19,9445881514501993226463),(20,140204713058539),(21,856726446942566714855270350939),(31,376),(33,1153061708514386107),(35,16912195675),(38,15384809751750262292499),(39,229265288675453),(40,140203907702970),(41,508949643947024417),(56,12215189656),(58,106398090113414984043274261),(67,873798943896707223),(72,9408897950512796328119),(76,1761364),(84,14353287334229856444462),(92,11437260579666835709971),(94,118209782292633),(104,1745058),(111,1148547663124029642),(114,11806461199358034903085),(116,207266465415199),(118,70125113741322199256195157),(119,193520355221533),(122,807173478793334111298919129117),(124,126033911165968225795260436),(125,12765628835850292469837),(130,1720492713923272766),(135,1441184869865881631),(136,77380661434357071432048809),(143,1053912139914076254),(145,574471583812817283805734969480),(161,9408979020803042885683),(184,1148557009375445175),(185,15238798580670030864421),(199,1148544911861473443),(207,911231467481445197567542747164),(211,8458710699116307488826641302667292),(217,8670884048183659610267),(220,1071985918360535198),(240,12483289151),(245,36574175493942533083865144),(246,1040449724912951465),(249,213312839983132),(250,1270046982769172501),(251,17047027771),(262,14463967798671845343323),(265,15495837041198489124944),(273,1657386792527945775),(291,72846340826355751168843929),(292,102262970982492),(317,139650460467263),(355,881501563356493292992666632231),(378,1720444883556589615),(379,210015244214303),(380,115463853326510728799469615),(395,1459212463790161989),(398,193522569969695),(411,12027736557651680100423),(414,27716444195),(415,4686036005155095937084),(423,193520154091551),(430,252565158334463871949644275778),(437,544997684567212080),(438,12175328513094859710533),(447,1585329197416144975),(466,792315780285699283117016465452),(474,1558368072724201498),(488,1765473183786131486),(489,13355929156956256428111),(497,27984945202),(506,193520355352645),(508,195719647174733),(515,106397868842558641094066208),(524,210015244394575),(544,2804103279580172009500),(553,27986313266),(581,193520355377181),(583,1148544913539522743),(585,218257487749171),(607,9445881516150388089015),(621,68727597367325),(626,208922913775707),(630,74961296860291768955387960),(648,210015244476447),(649,69792847325104650539482879886604443676),(650,1720563082667417631),(655,4685954936513311203401),(678,1612349146651091011),(696,210015244501039),(727,210021083242551),(734,15436030002),(750,210023768080478),(760,6789090952340601839637),(761,14352026299393808851010),(769,1039903789139043645361740128284),(770,11275214897),(777,1720444883825385559),(786,38085258972482823352860702),(790,1085496718316200105),(811,1058449279075770522),(823,17047142463),(838,14462819373070820950046),(886,213859441066002),(888,216058464321554),(890,218257487577106),(892,224855362748446),(897,3547457),(904,216059135492124),(905,217708402933788),(906,220457316237342),(907,222656205258780),(909,213860246470686),(910,2089050),(911,217708537167902),(920,3350805),(921,1040479),(926,3186971),(927,3219739),(933,210015244656687),(934,3252517),(937,3186983),(938,69293758047160790948467864244087668764),(944,3481897),(946,1753183),(947,3186987),(948,3219755),(954,3416379),(956,3416411),(957,1603347994374742093),(963,3219787),(974,66524614721561),(978,3252549),(982,3252551),(983,14094370921041806483550),(985,572023680311025751),(989,8892402627246200119465),(992,911158025127079014373318180892),(1001,66526628192329),(1020,3514721),(1024,544994935116857380),(1032,17047396447),(1034,3416427),(1039,33854018603831621241389086),(1049,27985199154),(1057,4464621024278825476152),(1062,4686017981958144327735),(1066,195720318378052),(1072,1720477324451766366),(1081,886461786363329532461824016431),(1184,66527030607922),(1185,871611341558249403838341152840),(1187,215509513912350),(1188,2877989338365145890834),(1189,31132717844420014532444178),(1191,139104127639708),(1194,2941049),(1195,3383607),(1197,2804202360970796040210),(1201,1139541013624758459),(1206,3481957),(1208,1603340847549161539),(1210,3481959),(1214,1148557009375576286),(1219,1914091971288031279),(1225,1630365194897940522),(1239,544996034964029478),(1241,208915598630972),(1243,3383679),(1245,3416405),(1248,6863008520379243937848),(1251,27918278712),(1252,210015244476478),(1256,3416445),(1258,563016480049299512),(1259,1153061708514517182),(1261,1697985717815205982),(1263,227057674674255),(1265,186923084324937),(1268,1720568580225597519),(1269,210015244378174),(1272,544968544220545055),(1273,3449209),(1278,3416421),(1279,572023680512278584),(1280,544987237797380152),(1287,3137657),(1292,210015244443710),(1297,196819964190790),(1298,1612358493171146822),(1306,1585329197550215200),(1311,3383639),(1321,1720477324451766382),(1326,1585317652476911648),(1328,130857387474983),(1330,69827109306430),(1331,3407993),(1342,1153060609002741948),(1343,32342123319906909152313362),(1353,68727597834325),(1354,213310356422684),(1357,1441182670104338464),(1361,351322555464122401),(1362,195720653922372),(1364,1153061708111864023),(1369,139104060145757),(1373,15704498285),(1374,1657386792527667248),(1385,210015244476475),(1389,1071983718196240547),(1397,1585317102452645968),(1401,1657386792662171689),(1403,544992186069606473),(1408,66526762467353),(1424,69827109437531),(1425,572025880273674325),(1427,188023938146383),(1429,1612350796187099206),(1431,563001636642324512),(1432,572023680713678942),(1433,563016481123303480),(1437,139653682085999),(1439,563016481458847800),(1447,206716306710561),(1456,210015244632123),(1458,3481969),(1461,1744986),(1463,1148557009375518942),(1466,1153061708111864030),(1468,1657393389933281360),(1475,1657386792527724585),(1477,33852911673072115048087580),(1480,23576045938027306682605586),(1482,1744982),(1498,139103053717676),(1512,1720444883825385563),(1517,208915598770267),(1528,1540300897656692806),(1530,11437481256048577101871),(1533,1139539911093215405),(1552,8892402629444485013660),(1555,111232981829712046639652901),(1559,140202699579566),(1565,11275280441),(1568,7017946483096804039786753329315858),(1570,27985240114),(1571,202317723713613),(1575,3763473600595984924690),(1578,911158025127079014371506241564),(1599,1657386792661942313),(1605,1585318751988457545),(1606,1540282755445907475),(1611,115465402853033813605998624),(1613,216060276678700),(1616,193520355418141),(1627,188025011888150),(1638,131956831412335),(1641,1917027),(1645,1558297154224087069),(1647,1585329197550215197),(1648,1585329197550370893),(1653,229255355883570),(1657,7969822189045649948808),(1662,1540282755446284355),(1668,1761370),(1679,15704399981),(1692,4464621031974131662896),(1693,4464621033075992297528),(1696,11806344093673095364656),(1710,10920981429183024775204),(1714,1085496718316462281),(1721,1441185969377509405),(1728,563016481055932472),(1731,4575134837390646280220),(1736,140203236450487),(1764,1148548761762881719),(1768,1085497268340744399),(1769,188022595969046),(1773,1153061708312830135),(1779,1333096279047479334),(1780,104465886920727),(1781,188022595969094),(1782,1540287703517159497),(1784,25502392365),(1786,1333157302681051177),(1790,1585336893997506640),(1792,1148547113099509926),(1794,8121049138),(1799,131957100691567),(1804,544997684500004920),(1808,572023680042491989),(1812,1794210),(1815,945889565199456730109604069442),(1817,1062978718233223331),(1818,1630365194897940554),(1821,23576045938032805247467550),(1828,227055258755142),(1832,792358097817810361451045961784),(1833,945824577541351404649922805790),(1846,210015244476471),(1852,208915598762075),(1853,210015244632155),(1856,25636626463),(1871,229254349103172),(1872,1071986469458370723),(1875,563016481123246136),(1882,70125667485961969869537416),(1893,195720318345284),(1902,12483739699),(1907,8376949636931952490052127688450078),(1918,16108044397),(1928,140201558532279),(1931,104575551798932478599061555),(1932,12483272765),(1945,1134973634134900792),(1949,16644489273),(1956,132507192090782),(1961,1148557009375371451),(1967,139101912670395),(1982,544985588395606036),(1983,140203773452446),(1990,1761442),(2005,9408897951063156121801),(2023,61151627494093708885569632131585990684),(2030,986394983572717723),(2077,963872583362273338),(2078,1035930177400258623),(2081,900822188578897983),(2116,101167352037399),(2118,1884259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2264998 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xec31480370371 0x4c617400f801e 0x4e00786291b92 0x26200ac04f14cd) (w 0x124c220855f06a2 0x1784389883304a2 0x27f416682cb211a 0x22ac4e88bdb1366)) (q (w 0x22d44e388a10002 0x67400680291e76 0x1440098009001e 0x4234010400f800a) (w 0x21044e88bdb1152 0x44558685116a 0x3c00680291166 0x14149400d800a))) (q (q (w 0x4e00284ec801f 0x22a2002c0051e75 0x445b80bd0f66 0x21bc4568c3b000a) (w 0x92200bc8af050e 0x660238b3b0016 0x14ea005c00b0029 0x21a419f87f9063e)) (q (w 0x2c45b8bd109f6 0x22bc45a88ad000a 0x6400b88ab008e 0x5c45588b5000a) (w 0x2cbc0238b6a8017 0x286445383150636 0x2f445487651646 0x22dc45a8c3b000a)))) (q (q (q (w 0x56507800b001a 0x5e3b28a0f0bb9 0x9c200cc6c10932 0x179c6e8803d05fe) (w 0x22ac51f848100de 0x643428e21107e 0x30ec2ca824704f2 0x127c4538765000a)) (q (w 0x1d9408f84991152 0x3b445540198932 0x229c00c88b70002 0x165424c849f1152) (w 0x5c200ccc3b0036 0x165400d80bd0246 0x5e05e80168043 0x22ac1b484651d69))) (q (q (w 0xa62358e2108fa 0x11346fe8f5f1565 0x3a84043402d8876 0xe4315835f19e6) (w 0x229c016801d0786 0x184c45785e70052 0x21244db8a3f0ff2 0x22a400b8685107e)) (q (w 0x6c2ca80bd0eca 0x22b400c8021116e 0x9e40028c3b002a 0x11c42f88a5c802b) (w 0x33cc24f88a70986 0x374c03782710612 0x21244dd8a3f0ff2 0x9e43428841107e))))) (q (q (q (q (w 0x30ec143886f0036 0x600088ab000a 0x22c40008b31116d 0x21bc23c8765002a) (w 0x140c588ad050e 0x2bdc45240019876 0x140c588ad0002 0x623c87651876)) (q (w 0x21bc61d80bd0009 0x42242404015850e 0x9e4342883f147e 0x1445480010eca) (w 0x76c0d94001802a 0x56198835c800b 0xb1a00bc48f0121 0x38a445540198a86))) (q (q (w 0x761ec88aa8037 0x22aa010c3df1155 0x34c455402981b2 0xce7ee88aa805b) (w 0x67a01ac6df0221 0x209c28940238046 0x1c7400684e4806f 0x19741f986608073)) (q (w 0xf634780088077 0x111429f8c8b00a5 0x1460298540809f 0x22d40058f191b01) (w 0x12ca005c8af0012 0x95c09a811714fe 0xc9419381e5038e 0xb9406282a9054e)))) (q (q (q (w 0x383c27a897c80ab 0x29fc2da84b30bfe 0x33ac19e82570536 0x1c74457908d115a) (w 0xb0c16087790016 0x1de438180551146 0x210441f884b0eea 0x31445780090d0e)) (q (w 0x2202bc8a30e3a 0xe6455240598002 0x383c77e8d3b1656 0x22bc00488ad1162) (w 0x229c26187d280b7 0x176004871d1ea6 0x1a1c42089d10071 0x16402d805d116a))) (q (q (w 0x37b438e40398012 0x12fc0b8405d915a 0x3b74675405f8dbe 0x28fc02e88a900be) (w 0x1a1c4568841107e 0x2c00488af00b6 0x24000896d0072 0x2c423803e8017)) (q (w 0x132005c00912aa 0xb9412980b900f6 0x1bb40bf81c9018a 0x1d243a987670e36) (w 0xf4c57981650796 0x255c0118e351326 0x27f440a8b65130e 0x2104423883f0296)))))) (q (q (q (q (q (w 0x3bf434389af1002 0x22b484688b11c1e 0x229a01cc8af0012 0xe402b8f53069e) (w 0x1fe442088150e3a 0x2402c86871092 0x1bc412b81c8807f 0x8540f389470ed2)) (q (w 0x15741e985ad0662 0x256a026c15310aa 0x13d44548cdb0a9a 0x95c76e817100be) (w 0x1de4456871d052a 0x15e42389751082 0x328457583791715 0x3d4c4548765114e))) (q (q (w 0x175402b88a30086 0x288c0a9804d0ba6 0x1944005908d135e 0x20544fe80390dbe) (w 0x21243fc884712ea 0x22bc38e8ceb007e 0x22b402c86871082 0x4fc20340438012)) (q (w 0x19447a988a71936 0xed40b8404d8e22 0x1344518edd0182 0x174c2ea85a50e22) (w 0x37ac454404d8e3a 0x1bd402f833100af 0x1c7414a82571dba 0x229c0b988a080b7)))) (q (q (q (w 0x16c4518f531bb6 0x13442a855d029e 0x251c38d871f0f92 0x10c2ff86150c2e) (w 0x2c457908d19d6 0x27f438e80390dbe 0x20fc51f88410ef2 0x16434388490ff2)) (q (w 0x2e01f8009115a 0x22d455d80471665 0x2438e80590016 0x1c742638b3e8017) (w 0x3445888b50012 0xe600480010016 0x1c6c01fc1f31579 0x1362de80088087))) (q (q (w 0x115c45384c306fd 0x22b438e83791152 0x16434388490ff2 0x2c00688b10012) (w 0x122c09c804280b7 0x10e2228a35009e 0x110201fcd73007d 0xfd429d805d8992)) (q (w 0x1d2438d813909fa 0x20042ad814f02ca 0x21243fc884113fa 0x8ec12080090d0e) (w 0x13f429f40618486 0x1a1c42487f90e3a 0x62032c00900b2 0x1d34129894b0662))))) (q (q (q (q (w 0x54c032871f1c76 0x196402989af1446 0x90c03085d90caa 0x423438e82410476) (w 0x25d442089fd115a 0x2402c8687108e 0x134005800d1162 0x11c45da88a68033)) (q (w 0x2fec26480f30d7e 0xa5c15f88a31b0e 0x1c74195832d05be 0x21044dd80390d46) (w 0x164343884b0e06 0x17642e4804d0012 0x2c00688b10bb6 0x14d42998f1680a7))) (q (q (w 0xf444398661059e 0x1e3c09c813f128e 0x14c09f87110e2e 0x423438e85d90bb6) (w 0x1de401c86a3115a 0x211c4ba8b651082 0x164343884b0e06 0x2c00688b10012)) (q (w 0xdb2029c019009a 0x14cc4a384ad0f0e 0x1961f781390a6a 0x11c420784e7114d) (w 0x3cc0178005129e 0xad415b80e30992 0xafc4518d8717f6 0xcb454d82df052e)))) (q (q (q (w 0x10ec1f780650656 0x261c2ad86630692 0x1c7400c80531002 0x1a8c2d188ad211a) (w 0x1de44dd89fd0072 0x1c0c4238b651082 0x2402c86871096 0x134005800d1162)) (q (w 0x182c02d8a22800b 0x1a1c4238975000a 0x2c00688b100b2 0x37aa002c009115a) (w 0x2e5412a801f06ea 0x7cc453873d0192 0x12cc26484c30096 0x176c06f83c5095a))) (q (q (w 0x142e48efd0bb2 0x1de432884f90062 0x1a1c420883f147e 0x2e38e80090002) (w 0x107425683f900b9 0x2e1c32d814f0482 0x2d9400588010cc6 0x210442389fd0ef2)) (q (w 0x19fc00480010d0e 0x2e21e871d09f2 0x229c4eb8f110285 0x12b402384c30dbe) (w 0xf2401e88410ef2 0x2c458800d115e 0x1438e841109f2 0x2e42005c0090002))))))) (q (q (q (q (q (q (w 0x1e744f88dd30472 0x95c4548887064a 0x17c01a82df057e 0x275c53e88a304b6) (w 0x1c7436f8f530286 0x1c0c41f8a3f0016 0x24000803d1096 0x139445a4019800a)) (q (w 0x3438e8019003f 0x401e884113a2 0x3400f40198012 0x401e884113a2) (w 0x32200fc71d0012 0x1cac39e86ed067a 0x12bc65080630796 0x2dbc27a8b01095a))) (q (q (w 0x130c022834f003e 0x1fe400c88a71efa 0x210441f88490ef2 0x1c7400688af007a) (w 0x660048001000a 0x7e1a8834f1291 0x19fc2d982a10961 0xd6a017c8150ef2)) (q (w 0x1c7c3d3805503d6 0xf2c1e386f5000e 0x1dd412b801f005e 0x21243fc8e190ef2) (w 0x1e343884b0e06 0x12bc030811b0749 0x4e427e8a9b0a7a 0x1c0c42487f90cfe)))) (q (q (q (w 0xbe00486871096 0xc5c22280511a71 0x11c42588031878e 0x1de44dd804b008a) (w 0x16cc61381c8806b 0xd400f8031095a 0x1c7c4a387a50ed2 0x20543bc8007005e)) (q (w 0x19fc2ae814f1c32 0x1c0c42487f913fa 0x211c5b282231096 0x43a003c0090d0e) (w 0x1d9c12181c90536 0x1c4454a8441128e 0x15a00fc14f03ce 0x12ac021801508ae))) (q (q (w 0x130c453801f0b66 0x88c00384c50992 0x2d9451f87f90e06 0x211c41f88491096) (w 0x347c3438e190aba 0x22bc458867f0012 0x159438e881513fa 0x2c0048001000a)) (q (w 0x87433040078032 0x10c02486ed007e 0x374c0a4804f19fa 0x115c5ca80d10eca) (w 0x1c744f18445114e 0x2d944dd88b10016 0x1fe441f8a3f108e 0x210442587031092))))) (q (q (q (q (w 0x640048001007a 0x3a844b18656802b 0x2b6c2598edd0176 0x5240248369189e) (w 0x3443b28dd31bd6 0x159438e8457172a 0x18e441f8a3f0ef2 0x401e8841000e)) (q (w 0x7e00a80050012 0xdf403187310f61 0x1d9450080751942 0x130c0048f7d1152) (w 0x76c4b1802a805f 0x5c7c68edd1d42 0x11401786390e3a 0x3df4261846f06a2))) (q (q (w 0x1fe400a801f114e 0x26ec3bc8007147e 0xf4420883f1092 0x400285650e3a) (w 0x3cca003c00b0012 0x22c438e8007008e 0x1e00480010032 0x37ac64585c91f9d)) (q (w 0x22a43b2802719be 0x18e438e8aa916ea 0x28fc4238b65000a 0x1a3c42487f9107e) (w 0x24000800d1162 0x189410e8e508017 0x37ac1b78fcf0f82 0x28fc4238b650d82)))) (q (q (q (w 0x322c4258703107e 0x1304222848b0e3a 0x1fe451a81391086 0x229c5ca868f1092) (w 0x159438e88430986 0x445880050b46 0x3400580110012 0x115c4f188a68017)) (q (w 0x21044dd800b0eca 0x24000871d0d1e 0x466989408017 0x2e00580070012) (w 0x22a441f83691c91 0x18e47d5803d0af6 0x229400480010e3a 0x1c22980050016))) (q (q (w 0x360048001138e 0x22c1328f7f14c1 0x1264248801180de 0xe246c888a100e2) (w 0x163c00384f50eca 0x4343883f12ae 0x2c452800d0012 0x63c6174015800a)) (q (w 0x126400884911f1a 0xe246c888a100e2 0x20fc4ab858f000e 0x3400480010d0e) (w 0x46002800b114a 0x4fc26480ef01f1 0x1bc43888041191a 0x10f4221837d0f56)))))) (q (q (q (q (q (w 0x17ca00bcdeb1ba6 0x2e1c63f81f3164e 0xf8c6f580170916 0x5b46f38d5d02c2) (w 0xda470288af1c02 0x5400888a91bd6 0x2d943b08a3f0ff2 0x2104423883f1092)) (q (w 0x163c34388b1110e 0x2c452800d0b0e 0x2438e8001000e 0x1a32002c0050aca) (w 0x842df40078c22 0x2c61080328017 0x13ec4ff400b805a 0x463378104801b))) (q (q (w 0x2294454851f1159 0x19bc5324015915e 0x20fc4db8010802f 0x3d22008c0010d12) (w 0x2702005c00b0052 0x5200cc00109f6 0x39ec2ff801115b6 0x2e5451f8bf106d2)) (q (w 0x1a2441f89b70f5e 0x3444088b6b0002 0x4645b800908ae 0xda41b98adb2079) (w 0x27245f885ff2086 0x20fc4db8a3f1cf6 0x45ca86890032 0x22dc0048b6b01a2)))) (q (q (q (w 0xcd462040118022 0x159c41940038006 0x1bc43d6804906fa 0x12044a3871f0006) (w 0x1b24362851517e2 0x26dc51f89df0ae2 0x1a24420883f0ef2 0x3440a48001172a)) (q (w 0xe5c004800396d6 0x22dc40882950022 0x666b288ac802b 0x120416f81831bd1) (w 0x26dc51f86c910c2 0xc34481f7107e 0x20440688001172a 0x5400883970012))) (q (q (w 0x361a001c005116e 0x8ec4398d730076 0xd64765401185de 0x251c38d871103e6) (w 0x7e1c48582802b 0x229a010c2f91ca5 0x134c67040278006 0x25c2014cca1152a)) (q (w 0x2a8c29f402b866e 0x2282016c5d90ca6 0x1502017c8b70b5e 0x1c018caa31936) (w 0x176c2ec8653063a 0x22847368d088067 0x38ba017c02f116e 0x9423e80370056))))) (q (q (q (q (w 0x1be401487b11152 0x183c36482f10e36 0x28fc4fe89f30c22 0x21043b28ca1107e) (w 0xae34288490ff2 0x1d9401585db0059 0x21243fc86110c1e 0x35ca015c5650d0a)) (q (w 0x229438881ed0c0a 0x326c74f835706b2 0x9046a0836a805b 0x141c3618007005a) (w 0x1a14420884b0e06 0x7c6fa8886805b 0x9430188a503da 0x1b24178871b0052))) (q (q (w 0x183c2ff802d1942 0x211c3b089f30c22 0xcc34288490ff2 0x21243fc86110c1e) (w 0xbc000802b0d0a 0x7e01388b1116e 0x96282843d0425 0x328417882ef18a9)) (q (w 0x21243fc87650d96 0x1a144238b65188e 0x22dc34289f3004a 0x7c01388b1004b) (w 0xae5908d088053 0xbc4177843d18a9 0xb636582131942 0xa400f802b116d)))) (q (q (q (w 0x22dc666801f941e 0x1ec422280f48053 0x544a386f90062 0x26bc51280230022) (w 0x1fe44ba88ad211a 0x27f442587031092 0x20fc4db8b611082 0x1a1c4238b65188e)) (q (w 0x11e401685070a0a 0x2d944f98c47004a 0x1fe441f89b7108e 0x22c445386871092) (w 0x22dc00f80010052 0x4600486a30006 0xda413887bb001d 0x22a465b847d00de))) (q (q (w 0x20a007c83f147e 0x22a465b89410092 0x3c2a2825b013e 0x186438a87350002) (w 0x15c474082df0bfe 0x28fc00886c90d8a 0x207a007c83f136e 0x1b142b88e8113be)) (q (w 0x19440078909136e 0x1ccc41f85650022 0x1a1439980171a12 0x3e342873313b6) (w 0x26ec26189e31285 0x3ec42487f91082 0x2a430c87c9004e 0x21043bc80110ca2)))))))) (q (q (q (q (q (w 0x20fc4db85710d8a 0x130c7108ee6802b 0x1944001801511f6 0x3c28887330022) (w 0x3e342883f136e 0x1de423881f5095d 0x2400788b6802b 0x564dd8014801f)) (q (w 0x1fcc4208b4f0a75 0x834288873f002a 0x5626184fb1392 0x141c4db89570041) (w 0x9fc127884d107e 0x5e46188d70d0a 0x189c00fcea10035 0x8600780110bce))) (q (q (w 0x3a047298bf51141 0x9ec76e800114a6 0x168c32885650042 0x255c4db8011001e) (w 0x860008689107e 0x179c36385ff003d 0x1a2441f89b70cde 0x7e00780110002)) (q (w 0x1a244208c45002d 0x7c13d80011dba 0x168c00886510042 0xb0c1934017801e) (w 0x5c45b401f827e 0x3d7c32b801a802f 0x74719801a8043 0x2e2f3800b0042)))) (q (q (q (w 0x2b6a00ec62d03ed 0x6c81d801306d2 0x2c313801d1a12 0x3c00b8001115a) (w 0x1dec54a40138022 0x1a2442089fd0a86 0x7c4f580e50e36 0x1c0c45182f705ea)) (q (w 0x1a1441f884b136e 0x2c01380130002 0x2c0f08011001e 0x2445b8011001e) (w 0x26dc00a8ee68017 0x130c27d883f01d2 0x168c3288ad3114e 0x4344883f136e))) (q (q (w 0xc0058011001e 0xe0028009116e 0x2c8c3aa80191151 0x1fe435589e9059a) (w 0x21244e88975136e 0x178c4208847107e 0x135434480e91576 0x1445a88b71d4e)) (q (w 0x2e00088a70006 0x22d445284d50fa5 0x24453800b0006 0x22d454988b08017) (w 0x2e453800b0006 0x251c003841916f1 0x2e0058008800f 0x15c440f8319192d))))) (q (q (q (w 0x344e48e7913aa 0x274445a804709f6 0x3a0442487f91082 0xc343883f136e) (w 0x22dc2b2800b16d6 0x14443888006801b 0x22d42688df10e96 0x211c5b2884113a2)) (q (w 0x2dac001883f136e 0x21044e886a901ee 0x342eb8b3f0d0e 0xc45b88b50016) (w 0x7c42ae4007800a 0x69a005c5e30d52 0x22d40058e8109b6 0x21044e889fd0a86))) (q (w 0x20fc4db884712ea 0x22b445b80030d0e 0x40048005000e 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h105 h114 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2807⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,Z1384,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z668 70),Z4121,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1573,(R u48 Z2388 48),Z3337⟩,⟨(R Z921 u3 3),Z1773,(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3825,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2829⟩,⟨⟨Z528,(R (R Z4048 u26 26) u90 90),Z528,Z528⟩,Z1445,Z2265,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z720 71),Z4154,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1601 32),Z2425,Z3386⟩,⟨Z953,(R (R Z1824 u44 44) u52 52),(R Z2699 u114 114),Z3629⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1178 32),Z2023,Z2847⟩,⟨⟨Z590,Z4068,Z590,Z590⟩,(R u32 Z1483 32),Z2329,Z3211⟩,⟨(R u48 (R u32 Z758 32) 48),(R u105 (R u65 Z1675 65) 105),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3445⟩,⟨Z1004,Z1850,(R (R Z2748 u113 113) u125 125),Z3663⟩⟩,⟨⟨⟨Z434,Z3881,Z434,Z434⟩,(R Z1344 u59 59),(R u121 (R u105 Z2104 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4089,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1535 32),Z2361,Z3295⟩,⟨(R u50 Z849 50),Z1730,(R (R u50 Z2566 50) u58 58),Z3512⟩,⟨(R Z1054 u69 69),(R Z1900 u69 69),(R u50 Z2770 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2811⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,Z1409,Z2201,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4127,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1579,Z2393,Z3352⟩,⟨Z931,Z1780,Z2680,Z3593⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2834⟩,⟨⟨Z561,(R (R Z4053 u26 26) u90 90),Z561,Z561⟩,(R Z1452 u61 61),Z2276,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1611 32) u64 64),(R Z2431 u112 112),Z3410⟩,⟨(R Z977 u52 52),Z1833,Z2712,Z3642⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1202,Z2038,Z2854⟩,⟨⟨(R Z601 u5 5),Z4074,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,(R u48 Z2333 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z792,Z1693,(R u57 (R u50 Z2497 50) 57),Z3488⟩,⟨(R Z1025 u5 5),Z1866,Z2753,Z3689⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3885,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,Z1353,(R u105 Z2112 105),Z2889⟩,⟨⟨(R u6 Z641 6),Z4107,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1539 32),Z2374,(R (R Z3315 u96 96) u112 112)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1746,Z2613,Z3519⟩,⟨(R u6 Z1067 6),(R u6 Z1912 6),Z2782,Z3733⟩⟩⟩,⟨⟨⟨⟨Z141,Z3789,Z141,Z141⟩,(R u7 Z1116 7),Z1958,Z2815⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,(R (R Z1422 u90 90) u96 96),(R Z2221 u123 123),Z3095⟩,⟨⟨(R u7 Z688 7),Z4131,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1584 u96 96),Z2398,Z3373⟩,⟨Z939,(R Z1794 u67 67),Z2690,Z3613⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3833,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2838⟩,⟨⟨Z574,(R (R Z4059 u26 26) u90 90),Z574,Z574⟩,Z1462,(R (R Z2301 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,(R u1 Z1644 1),(R u48 Z2439 48),Z3420⟩,⟨Z991,Z1839,(R Z2724 u61 61),Z3651⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),(R (R Z2061 u72 72) u112 112),Z2859⟩,⟨⟨Z612,Z4079,Z612,Z612⟩,Z1516,Z2337,Z3246⟩,⟨(R u1 Z804 1),(R u50 Z1701 50),(R u57 Z2505 57),Z3496⟩,⟨Z1037,(R Z1876 u5 5),(R u50 Z2758 50),Z3707⟩⟩,⟨⟨⟨Z477,Z4017,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2902⟩,⟨⟨(R u6 Z648 6),Z4111,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1544 32),(R Z2379 u112 112),Z3319⟩,⟨Z902,Z1752,(R (R Z2619 u52 52) u59 59),Z3531⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),Z2793,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3806,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2820⟩,⟨⟨(R Z524 u67 67),Z4044,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1431,Z2258,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1590 32),Z2420,Z3380⟩,⟨(R Z949 u67 67),Z1800,(R Z2694 u114 114),Z3617⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1168 32),Z2005,Z2843⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,(R Z1478 u125 125),(R u105 Z2309 105),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4166,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1659 1),(R u48 (R Z2457 u44 44) 48),Z3437⟩,⟨Z1000,Z1846,Z2730,Z3656⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3877,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1237 u26 26),(R u121 (R u105 Z2096 105) 121),Z2875⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2343 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u50 Z1710 50),(R u50 Z2560 50),Z3505⟩,⟨Z1045,Z1886,(R u50 Z2765 50),Z3713⟩⟩,⟨⟨⟨Z484,Z4022,Z484,Z484⟩,Z1375,Z2170,Z2909⟩,⟨⟨Z656,Z4117,Z656,Z656⟩,Z1552,(R u48 Z2384 48),Z3328⟩,⟨Z911,Z1763,Z2639,Z3555⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),(R Z2802 u114 114),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2808⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u32 Z1392 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3052⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1575,(R u48 Z2389 48),Z3339⟩,⟨Z926,Z1775,(R (R Z2646 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3826,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2830⟩,⟨⟨(R Z550 u44 44),(R (R Z4049 u26 26) u90 90),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1449,Z2269,Z3158⟩,⟨⟨(R u71 Z721 71),Z4155,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1604 32),Z2427,Z3388⟩,⟨Z954,(R (R Z1825 u44 44) u52 52),Z2700,Z3632⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1181 32),(R u48 Z2025 48),Z2849⟩,⟨⟨Z593,Z4071,Z593,Z593⟩,(R u32 Z1484 32),(R u48 Z2330 48),Z3231⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3446⟩,⟨Z1013,Z1851,(R Z2750 u125 125),Z3665⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3882,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R Z1345 u59 59),(R u121 (R u105 Z2106 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z633,Z4102,Z633,Z633⟩,(R u32 Z1536 32),Z2363,Z3301⟩,⟨(R u50 Z858 50),(R (R Z1743 u66 66) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3514⟩,⟨Z1057,(R Z1901 u69 69),(R u50 Z2771 50),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2812⟩,⟨⟨Z507,Z4034,Z507,Z507⟩,Z1410,(R u105 Z2207 105),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z679 70),Z4128,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1581 u96 96),Z2394,Z3353⟩,⟨Z933,Z1784,Z2681,Z3596⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2835⟩,⟨⟨Z562,(R (R Z4054 u26 26) u90 90),Z562,Z562⟩,(R Z1454 u61 61),Z2278,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1612 32) u64 64),(R Z2432 u112 112),Z3412⟩,⟨Z982,Z1834,(R Z2721 u61 61),Z3644⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3864,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1210 u72 72) u96 96),Z2043,Z2855⟩,⟨⟨(R Z602 u5 5),Z4075,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1496 32),Z2334,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z795 1),Z1695,(R u57 Z2499 57),Z3489⟩,⟨(R Z1027 u5 5),Z1869,(R u50 Z2754 50),Z3690⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3886,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,Z1356,Z2117,Z2890⟩,⟨⟨(R u6 Z642 6),Z4108,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1540 32),(R Z2376 u112 112),(R (R Z3316 u96 96) u112 112)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1748,(R (R Z2615 u52 52) u59 59),Z3521⟩,⟨(R u6 Z1069 6),(R u6 Z1914 6),Z2783,Z3735⟩⟩⟩,⟨⟨⟨⟨Z161,Z3801,Z161,Z161⟩,(R u7 Z1118 7),(R u7 Z1962 7),Z2817⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,(R (R Z1427 u90 90) u96 96),Z2251,Z3096⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1585 u96 96),Z2399,Z3375⟩,⟨Z942,(R Z1795 u67 67),Z2691,Z3614⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3835,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1158,(R u71 Z2002 71),Z2839⟩,⟨⟨Z575,(R (R Z4060 u26 26) u90 90),Z575,Z575⟩,Z1468,(R (R Z2302 u41 41) u61 61),Z3198⟩,⟨⟨Z739,Z4163,Z739,Z739⟩,(R u1 Z1647 1),(R u48 Z2444 48),Z3425⟩,⟨Z992,Z1840,(R Z2725 u61 61),Z3652⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3874,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1232 57),(R (R Z2062 u72 72) u112 112),Z2862⟩,⟨⟨Z616,Z4080,Z616,Z616⟩,Z1517,(R u48 Z2340 48),Z3247⟩,⟨(R u1 Z806 1),Z1704,(R u57 Z2506 57),Z3498⟩,⟨Z1039,Z1880,(R u50 Z2759 50),Z3708⟩⟩,⟨⟨⟨Z478,Z4018,Z478,Z478⟩,(R (R Z1372 u89 89) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨(R u6 Z650 6),Z4112,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1547,(R Z2381 u112 112),Z3320⟩,⟨Z903,Z1754,Z2626,Z3540⟩,⟨(R u6 Z1076 6),(R u6 Z1921 6),Z2794,Z3759⟩⟩⟩,⟨⟨⟨⟨Z187,Z3817,Z187,Z187⟩,(R u7 Z1129 7),(R u7 Z1971 7),Z2821⟩,⟨⟨(R Z525 u67 67),Z4045,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1433,Z2259,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1593 32),Z2421,Z3382⟩,⟨(R Z950 u67 67),Z1803,(R Z2695 u114 114),Z3618⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1172 32),Z2011,Z2844⟩,⟨⟨Z580,Z4065,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2315 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4167,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1661 u41 41),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3439⟩,⟨Z1001,Z1847,Z2736,Z3658⟩⟩,⟨⟨⟨Z421,Z3878,Z421,Z421⟩,Z1322,(R u121 (R u105 Z2098 105) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z4086,Z625,Z625⟩,(R Z1531 u96 96),(R u48 Z2345 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R Z1715 u2 2),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3506⟩,⟨Z1048,Z1890,(R u50 Z2766 50),Z3715⟩⟩,⟨⟨⟨Z486,Z4023,Z486,Z486⟩,(R u32 Z1380 32),Z2188,Z2910⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1553,(R u48 Z2385 48),Z3331⟩,⟨Z913,(R Z1768 u3 3),(R (R Z2641 u113 113) u123 123),Z3572⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),(R Z2804 u114 114),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2809⟩,⟨⟨(R Z500 u3 3),Z4031,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u32 Z1393 32),(R u105 Z2197 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1576,(R u48 Z2390 48),Z3341⟩,⟨Z928,Z1777,Z2678,Z3579⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3827,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2832⟩,⟨⟨(R Z552 u44 44),(R (R Z4051 u26 26) u90 90),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1450 u61 61),(R Z2271 u112 112),Z3178⟩,⟨⟨(R u71 Z723 71),Z4156,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1609 32) u64 64),(R Z2429 u112 112),Z3390⟩,⟨(R Z973 u52 52),Z1828,Z2703,Z3635⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1186 u8 8),(R u48 Z2028 48),Z2850⟩,⟨⟨Z596,Z4072,Z596,Z596⟩,(R u32 Z1485 32),(R u48 Z2331 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u105 (R u65 Z1681 65) 105),(R u57 (R u50 Z2493 50) 57),Z3452⟩,⟨Z1019,Z1852,(R (R Z2751 u113 113) u125 125),Z3666⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3883,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R Z1346 u59 59),(R u121 (R u105 Z2107 105) 121),Z2886⟩,⟨⟨(R u6 Z635 6),Z4103,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1537 32),Z2365,(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R Z866 u2 2) u26 26),(R (R Z1744 u66 66) u114 114),Z2594,Z3515⟩,⟨(R u6 Z1060 6),(R Z1904 u69 69),Z2777,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R u70 Z1951 70),Z2813⟩,⟨⟨Z510,Z4036,Z510,Z510⟩,Z1411,(R u105 Z2209 105),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z682,Z4129,Z682,Z682⟩,(R Z1582 u96 96),Z2395,Z3359⟩,⟨Z935,Z1786,Z2682,Z3602⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3831,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2836⟩,⟨⟨Z563,(R (R Z4057 u26 26) u90 90),Z563,Z563⟩,Z1456,(R (R Z2297 u41 41) u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1613 32) u64 64),(R Z2433 u112 112),Z3413⟩,⟨Z985,Z1835,(R Z2722 u61 61),Z3645⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3866,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1213 u72 72) u96 96),Z2049,Z2856⟩,⟨⟨Z609,Z4076,Z609,Z609⟩,(R u32 Z1497 32),Z2335,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R u57 Z2502 57),Z3491⟩,⟨Z1034,(R Z1874 u5 5),Z2755,Z3691⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4015,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,Z1365,Z2135,Z2896⟩,⟨⟨(R u6 Z644 6),Z4109,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1541 32),(R Z2377 u112 112),Z3317⟩,⟨Z898,Z1749,(R (R Z2616 u52 52) u59 59),Z3522⟩,⟨(R u6 Z1071 6),(R u6 Z1915 6),Z2787,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3803,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2818⟩,⟨⟨(R Z521 u67 67),Z4042,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1428,Z2252,Z3097⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1588 32),Z2401,Z3376⟩,⟨(R Z945 u67 67),(R Z1798 u67 67),Z2692,Z3615⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3837,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R u71 Z2003 71),Z2840⟩,⟨⟨Z577,(R (R Z4061 u26 26) u90 90),Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2304,Z3199⟩,⟨⟨(R u32 Z742 32),Z4164,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u1 Z1653 1),(R u48 Z2450 48),Z3427⟩,⟨Z994,Z1841,(R Z2726 u61 61),Z3653⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R (R Z2063 u72 72) u112 112),Z2863⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,(R (R Z1528 u90 90) u96 96),(R u48 Z2341 48),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z809 1),(R u50 Z1705 50),(R u50 Z2547 50),Z3500⟩,⟨Z1041,Z1881,(R u50 Z2760 50),Z3710⟩⟩,⟨⟨⟨Z480,Z4020,Z480,Z480⟩,(R Z1373 u123 123),(R (R Z2143 u44 44) u58 58),Z2907⟩,⟨⟨(R u6 Z651 6),Z4113,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1549,Z2382,Z3321⟩,⟨Z905,Z1757,Z2627,Z3543⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),(R Z2800 u114 114),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3823,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z2823⟩,⟨⟨(R Z526 u67 67),Z4046,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1434,Z2263,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4139,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1595 32),Z2422,Z3384⟩,⟨Z951,(R (R Z1820 u44 44) u52 52),(R Z2696 u114 114),Z3619⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3854,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1174 32),(R u48 Z2019 48),Z2845⟩,⟨⟨Z584,Z4066,Z584,Z584⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2320 105),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u48 Z752 48),(R u65 Z1670 65),(R (R u48 Z2459 48) u64 64),Z3441⟩,⟨Z1002,Z1848,Z2742,Z3660⟩⟩,⟨⟨⟨Z425,Z3879,Z425,Z425⟩,Z1336,(R u121 (R u105 Z2100 105) 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4087,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1533 u90 90) u96 96),Z2346,Z3291⟩,⟨(R (R Z840 u89 89) u113 113),Z1720,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3508⟩,⟨(R Z1051 u69 69),Z1892,Z2767,Z3716⟩⟩,⟨⟨⟨Z487,Z4026,Z487,Z487⟩,(R u32 Z1381 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2911⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1571,(R u48 Z2386 48),Z3333⟩,⟨Z916,(R Z1769 u3 3),(R (R Z2642 u113 113) u123 123),Z3574⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),(R Z2805 u114 114),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3782,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2810⟩,⟨⟨Z503,(R (R Z4032 u26 26) u90 90),Z503,Z503⟩,(R u32 Z1394 32),(R u105 Z2198 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4126,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1578,(R u48 Z2392 48),Z3351⟩,⟨Z929,Z1778,Z2679,Z3591⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3828,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2833⟩,⟨⟨(R Z553 u44 44),(R (R Z4052 u26 26) u90 90),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1451 u61 61),(R Z2272 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4157,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1610 32) u64 64),(R Z2430 u112 112),Z3403⟩,⟨(R Z976 u52 52),Z1830,Z2706,Z3641⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R Z2034 u8 8),Z2853⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,Z1490,(R u48 Z2332 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u105 (R u65 Z1684 65) 105),(R u57 (R u50 Z2496 50) 57),Z3456⟩,⟨Z1022,Z1860,(R (R Z2752 u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3884,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R Z1347 u59 59),(R u121 (R u105 Z2109 105) 121),Z2888⟩,⟨⟨(R u6 Z638 6),Z4104,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1538 32),Z2372,(R (R Z3314 u96 96) u112 112)⟩,⟨Z872,(R (R Z1745 u66 66) u114 114),Z2606,Z3517⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),Z2781,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3787,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),Z1952,Z2814⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1421,Z2214,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z686,Z4130,Z686,Z686⟩,(R Z1583 u96 96),Z2396,Z3372⟩,⟨Z937,Z1789,Z2683,Z3603⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3832,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2837⟩,⟨⟨Z567,(R (R Z4058 u26 26) u90 90),Z567,Z567⟩,Z1457,(R (R Z2299 u41 41) u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1640,(R u48 Z2437 48),Z3417⟩,⟨Z986,Z1837,Z2723,Z3649⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),(R (R Z2059 u72 72) u112 112),Z2857⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,(R Z1506 u26 26),Z2336,Z3245⟩,⟨(R u1 Z800 1),Z1698,(R u57 Z2503 57),Z3495⟩,⟨Z1035,(R Z1875 u5 5),Z2756,Z3696⟩⟩,⟨⟨⟨Z474,(R (R Z4016 u26 26) u90 90),Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2897⟩,⟨⟨(R u6 Z647 6),Z4110,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1543 32),(R Z2378 u112 112),Z3318⟩,⟨Z900,Z1751,(R (R Z2618 u52 52) u59 59),Z3524⟩,⟨(R u6 Z1073 6),(R u6 Z1918 6),Z2788,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3805,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2819⟩,⟨⟨(R Z522 u67 67),Z4043,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1429,Z2257,Z3098⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1589 32),Z2419,Z3378⟩,⟨(R Z947 u67 67),Z1799,Z2693,Z3616⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1164,(R u71 Z2004 71),Z2841⟩,⟨⟨Z578,(R (R Z4062 u26 26) u90 90),Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2307 105),Z3200⟩,⟨⟨(R u32 Z745 32),Z4165,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1656 1),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3434⟩,⟨Z998,Z1843,Z2729,Z3654⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3876,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1235 57),(R u121 (R u105 Z2093 105) 121),Z2869⟩,⟨⟨Z619,Z4084,Z619,Z619⟩,(R (R Z1529 u90 90) u96 96),(R u48 Z2342 48),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z821 65),(R u50 Z1707 50),(R u50 Z2551 50),Z3501⟩,⟨Z1043,Z1884,(R u50 Z2764 50),Z3712⟩⟩,⟨⟨⟨Z481,Z4021,Z481,Z481⟩,(R (R Z1374 u89 89) u123 123),(R Z2169 u122 122),Z2908⟩,⟨⟨(R u6 Z653 6),Z4114,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1550,(R u48 Z2383 48),Z3327⟩,⟨Z907,Z1760,Z2630,Z3550⟩,⟨Z1079,(R u6 Z1924 6),(R Z2801 u114 114),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3824,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1132,(R u7 Z1976 7),Z2824⟩,⟨⟨Z527,Z4047,Z527,Z527⟩,Z1440,Z2264,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4153,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1599 32),Z2424,Z3385⟩,⟨Z952,(R (R Z1823 u44 44) u52 52),(R Z2697 u114 114),Z3620⟩⟩,⟨⟨⟨Z368,Z3858,Z368,Z368⟩,Z1176,(R u48 Z2022 48),Z2846⟩,⟨⟨Z586,Z4067,Z586,Z586⟩,Z1481,(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3443⟩,⟨Z1003,Z1849,(R (R Z2747 u113 113) u125 125),Z3661⟩⟩,⟨⟨⟨Z428,Z3880,Z428,Z428⟩,Z1339,(R u121 (R u105 Z2102 105) 121),(R Z2883 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4088,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1534,Z2348,Z3292⟩,⟨Z845,Z1721,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3510⟩,⟨(R Z1053 u69 69),Z1895,Z2768,Z3718⟩⟩,⟨⟨⟨Z490,Z4027,Z490,Z490⟩,(R u32 Z1382 32),(R (R Z2192 u41 41) u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1572,(R u48 Z2387 48),Z3335⟩,⟨(R Z919 u3 3),(R Z1772 u3 3),(R (R Z2644 u113 113) u123 123),Z3575⟩,⟨(R u70 Z1093 70),(R u70 Z1940 70),Z2806,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
