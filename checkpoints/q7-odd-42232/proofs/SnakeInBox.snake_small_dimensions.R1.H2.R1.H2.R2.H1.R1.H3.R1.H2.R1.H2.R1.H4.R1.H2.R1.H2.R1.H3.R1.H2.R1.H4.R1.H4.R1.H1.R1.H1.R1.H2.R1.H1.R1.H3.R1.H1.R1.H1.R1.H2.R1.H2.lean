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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 120410416439491) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 1785946) (lf 118208171532435) (lf 118208171532435)) (lf 170428060712982) (lf 51132995624981) (lf 69826438225983)) (node (lf 4228112411) (lf 68723839311917) (lf 139103053717661) (lf 3162395)) (node (lf 127005338443943) (lf 141300197728441) (lf 59930565173291) (lf 3277149))) (node (node (node (lf 13691617436) (lf 105565196386356) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 14027432139) (lf 9372026984762365821102)) (node (node (lf 88520954912905) (lf 131957099724906) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 52232641470535) (lf 141304359002353)) (node (lf 35736342749209) (lf 139101174472877) (lf 140202699579599) (lf 3244331)) (node (lf 101716168335497) (lf 13624713411) (lf 68727060930667) (lf 3391851))) (node (node (node (lf 1220755) (lf 128655343566906) (lf 1220755) (lf 1220755)) (lf 11216124835161333661736) (lf 6375989319) (lf 9445818464107210014928)) (node (lf 120409073885339) (lf 1116998273120764072) (lf 52233044189211) (lf 3195139)) (node (lf 11476967587) (lf 69823350956063) (lf 7315431461) (lf 3424567)) (node (lf 102816082665643) (lf 13893165251) (lf 139104127639757) (lf 3539315))) (node (node (node (lf 117108525703317) (lf 119860995244116) (lf 117108525703317) (lf 117108525703317)) (lf 1532067) (lf 14027448525) (lf 2072701)) (node (lf 10805813403) (lf 105015911211163) (lf 120960977551514) (lf 3195149)) (node (lf 99517413499043) (lf 1144019871287689390) (lf 127558852591782) (lf 3547567)) (node (lf 3288703013) (lf 15637979273) (lf 62129856897071) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 981897982156300482) (lf 140203907735759)) (node (node (lf 1253401) (lf 139652607492186) (lf 1253401) (lf 1253401)) (lf 3825639465) (lf 5704818709) (lf 1720444884026638398)) (node (lf 6375858207) (lf 95507501207548606221221916) (lf 1135028616763637916) (lf 3178785)) (node (lf 126455515504802) (lf 9445602264933595545776) (lf 13355929156955920744490) (lf 3514795))) (node (node (node (lf 1695903) (lf 1474612) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 14027432133) (lf 1657386792662171696)) (node (node (lf 828750302635278484) (lf 136355548954736) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279021593) (lf 122609976533143) (lf 141304358904001)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 1144036915530088606) (lf 3440943)) (node (lf 6789194545579406164104) (lf 5704818755) (lf 7315742765) (lf 3309933))) (node (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 14027448519) (lf 9445818464106941382832)) (node (lf 837756402579759250) (lf 34638710399019) (lf 52232909905947) (lf 3293443)) (node (lf 1400995) (lf 69823216705567) (lf 1603340847549022244) (lf 3391803)) (node (lf 129205167038635) (lf 15503843527) (lf 1135039063399416012) (lf 3424633))) (node (node (node (lf 954848893111279762) (lf 131955623329876) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661720085) (lf 5839167571) (lf 208915598639164)) (node (lf 10805813397) (lf 35738222026805) (lf 51133398294557) (lf 3326221)) (node (lf 98967590576290) (lf 1144019321196232862) (lf 16175145191) (lf 3227975)) (node (lf 7315234853) (lf 127556637982856) (lf 61030076833871) (lf 3473791)))) (node (node (node (node (lf 17716936713) (lf 1376296) (lf 17716936713) (lf 17716936713)) (lf 4228243495) (lf 5436448843) (lf 131407411994799)) (node (node (lf 3825410069) (lf 2031736) (lf 3825410069) (lf 3825410069)) (lf 4362543129) (lf 120960574849172) (lf 141304358756543)) (node (lf 14966595743) (lf 139101174472891) (lf 69825364451407) (lf 3309861)) (node (lf 31339370061861) (lf 1597507) (lf 131407411765419) (lf 3457381))) (node (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 15906480325) (lf 132507192074417)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 122060220711062) (lf 141303956250817)) (node (lf 105563922071704) (lf 1564735) (lf 876643) (lf 3309873)) (node (lf 8560118009301034123400) (lf 14295802051) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 46732801155093) (lf 1572928) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 14966972619) (lf 25233924152)) (node (lf 1946378261) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3482023)) (node (lf 3557072931) (lf 106115691405487) (lf 1612349146651181126) (lf 3277117)) (node (lf 837765199746654370) (lf 127008023109831) (lf 1135039063399170220) (lf 3187075))) (node (node (node (lf 2080579607) (lf 119861129461846) (lf 2080579607) (lf 2080579607)) (lf 1387141674136010772) (lf 6107619411) (lf 141304224522429)) (node (lf 14832607389) (lf 33539064504365) (lf 68725718556701) (lf 3260687)) (node (lf 56628003282983) (lf 11806208975238779568160) (lf 15638257833) (lf 3342667)) (node (lf 12684992683) (lf 58829979623499) (lf 69826438291535) (lf 98966247473176)))) (node (node (node (node (lf 147339658756124) (lf 136350717116456) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 6241787981) (lf 140203773452463)) (node (node (lf 101715094462613) (lf 131956831289446) (lf 101715094462613) (lf 101715094462613)) (lf 8120639513) (lf 120960574849172) (lf 140754602934462)) (node (lf 12819095703) (lf 139100906021021) (lf 140202699612375) (lf 3457321)) (node (lf 10920724719606218129416) (lf 5033746499) (lf 129758144315562) (lf 3424615))) (node (node (node (lf 5570256915) (lf 116560715481146) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 5436465223) (lf 141303419347153)) (node (lf 10404368998033204142098) (lf 136902151184553) (lf 8120885273) (lf 1157564758855909568)) (node (lf 2886000675) (lf 4362592303) (lf 6913024067) (lf 3473717)) (node (lf 58827831861283) (lf 1630279) (lf 110016824881924623630434348) (lf 3359091))) (node (node (node (lf 117108257235091) (lf 136352327729216) (lf 117108257235091) (lf 117108257235091)) (lf 1080969475564880040) (lf 16040845519) (lf 17181909176)) (node (lf 6241394717) (lf 12685107371) (lf 122610245001371) (lf 3211529)) (node (lf 3557138469) (lf 140200686117023) (lf 131407277777095) (lf 3375425)) (node (lf 3288703019) (lf 13356277897) (lf 62129856929871) (lf 3416479))) (node (node (node (lf 10256777031044749778962) (lf 131955757547606) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12148056213) (lf 6107586579) (lf 140754468700348)) (node (lf 2214846487) (lf 68723570860061) (lf 121510733455517) (lf 3178773)) (node (lf 6912598055) (lf 106115691389105) (lf 16712016041) (lf 3424599)) (node (lf 15906250925) (lf 12175328513094859710530) (lf 110621361574202983892762670) (lf 1245208))))) (node (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (lf 3288719403) (lf 129206509461699) (lf 140203907735783)) (node (node (lf 86871620378770) (lf 126458467762266) (lf 86871620378770) (lf 86871620378770)) (lf 1396149973103722518) (lf 46734814781461) (lf 210015244632158)) (node (lf 6375596059) (lf 68723839311901) (lf 1135028616763703500) (lf 3195163)) (node (lf 127005338427555) (lf 141300197728417) (lf 61030076801067) (lf 3277151))) (node (node (node (lf 385055) (lf 116560312827956) (lf 385055) (lf 385055)) (lf 12819226795) (lf 13758980293) (lf 9372026984762097385646)) (node (node (lf 101715631349909) (lf 136355146301546) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119913) (lf 47834326425623) (lf 141304359002305)) (node (lf 35736342732825) (lf 139101174472861) (lf 140202699579551) (lf 3260715)) (node (lf 128104447385737) (lf 13624729795) (lf 62129722712109) (lf 3441003))) (node (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 7449731143) (lf 9445818464107210014896)) (node (lf 120407194820755) (lf 1116998273120764056) (lf 51133398278219) (lf 3219847)) (node (lf 1351843) (lf 4228341791) (lf 195720318304324) (lf 3473719)) (node (lf 129204361732267) (lf 14430036163) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 117110136316053) (lf 1736788) (lf 117110136316053) (lf 117110136316053)) (lf 1532051) (lf 16174948559) (lf 68726792364093)) (node (lf 10537361557) (lf 12550758555) (lf 122060489179290) (lf 3244301)) (node (lf 99517413531813) (lf 1144019871287689374) (lf 1071984270166769830) (lf 3195205)) (node (lf 4094042157) (lf 127557309087940) (lf 69826572574799) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 1053955576194228418) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 1884262) (lf 18143619768341) (lf 18143619768341)) (lf 3825639449) (lf 12544200348022960848916) (lf 1720444884026638398)) (node (lf 10805829787) (lf 95509714830349899919622172) (lf 1135028616360984732) (lf 3277089)) (node (lf 1384489) (lf 9445602264933595545760) (lf 13355938164155175485482) (lf 3375461))) (node (node (node (lf 1695919) (lf 126455917625396) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14832771277) (lf 1657386792661942320)) (node (node (lf 828746454143238280) (lf 138554572243056) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703145) (lf 14899929286) (lf 141304224751857)) (node (lf 88521290514584) (lf 9298023808194401697964) (lf 1144036915530023070) (lf 3178801)) (node (lf 8560118009301034123428) (lf 5704884293) (lf 8389533805) (lf 3285391))) (node (node (node (lf 29138736029715) (lf 116561118134336) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 14966989007) (lf 811091)) (node (lf 981871590655615122) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 3350935)) (node (lf 1351717) (lf 8523341871) (lf 195720318058532) (lf 3440955)) (node (lf 129204361715875) (lf 15503909063) (lf 1135039063399415980) (lf 3449251))) (node (node (node (lf 954862087250813074) (lf 136353669906516) (lf 954862087250813074) (lf 954862087250813074)) (lf 1387141674337476644) (lf 6107603027) (lf 1711436585126035516)) (node (lf 14832378013) (lf 35738222026797) (lf 68725718605901) (lf 3162383)) (node (lf 1368103) (lf 1581121) (lf 132506789404841) (lf 3342663)) (node (lf 7315365933) (lf 127557309087880) (lf 61030076833839) (lf 3506559)))) (node (node (node (node (lf 11342651529) (lf 126455112319016) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 5167996997) (lf 140203773485263)) (node (node (lf 2214797321) (lf 2064508) (lf 2214797321) (lf 2214797321)) (lf 8120705081) (lf 14765695124) (lf 140203773386943)) (node (lf 10671579287) (lf 103916399665325) (lf 69825364451359) (lf 3309863)) (node (lf 10920724719606218145828) (lf 4765294659) (lf 130857723322570) (lf 3539301))) (node (node (node (lf 5570207763) (lf 138550545711156) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 15906611405) (lf 141303419363537)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 122060220711062) (lf 1157564759124410608)) (node (lf 1335331) (lf 4362592315) (lf 811075) (lf 3375413)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 16040714443) (lf 141303956185273)) (node (lf 4093878299) (lf 1414164371814563866) (lf 122610379350219) (lf 3547567)) (node (lf 29140078370853) (lf 106115691405471) (lf 1612349146651181094) (lf 3309885)) (node (lf 1053937981860438178) (lf 1035945575865442498) (lf 1957999) (lf 3219847))) (node (node (node (lf 5838675991) (lf 1753174) (lf 5838675991) (lf 5838675991)) (lf 11363464596172608667668) (lf 5839151171) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 12839352759550854397980) (lf 3293455)) (node (lf 6912548903) (lf 11806208975238511067168) (lf 16712081641) (lf 3178833)) (node (lf 15906218155) (lf 58829979639883) (lf 69826438291503) (lf 102264782405656)))) (node (node (node (node (lf 1417373) (lf 138549740404776) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 6241755205) (lf 9372026984762366017742)) (node (node (lf 88520954929289) (lf 136354877866086) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542185) (lf 1761367) (lf 1153061708313116862)) (node (lf 14966579351) (lf 106115557138605) (lf 122610245099679) (lf 3522857)) (node (lf 101716168335525) (lf 5570617411) (lf 130857655943338) (lf 3457383))) (node (node (node (lf 10109185061857406386195) (lf 117660227125306) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 11215908654132681343016) (lf 6376005711) (lf 141303419347121)) (node (lf 102815008792731) (lf 136902151184537) (lf 8120868889) (lf 1157563659344281792)) (node (lf 6644097059) (lf 4362592287) (lf 6913024035) (lf 3522869)) (node (lf 10994520702001000833058) (lf 56630687883331) (lf 139104396091627) (lf 3391859))) (node (node (node (lf 117108525670547) (lf 138551351017536) (lf 117108525670547) (lf 117108525670547)) (lf 1532085) (lf 8781650092566125297862) (lf 16712007864)) (node (lf 4093878293) (lf 12685107355) (lf 122060556427466) (lf 3227913)) (node (lf 10773132750418941878306) (lf 140200551866543) (lf 131407143297191) (lf 3408193)) (node (lf 3020251173) (lf 14027382921) (lf 62129856929839) (lf 3441021))) (node (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 1744981) (lf 1153060608667254972)) (node (lf 4228128799) (lf 35738221977645) (lf 139103053766861) (lf 3227925)) (node (lf 10847144907794660253730) (lf 141300197744825) (lf 1117024664621465768) (lf 3359067)) (node (lf 12684992677) (lf 120410282221763) (lf 132507192090855) (lf 126454038577176))))) (node (node (node (node (node (lf 141841429446674) (lf 98967321215016) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 129207314800843) (lf 132507192058063)) (node (node (lf 117657945956498) (lf 128657491050586) (lf 117657945956498) (lf 117657945956498)) (lf 1515577) (lf 6241820741) (lf 210015244632126)) (node (lf 4228112407) (lf 68723570810925) (lf 995415378645057692) (lf 3244315)) (node (lf 95668787273890) (lf 141300197630113) (lf 13355938164705535475786) (lf 3318163))) (node (node (node (lf 148439304618014) (lf 117659824472116) (lf 148439304618014) (lf 148439304618014)) (lf 16040452267) (lf 14832738507) (lf 1974385)) (node (node (lf 101715094446217) (lf 138554169589866) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 52232641372183) (lf 141304358969585)) (node (lf 1297054836638056472) (lf 139100905971885) (lf 1144036915530088654) (lf 3309867)) (node (lf 101716705222793) (lf 111063963566275) (lf 8389501035) (lf 3457387))) (node (node (node (lf 1237139) (lf 136351925076026) (lf 1237139) (lf 1237139)) (lf 106114751783085) (lf 7449862223) (lf 8892402629997261095088)) (node (lf 120409073901723) (lf 1116994424494424216) (lf 51133398278171) (lf 3227907)) (node (lf 11476983971) (lf 8523341883) (lf 195720318304292) (lf 3522871)) (node (lf 102815948431523) (lf 15503777987) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 102266662305938) (lf 16174948557) (lf 208915598770268)) (node (lf 12684861595) (lf 855787295844155546) (lf 1810525) (lf 3260685)) (node (lf 94569275629730) (lf 9371810785588751483038) (lf 130857387475110) (lf 3227973)) (node (lf 7315267629) (lf 114362498449544) (lf 69826572574767) (lf 3408255)))) (node (node (node (node (lf 13020446866) (lf 117659019165736) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 1053962173398221003) (lf 140203773485287)) (node (node (lf 13745439023113) (lf 1917034) (lf 13745439023113) (lf 13745439023113)) (lf 8120639541) (lf 121510330671253) (lf 141304358887647)) (node (lf 10805829783) (lf 106115557187757) (lf 1826911) (lf 3178789)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 131407546245323) (lf 3391845))) (node (node (node (lf 13825851550) (lf 128654940913716) (lf 13825851550) (lf 13825851550)) (lf 8781505959783715651750) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 828750302635278472) (lf 139654083887216) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288703129) (lf 14899929238) (lf 141304224751809)) (node (lf 105563922088092) (lf 9298023808194401697948) (lf 1144036915261587614) (lf 3211569)) (node (lf 8560081976655523119240) (lf 1459212463857246274) (lf 7584194637) (lf 3309935))) (node (node (node (lf 46732801122323) (lf 117660629778496) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 16040730831) (lf 24831082578)) (node (lf 1286173) (lf 1414164371881812010) (lf 12765570287955625000986) (lf 3416479)) (node (lf 29139809902627) (lf 8523341855) (lf 1892455) (lf 3522875)) (node (lf 129205167055019) (lf 127007486173379) (lf 1080994218401956012) (lf 3473785))) (node (node (node (lf 954862087519248530) (lf 138552693194836) (lf 954862087519248530) (lf 954862087519248530)) (lf 1387141674337476628) (lf 5704933443) (lf 1711436585126035516)) (node (lf 12684861589) (lf 35738222026781) (lf 68725718605853) (lf 3211535)) (node (lf 2751782947) (lf 35738356260913) (lf 16712016103) (lf 3195211)) (node (lf 11879686315) (lf 127557309071496) (lf 69826438324303) (lf 3539327)))) (node (node (node (node (lf 11275534473) (lf 128654135607336) (lf 11275534473) (lf 11275534473)) (lf 7449600047) (lf 6241755211) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 2080894) (lf 88520954929301) (lf 88520954929301)) (lf 3825541145) (lf 14295793812) (lf 140754603065566)) (node (lf 12819095707) (lf 139100906021045) (lf 12913148743045081579550) (lf 3375401)) (node (lf 10920724715757726105608) (lf 5033730115) (lf 130857723322538) (lf 3359079))) (node (node (node (lf 1812127763) (lf 139650057355316) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 8707854109071898132676) (lf 141303419363505)) (node (lf 50031738724379) (lf 136901614280857) (lf 8120885333) (lf 1157564759124410560)) (node (lf 2617548835) (lf 35738356244527) (lf 811043) (lf 3391797)) (node (lf 1400875) (lf 14295867589) (lf 8389501005) (lf 3457393))) (node (node (node (lf 10182981046451145187346) (lf 128655746220096) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1080961229026328744) (lf 14966972615) (lf 17181909224)) (node (lf 6241361947) (lf 12819341499) (lf 122610379350171) (lf 3383707)) (node (lf 3020234789) (lf 140200686117051) (lf 1612345298024710182) (lf 3277119)) (node (lf 1053944579064422562) (lf 14027382981) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 12416622741) (lf 5839151123) (lf 140754468831452)) (node (lf 1302559) (lf 68723570860085) (lf 121510733455565) (lf 3326223)) (node (lf 56628003266595) (lf 11806208974138999439392) (lf 136905372803241) (lf 3342673)) (node (lf 11879686309) (lf 58829979607107) (lf 110620845065368920025317422) (lf 105563317338136)))) (node (node (node (node (lf 1679517) (lf 139649252048936) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 7315497029) (lf 9372026984762366017710)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542169) (lf 6376054855) (lf 140203706269886)) (node (lf 14966841503) (lf 106115557138589) (lf 140202699612367) (lf 3162411)) (node (lf 92919941079177) (lf 6644392003) (lf 1941613) (lf 3539303))) (node (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126824) (lf 7449747535) (lf 141303419314385)) (node (lf 120407194837147) (lf 136901614182553) (lf 1794139) (lf 3162371)) (node (lf 6644129827) (lf 8523358271) (lf 7181459523) (lf 3359031)) (node (lf 10994736874783114616866) (lf 56630687948871) (lf 132507057873101) (lf 3424627))) (node (node (node (lf 117110136283283) (lf 139650862661696) (lf 117110136283283) (lf 117110136283283)) (lf 1482915) (lf 1712209) (lf 140754200363192)) (node (lf 6241361941) (lf 12819325099) (lf 122060556427418) (lf 3260681)) (node (lf 95119098552483) (lf 140200551866527) (lf 130857454854342) (lf 3440961)) (node (lf 4094009387) (lf 15637995657) (lf 69826572574823) (lf 3473789))) (node (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 170428463513638) (lf 5704933445) (lf 139104060407996)) (node (lf 6375612447) (lf 35738221977629) (lf 139103053766813) (lf 3277077)) (node (lf 96218610196643) (lf 141300197744817) (lf 1925227) (lf 3391835)) (node (lf 15906218149) (lf 129206375243971) (lf 140203907735787) (lf 131951596797976))))) (node (node (node (node (node (lf 1335443) (lf 102265856147496) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 129207314768067) (lf 132507192058031)) (node (node (lf 117658348609682) (lf 138553095848026) (lf 117658348609682) (lf 117658348609682)) (lf 4362543157) (lf 6241820693) (lf 210015244501054)) (node (lf 6375596055) (lf 68723570810909) (lf 1135028616763703452) (lf 3277083)) (node (lf 126455112851618) (lf 7121298999747529801888) (lf 13355938164705535475754) (lf 3342687))) (node (node (node (lf 1433759) (lf 119858847760436) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 15906480331) (lf 1657386792662171728)) (node (node (lf 720660063086346376) (lf 139653681234026) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023593) (lf 12617996332616565440534) (lf 141304358969537)) (node (lf 106113677910169) (lf 139100905971869) (lf 1004422578034032798) (lf 3326251)) (node (lf 128105521225897) (lf 1613893) (lf 7315742797) (lf 3178861))) (node (node (node (lf 1269907) (lf 138550948364346) (lf 1269907) (lf 1269907)) (lf 132503030849709) (lf 14027448523) (lf 9445818464107209818288)) (node (lf 120409073868947) (lf 1531963) (lf 52232909905995) (lf 3260675)) (node (lf 1368227) (lf 69823216705583) (lf 195719646969892) (lf 3359035)) (node (lf 129204227498147) (lf 14430101703) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 810733705035423890) (lf 128657088397396) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 131955422773452) (lf 208915598770236)) (node (lf 14832345243) (lf 1548349) (lf 68725718605909) (lf 3293453)) (node (lf 98967322140834) (lf 1144019871287591070) (lf 136905372803303) (lf 3211591)) (node (lf 4094009381) (lf 1044949476048404616) (lf 69826438324327) (lf 3441023)))) (node (node (node (node (lf 1122313) (lf 119858042454056) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 1679437) (lf 131407411994831)) (node (node (lf 1677910037) (lf 1966192) (lf 1677910037) (lf 1677910037)) (lf 4362543145) (lf 14765695172) (lf 141304358887615)) (node (lf 12819112095) (lf 106115557187741) (lf 69825364451415) (lf 3227941)) (node (lf 31338833174565) (lf 9445602263833815416992) (lf 131407546245291) (lf 3424613))) (node (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 14832738501) (lf 141303419363561)) (node (node (lf 828750302635262088) (lf 138555109113976) (lf 828750302635262088) (lf 828750302635262088)) (lf 136902151184565) (lf 14430027926) (lf 141304224686273)) (node (lf 105563922088088) (lf 9298023808193998979228) (lf 843875) (lf 3260721)) (node (lf 8560118005452542083208) (lf 13758931139) (lf 7584194605) (lf 3375473))) (node (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 13893198023) (lf 2039929)) (node (lf 2214830107) (lf 1414164371881811994) (lf 12765570287955624935450) (lf 3449251)) (node (lf 2751766563) (lf 96114251527134608856825886) (lf 61029808365607) (lf 3178813)) (node (lf 129205167022243) (lf 127008023044291) (lf 1135037413930401964) (lf 3539321))) (node (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 1387139475112755220) (lf 5704933395) (lf 141304224653533)) (node (lf 14832345237) (lf 68723839311931) (lf 68725718556749) (lf 3244303)) (node (lf 56627600613411) (lf 11806208975238779568176) (lf 136904835915945) (lf 3293515)) (node (lf 11611234469) (lf 1663051) (lf 69826438324271) (lf 92369177608216)))) (node (node (node (node (lf 630829) (lf 131952670539816) (lf 630829) (lf 630829)) (lf 91277957943850287122169894) (lf 5436448837) (lf 140203773452495)) (node (node (lf 84122774184073) (lf 128658296356966) (lf 84122774184073) (lf 84122774184073)) (lf 8120639529) (lf 120960574849172) (lf 140754603065534)) (node (lf 14966579355) (lf 139100906021037) (lf 122610245099727) (lf 3408169)) (node (lf 10920724719606218145800) (lf 5570601027) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 5436465227) (lf 141303419347177)) (node (lf 10404224882845128286226) (lf 106115288604825) (lf 5839167513) (lf 1157564759124345024)) (node (lf 2885984291) (lf 69823350956091) (lf 7181492323) (lf 3424565)) (node (lf 58827831894059) (lf 116561924366530) (lf 8389500973) (lf 3482023))) (node (node (node (lf 99516071190675) (lf 131954281152576) (lf 99516071190675) (lf 99516071190675)) (lf 1080969475564880044) (lf 16040714439) (lf 140754200363192)) (node (lf 4093911069) (lf 105016045559979) (lf 121510733373595) (lf 3178761)) (node (lf 3557105701) (lf 140200686117039) (lf 1612349146650951718) (lf 3350935)) (node (lf 1417261) (lf 15637995717) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 5838725143) (lf 128657222615126) (lf 5838725143) (lf 5838725143)) (lf 12685058197) (lf 6107586627) (lf 140754468831420)) (node (lf 2214846491) (lf 68723570860077) (lf 139103053766869) (lf 3391763)) (node (lf 6912532515) (lf 141300197744829) (lf 16175145129) (lf 3424597)) (node (lf 12685025453) (lf 12175256455500821782594) (lf 110621361578709332567638062) (lf 117657945423896)))) (node (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 101715094462601) (lf 139653412798566) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 6376054807) (lf 141304359002361)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 140202699612319) (lf 3195179)) (node (lf 101716705222823) (lf 13356277955) (lf 7584194667) (lf 3359083))) (node (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 11216124835161333678124) (lf 5302214727) (lf 141303419314353)) (node (lf 120407060603027) (lf 864792845361676440) (lf 52233044189259) (lf 3187075)) (node (lf 11208532131) (lf 69823350956079) (lf 7315677221) (lf 3408183)) (node (lf 96218878664867) (lf 1468220762757849154) (lf 132507057873069) (lf 3473779))) (node (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 1482899) (lf 184723389923404) (lf 140754200363192)) (node (lf 6241624093) (lf 12819325083) (lf 999920078253801626) (lf 3178765)) (node (lf 99517145063587) (lf 864796144299262110) (lf 130857454854310) (lf 3522881)) (node (lf 7315234859) (lf 15638077637) (lf 62129856897103) (lf 3539325))) (node (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 170428463513622) (lf 5704933397) (lf 2089087)) (node (lf 2080595991) (lf 68723839311925) (lf 139103053717709) (lf 3227927)) (node (lf 127004935774371) (lf 141300197744801) (lf 61030211084331) (lf 3490139)) (node (lf 15906349229) (lf 129207314784459) (lf 132507192090831) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218c45ac4b510e5 0x208245cc891116f 0x125245dc28d0526 0x17424a48bd80c6) (w 0x23061d08592917f 0x19443dc87e30f89 0x231614988c38c9a 0x1994463c6cf0fb5)) (q (w 0x232e37680249193 0x9436087d30dd9 0x5dc0bc88cd800a 0x234620083a4919f) (w 0xf2c25548d38782 0x235e17f866691ab 0xd1434248d98b56 0x237628e84da91b7))) (q (q (w 0x170401048df880a 0x1f8c39e48e18b86 0x9f4472c7c511c7 0x1af43e886de91cf) (w 0x23ae00288e98032 0x12476c4070b31 0x1afc02686bd8d7a 0x23c62ea855291df)) (q (w 0x64370c6c30dc1 0x1a6247ac6ed11e7 0x98c00648f78d3e 0x238247dc26111f3) (w 0x13ec01048fd8632 0x140ac88e891ff 0x240625588b891d3 0x9fa481c17304f9)))) (q (q (q (w 0x1b443c8490580e6 0x241e3e685430f23 0x9ba484c0c709b9 0x148c34e490b8092) (w 0x1edc3cd490d86ba 0x20a2488c743121f 0x1f1a489c7f900a2 0x245e3c689158fb2)) (q (w 0x182448cc6a10d29 0xd741ad802c9237 0x247e0e082e4923b 0x1c52490c4270ce9) (w 0x222a38ac7950fc6 0x14c42c549238baa 0x249635286948b17 0x1e7a493c22b0059))) (q (q (w 0x24ae3ea89298fc6 0x14c42d288d70b0a 0x14c42d28584925b 0x24c6302802c925f) (w 0x24ce0bf856f0ac1 0x24d6298859f0b0d 0x249a49bc1cf0b35 0x14cc002493988ae)) (q (w 0x2482361c6c30d82 0xc6c0104921884a 0x109421985988637 0x151249dc0f10a12) (w 0x10bc010493d8a5e 0x25063f18794927f 0x1c8a4a1c2f504d5 0x12ba391c7070f56))))) (q (q (q (q (w 0xc7c33b49458796 0x245439a49478d46 0x1da63e18768922b 0x195a4a4c3cb0ac1) (w 0x1f9a4a5c2af0d62 0x1a8c33a494d8f96 0x1d1e36a8746929f 0x14bc2a34951859a)) (q (w 0x254e3e386cd0f1a 0x1eca4aac5190965 0x1f124abc7c90f96 0x1f8c3f049599282) (w 0x1a144aec7c512b7 0x25863c8873892bf 0xacc32d49638a8e 0x259e356865892cb))) (q (q (w 0x1f1c3ec873504dd 0x25ae190802092d3 0x1cea4b6c60b0059 0x174c2af473b8da6) (w 0x25c628d84b292df 0x1cca4b9c6cd0f2d 0x1f643eb497591c6 0x19d24bcc7c712ef)) (q (w 0x180c34b497b89fe 0x15bc15c865692fb 0x260620284e292ff 0x1f8c3dc49838a2e) (w 0x1c624c2c64d0e66 0xbbc33446d18da2 0x1b543d786288e33 0x1f8434349878fc2)))) (q (q (q (w 0x257434349898daa 0x263620384e09317 0x24f24c4c9890e65 0x1f4c381498f8b56) (w 0x1bb601280b90dda 0x1c0e34384450d09 0x19424c8c57912c9 0x19424c9c6cf0f92)) (q (w 0x265e36a89958f8a 0x266e34289998fc2 0x1a1a380c7d10e01 0x1b3c3e4499d9332) (w 0x1cf43f18758933f 0x268e1da848e9343 0x1a124d2c5730ca9 0x17744af494d929a))) (q (q (w 0x171c010495f8ca2 0x26a63ec878c934f 0x1cd24d5c9990d05 0x25a432849ad8fb2) (w 0x26be157865892d3 0x1a0a4d8c74f0615 0x26b43ad49b3887a 0x26de1dc8550936b)) (q (w 0xb24dcc5670ca9 0xf2c2ae49bb844e 0x26fe30b8694937b 0x26a438b49c18a42) (w 0x14bc2ee85529387 0x271e2978554938b 0x17744e4c52f0aa1 0x273646387369397)))))) (q (q (q (q (q (w 0x151a4d3c5c5134d 0x273e3f086d50f16 0x1a0a4e8c95b0f15 0x1b4c38d49d38be2) (w 0x275618f86788e37 0x265436a8795138d 0x275e2d58664932b 0x1bd24ecc2f5059d)) (q (w 0x1e1c365c0250d96 0x276e2e280208deb 0x199a4d9c43b1365 0x277e17789dd8b56) (w 0x276e193832513b5 0x1d5637887ab0ea9 0x196a4f0c9410f15 0xad432c49e3856a))) (q (q (w 0x1de63e5877893cb 0x9ca4f3c33d0d0d 0x1f6c46c49e992c2 0x27b63ed866493d7) (w 0x19944f7c95b0fa9 0x27ce142865893e3 0x177436a87e10d15 0x1f1c32847e18f16)) (q (w 0x1a124fbc6cd13eb 0x5ac2b249f9867a 0x1cd64fb873493f7 0x12c24fbc6050ab9) (w 0x5f40d749fd878e 0x280603180a893ff 0x157a501c7cd0ca1 0x181c4984a058ad2)))) (q (q (q (w 0x281e1e4855c9263 0x192630484630c91 0x1ee42c284c70c99 0x19ac3ea86d50f3e) (w 0x1e7e27e88fe898f 0x23fe33a86770642 0x84504c3230cf1 0x23fc2e385c50f3e)) (q (w 0x283621783b69417 0x24e24fbc3d113ed 0x283e34a869906b2 0x25aa508c1830abd) (w 0x114041496b8646 0x285628089a69427 0x25ea50bc6790cee 0x1abc50b896b0b8a))) (q (q (w 0xcb400d832a8b8b 0xe8421183b68657 0x1bcc3c287ac865b 0x1e3a2fac0250bea) (w 0x28662a1897b9192 0x19a250dc05104d9 0x16943324a1d85fe 0x1af635f86bc943f)) (q (w 0x6235fc8c90f91 0xba413546df8dbe 0xba41b847c9853e 0x13e027826c9193) (w 0x235a510c5e713f1 0x23d40124a238b4a 0x1b063e986c091eb 0x14c4512c59f0a85))))) (q (q (q (q (w 0x9f44a68740944f 0x28ae2d286669453 0x14c42d383ab0a85 0x28be0b98554945b) (w 0x1cc518c33304fd 0x28d623986bc9467 0x1e3a51bc5e70aa5 0x63431448c7918e)) (q (w 0x28ee4638a2a9473 0x151251ec5e70aa1 0x1b4c3af4a3f8f16 0x1d7e35086748da7) (w 0x138a520c6a10ced 0x14c42a24a438816 0x1b343c68544948b 0xacc32b46cd8f8e))) (q (q (w 0x291e2e986948f1b 0x18a2524c5d70d05 0xee41f24a4b8472 0x65e11c8196949b) (w 0x1ee636a87b90c99 0x154a527c2e9059d 0x151a528c52f02ee 0x1e62244c26f0912)) (q (w 0x29563f38a538f96 0x1f9c3a0c7cb0e81 0x279c52cc27d14af 0x25cc3dd4a5b867a) (w 0x25ce0b9864d0aa6 0x150a52ec1730aa5 0x1f9c3414a5f8b3a 0x1a0a367c7990d9e)))) (q (q (q (w 0x55c49e4a618bba 0x1241d3849494c7 0x175429b855094cb 0x29a61e5857a94cf) (w 0x1f6a535c15704d5 0x29be3348a6d9326 0x1a0a538c6bf0ca1 0x29d63328a7393de)) (q (w 0x1eba53bc9ef0cd1 0x1cec13547af8fc6 0x25043ea4a798fbe 0x28be2978a2e94f7) (w 0x29f632885ab0d7d 0x1e5436a87d50cc9 0x29fe14f86508dab 0x1662540c2f50cd1))) (q (q (w 0xb8c2714a8385b2 0x9fa542c40711da 0x29b450e4a8780de 0x2a2e27b88b89513) (w 0x2a3600480c71485 0x9fa547c5a10cc9 0x295e1a2868714ae 0x1e6e3db879b1391)) (q (w 0x2912377c6ef0049 0xcdc3424a918b3e 0x1ed63db87b49527 0x2a564e58a550d0d) (w 0x1a52543ca870959 0x12aa54bc6a10c06 0xadc1c34a998772 0xf3c04184b29537))))))) (q (q (q (q (q (q (w 0x11c06444b38012 0x2a7e2d58626953b 0x2a8600480431485 0x9fa3a2c7610e89) (w 0x1cf2551c7db0e82 0x1b544e5473d932e 0xa1c55146d58b56 0x1ac44d74997943a)) (q (w 0x2a9e35889b8954b 0x19624cbc33d132d 0xd7c34e4aa98d4e 0x1e3e3e5878e9557) (w 0x1dda556c60d0d29 0x1a7c34a47778f96 0x2ac6488827c955f 0x1aea559c49b1171))) (q (q (w 0x2ad634e869506aa 0x269a55bc0ed0925 0x27842a14ab981da 0xe8420549e18aa2) (w 0x25864b0826a9577 0x225a375c7d10dd5 0x99255ec52f0a62 0x2b060048abf8016)) (q (w 0x25860ab896114c5 0x2474561c5230d31 0xd5c0164ac5805a 0x2b26291802c958f) (w 0x1a5a565c1190959 0x2b14566c60b06b6 0x2b4635289b8959f 0x2ac60b98ab10aa1)))) (q (q (q (w 0x1932569ca13095d 0x15d43c647bb8f76 0x2b5635286548f1b 0xa3c56bc33304f9) (w 0x2104177885495b3 0x140427f802095b7 0x8e419b836e95bb 0x20444478895107a)) (q (w 0x1e664a6879895bf 0xd861b1802706c1 0xd8e08c811d0959 0x7fc07289210041) (w 0x19e44a6c4dd09b6 0x6c2e64ae189ee 0xd141674ae3803a 0x152c29983ac95cb))) (q (q (w 0x7c2e54ae78a8a 0x25dc3d845c98b92 0x154a2e5c6290cce 0x11c44304ae98a5e) (w 0x2bb62bc865c95d7 0x172a3cac7af0f29 0x38409547af8b56 0x15e432d4aef8216)) (q (w 0x2bce28c869c95e3 0x12aa57ac129015d 0x14342554af78786 0x2bee1e184ae95f3) (w 0x1a0a57ec1c905c9 0x1d541a74aff8bce 0xd3e2ef85e1004a 0x1d563ec87d70ccd))))) (q (q (q (q (w 0x2b23ebc9ef0ccd 0x10f43164b018026 0x2c0e2bc88b8887b 0x1d8a582c3110ced) (w 0x81413e47638fa6 0x1f0c3b24b07840e 0x64370872c8ecb 0x12584c23b0dc3)) (q (w 0x15d432e46c18d82 0x2c362d086669617 0x1b9e00c87850dcd 0x9f2587c0dd04d9) (w 0x19a2588c2150426 0x1bac0124b13860e 0x16f42df80208dd7 0x1e863ec87a0962b))) (q (q (w 0x9ac39bc7cb0e6d 0x2c6600980ae962f 0x1e920cec19d07cd 0xa2c48243e78f6e) (w 0x1ede202845a8f4b 0x164a58dc56f0cb5 0xe3a58ec4050c1e 0x101426d4b1f8252)) (q (w 0x142c00f832e9643 0x108c55d4b2381e2 0x2c963568b049577 0x2bb2593c2bd1601) (w 0x1abc5054b29857a 0x278629789e09417 0x121a7c5dd069d 0x1b1c00246c58d8a)))) (q (q (q (w 0x1636480048d8f 0x62364c6e50031 0x1ba400c46e38dc6 0x1b9637880248033) (w 0xea012c6f30049 0x1ca410b403b8dee 0x1ba63df864c842f 0x1932378c7bd0c99)) (q (w 0x1e243bf464d8f82 0x1bde3b0874c8de7 0x1d22394c7e30ef5 0x1f643be47498fb2) (w 0xee3ec803a8e9b 0x1bc23b0c7d90f75 0x1f4438e46f18f96 0x1c7e3e9871e8e3b))) (q (q (w 0x1b6a3b6c7d30ed9 0x1f0c37d46db8f86 0x1bfe3e186fe8df7 0x1b12387c7c30e1d) (w 0x1eac36e46c58f86 0x1cbe3d5872e8dbb 0x1b22363c7ab0d8d 0x1eac37246c98f56)) (q (w 0x1dbe3c2876e8dcb 0x92002c7850009 0x1d5c39340258f0a 0x663ab80188e4f) (w 0xdba3abc1551279 0x5cc13e877b9342 0x166a3bec333051e 0xe923bfc59303e6)))))) (q (q (q (q (q (w 0xa3c1b74785880e 0xa6c53547898666 0x1eee2b6865a8f57 0x134c27c877f0041) (w 0x1efe0ab89428f7b 0x1f062c9877f0ba1 0x1d842aa84a30501 0x199a251c52f02e6)) (q (w 0x16ac3df87c3939a 0xecc3e047cb85ea 0x13d43de47d18742 0x1254077848e8f7b) (w 0x1f4c284848e8fa7 0x21cc25c87f88fb3 0xa3c14887ee8973 0x268612e81648fc7))) (q (q (w 0x248c4464a6b84f6 0x2cae08d80869247 0xf92596c4b91121 0x18dc2c94b2f8762) (w 0xa42924b318c5e 0x9c29645258a52 0x2cce22c86230a53 0x28be40e8a2f113d)) (q (w 0x228259ac3450d0d 0x150a59bc5ab0b4a 0x279c41b4b398a62 0x2cf62d285429677) (w 0x2ce44534b3f957a 0x2d0e08b80c89683 0x2d065a085a5114d 0x28da59dcb351675)))) (q (q (q (w 0x11541e94a378a6e 0x2d1e2b4855c968b 0x11442cd877f03a1 0x2c542c94b498056) (w 0x2d360c185649697 0x1fba5a7c1110255 0x161a5a8c299052e 0xbbc1b74b538baa)) (q (w 0x11541f54b558666 0x14845644b578896 0x2d6e0e1859696b3 0x2254440850f10e5) (w 0x1eae17487aa96bb 0x2d7e14b828d1009 0xa8c4104b618ca2 0xa7c4024b639012))) (q (q (w 0x1eaa5b1cb63054e 0x22324c4c3371312 0x1d825b2c88b0c1a 0x14bc4324b678a5e) (w 0x2dae297897296d3 0x2cd45b6c7610fc9 0x2dc615d865896df 0x1fe444a898910a2)) (q (w 0x20445ae8873096e 0x1bfe37f86ee96e7 0x19d433c832311c1 0x20a45b9886296eb) (w 0x22e434c883d16e7 0x20f45b988b896ef 0x14bc2988b6496e7 0x222c39f890296cb))))) (q (q (q (q (w 0x2d94142856d0ec2 0x204455786590caa 0x1df25b2c4691126 0x2d944394b798472) (w 0x2dcc45c833110c6 0x25ac33b4b6596ee 0x140427f8b7391c2 0x15b432a4b7796ea)) (q (w 0x223c4dc888a96f7 0x1f943418a490bce 0x2ddc44685310ec2 0x2254408898910a2) (w 0x2df6449882908e2 0x1bf232bc5670cad 0xbcc363c0550d8e 0x9ac137816d00e6))) (q (q (w 0xd14144827d04fe 0x1d04378847308ea 0x14c459a87e70e6e 0x55c4278b77110a) (w 0x203c41388871312 0x203e23d8b7d1112 0x1af437c808f00a9 0x9ac137816d05e6)) (q (w 0xd14144827d04fe 0x1d04378847908ee 0x14c459a87e70e6e 0x55c4268b7710ee) (w 0x203443888251312 0x2d74407887f10fa 0x14c43b0408f88f6 0x19445bb87c7111a)))) (q (q (q (w 0x262423882a310a2 0x225440888811122 0xa8c328480f96ba 0xd241a388f4904f) (w 0x203e4078828910b 0x151446585a711e5 0xd241a385310bda 0x1a0c43b82f305e2)) (q (w 0x256c5bb826b0d0e 0x1f1442689a9135a 0x209c0ab89890f8e 0x21fc40688250546) (w 0x224c5ae880f10f6 0x14941638b65011e 0xd1e1a2827e811f 0x2e402a86fb0e09))) (q (q (w 0x197e15d865e8a4b 0x1bee11c829b06dd 0x28da407c0f10a09 0x54c135488782e6) (w 0xdba178c2f116cb 0x46c2954b7d8472 0x23544a289bd08b2 0x2e06174826c96ff)) (q (w 0x14f45c1c4770ec1 0x151c532826e8a7b 0x55c532c9a9135a 0x2e1e5b18650970b) (w 0x267619b82a71339 0x12b25c4c4790d89 0x9fc5c5c50d00de 0x1cfc3f28b35068a)))))))) (q (q (q (q (q (q (q (w 0x55c44a853114ca 0x16525c6c2851022 0x2b7c0da85d30b76 0x256c3ad82cd0d0a) (w 0xba439989ad0e8e 0x2ddc42883370f56 0x19641428b8d111a 0x2e364088895058e)) (q (w 0x2ddc446853114c9 0x1f1c4d687ab10a2 0x2e3444882a30ca2 0x224c408882902ae) (w 0x11bc35e4b8d811e 0x25d43d54b8f88da 0x2e4e2ee88da9723 0x9bc32584830a8d))) (q (q (w 0x2e5e15182f0972b 0x2e6644585dd111d 0x2e6e4288b710ff1 0x27cc13787ab00a2) (w 0x2dec4454b9d82ae 0x2e7439987b90a5e 0x218c440846b1022 0x17ec2ae4b9f971a)) (q (w 0x2e8e1e585691743 0xeac2a585ad111e 0x222c44686bd0dbe 0x14bc2988053009a) (w 0x2e5c13785330a6a 0x1f1c4d489ad0ec2 0xa8c23581570ca2 0x22045cf8891172f)))) (q (q (q (w 0x2e3404788631022 0x13dc249408f9052 0x2e7e01f8b42971b 0x3b4010892109c2) (w 0x19d40ff8ae1171a 0x2aea570c4f70cf2 0x238433b4ba588a2 0x13ec27e8b72974f)) (q (w 0x253433a4b7396ea 0x83c376494d8cf2 0x13845cf84969753 0xc8c4b589210862) (w 0x2eae0ab854a973f 0x9aa5d6c3a70a95 0x2ec60ab8baf8e6a 0x9b22d3c5a70b0d))) (q (q (w 0x2ed61798bb380a6 0x16525dbc4690de1 0x13f45044bb9838e 0x21542eb88569777) (w 0x2e439181bc977b 0x2c4437f80788e47 0x84c0c9407984fe 0x2c426e42138412)) (q (w 0x2efe1e8802c8dff 0x28fa5e0c5170059 0xccc42e4a3f8f72 0x2f16234887e9787) (w 0x1f9413f8b8b0d0d 0x5140e84bc78e7e 0x11b423786c09793 0x223c2eb888c88db))))) (q (q (q (q (w 0x1a145058b731797 0x19443e2895b068a 0x2e725e6c8910546 0x14c42a287930e76) (w 0x23fc5b9859d111a 0x14525cec157179a 0x1c243c38125096e 0x111406786eb0d96)) (q (w 0x1a1c1b88103041e 0x1d6c16782cd0d0a 0x1ccc4d6874712b6 0x33e14d82e9066e) (w 0x223a384c5e71119 0x33c3d547879246 0x12f45ce8851019f 0x218a5cec8951022))) (q (q (w 0xb1c4498b9d15c2 0x14d4361408f811e 0x2e762b489bc8d87 0x2f3641785dd1055) (w 0x19d433c8b9f1299 0x23c4144b9f89ee 0x2f3e39b87be811f 0x1ba25e8ca810fb6)) (q (w 0x13405c4bd3921e 0x6f25eacbb504da 0xa8c5d845838b06 0x204417a88911763) (w 0x1d1c5ea82ce97af 0x2f663ed87d50e6e 0xbc40ef89510e65 0x13bc27886df12a3)))) (q (q (q (w 0x1c1c5ec8a810cce 0x2f6617a86e50dd6 0x13bc5ea87010dbd 0x2ed41788a81059e) (w 0x1f9439b89770e92 0x2f6438187018fce 0xa845cd4bd585ea 0x12f45ea8bdb8536)) (q (w 0x1d2a5eacbd71022 0x83c1668bdd979e 0x1c043424bdf85ea 0x2f545ed82f517be) (w 0x1c065eb8811097a 0xbd40818bdd059d 0x1a1c5e787e697ab 0x2f5c3808bdb17aa))) (q (q (w 0x225404783451022 0xc438380b88e03 0x2f3e178826d0d92 0x1e022c0c5810379) (w 0x1d2a279c4f30d92 0xb3c3c0c26d0e6e 0x254427980d501ba 0xbd45408667083e)) (q (w 0x2f7c08186ec92a3 0x1a1c38180d10062 0x256c13682cf0d0a 0x1f6c3ea87370e8e) (w 0x2242376c2f512a2 0xa8c14d82a11736 0x20441a286ed12a3 0x225438084bd011e)))))) (q (q (q (q (q (w 0x2e6e4f786868e03 0xb3c34384c11501 0x1cec3a3895b0fbe 0x22041a287bf0e66) (w 0x2044380808f05ea 0x23e44a881112a2 0x1c060b988e70ca1 0xbdc473c5b70ccd)) (q (w 0x2f562db875692a3 0xbdc33381df0599 0x23e047882897af 0x13a5eec1b50b29) (w 0x1c7c0de404f85e6 0x2f8e20f88f297c3 0x2042179c2f3161d 0x23544454b0f819e))) (q (q (w 0x2144357888f0bba 0x12f445a88db161e 0x1340818ba8961f 0x2ea613682cf059a) (w 0x2c3e2868b0f10c5 0x2c3c4408b9716b9 0x2cd44318811011e 0x19f2587c8931122)) (q (w 0xb9c2058b9791c2 0xe84211826d0052 0x124071803f0192 0x123c24984dd09b6) (w 0x125a5f2c73509ee 0xb1c5f24be781c6 0x38c01f806697cb 0x2fae372870a97d3)))) (q (q (q (w 0x13825f6c11709c1 0x101c0064bef97d2 0x2fce5f4849297e3 0x2f944494bf589ba) (w 0x2f9628688110546 0x12b4037873d04fd 0x14345f28b5d068a 0x204444882a3166a)) (q (w 0xd14482473d961e 0x20444138890961f 0x1cf639e87e7133e 0x1cf417a8bb11021) (w 0x2fb426d473d9122 0x2fb6224846697cb 0x1bc25fbc3370d0d 0xba437d4bf98a5e))) (q (q (w 0x2fee3b383be8df7 0x1eea5fec56d1379 0x11c43b04bff8576 0x2b4074812c9803) (w 0xbd44ee4c038156 0x30164e6826c93bb 0x196a603c2a11435 0x27345404c098ae6)) (q (w 0x302e4bb873e939b 0x83c46585d717c1 0x1c0c342814d0206 0x9ac16782cd0d0e) (w 0x1cdc3a4895b05e2 0x2b7c3ae875b0eb2 0x223c19b82e90536 0xb1c35686ab10a2))))) (q (q (q (q (w 0x1cdc136414d9022 0xb3c0248780841f 0x1e0627284c10926 0x160256fc2890f95) (w 0x139c5ec413d827a 0x1f7c1678a810206 0x301c399873b0e8e 0x223a150c2f50542)) (q (w 0x534449881115be 0x1eaa2c0c08f0e7a 0x1e0454087db0e6e 0xbd423d89890dda) (w 0x2f3a376c29b066e 0xdc427384ef01ee 0x1b4c5da8a81059e 0x1fb439b89770e92))) (q (q (w 0xa6c17a87e70fca 0x2a0427380ce8f03 0x40c5f58124819f 0x1b4c5da82cf06e2) (w 0x1f543ef87370e8e 0x2f7c15080cf0fb6 0x1e0434387030d0a 0xcdc14d86ed10c6)) (q (w 0xbd42c086b110a2 0x1cf4408814d1126 0x33e44a808f811e 0x154a0a6cbe9092d) (w 0x24f2150c53b02de 0x16064e285ab1472 0x19a22d9c5b30ccd 0x159c32d46ed85f2)))) (q (q (q (w 0x33e06788288e7b 0x212a3c0c2e916f9 0x16b45d54989896a 0x23bc36f4a398756) (w 0x117c00c877491df 0x654102823e96fb 0x2f660088bcf8332 0x1a125efc5d70d09)) (q (w 0x1e443744be18bca 0x301e4e88a4897d7 0x55c5484c0d944e 0x1bd637a85149523) (w 0x303e39c87911521 0x1f7a50dc29d1435 0x1ca42654c118dee 0x76c0de4c138faa))) (q (q (w 0x245413641db826e 0x30561288646922b 0x123a60bc03d00cd 0x14dc4784c19874e) (w 0x306e00983e891e3 0x307622081091195 0x2dc260fc1130105 0x1e543144c218d4e)) (q (w 0x84410389c51847 0x123a612c5dd0b56 0x235c0ad4c2789ca 0x1b9c39687110476) (w 0x106c10280df11e6 0x199c31481e7026a 0x150c4e285810cca 0x294c4bb87b5127a))))))) (q (q (q (q (q (q (w 0x1f9c3f287e90f1e 0x16062ee852f0b56 0x1cb6220841708bd 0x1f74332841908bd) (w 0x1dcc39685430f22 0x14bc2d586270dd6 0x11043428c250212 0x1cb62ee85810d06)) (q (w 0x106c3b184850759 0x1d9c24e83be875b 0x150c3328393075a 0x1ecc3d8878f12ee) (w 0x14bc2d584410e5a 0xeb62ee85810d06 0x644d9877508bd 0x199c31380df03ce))) (q (q (w 0x26a44bb87b3127a 0x1b543cb8a530836 0x16041d6855113c2 0xeb62d5852f0bba) (w 0x239a22fc5350ec1 0x5444744581860a 0x1cb65f585428dab 0x1d8e2988beb1521)) (q (w 0x1dce52589a90f61 0x1dd629885d70a86 0xbfc14d8157162d 0x82c09c81ba91cf) (w 0x189c4ab865091d3 0x2fae1778b7892af 0xa0413e8105069d 0xbfc4a088e30aa6)))) (q (q (q (w 0x298c4b081730f16 0x1e5c2a9434f8a5e 0x30a63b0873e984b 0x150a615c4710de1) (w 0x30be3ed8c2d8f1e 0x1382618c39f07a5 0x10c40104c338182 0x19d418b8319186b)) (q (w 0x30de57084f70cf2 0x2b7401084310ce9 0xccc614827e9873 0xc5c18c8c389877) (w 0xc94193893e9873 0x8249fc6770cea 0x233261ec325064e 0x29121ddc3bb077a))) (q (q (w 0x44409648cd82b2 0x310608a835e987f 0x1f52621c45109c1 0xea44754c458f72) (w 0x1a9c34c4c478756 0xfb2625c3551893 0x4b25f6c3e917da 0x313605780ab021a)) (q (w 0x1d2426e80b115c9 0x1e2611c8788989f 0x1af23e1c7c304d9 0x56a628c5330a6a) (w 0x1452386cb8f0e1a 0x14563728783096a 0x1b9608e811705c9 0x55c366c6cd0ca1))))) (q (q (q (q (w 0x314e19e827c8f07 0x1a1262ac1cd0b29 0x2d3a62bc34b1622 0x256c4f34c59856e) (w 0xdba62ec7c518b7 0x95206bc37301ae 0x14dc4b94c5f843e 0x1ee43e24c618baa)) (q (w 0x319628f84da98c7 0xc2636487510611 0x1d42633c39507ed 0x9fa3a8c30b0d92) (w 0x16ca038c34d00e2 0x106c33245b3860a 0x31ae2da8bab18d3 0x9fc636c1070d0d))) (q (q (w 0x6142b2434d869a 0x1ac42b9865c98df 0x30960b98c2498e3 0x31ce34387030de9) (w 0x2322086c10d010d 0x2eca464c2870666 0x1dc13f4bb385fa 0xdba03bc2870676)) (q (w 0x2d9c39f4c7585fe 0x143c5cd8a1c98ef 0x63463a4b9b89ce 0x31e61158366831b) (w 0x154263dc1cd0b35 0x12a41f24c7d8882 0x9ac0f0836e98ff 0xbec5b24c8185f6)))) (q (q (q (w 0x26e635589b896cb 0x1d82641c4e70cd1 0x8141b74c8588de 0x322609a826a990f) (w 0x1d6a643c211190d 0x322e1b7866712ee 0x323634e862f0d31 0x3ee07d80fd0d0d)) (q (w 0x3f6309851d0d39 0x136c647c4590b25 0x324e28786869923 0x1aca64ac5e70d09) (w 0x325e1c583870c7e 0x258264cc5130d0d 0x143c5244c9b85d2 0x16dc1808666993b))) (q (q (w 0x3286287899c993f 0x3152651c60d0d2d 0x27344a14ca58c22 0x329e0a788ea939b) (w 0x84e0b882130aa5 0x1d5e49e8757194d 0x1b561d583a90da9 0x2eba653c2ff0cd9)) (q (w 0x3ac0954baf851a 0x32ae074838c9953 0x1022656c0e50191 0x143c3414caf8846) (w 0xd3e144834e9963 0x32ce07880e705c9 0x21d265ac23711e9 0x2de440f4cb79206)))))) (q (q (q (q (q (w 0x2014415882f1042 0x5cc03987fa9973 0x32ee65b827d04fe 0x9f265ec0ed00cd) (w 0x310c26e4cbf850e 0x194448b8a269887 0x330e29f826a9983 0x331642d8ad7108d)) (q (w 0x1c0c07d82091195 0x97c0064cc78d0a 0x20a665c25d1993 0x333646a89450236) (w 0x1a5a667c6a712fd 0x334e30c8cd186ae 0xd6434c4cd58d46 0x33660c0855e99af))) (q (q (w 0x336e47083270cf1 0x19e433a8319134d 0x2e2623b8b8899bb 0x337e21980f10041) (w 0x52379c6f30fd5 0x25923f5c2b3056a 0x81c5f04ce18ade 0x2124443884097c3)) (q (w 0x33962cf858499c7 0x164a673c2530c85 0xfb2674c3d30746 0x124a675c3eb1862) (w 0xf40434ced80c6 0x2b2677c0af015a 0x51c0c24cf1856e 0x1d8439f890499e7)))) (q (q (q (w 0x33de144896099eb 0x154267cc0c709c1 0x25ec59f4cfb94a6 0x16ac50c497b8b4a) (w 0x33fe17f826c99fb 0x2782680c5a50a89 0x7941b749e18b3e 0x262e19b898a9a07)) (q (w 0x2412682c40709b5 0x11143134d07867a 0xc041b7443b8876 0x342e17786669a13) (w 0x343619f85f30d09 0x343e2f2834b0d09 0x235c688c8e70fb5 0x32d61198cb49a27))) (q (q (w 0x19a268ac2930505 0x3641b84d1789e2 0xcf4149899a9a33 0x346e2ba89649337) (w 0x154a68ec5bb0ce9 0xcf429781730f32 0x34862d786de9a3f 0x1a1a691c2a70ca1)) (q (w 0x78c11e4d258682 0x34a635889a49a4f 0x2ba2695c00900cd 0x8462f986850422) (w 0x1512502c6031409 0x9f209ac535026a 0x123a696c73311c6 0x2c1db4d2f8762))))) (q (q (q (q (w 0x34ce35189d49a63 0x8f269ac3550d2d 0x81e1b88375040e 0x2c621a7c5ab069d) (w 0x280a1bac2b100c6 0x73c2ca4d378f22 0x26de4db83e4839f 0x197a0a0c14102c9)) (q (w 0x1a9c32a465f8d62 0x34ee19e8cbe9a73 0x1e2269ec2f50ccd 0xa2c136478985de) (w 0xbd43e14d3f80a2 0x350e00380669a83 0x9f26a2c28704d5 0xc4433c4d47868a))) (q (q (w 0x281e503802c9a93 0xfb26a5c29b0f95 0x307a6a6c3e90892 0x8845e44c1f8086) (w 0x4f60ef813c9793 0x28f20efc60d0ac9 0x11645a44a3d8a6e 0x2d9614d8b649693)) (q (w 0x339264dc29b1935 0xa8c3c14ce58a62 0x23e33f808e8f07 0x33a6a7c267019d) (w 0x742834d518cfe 0xac30e45038a06 0x38c01045078c36 0x18762d488cc8c37)))) (q (q (q (w 0x341a466c57d167d 0x99c0474b3f8522 0x1dd62cf8774811f 0x6c2683c2290059) (w 0x4c0d94d538026 0x16ac14d89609aab 0x213443c880d05fe 0x356608c89389aaf)) (q (w 0xfa41f58429076d 0x35764c287aa9ab7 0x1a5a6afc22b0c3d 0x184c34a4d618c2a) (w 0x1e026b2c5211ac7 0x2aa3c0c7ab136a 0x4b409780e90026 0x2f4e5e98a669acf))) (q (q (w 0x142a6b4c07f0959 0x138c26d80e7085e 0x10842334d6b865a 0x10ac2854d6d888e) (w 0x35b427184db01ce 0x35c611781aa9adf 0x35ce43184e71101 0x150a6bac52f19f9)) (q (w 0x27244154d778a5e 0x1a646ac86949af3 0x35ee02180c89ab3 0x210a6bec0511a81) (w 0x6c2854d7f8b56 0xf8c1d183d29b03 0x136c07380c89b07 0x4641af4d8589c6))))))))) (q (q (q (q (q (q (q (q (w 0x207c1778cb89b0f 0x55c4034d899042 0x201c1a7883e9b17 0x31143324d8d9086) (w 0x36461438a309b1f 0x2cf26c9c4250815 0x179c68f4b3d8a62 0x365e4f78bf69b2b)) (q (w 0x1c7636f871d0375 0x287a497c3ef125d 0x1f943454d9994e6 0xee451e4d9b8ec2) (w 0x367e0bf81ae9b3b 0x326d0c0cf103d 0x69400a4da380f6 0x369625a8824834b))) (q (q (w 0x8026d3c2470c8d 0x182434a4da9836a 0x318e2988c629b57 0x4c6774dad8ca2) (w 0x36be2bb8d5299df 0x35ea6d8c3c70955 0x186434e4d7b8226 0x36d6130800c9b67)) (q (w 0x157a4a4c5711291 0xe8c2044db78ade 0x1ac45854db9889e 0x1ab45b94b0b8572) (w 0x336e66d86749b77 0x13ec27e8c3d174d 0x36fe11181d09b7b 0x7426e0c5fd1695)))) (q (q (q (w 0x370e2cc8593044a 0x13826e2c33d0d11 0x29545744dc789ea 0x6126e5c6891b93) (w 0x37362b0855d0452 0xdb406d86eb1361 0x9bc221810503c6 0xa04109819304d6)) (q (w 0x1cec574855504fa 0x1e4c4a088e30e36 0x14bc0ab85470f16 0x20a082c28902e6) (w 0x39c6bd436d807a 0x138c4aa84db1363 0x16526e8c4531b9f 0x15b41f14dd391c2))) (q (q (w 0x17c1568a6a9bab 0x7fc0fe827a9baf 0x376e0b9888a9bb3 0x215a6eec8e30501) (w 0xb26efc8ad067a 0x378e28e8de18a3e 0x230a680c5311a01 0x3ac2494de5853e)) (q (w 0x13e427a80209bcf 0x37ae1e485629bd3 0x56449e81eb04d5 0x37be02c84929bdb) (w 0x340a6f8c5ff0059 0x1c0c2fa4d0383d6 0x12424c45f58d0a 0x37d618b80209be7))))) (q (q (q (q (w 0xc340104df78632 0x186434b430f861e 0x72e0e5802c9bf3 0x37ee3d5852f1309) (w 0x37f633c89db0ce9 0x28da6ffc6ad16ed 0x30f2367c5e70d9e 0x380633b867509fe)) (q (w 0x1fd2701c57315a9 0x9aa702c2990526 0x2f8a703c36f136a 0x28740f28cc701b2) (w 0x1f9c63a837111ae 0x79617f875d0fb6 0x136c06083ff0041 0x3b461a4be389ba))) (q (q (w 0xc6a61ac493091e 0x18dc100431b863a 0x3ac0104c758c7e 0xae41c4838b049a) (w 0x9542dd81d2998f 0x84659821904c2 0xb92704c43303f2 0xaec01081f315de)) (q (w 0x38241c6838901d6 0x952704c4330d5a 0x9740064e0b8436 0x51c0a181ac9c1b) (w 0x185c30c802c9c1f 0x384e2b885629c23 0x1c6416784e50dfd 0x172e11c85ca9c2b)))) (q (q (q (w 0x1b8a70bc4071b85 0x183c016470f8e1e 0x4744934e198c22 0x874323492788b2) (w 0x387617488489c37 0x3270fc3cf0ac9 0x185c6f54e21879e 0x388e12481a89bd7)) (q (w 0x19a6f5c5711bd5 0x2c32712c4950fa6 0x30441674e2785ea 0x38ae17a8d3d1c53) (w 0x38b6548859f0ee5 0x384a717c2270309 0x1fc0164e138796 0x38ce0b1827a9c63))) (q (q (w 0x309a71ac60d1379 0x183434e4c27874e 0xa7c53688d89c6f 0x367e0af8d9e9c73) (w 0x38ee6218abb09c1 0x38f619285c70ced 0x38fe129856b0361 0x19425e9c53717a5)) (q (w 0x3906574895992b2 0x390e0898043010d 0x391601083ff1695 0x330220cc41909e5) (w 0x22ac42d88a5053e 0x392646b88509c8f 0x218c725c4b70ff1 0x30344524e4d90e6)))))) (q (q (q (q (q (w 0x22e2727c8ab1166 0xeb44454e518a2e 0x19d418886b89ca7 0x27442a14e558cfa) (w 0x1e0a72cc6871caf 0x22a44178e5b8a62 0x227272ec8a1102e 0x397e45988a50d9e)) (q (w 0x228272cce591129 0x398645688990d9e 0x227440d81051065 0x39960538b2c9cc7) (w 0x233248bc9171681 0x226c4578c9513a2 0x16943c14e679146 0xdec1bc86469cd3))) (q (q (w 0x228c59e88ae86f3 0x20b40ab88149cd7 0x2af4736c547119a 0xda428e84de9cdf) (w 0xedc196801d0192 0xac014800b000e 0xf5c2554e7184c2 0x20ec23488389ce7)) (q (w 0x39de4b5867c9ceb 0x21e26edcddb1021 0x154a73cc86908d2 0x3a40364e7b8a6e) (w 0x20aa73ec0ab015a 0x204c41f88530df6 0x39fe0a385648df7 0x39ba740ca271149)))) (q (q (q (w 0x2cdc2a14e839352 0x3a1474088aa9d0b 0x32407184929d03 0xa40038c431d0b) (w 0x2112738ce7104c2 0x33c4234e87819e 0x3a2e07180c89d13 0x20fc746c3ad1085)) (q (w 0x3a3e74480cf1092 0x211c4038e691081 0x3242704e69811e 0x45426f4e91800e) (w 0x3a467488e93823a 0x1f3434386511161 0x3a563c5879112b6 0x225274bce671161))) (q (q (w 0x1e2c4ad8e998d0e 0x1eba74dc50d0a8e 0x22b411c85d505de 0x227c42488a710ba) (w 0x1a1a74ec81d1166 0x7474849cf939e 0x3a4600583b7065a 0x3a7e11582230b29)) (q (w 0x2112750cb990d09 0x2172751c0cf16c2 0x23c2752c81d1a46 0x2d040b9878b1282) (w 0x22cc44f88a7115a 0x1dd44294ea7903a 0x1dd64098899112e 0x3a6a754ca55110d))))) (q (q (q (q (w 0x3a92755c8a70a62 0x330248bc8b3122e 0x229c42e88ad0526 0x38143284ea59162) (w 0x22942cf88aa9c0b 0x1e3c7404ead966e 0x2af475386870fce 0x3a42757c50d1d03)) (q (w 0xd740164e9184c2 0x1c7428e3a9d63 0x3a1674f80271d22 0x22b4748c28d1981) (w 0x45426e4eb3914e 0xb275bc11d1d6b 0x39c67388eb71d0a 0x2582742c2931331))) (q (q (w 0x9847384eb985fe 0x216c3d5881a9ce3 0x22ca75dc8471066 0xeb44544b419682) (w 0x3afe067883c9d7b 0x22aa760cb370ccd 0x223a512c8a5144a 0x3b0e4498e539ca6)) (q (w 0x1ad2762ce8b015d 0x3b1460f4ec78d22 0xdfc29684af0086 0x1a442b98ec706f2) (w 0xac1ef83d70c8e 0x9c1f0821d0456 0x39d43ee8d0a86f3 0x3b162a1872d0f22)))) (q (q (q (w 0x2af41d38b3710a2 0x3b262348c609d8f 0x2274455881b10fa 0x15e476388a510da) (w 0xd5c28c88b90ada 0x159455e8e589d8f 0x39662868e4f166e 0x20d2765c03f1d15)) (q (w 0x3962759c8b11d66 0x8ac1eb8331074e 0x11a43b14e59844e 0xde47638e589d9b) (w 0xde619684e109b6 0x19f272cc6910ce9 0x14b42578d7b01ca 0x136c72c802b07ae))) (q (q (w 0x9c19684e106f2 0x3966656867c86f3 0xda419688dd0059 0xde61bc832d1d26) (w 0x1f9c4cf86511cd5 0x39ae74a8b410d0e 0x3a5645d828710b1 0x3b1e19682df09c1)) (q (w 0x5cc478437986f2 0x3b46728802c9d9f 0x32769c56f18dd 0x3b5e2708ed5818e) (w 0x124a76cc1670401 0x38ec08a8edb9d96 0x3304421437986f2 0x227276ec841108a))))))) (q (q (q (q (q (q (w 0x3b2c71d4edf8bce 0x1740064ee18926 0x22a471388309dc7 0x389e42288a3115e) (w 0x326c5cd8b103d 0xb7c71d4ee58742 0xac1af437986f2 0x215464a88529dcf)) (q (w 0x21042d088429dd3 0xcac10080209dd7 0x2112776c05d00b6 0x3b3c4084eef859e) (w 0x3bc6447888b111a 0x201a65bccb71019 0x206a671c83f19c6 0x3bce452889d110e))) (q (q (w 0x33e6016845119f1 0x3bd64848ee509b5 0x164a77bca551929 0x2d2426d4ef98456) (w 0xcb47498ef9005a 0x59c2bc8b2c9d27 0xd5c34886751dda 0x1746f7821d0446)) (q (w 0x22bc75e889a9ddb 0x24543284ebd9162 0x12bc776852c922b 0x124c765803d09ba) (w 0x23041ff800d07ae 0x3adc015822b1df2 0x3bb673883791d26 0x3277dcedb09b9)))) (q (q (q (w 0x3b6c6214efd8762 0xde47498eb7005a 0xb2749ceed1ce2 0x146445c4eed9642) (w 0x8ac460800c9dff 0x165c17084e09e03 0x15cc2b686229e07 0x3c1e22c802c9e0b)) (q (w 0x1942763cec71d25 0x34140064f098526 0x39c41bc8e931212 0xdb4257852c9e17) (w 0x3c041eb8def0926 0xde4738802b06b6 0x3c2c7638eb71d26 0x3c0628e802c86f3))) (q (q (w 0x39c41d88cf90019 0x3adc7498f0b06f2 0x45406443799d8e 0x19945124cf981ce) (w 0x3932738c9a912ee 0x3bc0758e93814e 0x47428c850b010e 0x3b1e0048cf909c6)) (q (w 0x24785ccf909c5 0xcb41bc8f0d941a 0x286655e8a189e1f 0x289c4464f119d5a) (w 0x15dc0578b50944f 0x3a5c7358b37050a 0x142c07780eb1432 0x143427283310aca))))) (q (q (q (q (w 0x3a6a789c2270456 0x206c3678e6b031e 0x14c42b48577113a 0x3c4c45288b31c9e) (w 0x227274dc50d0662 0x3c444558a250fc2 0x15e42b68ea7157a 0x13941988e9b0ae6)) (q (w 0x3c4444947e18a1a 0x39442b9856d144b 0x3c3c08e87e1005a 0xcb427283a71d8e) (w 0x10bc1f08a0d07ae 0x30f413247e186f2 0x2434886771d8f 0x273c7554f0f8016))) (q (q (w 0xd844b582010296 0x2af410e82230662 0x143411582270aca 0x3c3c08e83690f3e) (w 0x3aae3568b70939f 0x3c3e296802b06d1 0x33e43f089cf09c5 0xcb41eb8a0d0012)) (q (w 0x1f861bc842f074e 0x2aec4e7ca9d09c5 0x1f8427c802b004e 0x2aec2714f1186f2) (w 0xb4789c029022a 0x1aa43048c149e2b 0x31be73f8c6e9e2f 0x224a738cead1ce1)))) (q (q (q (w 0x150c3c887dd0cca 0x15c46374f199d5a 0x3c5c78c8abd0c2e 0x3c4478a84e506be) (w 0x13dc1d383d707be 0x1f8478983791bd2 0x3c5e2b28abc9e2b 0x378c10e86471e31)) (q (w 0xafa78dc6930d22 0x2de440d4f1d814e 0x211c42d889d1156 0xf7c78b8f1a9e3f) (w 0x1a4c28e83d71376 0x13941d38f15023a 0x3c561bc87e109ee 0x46478dc10f1cc9))) (q (q (w 0x3c4478983689e43 0x25ec4234f119e2a 0x324bdc0cf1082 0xc6c12f827b02c2) (w 0x1ad41158e1a9e47 0x24c42b2436586ca 0x3c8c4bd4e1b87ae 0x39ac14283b10aee)) (q (w 0xcc41d383651c36 0x37a4246842f09ca 0xf7c27b8f150a1a 0x145c4dd83790fc2) (w 0x2d021b2cf11023a 0x1f543c7895b0d0e 0x3ab472786650fb6 0x386c1b28f0e9c37)))))) (q (q (q (q (q (w 0x13dc2728331074e 0x143478a83790fc2 0x25ea1b2cf11023a 0xec42bc856d1996) (w 0x1f8427b84e5074e 0xd961b283791e2a 0x145c3f0cef90059 0xde4739811d09a6)) (q (w 0x1c0440d497b86ca 0x3c6a70dc89d115e 0x3a7c787c35f1b0e 0x3052788c5fd124a) (w 0x12346f48f110d52 0x10bc2fe88c1076e 0xd941ef83e112f6 0xcb47864f1186f2))) (q (q (w 0x3c563db802c9e1b 0x3c5678a86130059 0x3c6e17a82ef1041 0x1aec34a822b1e1d) (w 0x30441664f0f89ee 0x36246c682f51502 0x3c7e1748f1e9823 0x3044423885b1066)) (q (w 0x3412f8595036a 0x13dc27283311772 0x332c15f4c119bd2 0x361c32c810f014e) (w 0x3044115868f06be 0x1a3e78785790ada 0x1a3c1ac83571e29 0xf844bd83d71e22)))) (q (q (q (w 0x3c341d8848d07be 0xda2347c37906ca 0x332c75f4c119d3e 0x3c846084f0f8aee) (w 0x3412f8e8e9e23 0xa40138f051772 0x3c442bc856d1822 0x37a41d8868f1e1e)) (q (w 0xf84786848d09ee 0x1a3e4bd836506f2 0x4741b4811d1e01 0xde434784d31df2) (w 0x8ac34a436586ca 0x20bc547882c8d1f 0x1992608ca8112f7 0x1592608cc111dd6))) (q (q (w 0x145c4dd802d0456 0x33c4244eeb823a 0x242038f0a9e0b 0x2a744c0802c9e17) (w 0x9ec12f80689e1b 0x3c4635389ae9e1f 0x188a78acd891065 0x3c86269859308b2)) (q (w 0x1f1a791c5190955 0x241c3284e839d06 0x147430987b69e4b 0x3c9e13081668f6f) (w 0x146479189390d29 0x46408e84b09e53 0x2d82796c3671e57 0x23ec1b24f2f9d06))))) (q (q (q (q (w 0x3c4e08e8f129e63 0xb428e860908b5 0xb2799c35b06ba 0x3a6e08e8e511d36) (w 0x3a6c74f8df11181 0x10bc1f083a7023a 0xe7c1ef8f3306f2 0x35ac1b28f310742)) (q (w 0x3ba469188109be3 0x1e2c3c8895b0f9a 0x3ba655e88950a8e 0x206444d8d9510b1) (w 0x3ba479ac8b11146 0x88c10e82010296 0x3cb445c4ee98662 0x282c18b8f331dd2))) (q (q (w 0x3cc41cf83a1074e 0x1e7c2bb856907be 0x3ba66f8836506f2 0x3ba4796c1c90b31) (w 0xd941bc8df10f3e 0x19426f8cf310742 0xb7c2714ee9851a 0x3cc41d88df09e67)) (q (w 0x3c061ad8f009be3 0xe7c1d38d6b1d36 0x3c4c1bc842f07c2 0x12aa74dc3651e62) (w 0x22e279bc8b91dd6 0x1ae433b4f399e46 0x116a79dc79f062e 0x3cec1a8802d0a2e)))) (q (q (q (w 0x3cdc79c85071172 0xe841b28f131d36 0xf7c6f88f31073e 0x474783445b86f2) (w 0x3a7c46082e109c6 0x116a283c3a10b32 0xd9479885070762 0x88c10e820088b7)) (q (w 0x3a6e12d8f269be3 0x3cca783cabd185d 0x3abc2714f279e02 0xcc43cf80210182) (w 0xd9c74d8df09d5f 0x3bca799cb25062e 0x2af450c8e710f2e 0x13947998ea71d5a))) (q (q (w 0x15e42b68f271d5e 0xde421783a70ae6 0x141c78983a108b6 0x22821b2c3651e62) (w 0x225a1bcc8990bce 0xde61bc85dd0bae 0x116e3348a1f15b5 0x3bec283c0291575)) (q (w 0xccc70d4a1989b6 0x22bc40d885b052e 0x332c7374adb908e 0x139422d87db0f1e) (w 0x2b6c1d388b91dc2 0x386e2b48c8d0a3e 0x378c305824b0c8d 0xd9470d86a9191a)))))))) (q (q (q (q (q (q (q (w 0xf7c1eb8f230aee 0x39c627b8a0c9c37 0x20ca70dce1b0ebe 0xcdc42a4eaf82ae) (w 0xcdc74b4ee19082 0x20a274bc84510b2 0x225474b8e691996 0xe9c2b48577157a)) (q (w 0x39a44224f279c36 0x2102734c829019e 0x2c4447a4b3d967a 0xd345eb870305f2) (w 0x3cc61a28ae511b6 0x227445285e711b5 0x231c50f4f33908e 0x2d0645388b31682))) (q (q (w 0x2bc12f810d0155 0x39cc7348b2d055a 0x2864272848d1682 0x2af41f083a71ad6) (w 0x386c79385690aee 0x2cf61a28b3c821b 0x1a1a734c345108d 0x26a44ad8f33167a)) (q (w 0x1942793c7c70f8a 0x11c5a14f3796a2 0x3c9c6658ea29e77 0xe9c2b48577112a) (w 0x436086850d1c36 0x39a43e389a91679 0x2ce270dce6b0ca2 0x22bc2d28b3513a2)))) (q (q (q (w 0x1a0a734c8451146 0x26a44ad88cd1dbe 0x194477087c70f8a 0x9ec5b14e6b9cd6) (w 0xcb2735ce6b050a 0x2e32751c4db1432 0x12bc45c4edf807e 0x45c7654f279af6)) (q (w 0x3cfe71d8b8d1e7b 0x138400e83d71e4d 0x3a8c79f83b7065a 0x4360868f279ce2) (w 0x327a0c05b0019 0x5242498f438082 0x1a5c5988595065a 0x3d161b2810d0bfa))) (q (q (w 0xfc7a3cbb90019 0xb27a4c4dd0c36 0x3d2e28f84d316b6 0x32327a6c5fd191a) (w 0x28346f48f4b06ca 0xf5c1ef87b70bfa 0x1382086c10d1e8a 0x7479dc4db1e76)) (q (w 0x13827a2c3b7065a 0x827a5c4db1e7a 0x3d040104f479e8e 0x254e4a986509e83) (w 0x3d1a7a7cb631355 0x124a7a3c0bd0186 0x71c2cc4f519e96 0x3d560e585949ea7))))) (q (q (q (q (w 0x12bc7abc03d0019 0x20fc15189529eb3 0x21144038d8b103e 0xab46544953819e) (w 0x254a7adc38d0712 0x4342bb85691996 0xcf441b410d874e 0x3d7602c8b2c92a7)) (q (w 0x3b2a79cc3d71e71 0x286471d84930a3e 0x8041c18e649ebf 0x86c12f804502ce) (w 0x31bc00686bb0442 0x3c6473f86971e2e 0x2a740858e648707 0x378c55d84e31af6))) (q (q (w 0x37a41c186190c2e 0x3d7c27284f9091a 0xd941d38f231e72 0x4341eb83e10af6) (w 0x31be5068f448707 0x124a732c4531575 0x286650c8e3b1e7a 0x2104421853119f9)) (q (w 0x139466580cf1d12 0xe9c1c18c6f1432 0x15c45124383821a 0x394c44a4a2589ca) (w 0x1a0a729c50d1c9e 0x20a272bc3791cae 0x274459e4f179a7a 0x289450c8f4493a3)))) (q (q (q (w 0xe0e08683a70706 0x150c512c8c71a79 0x2f940e58dc2967b 0xedc196801f0b32) (w 0x2f220e5cb1d141a 0x38642ca85650386 0x2c74255851b005a 0x152c1518d369b87)) (q (w 0x201c6c5881f1afe 0x3a1e74480cf1d0e 0x77c2ca82210059 0x2c74651851f0d1a) (w 0x3a1e6658e869d13 0x3a1c744ce891c6d 0xd941d3857b07ae 0x1aea743c383021a))) (q (q (w 0x332c34c8be919e2 0x124c77d81130216 0x4346b583e106ca 0x20aa678c4dd1d0e) (w 0x3c6641f889913ba 0x51c10083810351 0xe06126814902ba 0x11c08f81271659)) (q (w 0xe04786800d008a 0x1a6435d869d0c2a 0x3ce6061800c9e1b 0x3cf630a81c30b29) (w 0x3d164218a81105d 0x2a042d58d77107d 0x3d164d489771e8a 0x33c427c8f0d1bd1)))))) (q (q (q (q (q (w 0xf5c1f083651e46 0x4341c18e871ad6 0x3d24013862299e3 0x136c20284931df6) (w 0x2ac15b812c9e1b 0x1f1c7744f5f814e 0x224c4148f451ec3 0x3c342728ccb1d7a)) (q (w 0x33c46b583b5074e 0x4341c18e870ae2 0x3af67aa800c99e3 0x2d6a786c0611659) (w 0x3d16269802d0c2a 0x3cf40164f639bd2 0x124c78680211ecb 0x3c8c45c83b50a3e))) (q (q (w 0x33c41eb83df0f6e 0x3d946f44f678706 0xf7c3db88b91ece 0xf5c7918cf10a3e) (w 0xac0e847b78706 0x12bc599852d0b2e 0x2f946bd8b43000e 0xcb400e801f09c2)) (q (w 0x12ba0e8ca0d076e 0x3d96010806106da 0x6a27b3c05d1c19 0x3d64033809902ba) (w 0x16541148041095e 0x6c7b382430386 0x3d6628b802d1eca 0x37a426981c30b31)))) (q (q (q (w 0xed41f08f590926 0x145c01683d703a2 0x2cd441f4f598ae2 0x177459a88429ecb) (w 0x1edc7ac4f659eca 0x4341c18e8719e2 0x14b420285929eb3 0x33c43db8f591666)) (q (w 0x4341c18e870ae2 0x8478684929eb3 0x3c361da8bb91e42 0x3c847aecf5d0925) (w 0x146c3118f0d001a 0x7447ac8029004e 0x15c41eb8cf10f6e 0xe0e1c1810d1d0e))) (q (q (w 0x1ede2c982250b31 0x14b2678cf270705 0x3bec1eb8dc31d12 0x39c41b28b1d0396) (w 0x212a0e5ccf10706 0x3bfc0e84b1d8666 0x746738832d09b6 0x1a347aa8f5d0019)) (q (w 0x3b2c35c8c430a32 0x2e3433a8efb1cee 0x72c1eb81d1076a 0x33c41c18e71021a) (w 0x5e403a83ba8397 0x238c2a985511b22 0x9b439c8733121e 0x226c43d88590a5e))))) (q (q (q (q (w 0x4cc1428915108a 0x174c0068829015a 0x42c08980c317d2 0x3a2479184dd1e92) (w 0xf5c07a83650a3e 0xb9c1f0896b187a 0xa455d83ff0cfa 0x2f941968b8d0092)) (q (w 0x1ae41c18e710396 0xffc33e896b0cea 0x72c0148be51576 0x3d61c18e71021a) (w 0x4360168b4d0019 0x1a6a099c70f02b5 0x72e55d8e650a3a 0xe241c682b715dd))) (q (q (w 0xe0e05f800c83a3 0x222a387c0ed1955 0x1fe239cc88d11e2 0xccc65b48f180e6) (w 0xb025a6c83b109a 0xbfc41b4cab9c1a 0x33c679e8020996f 0x6f26e1c0bd0041)) (q (w 0x6f616882cf041a 0x2aea743cb7910b1 0x3a2626e84e10a3a 0x206444d8e871151) (w 0x3cc441e4e87908a 0x323e2028c8e9e1b 0x70c793c2450401 0x32462028c909e63)))) (q (q (q (w 0xe327a4c0610925 0x210a0d3cc97034e 0x2f144374f599492 0x20fc19b8852978b) (w 0x2f0e5e188489ecf 0x20b27b4c0430019 0x20ba7b5c841011e 0x21327b6c843011e)) (q (w 0x3d6442049899312 0x179c7b34f59966a 0x3cca770c6871dc2 0x32aa52acef314aa) (w 0x287441b4cab84be 0x3bce3348f1b103e 0x213256cc17315b1 0x12d441d4f33896a))) (q (q (w 0x27bc5494f6f9072 0x36742554f718e32 0x365e6cb87189b3b 0x214278fcf1f10b5) (w 0x224c40888291a96 0x55c4b187aa9ee7 0x216c41989638a5e 0x3dcc4474f759036)) (q (w 0x18540164f73907a 0x124c7a581cb1eef 0x147c28e896c8397 0x25b63528c8d0d2e) (w 0x3c5429785ab1679 0x215c4b1882e967b 0x20aa4b1cb3d102e 0x226440988531a96))))))) (q (q (q (q (q (q (w 0xa6c4f4496392c6 0x207c41b898f05fe 0x201c6c5883f1086 0xe9c249804912c6) (w 0x258e2bc896d1996 0x204c42987ab1055 0x215c3d5882e93d3 0x1cdc4f48d75102e)) (q (w 0x329a59ecef30fb6 0x207c41b898f118e 0x362c41f88431afe 0xe9c4b184e5167a) (w 0xd94637896d1996 0x22724b1c0f50af2 0x15e44b188471eea 0x258e07a8ccb074e))) (q (q (w 0x147428f81cb0d2d 0x3ddc73741cb8d32 0x2cf64eb87db0f1e 0x2cf440b8bd1105d) (w 0x2f466c6881e967b 0x72c2728893167a 0x1a6434b851f0a3a 0x2aa43538285055e)) (q (w 0x31bc4b6857912c6 0x72e1b280f5074e 0x1a7c5708a0d0ce9 0x15b40e5496381ea) (w 0x3b2a0e5c0f512c6 0x3d2c71d8abb0052 0x25b652e880492c7 0xa541a28a5911b5)))) (q (q (q (w 0x20143f881730bba 0x23e047882f1056 0x72c52ccec31129 0x2cf607a856d0ae6) (w 0x29964828a650e7d 0x216c637c5dd1a3d 0x352e44e88ab1036 0x14a26bac5e71115)) (q (w 0x175c71645298056 0x3db4403881f106e 0x3cea737c0cf1ed6 0x19f41938c3d0846) (w 0x20fa7b5cb3d1ce2 0x32e40678807020a 0xb9c7b585790ada 0x19d433e86ab0d5a))) (q (q (w 0x72c59e86611ce2 0x188a07ac3a701ea 0x3912082c5930f6e 0x245c4584b3d8bfa) (w 0x216419e8e66922f 0x399e10888f49c8b 0x292a51dca3b1199 0x22ac452885b0baa)) (q (w 0x1ec4760881b113a 0x150c3c889a90fba 0x2c323d8cabd1d5a 0x214c44c8b0d85fe) (w 0x3db619e88529ed7 0x206c4198e5b1149 0x3abe757881a9cb7 0x39327bac0af1c99))))) (q (q (q (q (w 0x11642b24f798576 0x175c4c34f7b88aa 0x31c6da49879492 0x20b45d888149efb) (w 0x23e407a4bb19146 0x3e0618b867c9eff 0x3dfe07a82611efd 0x3b5a7c1c33d10a9)) (q (w 0x22ba76bcef5174a 0x22e27c2c8a31476 0x1a0a7c3c021076a 0x3abc2a34f8986f2) (w 0x1f1c4d48abd1cda 0x3e167c28f8b970e 0x28ee4538a3b1165 0x3e3640985e71029))) (q (q (w 0x3bd27c7c17d0459 0x1a945664f9184c2 0x3e560558e4c9f27 0xb27c7c2491f1d) (w 0x32465f28c910f6e 0x3e127cbc9e710a9 0x191a7c2c2e7061e 0x3912323c44b08b2)) (q (w 0x391622c8c151f16 0xb40e082470401 0x3e1400581671c8a 0xebc2bb8021112a) (w 0x324406083a707be 0x3dfc1d084e117ca 0x6147bd4e4584b6 0x39162b48e449f0b)))) (q (q (q (w 0x3e2e14982971011 0x8463a81c11da1 0x2c0b383af0762 0x3e6e14688289f33) (w 0x3e6612d85771f31 0x3e6435a83af061d 0xcf442c46b58182 0x138435a8e449f33)) (q (w 0x1ad67bf83a117ca 0x30b43f38f891d65 0xe9c12d8abd1d5a 0x3dfc1d08c910a1a) (w 0x7047934c2d8d6a 0x3e5c5248dde9c8b 0xc347224eb38d0e 0x1f144ad8eb31da2))) (q (q (w 0x3b46448850d16c2 0x74612686b303a1 0x228c4548c071671 0x2c0b38ed0980f) (w 0x74474d8e449da3 0x3a6e1d7802083a3 0x3944016836503a2 0x74616d80c10762)) (q (w 0x15c448b825b1da1 0x7441d783a70042 0x2f9435a8c2d0762 0xe8464884e10182) (w 0xec445c41d19efe 0x3dfc0e886b58a32 0x19f41d98df483a3 0x22a42cf8c06985b)))))) (q (q (q (q (q (w 0xb6c33e4c079146 0x3dfc1d084e103a2 0x884112856483a3 0x1a0a728c1d31beb) (w 0x386c7344ed19dc2 0x143464b8285112a 0x28ec177885c992f 0x3a5a51dc8491166)) (q (w 0x28ec0b28e1b9cd6 0xe9c64b85690aee 0x32b47a5850d0016 0x2d0c070801b17ca) (w 0xe8464884e10012 0x28ee1b28f7f03a2 0x15920d3c6b3034d 0x1acc1c68c5f1c16))) (q (q (w 0x32b41cf81a70af6 0x245a180e10036 0x20444ce8850834f 0x245e48b8c07107a) (w 0x69c48b85711ca5 0x14341b283a71476 0x13840e88c9117ca 0x3dfa0d3cf7f0742)) (q (w 0x39620d3c1a70d6a 0x7440d384e117ca 0x136c7bf83a10012 0x3e5a0d3cf7f0742) (w 0x69a0e8c6830bce 0x391401046b58ae6 0x2eac40a4917861e 0x2ce44164a3b9672)))) (q (q (q (w 0x2af42a14a3b9476 0x3e243f3878f1d5a 0xe9c7698ea7074e 0x223259cc39f0016) (w 0x28ec3c5895b1492 0xe9c12d8895111e 0x2af472b4a3b9d5a 0x3ab451d856f112a)) (q (w 0x143464881a7074e 0x28ee7bf83a10d6a 0x2c0b383af122d 0x1474016825b0af2) (w 0x3045f281a71476 0x2eae7bf83a109c2 0x96c721806d1d25 0x14641d8800907c2))) (q (q (w 0x3045d58c3f1476 0x28ee7bf83a109c2 0xb25d5c4590c41 0x3e22603c5170a36) (w 0x22547408a5513a2 0xe9c2bc856d13a3 0x3dfc1d08c91034e 0x69e51d86b50a1a)) (q (w 0x1a9c1c68c5f0d2d 0xec47218e928d6b 0x3d2c5a180e107c2 0x28ec0d38e890a32) (w 0x3dfc1d08c910012 0x2f9416d8cac81c3 0x136a0d3c67d09c2 0x241d081a701c2))))) (q (q (q (q (w 0xec47bf40e19efe 0x301c16dc8b9034f 0x28ee07084d30f6e 0x366252ac2971021) (w 0x3cbc451889b0bce 0x1394163825b1cc6 0x2d0c64b8e1a9687 0x2d042b4857702ca)) (q (w 0xd941d382db0a32 0x3dfc005850d09ca 0x3ac077801b1476 0x10bc0d3850b01e2) (w 0x2f2c3414b4381c2 0x2d0433287d512b6 0x22e428c8ead1c9e 0x143427283a71686))) (q (q (w 0x2d060d38a3b01c2 0xf7c016860b1b4d 0x1e7c28e851f0d42 0x247a5a1c0e11682) (w 0x274257491f862e 0x25ac1c68389169e 0x3e2c328409d8d5e 0x3b443f3899f192f)) (q (w 0x27479a850d112a 0xe7c21785690aee 0x301c48f824709fa 0x2d043cf8f7f05b6) (w 0x2d0c1b280e109aa 0x31641c4409d9476 0x2d06126896b071a 0x22544478c0d1119)))) (q (q (q (w 0x2741d38b438a1a 0x27651d82db0a32 0x224c41e8d9710a1 0x27251dc89505b7) (w 0x72407a4c598ae6 0x38426988c10b2e 0x22341bc8d9881eb 0x2ccc07a8893112a)) (q (w 0x37a462c850d09ca 0x194c1c340f581c2 0x44451d8d99871a 0x7240f881ed0a5a) (w 0x13941b288ed191e 0x37a47bf809d0a1a 0x2eac7694a3b81c2 0x3dfc00580f51476))) (q (q (w 0x14a41eb8c59013a 0x2ccc7908b3881eb 0x3d41db85790ada 0x384286842f0a52) (w 0x3e5207acc59013a 0x19dc0368b2b0ca6 0x23fa036c31704b6 0x39bc7824a3b8d5a)) (q (w 0x80413c8f749667 0x2ccc49f8c3d0ca6 0x75451d8c3f04b2 0x15e42b68f2100da) (w 0x14a4004800b07c2 0x1e7c27e84f71efe 0x274070842f01ea 0xec447d406d98b2)))))))))) (q (q (q (q (q (w 0x3d41d881ca81eb 0x287c42a427980da 0x1ec4731897b05fe 0x1e443ee82c704b6) (w 0x1ec67568abd0a86 0x3dcc53582b51c99 0xb435a87b70f62 0x3ac07885790ada)) (q (w 0x9e4285801b01de 0x134c21784e5074e 0xd9404e8c5901c2 0x9e6036851f0a3a) (w 0x72c004800b1d8d 0x1e7c34f8677062e 0x384217806d04f2 0xc3c172406d813a))) (q (q (w 0x22640b98e608397 0x244456c4279902e 0x229c42e88491d9e 0x366235ac89f103a) (w 0x3c465987b10432 0x866272850b01d6 0x86610c891f0f3d 0x2ba42cf81731029)) (q (w 0x1f9c3c78a530a86 0x2af41bc87751d66 0x28ec13c86b504f2 0xb4082821913a2) (w 0x146c0d385790ada 0x316403685190a2e 0x14342178365074e 0x27407084d509a6)))) (q (q (q (w 0x944187820080db 0x2760e4826102ce 0x3df210cca1f1119 0x5cc40542798762) (w 0x2044764888c8d6b 0x5cc73d477590c6 0x1ec6406887510ee 0x212441f8a21106d)) (q (w 0xd145e147b79082 0x216417f8830903b 0x69c0368d6a927f 0x1b41eb890092f7) (w 0x2b47264901834e 0x19dc0968e430ca6 0x1e7c1f08317018a 0x28ec19684e309fa))) (q (q (w 0x3844808e7312f6 0x3bc2329c06d034e 0x2af42a3878b1282 0x2ccc61e82010296) (w 0x9c082825903aa 0xe9c32980c90052 0x13f43cf800b0012 0x15e42b9832d09c6)) (q (w 0x69c070842f076e 0x25ec4808a3b00da 0xd944bd890111ee 0x314271406d80da) (w 0x15b448040e1805a 0xa9c38041a780da 0x227440d88af10b6 0xd9660a802084b3))))) (q (q (q (q (w 0x8fa217c01f1b01 0x164a11fc6eb0e56 0x32329c4050bfe 0xfbc26d470191a6) (w 0x22aa469c4e50e57 0xe9247bc8a514ce 0x37a424b49018786 0x27464f8868492f7)) (q (w 0xe942c984570209 0xc5c3cf4105880e 0xb7c20084e293e3 0x305628e8daa9673) (w 0x22c262ccde909b9 0x17747b64c8f9f32 0x360634386831bbe 0x13846d3c40711f5))) (q (q (w 0x48e09188f49bbf 0x25ea47ac2f50599 0x22f4596497b80ca 0xbbc2e54e1b9172) (w 0x39161f387e88b97 0x210a3dbc8db0f6d 0x17424b4e4f91b6 0x395e1e1800c9ca7)) (q (w 0x287c272892f09b5 0x20ac5118852925f 0x1e844bb892e9447 0x39660ab8d00925f) (w 0x28f434183b915f1 0x13ca57cc7970fca 0x28ac20d8e6181be 0x25dc30e8e6d143e)))) (q (q (w 0x179c57c4e699352 0x11b6236876095f3 0x3072735c1a7091d 0x1f1c4d5868508da) (w 0xa842a887c512b6 0xa8c32887cd121e 0x1f3448786d10426 0x11b60ab82a30ca2)) (w 0x1b9c07d82fd06e1 0x16e43d387a90dd6 0x37b42dc47a99a06 0x16e615186eb0f4e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222655534088210),(12,224855228514332),(18,222656339492894),(29,15384953866938338148371),(39,11363460092572981239833),(54,1062977620600905925),(56,1396185707231567897),(59,1396163717603172383),(60,6287821825815522278888666686488594),(71,72544035489891958981124155),(78,4888645093210514314900121958326440),(103,139650057699387),(107,11806208975238511067165),(112,8191340770308690239662),(122,14295802043),(125,210015244001311),(126,1148547112294277310),(130,628946084214071732561113546947),(134,71939609590682877617750162),(145,193141618117375920195154198553),(153,22971509232241996432949276),(154,195720317820963),(158,1342132618984276011),(160,94569476980901),(166,8117526766917053014168),(198,6490680577825688097965428208623653),(203,89464679908407982143356936),(206,70125372275003645008076965),(210,101716705083529),(211,129758010237125),(222,777516413555760094552778883098),(229,7527140881267734954138),(231,1071986469458370723),(232,14094366420188542066782),(237,1342130966160039973),(239,1148547113099509926),(242,126941897095516477280682037),(259,6491123774564741343056225133461536),(263,1896048432230342676),(264,1720571878760570927),(265,886454532439454422123831173156),(267,126941269622481847776002086),(268,208922913775708),(287,33852800929542432855785502),(300,76171477256715676630876222),(316,986405429604475035),(336,1612349146650714147),(365,9298023806541174128732),(376,11363460092572981370921),(377,11363613216609780801565),(388,22971952030670855738851356),(391,112163139592379),(397,112163139592373),(405,1135012671898730676),(406,14228742341),(419,1396185707433099286),(422,1720545490481119263),(423,4612194981814022348841),(432,139650863194298),(433,14429970591),(434,633898146676459625116834734236),(438,86871620378773),(442,959366237774938265),(444,1080992568865448047),(448,77682191642732562564276360),(449,986394981894955163),(470,69827377897575),(477,31133049908326391303356434),(499,3481963),(524,3431499767861364490268),(535,138553297895597),(541,1657386792527847503),(542,13577312606038266601520),(557,14020579443897663463516),(559,27985068067),(566,314473344043277553216407380009),(580,107605761581450898117664804),(593,126043725959754382674690089),(601,8523395679381676605592),(604,14362542201),(611,2535573579910046760885642238582844),(633,3431499767861028945948),(641,138553297944788),(643,128656485163167),(650,36573511330087238292062238),(658,222854595620511116751668420626),(660,139652943757487),(670,229255355785283),(704,208915598319661),(705,90069069184355891866329122),(709,1630363545428901930),(723,13355938164155175510058),(729,1711436585461260333),(732,266418961728907874173888817863464232340632187053613086),(738,139104395894977),(740,138554573168874),(741,37783101322573157069447209),(762,945824577541351404649922805790),(781,112161730027669),(782,195720250826797),(803,9445818463006825767088),(804,9445881516150992003248),(806,28991832146),(809,1085497268340744399),(811,1153058409979633848),(815,1121528813937238169),(839,1153061707239121071),(858,954855486892179495),(862,213859441066002),(863,207266331328604),(864,216058464321554),(865,26374594578),(866,218257487577106),(867,25389877335262724433813522),(868,220457182003228),(869,224855362748446),(870,544994935116857380),(871,572015983461122086),(872,3481897),(873,3547457),(874,3136257270044453732370),(877,3252489),(878,3285257),(879,213310356422684),(880,167680623869980),(881,217708402933788),(882,1004406083547381919),(883,222656205258780),(884,28454961234),(885,213860246470686),(886,1711436584052023325),(887,217708537167902),(888,28253634642),(889,3137883),(890,3505286745255513014302),(891,3547451),(893,6490940583621908151627493835325502),(895,122060556427291),(896,986402131002278034),(897,210015244378174),(900,128651384184935),(902,25692736060538478311809058),(903,9445602264932790018197),(906,2941225),(908,1711436584052072507),(909,3547433),(910,22971730602180279628218396),(911,3219755),(913,17614096474918247351157474233877225490),(915,3350827),(916,3383643),(917,122060556427339),(918,59380205240388),(919,3285297),(922,20737630264),(923,3449141),(924,1612417324895051814),(925,3547445),(926,136905372786872),(928,3449143),(930,3547447),(931,3383611),(932,3416379),(934,3416411),(936,37479504601416623416770588),(938,229256563884092),(939,881445952768691939758376714258),(943,1148557009375559900),(944,27985199186),(945,508965587268313129),(946,3252549),(948,3252551),(950,3219787),(951,3318091),(953,13171484235866900537385),(954,8634031081983633580119),(955,3449173),(956,3449175),(957,11474167581912007639088),(958,3800322046149255364649),(959,130857655943341),(960,34154552760098472675680297),(961,544994935116832809),(962,1058466322244468931),(963,131957100691567),(964,11806479219254303875113),(966,1153058409979224233),(967,3449189),(968,3481957),(970,3023207),(972,197370860912702),(973,233653603721286),(975,139103053766828),(976,3416427),(978,1396163717401845785),(980,285875567684740053184403909086517206805716051884941358),(981,1387144423317872681),(983,563012083210747952),(984,108207494967681380520935510),(986,3481969),(987,945862965437688218951489675374),(988,27716763730),(989,16711999672),(990,8781708647608557986005),(991,11363757331797856657449),(992,9298240007917838893258),(993,4612172440176251281428),(996,11363739320698083385380),(997,4612194957624632320041),(1000,76171182144862936817508547),(1001,14295793821),(1003,210564866211900),(1004,1135026967160651972),(1008,8707921661966595645598),(1009,92369177813049),(1013,136901614280841),(1031,995415378645057725),(1038,1144019870951137339),(1043,206716306628649),(1090,38386272807148185243189276),(1091,1612358492768493609),(1114,14362288213),(1115,14363033721),(1116,16644751572),(1117,105565196853305),(1118,117111143178393),(1119,117111143178387),(1120,1071986469458452675),(1121,66527030820920),(1122,66527030820929),(1123,3121509),(1124,1441187618846318624),(1125,215509513912350),(1126,1603407919570575428),(1127,3800380596241603739666),(1128,986402131136774339),(1129,122060488286283),(1130,15503966423),(1131,1711436585125814325),(1132,1711436585461358645),(1133,210015244632123),(1134,1148538865957069002),(1135,1148547112361484495),(1136,139104127639708),(1137,3383607),(1138,3088695),(1139,1896084166962225193),(1140,1342104577746755623),(1141,2804202360970796040210),(1142,1062978719374139562),(1143,210472778704296257388619726869),(1144,10201260055),(1145,216059135492124),(1146,11585118262331840045098),(1147,108208159095515022501929030),(1148,13020651682),(1149,1589435),(1150,1139541013624758459),(1151,1153060608667246785),(1152,118211057582275),(1153,1396172513494892585),(1154,1396163717401870361),(1155,207265190395972),(1156,999920078253678739),(1157,1387190602604912676),(1158,1148548761293119647),(1159,3481959),(1160,2941239),(1161,98966247743509),(1162,544968544019193876),(1163,71334150498142738969821340),(1164,1148557009375576286),(1165,1148557009375445199),(1166,140201558532283),(1167,9334908288042316177562),(1168,140754468577483),(1169,128658296414319),(1170,1148554810352320734),(1171,16040845503),(1172,3383659),(1173,3121515),(1174,4612181473215237333045),(1175,15385584476995955048555),(1176,132507192058014),(1177,1121523314097201315),(1178,1630365194897940522),(1179,1071985917487964323),(1180,131404995747998),(1181,9298217480572712231082),(1182,195720318345252),(1183,9150449850652828827709),(1184,3383655),(1185,11363757331797856657444),(1186,15503909014),(1187,1148557009039663285),(1188,127008022798502),(1189,1121528813937238197),(1190,1153060607727730907),(1191,1148557009039884481),(1192,208915598368813),(1193,864793391559860282),(1194,1148538315932745878),(1195,4464621033075992297528),(1196,24093073464),(1197,3383679),(1198,3137913),(1199,4686017992406457630776),(1200,3984960623671989674025),(1201,8634067138823836876949),(1202,136904768397481),(1203,139104932602040),(1204,544966344794472468),(1205,139101912703165),(1206,108205502440041064025571380),(1207,127558852329583),(1208,986406529182982294),(1209,495452590436925481),(1210,2548021),(1211,3416445),(1212,3121529),(1213,8080633278769701159069),(1214,1153061708514517182),(1215,1153058409308233897),(1216,1058467972921286810),(1217,1058466323385409690),(1218,20737441874),(1219,4685981960860928294960),(1220,963886881375723584),(1221,1697926884815806523),(1222,1058466873409560730),(1223,1603350194404778020),(1224,16711590057),(1225,28253823032),(1226,544992184458739750),(1227,4686035995257544810518),(1228,25703686200),(1229,69827109437505),(1230,4686017981958547005481),(1231,3449209),(1232,99517346414757),(1233,14765695181),(1234,17181909233),(1235,139104396091548),(1236,3416421),(1237,572023680512278584),(1238,3416373),(1239,140754200043701),(1240,121508518387863),(1241,210015244394575),(1242,2629941),(1243,108206535583824275447799906),(1244,139104932995303),(1245,113262516822174),(1246,130857454854359),(1247,1153061707843354831),(1248,1153061707843297487),(1249,2924841),(1250,1612358493171146790),(1251,196819494158374),(1252,196819964190790),(1253,1612358493171146822),(1254,4612100382032457539620),(1255,8191340768108593004700),(1256,4686036005156035461182),(1257,1720444883556876367),(1258,1153060607593291957),(1259,208915598811228),(1260,11585118262331840045082),(1261,1139543212782231733),(1262,1711436585461309493),(1263,1711436585461358651),(1264,4169459615448154292292),(1265,136904768397465),(1266,140754199945369),(1267,210015244501057),(1268,93095774477390448622878779),(1269,1891580570556178485),(1270,230905831325788),(1271,3137917),(1272,1139532216457994427),(1273,17181909049),(1274,27918278712),(1275,1085495069049020623),(1276,210015244632129),(1277,130857387474983),(1278,122060220784790),(1279,70124486727690471777525896),(1280,7859141737248246145174),(1281,28455149624),(1282,140203907670182),(1283,1071984270166573214),(1284,1153060607593291933),(1285,139104395944129),(1286,121510263562434),(1287,1153061707239186625),(1288,1071984270166581411),(1289,10604445847),(1290,1139543212782493909),(1291,1153060609002741948),(1292,8634067138824910708922),(1293,11363577191111565156377),(1294,1711436584052072501),(1295,208915598762076),(1296,1720444883825385537),(1297,114856439230453770881949798),(1298,1607853793696243765),(1299,195728774144068),(1300,572017629976789030),(1301,208915598762044),(1302,195720251088973),(1303,13209012797536503578694),(1304,1396151622572638230),(1305,11437373174605591019545),(1306,1751948089373245458),(1307,1612358492768493606),(1308,13134590733973505613865),(1309,1139547610761879745),(1310,1612358492768493638),(1311,59380205240356),(1312,1148557009375559868),(1313,70730351788226115544826010),(1314,195720318378020),(1315,140754602934383),(1316,1720444884228071518),(1317,13577312605488510672937),(1318,114362363740231),(1319,11584848046354197815322),(1320,196819964190755),(1321,3449191),(1322,11275280441),(1323,572008833682440214),(1324,139654890127590),(1325,572008834085093414),(1326,1612349146651181097),(1327,195728975347780),(1328,1720444884228038750),(1329,1603340847884443689),(1330,527392078628165278314048815129),(1331,1612350796187099206),(1332,9150666052578041192616),(1333,6936804533563573993620),(1334,25569468472),(1335,563016480049299512),(1336,563016481123303480),(1337,209465488818270),(1338,4686036005156035477596),(1339,210564866080828),(1340,1715904447135522852),(1341,3121511),(1342,563016481458847800),(1343,206716306726965),(1344,1711436584052023349),(1345,1062978718233239739),(1346,8707921670763829551291),(1347,1396237944704450616),(1348,4612231004564197146677),(1349,1139547059999432918),(1350,70730351788226115544768659),(1351,1711436585461702748),(1352,1603343596931948585),(1353,1720444884026400827),(1354,4685981958111276613694),(1355,1148557009375518942),(1356,14899929159),(1357,58337681405927365620793497),(1358,102265185861787),(1359,1657393389933281360),(1360,70730351788226115544473747),(1361,209461126299670),(1362,136905372475573),(1363,136905372786881),(1364,140204444229816),(1365,77077802650516378510278814),(1366,1153061708111864030),(1367,1148557009912447198),(1368,33249260510072737022541865),(1369,16644735063),(1370,77078319276470424458477755),(1371,120960574791837),(1372,1139543212782231701),(1373,128656686538949),(1374,15705358435),(1375,107214867431570),(1376,13087752372),(1377,1153061706769350815),(1378,9445881501855595847854),(1379,1148531167630712990),(1380,1148540514956066990),(1381,122060220653727),(1382,1153061708514156719),(1383,9445881516149851144379),(1384,140204444623079),(1385,118210788835480),(1386,140204444623080),(1387,1396151622572638246),(1388,1396172513696243753),(1389,76171477256715677839196284),(1390,139103053717676),(1391,563012079788138537),(1392,1153060607526346938),(1393,131957302050973),(1394,1414200106009714714),(1395,13135541006139734458404),(1396,196819964190758),(1397,981901272838471763),(1398,140754199969961),(1399,10805797016),(1400,16711614633),(1401,1148548761561784510),(1402,7121271961105254744200),(1403,14899929283),(1404,1873615651009814631),(1405,14430003350),(1406,8670825501939333439642),(1407,1720444883825385566),(1408,828755250907390102),(1409,128107467669673),(1410,1153060608667033787),(1411,170428060803119),(1412,22971951976621062603735068),(1413,136905372475561),(1414,14020088508102268690485),(1415,11437553330685313744921),(1416,170431751847983),(1417,1711436584051974173),(1418,132507057873052),(1419,1896048432230342692),(1420,828755250907390100),(1421,136904701313193),(1422,954868679756472379),(1423,77378373745326615895974041),(1424,1058467972988494031),(1425,9298154425228381888692),(1426,1139547610761666747),(1427,1121489226686472342),(1428,140754199847065),(1429,122609909031058),(1430,16644751512),(1431,959381083128357000),(1432,1157557611157856458),(1433,76775645036632211583303848),(1434,210015244501051),(1435,131957099831405),(1436,8191340770857976324283),(1437,1720480623255085150),(1438,9408924974309382127772),(1439,1396185709312221209),(1440,5192923323599847615346438571368604),(1441,1144046262452740164),(1442,1035950524204638402),(1443,132507124949190),(1444,1058468521871622306),(1445,1085498367852232860),(1446,767592345487634868557002227768),(1447,122606352302232),(1448,92369178271801),(1449,109411956125732189210689578),(1450,11806479192865622130736),(1451,127558315794568),(1452,140202699579566),(1453,8781713157803979694253),(1454,139652608213087),(1455,98967321780281),(1456,206720266993785),(1457,864790095776915513),(1458,1387144422915153961),(1459,27985240146),(1460,126458065084500),(1461,60480052412457),(1462,25703497810),(1463,572011035054719035),(1464,140754200043673),(1465,1153060608600137921),(1466,1153060608600146113),(1467,1153060608600088769),(1468,4169428067158132744233),(1469,17181909223),(1470,364834455871127580),(1471,1144041864204861655),(1472,11363487115820214427668),(1473,229254751805507),(1474,15385543878074224255017),(1475,1693459025088544889),(1476,218259165700130),(1477,14429184023),(1478,139102919499924),(1479,213860716535842),(1480,1400655222199984169),(1481,1720444884228038715),(1482,107605761522903003450220580),(1483,1139539913106489500),(1484,131956831412335),(1485,314474552268048828302413512757),(1486,132507124949207),(1487,9445872496855834173626),(1488,1085496718383702214),(1489,132506923622615),(1490,128657827389637),(1491,1153060608599883932),(1492,28685404098480700806685072708070102317776863928348),(1493,9372026984762365960366),(1494,195726291075108),(1495,66524480446500),(1496,9150639001840063955004),(1497,11363577191111296720925),(1498,11363577187812761837597),(1499,231453775028309),(1500,1071986469458256035),(1501,1153060607526183069),(1502,8855491103255029473344),(1503,1040449724778659998),(1504,1004423127856693406),(1505,1144019870951653439),(1506,1144031967324389459),(1507,1873615651009445944),(1508,102266125508775),(1509,131957099847791),(1510,8855473082259450224692),(1511,6166585413865649138679527527186440),(1512,72544035516920154888839226),(1513,508965588677836870),(1514,1603350193733214249),(1515,14020939695025891532845),(1516,50516668086735677091855618646626041880),(1517,1153058397630144553),(1518,130857723322411),(1519,1720444884228071486),(1520,1720444884227596335),(1521,8670969634721742938284),(1522,120960977551519),(1523,990909029164490907),(1524,98966449619093),(1525,4612194981814492160041),(1526,1080991467609555080),(1527,8117553791813352095893),(1528,1058466322579734674),(1529,990909028090732696),(1530,8191345281055881330840),(1531,1720444882952659003),(1532,28253675602),(1533,1765458338164301890),(1534,136905171460311),(1535,136904701386905),(1536,229254751805527),(1537,7084378473507591471240),(1538,1715904447135522836),(1539,122610245099694),(1540,16712081592),(1541,3121463),(1542,572019282264440900),(1543,1391674414445535273),(1544,114856808354489731648561244),(1545,14056842373115293614154),(1546,1153061708514418895),(1547,810733705035440277),(1548,14765695045),(1549,1044943978355826841),(1551,10403119255),(1552,140204444229785),(1553,1616854396015837232),(1554,1873557925038669865),(1555,14294949957),(1556,20871659602),(1557,231453775061079),(1558,626468994619286449688080244892),(1559,209464213651524),(1560,1035945575865442501),(1561,990912328102273181),(1562,1067474072261599404),(1563,1153060607526346949),(1564,9445872493556225515707),(1565,3615931169354604281878),(1566,139101912670389),(1567,122608432717980),(1568,864796144299262107),(1569,120960977592474),(1570,25569280082),(1571,3136257265096450080786),(1572,1148554809076883646),(1573,1148554809076883643),(1574,7084378472408079827080),(1575,126038708040106141572104251),(1576,26106159122),(1577,1396185707835752486),(1578,1071986469458370735),(1579,1720545490481119279),(1580,999919528095088794),(1581,227057674731585),(1582,207266465431617),(1583,1080995314088116392),(1584,508965588677836841),(1585,25300918354),(1586,1148538865957027999),(1587,12175256455500821782597),(1588,1711436585125912645),(1589,14021128846211247677481),(1590,1720444880804896791),(1591,572019281995767849),(1592,136905372475576),(1593,115457101651563058035015710),(1594,77682376290325531360313508),(1595,20871700562),(1596,1144045709878091934),(1597,1071985917487964335),(1598,13208364209366475989071),(1599,8228216245156708540552),(1600,96725429056287803458363437),(1601,1711436583985127484),(1602,229254751756307),(1603,11806208974138999431207),(1604,11363464596172608692259),(1605,37782916652445147639250992),(1606,1148550411768807614),(1607,1144050657679835199),(1608,1062978719441445066),(1609,1720444882751512638),(1610,1720444883825385534),(1611,206721072300153),(1612,1720444882751307807),(1613,3984960626420970070057),(1614,14093884491596361850967),(1615,208915598417965),(1616,38387859294705713217495081),(1617,1153061708111863998),(1618,1062978720179380399),(1619,14020088505352482988085),(1620,121506840690840),(1621,9150458864453180367016),(1622,851282594758877330),(1623,981897982089142466),(1624,1720444884026613847),(1625,995399983804268701),(1626,34155032438498081972142108),(1627,7084387462558729584693),(1628,594280739175997865931605246004),(1629,93700237486261554735677481),(1630,851279295821291666),(1631,1396151622773940262),(1632,544997684500004920),(1633,11363685296194319745077),(1634,93701049043940302012219430),(1635,633900563900765432433706762409),(1636,13020602530),(1637,1589429),(1638,127008022659218),(1639,1148554809680863401),(1640,1153061708312879279),(1641,1153061707843117231),(1642,1148557008704118959),(1643,1153061707239137439),(1644,1071984270166581417),(1645,1153060608600146101),(1646,1153060609002799291),(1647,130306960498860),(1648,136904701288617),(1649,108208232855467524713939002),(1650,1630365194897940554),(1651,77380144857966264442167465),(1652,71939794188745597435625671),(1653,8560325195777231667336),(1654,120960574726297),(1655,7896035218798595522713),(1656,9408902456310238666908),(1657,11678318759),(1658,3615953696698791297049),(1659,486445388631810089),(1660,995400533492850834),(1661,1896075923175522374),(1662,563012082405703748),(1663,11363757335096391540756),(1664,195721459228708),(1666,1058467972988494019),(1667,131405465313438),(1668,96718677547956825762431021),(1669,1711436585125814331),(1670,1720444883556638767),(1671,210015244656687),(1672,1715940181867405353),(1673,563009331411722281),(1674,11437526296993122795542),(1675,1711436583582269469),(1676,96717496956336108619628573),(1677,136905372377257),(1678,1153060609002922204),(1679,572017632728326185),(1680,1747458785142210588),(1681,206716306726953),(1682,1720444882952658975),(1683,11216124833512066236456),(1684,16712081601),(1685,878300893853974677),(1686,169878707699750),(1687,14765695171),(1688,116561924366499),(1689,1148557007965921461),(1690,1153061708312879291),(1691,23958855736),(1692,140204444549313),(1693,1396185707835727910),(1694,1711436585125765173),(1695,1387155418501259289),(1696,4612172439626495467540),(1697,810737553594581141),(1698,1387144423384981540),(1699,1396185707433099302),(1700,1153060607593291963),(1701,76171182108810497278075004),(1702,127557241962632),(1703,139649251500085),(1704,98967321829435),(1705,8560118009301034123417),(1706,8560118009301034107033),(1707,594275903472638312380682125365),(1708,1153061707239186583),(1709,1044951675071643784),(1710,3615931169354604257321),(1711,8855513644349823500479),(1712,1153061708111528111),(1713,1153061708111790287),(1714,1153061708111732943),(1715,7084378479555442360470),(1716,122060220391577),(1717,1135029166586626245),(1718,16107839691),(1719,9298239999120672194769),(1720,8560118005452542083121),(1721,119860995530845),(1722,126452360929387),(1723,195720318345284),(1724,13208904683653763219508),(1725,102265051635863),(1726,37782916742515490650759193),(1727,1080966173539803194),(1728,115461787800176897928716382),(1729,70126184003807081819365572),(1730,8191340768108593004690),(1731,864796144299262103),(1732,594280739175997865931605778484),(1733,837768498012176421),(1734,72544035516913554932842549),(1735,563009333626634322),(1736,1396151622572613654),(1737,1053963822665654466),(1738,572015983460884521),(1739,4686035996358868475963),(1740,75264229323048209081565344),(1741,4685968444563615531070),(1742,13208868674099338895463),(1743,70126220762172394527023240),(1744,1144016572014460980),(1745,873787398823288983),(1746,963869284424654900),(1747,129207314768059),(1748,8707709976289488437291),(1749,1153061708514443471),(1750,66527634800696),(1751,8892159402627806052505),(1752,14899929295),(1753,1148544913472209071),(1754,13020651666),(1755,1121527164602491046),(1756,119860459299015),(1757,1139547610694770881),(1758,9445872505652464279733),(1759,860289794953273506),(1760,1148550411902861468),(1761,986400480124199067),(1762,1720444884026638401),(1763,986405430141468826),(1764,210563859537958),(1765,4685968447312394436646),(1766,1044962120431894690),(1767,77077212341207866380173498),(1768,631421661544606689548570247354),(1769,1139541563380416668),(1770,1121523314768527556),(1771,58337607587423674300604569),(1772,1067454278904684692),(1773,15436415015),(1774,227052909543446),(1775,1058466873409495194),(1776,1148540515224502446),(1777,140202699612334),(1778,544989436485050421),(1779,117108794171540),(1780,121510733455532),(1781,1148544912465404070),(1783,120960574496915),(1784,8707723493685574607012),(1785,120960574849045),(1786,127006881996971),(1787,139101912670395),(1788,1153061707843092655),(1789,3800398610091699773481),(1790,1153060609002799285),(1791,1139547610694721729),(1792,1153060608667197621),(1793,17114800369),(1794,206721072169081),(1795,19647332235249631598346276),(1796,5132066195500445878982106867523752),(1797,1080961228892078247),(1798,13020602514),(1799,1044931881915932808),(1800,140203773452446),(1801,1071983719336976550),(1802,7708093142835769205414487828955195),(1803,71335294313373298058428578),(1804,131407411994782),(1805,136353804746933),(1806,9371783728248738258997),(1807,1071983719337189542),(1808,1040449724778561682),(1809,58337459986447837458366600),(1810,959374484850278546),(1811,940910601334190783687191593080),(1812,1715905546915635226),(1813,4612172441275964235802),(1814,4169459615445604016169),(1815,105014636109986),(1816,968387181260513431),(1817,6936804533563641110676),(1818,1148547113166889175),(1819,1148547113099706558),(1820,563016481458626613),(1821,1053963273782206618),(1822,1153060609002479789),(1823,72846303896839356083912840),(1824,544996034964029478),(1825,14362566807),(1826,3137899),(1827,623994323982949522102007922741),(1828,1711473419906547765),(1829,10201260117),(1830,14363033752),(1831,14094393438487771480174),(1832,8634116666873188016290),(1833,990909029164687507),(1834,76776124715054914449670331),(1835,118210855977106),(1836,1603350194001715241),(1837,76170960522688434302558316),(1838,74962256307203669542961260),(1839,76776087758510867172016166),(1840,3431499767861029085228),(1841,76170812948735844625711162),(1842,131407344656581),(1843,7748766872050261587590893558546460),(1844,567629872608401983879714807731429021745205),(1845,1062977619929817301),(1846,881484038617951225741583335492),(1848,1139532216458059970),(1849,128108004565189),(1850,963886880972759098),(1851,1139540462862434497),(1852,1080981572541087827),(1853,1612349146919657510),(1854,64079857652126527008161928),(1855,130857387475107),(1857,113949892610832177403240516),(1858,25703686209),(1859,614090803521092561401153519676),(1861,837756402512601234),(1862,8855274894738653503546),(1863,76776087785532469097693352),(1864,544997684500004917),(1866,1116998272784212021),(1868,210023767326782),(1869,108314982973596),(1870,5152356033651507408378877432889470),(1871,129758144225455),(1872,1720507014486941758),(1873,8634076146574323916986),(1874,76775940211582078846746692),(1876,1724948483452756009),(1877,139104932602009),(1878,138554573144173),(1879,1135006073419169829),(1880,1148531167496462510),(1881,115461787800179096951971934),(1882,999920078253711519),(1883,120960977461407),(1884,37782916823583582478311465),(1885,93096586134132991183880316),(1886,71939794188732401953521810),(1887,139650460450984),(1888,1711499815500619836),(1889,138554573111423),(1890,529902416745334137756664234049),(1893,102265185853589),(1894,4169446093652947804201),(1895,1612350796187099177),(1897,75264413970655471931343010),(1898,986394983572717723),(1899,70730278001244872233148578),(1900,584364524697841972512619298978),(1901,990909028493410459),(1902,74962256307206961366515768),(1903,1139531116543434899),(1905,959373385405841557),(1906,111613651992722),(1907,932350688801276062),(1908,25233924149),(1909,8523400185181669736639),(1910,8670969634721742831774),(1911,94909827262544455701856282),(1912,1612420623699329192),(1913,14020390289414376366172),(1914,8191345281054807646370),(1915,1616862092395864126),(1916,1062978718233256111),(1917,8191345281055881379998),(1918,117111210131602),(1919,1148554259388391636),(1920,9408843900718117511326),(1921,589330793994158900944882360507),(1923,1716000116324532292),(1924,25233924161),(1925,71032583252144118314819770),(1926,63478344891899163850917654778771603482),(1927,64080005244108909296451736),(1928,140204444229813),(1929,1053962722549948575),(1930,623994323835375603601152213044),(1931,1711466822836781115),(1932,114856808336475333139079270),(1933,864790092890742843),(1934,475424894546327761404428451976),(1935,5111761500859396944694038906757173),(1937,140202431144134),(1938,544994935116955704),(1940,9445881504055223115934),(1941,118210789105823),(1942,1062978718233223341),(1944,71335294196275858717909156),(1945,963875881494421568),(1947,206719461556345),(1948,986394981894971547),(1949,990912328102264988),(1950,1148547663123570861),(1951,626468390267088644108977742010),(1952,7859231816388424515733),(1953,13020446869),(1954,5172598827662338803228567936540830),(1955,589330793994154389098380648603),(1956,120960574529689),(1957,990912328102264981),(1958,42374031010737405033161024827045691565),(1959,58035080926043300332159070),(1960,990912328840593594),(1961,1062978718233108643),(1962,8781713157804248031390),(1963,106663500767381),(1964,14094393464880010092638),(1965,633892100386947408757582594206),(1966,1117013668229980307),(1967,51082945752491039426510984),(1968,27918278709),(1969,5172598827662338803228568406573214),(1970,115461271246282644169547870),(1971,8486367067297953923135),(1972,106663500800151),(1973,940906973892432920435323879477),(1974,1035933475935141951),(1975,963886880973070394),(1976,4686036005154961498171),(1979,1148549312391266462),(1980,1121513969188085945),(1981,127008559980710),(1984,1139540462862295213),(1985,1053947874444656703),(1986,8523400178581848260770),(1987,1117010368553910428),(1988,14094393464882962882654),(1989,105564391546937),(1990,8634112146777865838632),(1991,71938207566063035659657379),(1992,999920078253760699),(1993,1148554810351902895),(1995,14094366420188542091358),(1997,12080586809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c42dc83410f51 0x1f144ad89ad08da 0x1b4410987cf0da6 0x1e0c20e87cd121e) (w 0x19443e389a90a8e 0xefa109c1570546 0x107622084a10736 0x11b637787690ec2)) (q (w 0x3254084844102e2 0x1f14487895b147a 0x39044d587c70f9a 0x224a250c5e70ca2) (w 0x28dc0c785b99a02 0x1da420e86e88f4f 0x1ea622081090dde 0xefc1fb876d0ecd))) (q (q (w 0x8342c585a70732 0x1276220849d0f52 0x28ac20d84851cc1 0x224c4668bd5143e) (w 0x121625e89a912ee 0x1e2c3c889290939 0x1f9451e8c950f4e 0x2af425e84850f2e)) (q (w 0x1e3c2dc44858bce 0x1a0c36787e7031e 0x21420c7c4850bce 0xa9c0c784859416) (w 0x11b20c7cabd0942 0x3254220833f0212 0x1f14487895b147a 0x11b632887c70f9a)))) (q (q (q (w 0x63e445818f1021 0xa0c25281070de9 0x150a24ec1730aaa 0x15521d5c3ab0b6a) (w 0xe001816f077e 0x1b20a0c1ef0281 0x22320b7c3a714be 0xc1c68b418f831e)) (q (w 0x129611a8d088943 0x14522aac3ff0869 0x1a0408485510882 0x256c3e6890f0422) (w 0x1d8228ac52f0f8a 0x1b7c3b38003171e 0x243c4bb84a111e6 0x26a41d58bd50f9a))) (q (q (w 0x35da001c52f0f8e 0x25dc4d485b518d2 0xc0c68c86688757 0x1f3c36987c712ee) (w 0x169e20f85428b17 0x5c60b885f315d1 0x12f428a87030939 0x14bc3e288e312b6)) (q (w 0x218c3e6890f02e2 0xa5c328449d852e 0x12764458811093a 0xcdc28ac25b1079) (w 0x282c42545b99052 0xd9658a83648d9f 0x20f444284f10dd9 0x2f54001882904b6))))) (q (q (q (q (w 0x1f1c4d489770756 0x224c3e2895b0d0e 0x19444d585f1096a 0x20444318297093a) (w 0x12d661e867c8007 0x13c61ff84650869 0x15f431282130b71 0x256c343852f0cc2)) (q (w 0x84e2428d230f8a 0x84c3678c5d1a45 0x12740c780031022 0x7242ca40039116) (w 0x1da420e87b88427 0x4242a884410dde 0x1c6441e441d8d02 0x125c7a38e8a890b))) (q (q (w 0x127626e8d051ca6 0x3b6204ec09d1bd1 0x2f8c12881c91772 0xc3c286825b013a) (w 0x1b3e54288fa8b73 0x40c78646ed8a1a 0x20f417c88f31196 0xeac33487f90552)) (q (w 0x224c381874912ee 0x12742728de903ae 0x1f14471850d117a 0x1f3448781710f8e) (w 0x107475f86850ba6 0x1f1448781710dda 0x14bc0c780030f9a 0xcc41c442a9834e)))) (q (q (q (w 0x174c31786310d0a 0x2d4220ec30f0b72 0x10746d0849d917a 0x194414282a310a2) (w 0x63c00182a91a46 0x127441442a9834e 0x1f9c4cf86510546 0x20440d380030552)) (q (w 0x316430d84928553 0x143415485bf1bd2 0x10d2154c18f0006 0xffc23283b509ea) (w 0xaa4445441d8b7a 0xaa60c78003083a 0x96c428899d1079 0x55c06e8272886b))) (q (q (w 0x23cc18188290cd2 0x25dc4d483ab17aa 0xd044658893135a 0x17cc4ad88510d0e) (w 0x3d3c3e387c50be2 0x204421a8b8716c6 0x10d659a883c84e7 0x3cdc3e2895b04b6)) (q (w 0x125a24ec1a7117a 0x55c151809d1216 0x66204ec829107a 0x26b404e45b98022) (w 0x33c20e82730f8e 0x19441518828813b 0xaa40d3849d013a 0x222c408818f0006)))))) (q (q (q (q (q (w 0x9ce0328492813b 0x3046ef42a99bd2 0x207c3c18806893b 0x1674297849d0b7b) (w 0x18c615480cf1bd2 0x33c318849d107d 0x16fc58a8de90552 0x2760c78003013a)) (q (w 0x27427b85bb1cd5 0x2402001c18f0006 0x37a45f1409d880e 0x2f544638c9e831f) (w 0xd441a9802c893b 0xe00188908c63 0x23e2376c1cd0059 0x1c660e48bb911da))) (q (q (w 0xa3b4c4f7091d 0x101c3bf40038aee 0x5740e382008f4f 0x231e7cd86508f53) (w 0x233601686011ea9 0x2c70b490b801a 0x233632988cc933b 0x1ffa51bc5810dbd)) (q (w 0x36410347ff8562 0xba414f836e81b3 0x1e7c2698f2c840f 0x2e3e79f848e94bf) (w 0x2f5615581630351 0x26a44d68b950ec1 0x2c543008b5a972b 0x171c190867a96b7)))) (q (q (q (w 0x39471d84968cf7 0x347433a89a71572 0x1e5a072c4f7142e 0x55c1448887172a) (w 0x2c544664a178a5e 0x1c7609b871c9573 0x31d2001c0031129 0x1b20e2c1c502c2)) (q (w 0xcc02a4c1d9bb2 0x21e41d6887c98d3 0x21a41d6886c9a07 0x345e57b8cca9a13) (w 0x3b0a68cc3ad111d 0x5f47114da18006 0x385e1d88cca9bdb 0x30746f44e23917a))) (q (q (w 0x30766768063117a 0x63a729cdd91bd1 0x368444a4e6f8efe 0x36f66de8cda9b43) (w 0x1c041e1846707c9 0x13ec12f825d1996 0x3d2c0574e818026 0xc5461e812d1242)) (q (w 0x19d433c851b15c6 0x12aa744cdbd129a 0x3a041d383d71686 0x15ec15880131d12) (w 0x368400186b91b7a 0x11b623689aa9687 0x1f144ad825b0f6d 0x2d0c6de83791c0a))))) (q (q (q (q (w 0x1ede6d080030d72 0x386a395c72b19c9 0x19d433c8c3d0862 0xc3db86b91516) (w 0x1ea40c447b79b42 0x58c1268bd51e62 0x36f418f879f0cde 0x238402f8af49517)) (q (w 0xc7c0098a8b0cfa 0x58c7874a8b8556 0xc7c27b879f09fa 0x146c5694af58556) (w 0x2a2c6658d170786 0x23842e182a91172 0x15ec5458af50cfa 0x36843db831f0006))) (q (q (w 0xe2433782009517 0x9740c482270442 0x1e7c0b1824d17aa 0x32569c2ab063e) (w 0xf9427083c3008e 0x842168431084e 0xf925a1c16302be 0x332c6b6832d0746)) (q (w 0x4c676825b1e76 0x4c569867d15c6 0x68c5a14ad3863e 0x1a4772848e8347) (w 0x9ec12f8f3b04ba 0x12e415581a304b6 0x2b4c57a867d15c6 0x15ec3db831f1516)))) (q (q (q (w 0x19e20d1cda10006 0x68c44847b78d72 0x1c463b787108347 0x2e9a545c8db1079) (w 0x1ae43cf84fd03f6 0x2e9a569c0031b42 0xc6d086b909fa 0x5ac45d8e4095eb)) (q (w 0x214c549883e9687 0x20aa5a1cb991686 0x27143288853053e 0x2d0c3f38a53133e) (w 0x223c00981a902d6 0x38165cc8a8a9687 0xa1432887c512b6 0x2bd418b81f71686))) (q (q (w 0xc2bd879f15a6 0x26da0fbc1a31b42 0x26de29785dd02de 0x1ed4487862708ba) (w 0x17743e387cd1352 0x2b4e6d2882288bb 0x7dc6d080030f6d 0x2bd6001888e8f6f)) (q (w 0x2a4c34387031751 0x14c4d6874912b6 0x194448a87c70f8a 0x21947b3883f053e) (w 0x36825a1c8531056 0xc35c81f70cea 0x3696009845c9753 0x68c6d288bb0ca1))))))) (q (q (q (q (q (q (w 0x124c5a180030af6 0x167447088fd01da 0x1edc1738af51752 0x68c6d084bd03ee) (w 0x1ede33b8da083ef 0x1edc47084fd0cf1 0x1ede0018da10d72 0x2d0e6fb84fb0ce9)) (q (w 0x1439281db1a89 0xb3401c81390416 0x27144e5839b1dde 0x1cdc52986f10e92) (w 0xcdc54987e70fca 0x17742978831108a 0x82c47e8b428417 0x21643db82e70d72))) (q (q (w 0x15f40fb889b1152 0x7de0d18da10006 0x20bc450829f08d9 0x82e1bc889910ae) (w 0x29fc22e859f1119 0x82c009882910a2 0x68c0fb8abd1116 0x7de44880030af6)) (q (w 0xee4233844b0955 0x26a448789cb136e 0x68c46387c70f9a 0x2bd4001857b0026) (w 0x368427b84fb1172 0x82c33e8da08417 0x13741968c7e88db 0x22e44c1846709c2)))) (q (q (q (w 0x2bc056806101c6 0x11b42e088e10252 0x7dc15b80130416 0x82e001857b1b42) (w 0xc8c27d83ff1e75 0x7dc105831112d6 0x117477441f79b42 0x4c44688290b3e)) (q (w 0x15ec0d18af503ee 0xe448888b0006 0x1e7c337824d0711 0x12b40218cac83ef) (w 0x12ec3fc420b89ba 0x11b627b845d90c6 0x11723dbc0031b42 0xc0d387b7091e))) (q (q (w 0x105c21c8b7c8f6f 0x35dc31389cb02b2 0x26a43da890f127a 0x3ba42ee87c70f9a) (w 0x2384066882915ea 0x36840d187b70b3a 0x123c5f48e3a819b 0x11b4066845d0926)) (q (w 0x222c6d081a30006 0x24f436a85428007 0x68e47e8678819b 0x33220bc8e109fa) (w 0xc44840cd8a5e 0x11b63b787308007 0x10c42138f4b092d 0x19e433a8315187a))))) (q (q (q (q (w 0x3e4092476f89ee 0x49602686d481f3 0x178457482050c51 0x2252102c90f0f6a) (w 0x15c00640038006 0x1ede2178b3c8dab 0x3bc0788cab14d5 0x1ede217899d0f6e)) (q (w 0x1eda242c48510a1 0x1ede2bb800304b6 0x32463c3ff1b81 0x1a846de498380fa) (w 0x36fc1ac88cc936f 0x16542c984d30d36 0x1edc21786a904b6 0x1ede00189b70bfa))) (q (q (w 0x1554781863d0d2d 0x69c2fe802107fe 0x164c2038cc88aab 0x1edc27880211772) (w 0x18f600185fd034e 0xe0c4dbceff09b9 0x147c7a384dc8707 0x743db8383119a)) (q (w 0xc2fe825b133a 0x1a6a1c1c63d0036 0x1a5231ec3590a3e 0x18dc45c87b78a32) (w 0xe0e00185fd0706 0x1a4478588bf0019 0x147c7a246918006 0x1a4407e8f4c938b)))) (q (q (q (w 0xc2fe8bb9034e 0x1a5460a89c48d23 0x17f438c848f0d22 0x1a460018383034e) (w 0x107434882a90041 0x6c4bd42a98706 0x2c5427c82728d23 0x84a139c3830552)) (q (w 0x3bb2109c0030bfa 0x70c6f18c8d1d6a 0x17f45dc816718ea 0xc21782130656) (w 0x147c6f8802c8553 0xaa460a86950d2e 0x17f45dc81670656 0x1d7a154c0030426))) (q (q (w 0x1a5c28f87e109a6 0xaa43508c150d2a 0x2472154c0030bfa 0xe0e0018c8d1302) (w 0xe0c38cc4d31661 0x2cf23f0c0210182 0x1f8600187e1003a 0x1f8460a891d0d2d)) (q (w 0x16523f0c0030bfa 0x147c28e85fd0dda 0x155406080030706 0x9cc15480030fc2) (w 0x15567798ada8707 0x1bb62fe8dbf0b29 0xaa437687191919 0x1c6600182730706)))))) (q (q (q (q (q (w 0x1a5a3f0c1490b29 0x17f43f087190dda 0x9cc1c182a90006 0x1c6605f89b68ddb) (w 0x2b6c41e8f1b0599 0x165464681b50662 0x1c6400688cd0a3e 0x844ce87490bfa)) (q (w 0x1f1c15481a709e2 0x9cc1c186ed170e 0x1e7c3af43838006 0x9cc00182a90706) (w 0x305456386968553 0xaa42fe86a90c7a 0x3242154c5770006 0x17f434a4383880e))) (q (q (w 0x1bb600e88c689e3 0xe0c46f851f1215 0x84c6f48be304c6 0x1252109c2a90006) (w 0x25dc2aa4719807e 0x15dc2728b870f8e 0xc35082730426 0x1f8676584968aab)) (q (w 0x155468284dd1e8e 0x84c0d380030bfa 0x3d8a2aac2a9083a 0x31d2463c51f0a3a) (w 0x16c248490b8386 0x34485802100b7 0x231c1c1802d083a 0x147428f88cd02ce)))) (q (q (q (w 0xaa40d385770aaa 0x1a8413982130656 0xc27885558006 0x17f46f8869689e3) (w 0x16c59e490b8656 0x59c1c1800d1216 0x69c2bb802d119a 0x13c4463851f0a3a)) (q (w 0xc13982a90aaa 0xaa42aa80e50426 0x18f4563869a80b7 0x37a41b284631e8a) (w 0x1bb42fe863d09f2 0x33420b3c0030d52 0x237c01682138d52 0x1aa431e82a902ce))) (q (q (w 0x16e00185fd00b6 0x16f20b3cf1b0ccd 0x2b6a154c83f0a5e 0x1f1c4bb82a902ce) (w 0x16741398577170e 0x377a139c05b0b76 0x2c5413980c109f2 0x17f43db88b900b6)) (q (w 0x9ce001805b0c6e 0xb41ab86970005 0xc31e86950a3a 0x17f402d863704e6) (w 0x1694446405b8006 0xaa62bb8c9684e7 0x16941b2cd0b10a1 0x224c278c83d111a))))) (q (q (q (q (w 0x1a8415487c712ee 0x2102154c05b0006 0x20b22aac81f1cd2 0x3c6c2d2854104d6) (w 0x26a4736855502ce 0x2e1c5b187c7135a 0x2e1a2a0cabd0aee 0x155625c8577117a)) (q (w 0x3ca42dec5191595 0x173a31ec519191a 0x1b421880631bb2 0x12e2036c4b9050a) (w 0x116c2a084e519da 0x16c25e87c712ee 0xc154863d08f6 0x15540368b868a83))) (q (q (w 0x16c2bb85410ca2 0x224c00182a90c7a 0x14646ac84ac80db 0x1b42a0c8b91e46) (w 0x1502036c2a90006 0xc154806d01ca 0x1f144718a8680db 0x2bcc6d8891c8553)) (q (w 0x215417f8bb08ddb 0x2336452882d118f 0x227443e84a31035 0x2d8c4bb8a1f0947) (w 0x238c3e6890f0f8e 0x1c72485cb870f8a 0x37c2c481e70bd6 0x1694680892f0836)))) (q (q (q (w 0x2af47368a231456 0x1f1c3d089771352 0x139426d83ef170e 0x243c3e38b630946) (w 0x2e1c3e288e30f9a 0x233416386ed1216 0x1c7672488288bd7 0x323419882590b4a)) (q (w 0x23345c387c712ee 0xc02d86a10aee 0x243404184ac84b3 0x69c45e825f1c36) (w 0x22e2466c62f0c6e 0x1b412c88cd0dda 0x20a212cc0030c5e 0x2d8c2518abd1cd2))) (q (q (w 0x243c4718577111a 0x15543e387cd0f8a 0x69c02d84bd08f6 0x96428c86a10c6e) (w 0x96428c88b90006 0x966036825b0006 0x17ac304891d1919 0x964072806d00b6)) (q (w 0xb2251c5770006 0x147412c806d159a 0x150400184a30a3e 0x1b412d800304b2) (w 0x16e02d888c80db 0x334212cca47125d 0xc35484a38c16 0x96428e851f005a)))))))) (q (q (q (q (q (q (q (w 0xc03686a900b6 0x1b435480e51126 0x30745b0405b8006 0x1f1c32884b9050a) (w 0x1b4354863d00b6 0x150202dc5770006 0x16c001806d0d52 0x16745ee405b9122)) (q (w 0x25dc3a48d0b059a 0x182c34b406d85de 0x155657988b884b3 0x33da2f5cb150ca5) (w 0xc4c0e2463d85ea 0xc4e2028e6e838b 0x1372329ccfb0fb5 0x109427146ed8fc2))) (q (q (w 0x242e085802c919b 0x1a6e30583570d35 0x12524bdcad91135 0xf8424a499d834e) (w 0x6244ce81fd0352 0x1c126869d06f6 0x37a476580c90d76 0x15ec46f84e309f2)) (q (w 0xc309802b0052 0x12dc43e499d880a 0x10bc46f49b790da 0xc3098592938b) (w 0x10cc26d4a23880a 0x29fc4e285d094ff 0xc202899d1446 0x33bc25c499d80b6)))) (q (q (q (w 0xdec1bf8db1138b 0x12e2511c0290d76 0x115c53fc3e50026 0x288c6d8869d089a) (w 0x17240d3857b0006 0x29324cec05b133a 0x16f40164a238026 0x16341c04a4d86ae)) (q (w 0x44c00684e318b2 0x2bcc30a802d0102 0x3c8c04e83dd149a 0x2712526c4ad1ce6) (w 0xd644e2c37b06fe 0x23b41e94ac78d76 0x12340ff81f107ca 0x4c09380af070e))) (q (q (w 0x93423384b9056e 0x18540168de909ea 0x16347354acd8d3a 0x18540168acd18ca) (w 0xe1a566ca4d0d3a 0x2b1c5664af5849a 0x15ec4ce86bb149a 0xb2526c00300b6)) (q (w 0x2b361ab8ac786b2 0x3e6a598c1150d39 0xd5c34e4b3d9c36 0x1aec4ce8003005a) (w 0x2cf43284b4380b6 0x2d0c1ac869c967b 0x2d0e02d86bb0006 0x3c8c6bd83c31485))))) (q (q (q (q (w 0x288c2a84a43895a 0x294c521888b0972 0x13d433284670fb6 0x3ab455e84e509f2) (w 0x9c37685c9034e 0xc5a185d30c3e 0x17240d3899d0af6 0x290a25cc05b149a)) (q (w 0x224a376c4f509f2 0x2b3434e44b98972 0x1d82526c6bb0006 0x57c13d4b639cf2) (w 0x38c42564b7d8556 0x12b25d4c45d1172 0x2ea25d8c4dd0226 0x12e40018b430c2a))) (q (q (w 0x288c22e4b43933a 0x22325d4ca530aa2 0x1994272888f0e56 0x35bc5d487a30fb6) (w 0x293444585d31d5a 0x2af425c899d0af6 0x16c5a185c9034e 0x11b6236823a8973)) (q (w 0x215a25cc4b91125 0x19a46bf85ab05de 0x1f1c4bb872b8cca 0x43c08c80ac933b) (w 0x24e46e8802c949b 0x29fa5a1c22b0b7a 0x113422b85c9034e 0x2cf253fcb430c26)))) (q (q (q (w 0x13942c681a7133a 0xd6408a84dd09c6 0x15ec53f8d5f005a 0x1a6434a8b430456) (w 0x224c001805b0972 0x26765a186988973 0x3c8a53fc4050efd 0x1fc60b4b3d878e)) (q (w 0x12543e98ccb005a 0x13725a1c09d095a 0x10c55084e3084a 0x2a8622b8dd08087) (w 0x2ea601480270c3d 0x2f41ff88e11e8d 0x137477d8d0509b6 0xcc413f4bdd89ee))) (q (q (w 0x2f8e2568af300de 0x305e739809d1995 0x58c34e8df106bd 0x33a43c28cc8983b) (w 0x69c5dc8c1d0052 0xc3cf866f0ce2 0x2fc7064c1d9b7a 0x136c1ff84b511c2)) (q (w 0x305c60e84dd1a0a 0x22e460b88ba817f 0x36a260bcbdd0ca2 0x81c0a582cd045e) (w 0x3cca103c7c905d2 0x2c767b78b1d0666 0x2f7445d8be31171 0x12e460b87c511c6)))))) (q (q (q (q (q (w 0x2fe25c80bf0006 0x169a5eec52f1055 0xffc2c9441b8836 0x2f8e35186948b4f) (w 0x2fe25c8003017e 0x214260bc09d0019 0x238c256806f1462 0x20f445c86510f8a)) (q (w 0x307625c84f71176 0xdc410180f70e45 0x20401640f786de 0x22e42568c170e47) (w 0x170c0d38c1d04ba 0x184c25c84f70f3e 0x305e00180bf0c2a 0x3dbc58ecb1d059d))) (q (q (w 0x19443e38749091e 0xb9c6568bb11176 0x69c33e84b5008e 0x136c05883ff0b1a) (w 0x2fc25c8c1709ba 0x1a8c5cf8540817f 0x15ec25c8003017e 0x32427140bf80b6)) (q (w 0x100601480090802 0xc014835f0aa9 0x3325cfc4b909ee 0x16f457940cd9766) (w 0x2e7c01688b90b7b 0x2e7e25c84f70006 0x2e7c0158a431171 0x13ec27b80bf0006)))) (q (q (q (w 0x23fa5cfc4b909fa 0x12e40018b9f0d46 0x2ec60148ee691ff 0x13dc47f866f0a81) (w 0x19f22a0c4b90006 0x16f46bd820b15c6 0x332105c4dd095a 0x210440f88370b3e)) (q (w 0x33641f88431072 0x19443e387491639 0xea2dec8bb107a 0x334366826900ea) (w 0x2af440f883b1cea 0x19443e389ad1352 0x2b4c17489888077 0xb9c33e859d0076))) (q (q (w 0x123c45d820b0b7a 0x253426e86a30162 0x12e400185411d46 0x215201dc05b017e) (w 0x82c70d40cd8526 0xec5f18b9f1d46 0x16c05f84b90006 0x12ac1e1840a8077)) (q (w 0x82e2568d7b003a 0x13f445c8aa11485 0x12e400184f709f6 0x22e2134c0bf0076) (w 0x136c229820b1df6 0xec5d4826909ba 0x205a01dc05b017e 0x102a05fc85715b2))))) (q (q (q (q (w 0x17843d7420b88a6 0xec44842698466 0x342c1998e288077 0x14c09244b985de) (w 0x496351869880a7 0x150626d89b109c5 0xea2dec4f71299 0x24bc3cb483b8ae6)) (q (w 0x23fe41d8d189083 0x21a44058beb1095 0x215c39f8ad8929b 0x2eda4c4c81716c6) (w 0xa3c40649b18a5e 0x1f6c3a089b1169a 0x26242d588511a16 0x14bc44a8f11129a))) (q (q (w 0x20f441d88ff0076 0x309247fc03b0af2 0x2b324a6c81716c6 0x1a9c34c86950c26) (w 0x23fe47f88929313 0x2972521ce8d1091 0x23fa550ca4b0f2a 0x346444a48ff9a2e)) (q (w 0x205c7548e4e95a7 0x2fac4284b1d9142 0xe1c35b4b639022 0x7e432c8aef173f) (w 0x41413a827709c6 0x9740068f0b080e 0x125402e848f1bd2 0x385c41d803b117a)))) (q (q (q (w 0xde42ea88a6820b 0x9dc611855084ef 0x33e46cc822f111e 0xee41d184e315de) (w 0x34200846707ca 0x196435b831b04ba 0x543488ead157a 0x17424784f5117a)) (q (w 0x4142e481a7092a 0x2bbe47f803b1076 0xde46a583ad1639 0xabc5774be39d3a) (w 0xec41d810517c6 0x29ec395410591fe 0xccc5584a7b9392 0x200442d852f052a))) (q (q (w 0x312453d88471036 0x1e1434e83b90ba6 0x139402e800d1e16 0x97445e848f092a) (w 0x1e141d88cc88f0b 0x294c778478584ba 0x2a745d4869c94f7 0xf941d184e319f2)) (q (w 0x357a558c40108ce 0x2bbe34c86951762 0x13d402e8ab11c19 0x22f42478495002a) (w 0x1e142e481a70d22 0x23fc01d883b020a 0x3a3a082c03b0af2 0x18f23c2c1051076))))))) (q (q (q (q (q (q (w 0x10cc2e848ff8b56 0x20064db88008ba3 0xf1c1e1840b0a81 0xec2bc8784936f) (w 0x26c46ab88248f0b 0x16ac2bc81670fb6 0x20bc6ae88569563 0x14bc4218e79102e)) (q (w 0x25343538a4697c7 0x202a4a6c52f17c6 0x2f8e41c88230c7a 0x1d843cb8ddb0aa5) (w 0x18f44064beb88d2 0x15e45f58c17904a 0x2ac25f5c5ab0a5e 0x174c5f54ab18d4e))) (q (q (w 0x16ac5f18ab10d2a 0xec2bc8bd1129a 0x2ac63b188a4929b 0x262442d8b911989) (w 0x11a414481731562 0x21b440d887d1066 0x15e44a688471156 0x4143c2883b0076)) (q (w 0x298c6c8880890db 0x59c3ed878f0e82 0x3c545e8888f0b56 0x253678f884690fb) (w 0x35643538f1510fa 0x15e4256806f0956 0x20ec01d878510da 0x3adc77d486d820a)))) (q (q (q (w 0x13942ce8e6a9563 0x215c14d8c9b139a 0xcc45324be382ae 0x2aa434c87fd050a) (w 0x55c5f186a71842 0x210c43c8817105e 0x239c4f54a658a5e 0x25b44888cba91cf)) (q (w 0x1d043d249eb900a 0x258433587ef0fb6 0x174c27289eb05ea 0x1a5414283311562) (w 0x1a9c6108aa90d32 0x19ae60b852f0076 0x202402482870f85 0x1e3c0b78a63092a))) (q (q (w 0x36240b38f1b0fb6 0x29942d58bd10cd6 0x15e44368e8f0a5e 0x224c41d81050076) (w 0xa2414388088cd7 0x2f4479e859d1a82 0x37a4024894d1686 0x123c24a86ed1e2a)) (q (w 0x15e47398db10d4e 0x12b425587851ab2 0x20ec01d886d0cd6 0x1dec65f4105820a) (w 0x1a602080688cd7 0x222a376c2391c0d 0x276c33c4105820a 0x38f43cf8dfc8ef7))))) (q (q (q (q (w 0xa3c52d47858d56 0x2044637885090db 0x276e4478961912a 0xec08287851b76) (w 0x22b41bc8b1c93d7 0x27940348dd894cb 0xabc5dd89d50f3e 0x2584034ca3b0d5a)) (q (w 0x4143c289eb14ca 0x222c01d85790076 0x21cc766888c93ab 0x3afa4f5c8111052) (w 0x275601d857913aa 0x1e146de806915dd 0x41401d89d50d3e 0x2410584e28f0b))) (q (q (w 0xf942008a0c94cb 0x136c32c82bb002a 0x2dcc6af8453089a 0x1a645578a0f1776) (w 0x2754082803b0d3e 0x11c5324a0f9076 0x203471688769563 0x2fa58ec825109a)) (q (w 0x226441788571722 0x297205fc8171086 0x5cc0ab81950e2a 0x381a38ac8090a5e) (w 0x1c54408823902ae 0x1bec4da89e88e2b 0x32e405f87150df7 0x362c37688368e2b)))) (q (q (q (w 0x32e40078715100e 0xf4c73882e707ca 0x13f47858467174e 0x2bbc19885d309f6) (w 0x267405f86991762 0x1e1441d8a0f155e 0x275434f8659050a 0x137a007c03b020a)) (q (w 0x1a7c55786750b1a 0x8ac1af8115001e 0x1a7c5778699155e 0xec4ea883b141e) (w 0x3e01d8579020a 0x38c0d388e112c5 0x13dc24984dd091e 0x1972007c105001e))) (q (q (w 0x195201dc00f055e 0x3c32e40e3801e 0x204450b888c820b 0x137e43188951052) (w 0x20444288d951119 0x3c32d46ed912a 0x1e1615e865a8e2b 0x1bc408184690de9)) (q (w 0x1f542f98747059e 0xcdc7b884450fb6 0xb6c242852f05de 0x218c41e889510a2) (w 0x139425e888b1126 0xea16dc0e30d62 0x1ac4082403b8d62 0x1efc1a28d2c820b)))))) (q (q (q (q (q (w 0x225441488111bb6 0xa1415c8893107a 0x79201dc03b020a 0xa740288105841e) (w 0x83e37881e480a3 0x1cfa41dcc1f0959 0xacc4088ad9189e 0x1fe24cec89510a2)) (q (w 0x20a40678051057a 0x214419b82ef133a 0x224c431883d112a 0xb6c01d87151116) (w 0xb6e5db87e68077 0x2b5201dc03b14b1 0x23624cec03b001e 0x20a42978469188a))) (q (q (w 0x218c447885110e6 0x12b4037887c936b 0x267438a888b057a 0x1fe42d58d7c90fb) (w 0xa1441e888f1052 0x222c4da887d10c6 0x223a43ec99d0e2a 0x267441e89b596c6)) (q (w 0x222c43e87150566 0x1a9c32e47159126 0x21a43e5880a8cbb 0x34e438a487d9046) (w 0x1fd201dc00f0076 0x28ca38ac2870516 0x3424437499d8522 0x27a65d8869c93ab)))) (q (q (q (w 0x283e38a82910fe1 0x59a50bc4751469 0x8e43354a339546 0x210c40382ff02e6) (w 0x1952335ca33106e 0xec0078a358d3e 0x2d0e355865495df 0x222a5b9c03b001e)) (q (w 0x26dc25544df89be 0xec27d8e4d095a 0x26dc3c28b32936f 0x1ab45b98aef001e) (w 0x21ca5c8c03b01c6 0xfaa16dca9305b6 0x278c4db4bb7889e 0x17324dbc00f1722))) (q (q (w 0xb6c4284b91884e 0x393441d84dc85b7 0x2af43b0483b936e 0xaf415a8b32936f) (w 0x38c356883b0cb6 0x2dcc577803b001e 0x39343c28ebe9077 0x3932577caef001e)) (q (w 0x2bbe0078aef13c6 0x1ea45f1c0450019 0x13743cf86710cde 0x27c15f8c1f034a) (w 0xf0c6b6832d07da 0x12ac32d86550a82 0x20ec5778dbb095a 0xee007803b16e6))))) (q (q (q (q (w 0x1fac6b6832d07d9 0xec256865b0a82 0xee0078b7315de 0x6f204fcc451de5) (w 0x5d42a941a58062 0xadc6aa41758bc2 0x154e0ff8cde865b 0x319a41dc3a1195d)) (q (w 0x99c74a4aef8826 0x1a6e354869a96e7 0x283a33dc6af0cf5 0xb1c40e4a0f86d6) (w 0x2fae0ff8c34903b 0x9da60bc11d1e01 0x9345ea42778a9a 0x2d6e00d8b5a97ab))) (q (q (w 0x373a60ec4f91e91 0x2c6e64c238a32 0x258e2468962984b 0x375a0bac53b02e9) (w 0x19cc704453b8036 0x7de2a981f68ce7 0x3c1a61acced1051 0x19fc7594b37966e)) (q (w 0x313e50c848e9893 0x166c74f84271b71 0x26ec2b2802d0446 0x328c4e086950a46) (w 0x2faa111c60d0f6e 0x189413b47b78aa6 0x2fae1e78eea84ef 0x2c9218ec31d0a75)))) (q (q (q (w 0x13dc5c7453b8ce6 0x2e3e0098f5e8ce7 0x24f2028c2ff00a1 0x22e20acc5af02b2) (w 0x11a443945af8076 0x319e378886318cb 0x190a637c4f10fb6 0x8742ce88110aea)) (q (w 0x21440168e490f56 0x31943dc87d50e66 0x218c35285fd0d2e 0x3196637851d0a3e) (w 0x31be4288bf71129 0x21cc23486f10fce 0x20f42868c6510c6 0x10b6216846698cb))) (q (q (w 0x1ee444787d511b1 0x16ac23e8ec498eb 0x218c4288c751cf2 0x15d45a14c6598ca) (w 0x99c44980cf1687 0x20f42d78c651c06 0x9b40a886c698ff 0x2fa363c2871a8a)) (q (w 0x2042646c2671652 0x1a7c6468b2916f2 0x393442882e91126 0x31962d78c7f18ca) (w 0x225444785dd05b5 0x46c0888b2685b7 0x4c2bc8b570a5a 0x218c63282da991b))))))))) (q (q (q (q (q (q (q (q (w 0x96216dc83d18fe 0x31961ab82598d4a 0x3934638c2bb18e1 0x13840238cac98ff) (w 0x325e1ab8d609923 0x33a655cc211c99 0x32ac7268267191a 0x211e52188469957)) (q (w 0x16bc16d8cab1079 0x14bc44542db9116 0x2bb216dc2db0b5f 0xb6c45c4a438572) (w 0x11a45b7889485b7 0xec701850d10e6 0x32b64c888289957 0xd924dac893136a))) (q (q (w 0x32ac4da4caf8b56 0x2bb61598aec936b 0x20a44478dbd0eea 0x32ac4da869f10e6) (w 0x1dd46468e4c8eeb 0x26d616d803b10c6 0x21444088ddb10d9 0xec28689b5112a)) (q (w 0x20f416d88630eea 0x1dd6445852f1116 0x224c7888aa515a5 0xb6c445882900d2) (w 0x1dec3af42db8eea 0xb6e16d88b88eeb 0x6cc0d7821b0311 0x21b66b68bb68ef7)))) (q (q (q (w 0x1a947c98eb10d31 0x2b4e49787e4936b 0x1a9460a8de11369 0x83a4dac2db1f26) (w 0x14bc428833d050e 0x26d444a888b08d2 0x20a4449887310c6 0x1b1e39b86c6841f)) (q (w 0x13f46fb89a70ced 0x26d63558cdd09f6 0x1bba107c2db041e 0xeec36285510bbe) (w 0x1dc378847308ea 0x17421ddca530e82 0x11a463a45df885e 0x5441dd4c758a5e))) (q (q (w 0x9a43ed878f131e 0xbfc297885f11b2 0x1744170859684d3 0x184c46e84e3085e) (w 0xb8628e80fd080a 0x7346da84070b35 0x9a443443bb8c2a 0x382134c8651096)) (q (w 0x15e43c248dd880e 0x214463a8872991b 0x147c46e88f898eb 0x31d44454cab804e) (w 0x32aa134c20f04d2 0x98c1dd4c7584c2 0x20a413488928777 0x32e65948e4c84d3))))) (q (q (q (q (w 0x27c633a89f10ced 0x11a465c87631021 0x1a7c439888f111a 0x27c420b820f10c6) (w 0x20a413482db0d3e 0x1dce3b98a6284d3 0x26c43f3833d1d41 0x218c1078269112a)) (q (w 0x83e42888731116 0x2474016851f0d31 0x147c1ae869884d3 0x440a981989363) (w 0xb20a9c6d70dbe 0xeec07e819998ea 0x298e26b82e48daf 0x83a3cac7951495))) (q (q (w 0x2192107c2db04b6 0x15d432d49d593aa 0x33161bc86889977 0x20424edc9db1115) (w 0x10142704aa19542 0x33766dd8a5899a3 0xeec1344cdf841e 0x36ec66f86a705c2)) (q (w 0x4aa134c20f05b6 0x7dc1c783531652 0x1e7c0fc84df0572 0x28ec1888d491776) (w 0x9a410782db0d5a 0x331c29d412b94b2 0xc446a484fb04d3 0x2042170c3550d4e)))) (q (q (q (w 0x223c449834f1972 0x1a9c170888b1052 0x83c16d82c70256 0x83a095c2db04b6) (w 0x19a2095c12b18fe 0xd4c654420f980a 0x298c79642db871e 0xe0c52f8a8485c3)) (q (w 0x23843378c328707 0x98c00684070706 0x105c4f8438384c2 0x195220bca590706) (w 0x307c2714a5f8af2 0x298e25584ad0746 0x3db46628aff1f05 0xa1c13f4a85998a))) (q (q (w 0xa1c147880495ff 0x225c68f88149867 0x331664689da9973 0x364a51ecef71479) (w 0x20c27184dd0052 0x337e2568a63183e 0x223a674c5511115 0x1f9c529888b1396)) (q (w 0x12bc1dc8895150a 0x337c286851b0106 0x98c20b812b198a 0x138c6c984dc882f) (w 0xb92677cc1f198b 0x2c344144cf783a6 0x21444478893111a 0x2cd44a9868899f7)))))) (q (q (q (q (q (w 0xba450d46899eca 0x218c42887f91052 0xd1c4a94a1b907a 0x1cdc50d4d0984fe) (w 0x323444a86890fce 0x105c01d850d1322 0xfa42148466882f 0x105c4ed4d1987d6)) (q (w 0x20a419e8050882f 0x218c42888930ff2 0x298c1e38cee80a3 0x1a1a4edc4ab095a) (w 0x2bea0e8c1d11eda 0x142531c00d0106 0x169441640518d56 0x1e1402889a499df))) (q (q (w 0x225420b857512ca 0x12b404e898280a3 0x180463d4d2d9ad6 0x34b447c8407180e) (w 0x14415f89b504c2 0x4ac20b85730cb6 0x105e12d805109be 0x2692300c5750f09)) (q (w 0x2b644084c7b8d56 0x1d04696c83d10a2 0x22544458b3b0fce 0x105c01d850d00a2) (w 0x1ab429d8d4880a3 0x14ee3588a58882f 0x1e7c0fb824d05b5 0x28ec1888d4916e2)))) (q (q (q (w 0x138a0fbc2b90d5a 0x72a16dc0c117e2 0x31407081d3084a 0x6c25f8c029004e) (w 0x7dc52c4d4b8312 0x337a0fbc0511616 0x98c1a983511782 0x1ab46dd841716e2)) (q (w 0x7de0fb80510256 0x22547c48a7b0fcd 0x206c0b98e5e94f7 0x34a452c4bc1913a) (w 0x1420fbc1f700a2 0x2a9475f4cdd99ba 0x7dc66e8cdf9616 0x2e446484cdd80a2))) (q (q (w 0x137a5c8c6790642 0x154c0fc838f0572 0x2dc45a78b910f3e 0x1ab451d80691776) (w 0xec28d805114b2 0x337c66e812b03ee 0x1a62028c1f700a2 0xf0c47d406986aa)) (q (w 0x146401d8f2303ef 0x237201dc12b00a2 0x23ec028c0270052 0x137e143820e8257) (w 0x21d246ec0fb06e1 0x1ccc6a24a3b9a06 0x211e423883e969f 0x1a1a5c8c2bf0cb1))))) (q (q (q (q (w 0x6d411647d78fae 0x20ac7b588969777 0x33762e989d09923 0x216c41987731035) (w 0x28a23b9c89d1156 0x14dc2c34cdf82e6 0x4c15e8e7c9a07 0x355e22783e29aab)) (q (w 0x354e2bc82bd1aa5 0x35762af84570ac1 0x357e229844f0ab9 0x35862b08d070ab9) (w 0x18826bec3a3018a 0xe8c26b855d123e 0x35f447d491f8f3e 0xec2b784db09ba))) (q (q (w 0x23840e482e09afb 0x13ec6fb879f09fa 0x15840c080e085c3 0xb8447d83c5123e) (w 0x247e01d856f1afa 0x30925e5cbcb1129 0xec47d856d078a 0x34146da491f923e)) (q (w 0x6042b04d7d84c6 0x8a43104d7f8ade 0x23ea6c4c5610aba 0x15b46c9cd89078a) (w 0xb26bec03b1afa 0x364c095c12b194a 0xec6be85df0ada 0x167c447491f923e)))) (q (q (q (w 0x364e35b86549afb 0xec2b68d5f09b5 0x2c9c7264d95923e 0x33cc09684e31c86) (w 0x15b46ae8d5f09fa 0xec48f802b0052 0x35ac3804da19b2a 0x2c5068dd48e03)) (q (w 0x36546d082630e02 0x15b41e48a07089a 0x247c01580290076 0x98471084aa8e03) (w 0x12aa6cac909141b 0x2a345064da187a2 0x36546d084fb05c2 0x32ca506c03b0e02))) (q (q (w 0xe94212850b1ca2 0x984217800d1c42 0x35ac6ca85df0256 0xec3808a0d04c6) (w 0x1c0601d87011b42 0x2c6a506c6ad1a91 0x1ab44bf4d958572 0x6aa6d2c41712ff)) (q (w 0x6ae15c81810492 0x23426d4c3c51b11 0x346b588d1879a 0xf246ea4dbb8076) (w 0x247c1308dba9b7b 0xec3808da504c6 0x96c59182e48e03 0x181c68381d3018a))))))) (q (q (q (q (q (q (w 0xec2b385610aba 0x2c5248fc9b5085e 0x4ae131812b05b6 0x3146b083a30019) (w 0x191216dc4db09ba 0x142c10d84330856 0x138c30380c10abe 0xb6c48f83a301c2)) (q (w 0xec2b3812b001a 0x86e13089b504c6 0x10bc5f883c51ac1 0x159c095800d05b6) (w 0x9844da82630076 0x1814503412b8436 0x159c09580290056 0x1a12095c7010076))) (q (q (w 0x23e210dc5851c8a 0x157a16dc4e3080e 0x142e6b089bb1272 0x23ea16dc0c505b5) (w 0x362406284e30746 0x4ac01d850b05b6 0xb6e130803b0ada 0x32303c8cd1519)) (q (w 0x4ac16d82631672 0x183c49b42db84c2 0x14c42eb821a8e03 0x1c062028700919b) (w 0x205a49bcbff1c99 0x355472649398b3e 0x341d18c2512e2 0x31412d84e304c6)))) (q (q (q (w 0xec2b3850b0232 0x3b52095c2db0256 0x357c2ae84e3079a 0xb6c2b3812b0c0a) (w 0x32fc414412b8076 0x2c8c26e42db90a2 0x4ae130812a879b 0x181e06386071211)) (q (w 0x200a484cb1d10f1 0x1e9643f88350f4a 0x11642ae856f19e5 0xec0158f7b08aa) (w 0x38846b049718256 0x369c2cd4a8d8a5a 0x2ce630881cd163b 0xec5f8c56d1b25))) (q (q (w 0x2a342b6803a984b 0x341e01d812b04c6 0xec1318da90019 0xb844c64d5592e2) (w 0xb842b68d5485c3 0x341c062811d001a 0x309413189710256 0x1572170c2610076)) (q (w 0x2a324b8c45508b2 0x23e42b389710012 0x20cc69d885a931b 0x20a4496888c984b) (w 0x1f9c3a08c2510a2 0x13841f788950d06 0x158448f85d302d6 0x96c4b8850d0aba))))) (q (q (q (q (w 0x31408e89b50ace 0xec09582e1131a 0x2c8c0e986e4923f 0x247c1d18be5085e) (w 0x26340138263001a 0xb8412d89b50256 0xf14006491f8076 0x159c48f8ba104c6)) (q (w 0xb86130803b05c2 0x4ac4b882631519 0x72a48fc2610076 0x37d41d284d907f6) (w 0x388429644d986a2 0x24468802d09b2 0x69c170812b11f6 0x98401d891f0b92))) (q (q (w 0x1154769897089b3 0xd440168bab04c2 0x4ac01d84d91b4a 0x2ce401644d985c2) (w 0x15bc7c2491f92e2 0x247c59c802d1672 0x247e01d812b09b2 0x2ce448f87010059)) (q (w 0x36a226cc4d90076 0x136401d88fb0052 0x2002380c03b0ada 0x1a0c3f2897713ae) (w 0x14345ff888f112a 0x164c2e984e50a36 0x36945f2842f0ba2 0x136401d82e1023a)))) (q (q (q (w 0x4ae38084070256 0x23e226cca770d05 0xb8455382610256 0x1d0457f412b8076) (w 0x1746215846685c3 0x35aa380c35b1b65 0x185c00688d1155e 0x1c04016812b0076)) (q (w 0x984131803b0256 0x23461e2855c9003 0xb448fc619001a 0x4ac400851d0076) (w 0x24b615a87ba9003 0x98c400498d9c9a 0x1f7467d480184c2 0x15b440049b58f22))) (q (q (w 0x10bc67b48018076 0x9c12d84dd079a 0x984062835d0a3e 0x26c46258e370d3e) (w 0x4ac400851f06ba 0x18442cd43cd8076 0x29de2038d849003 0x335a546c61119b1)) (q (w 0xb2591c6a70a3e 0x2c8c3538c1518ca 0xec47888e249673 0x260260ac00d1842) (w 0x260664b802d0a3a 0x309624a85c9034d 0x10459c8c658caa 0x11c4c0826315c2)))))) (q (q (q (q (q (w 0x26063538b23182a 0x325c016851d1ac5 0x31943878066982b 0x30841ab8697043e) (w 0x2b8412e80071672 0x2c8c4c08c1504c2 0x114c6c2421f8d4e 0x87c016851d0d2a)) (q (w 0x1a9c4c0800704c2 0x297c5c8421f9646 0x125a387c21f04be 0x1dbc33c8c37197a) (w 0x9d424a476f89ee 0x19642e481a71c4a 0x9d6387876f0caa 0x1c3e32a8b8d1849))) (q (q (w 0x1cdc529826d1af1 0xb94173866d0fb6 0xee45a2800b04ca 0x13d426a846707ca) (w 0x1dcc0d3848f09ca 0x19545948ead0b92 0x294024828513ca 0x19b638780590cb2)) (q (w 0x9d43368c370ed1 0x8ac11286990a32 0x32da112c21f0ba6 0x123c272820f1e36) (w 0x3c540248963129a 0x19644f2870f050a 0xd6c57082751652 0x83e10f82250d2e)))) (q (q (q (w 0x83a112cd2d1115 0x2b04662420f9c06 0x9d61af8693022a 0x380c30f8de10d29) (w 0x1474071420f841e 0x114c27182df041e 0x83c28e86990d2a 0x59c653881e81c7)) (q (w 0x124c3e88ee2841f 0x3c34987bd091e 0x9745708e030caa 0x147c7bb466d81c6) (w 0x3f634c869701fa 0x1492336c0e30cda 0x19ac068803101fe 0x2242d58e2b1a82))) (q (q (w 0x2fc14282bf0df6 0x12f419886591b1a 0x2b8478a894d08f6 0x3f410f866d1c06) (w 0x184c48e40fd81c6 0x149460b86948a4b 0x38e07180fd0dae 0x1f6c39b8cff1051)) (q (w 0x350441040fd841e 0x224c07ec0fd106e 0x38e52f80e2841f 0x1fe467d8c0b1339) (w 0x1cfa335c873107a 0x2674336c2ef0eaa 0x1a4e439883d0ff2 0x1a4c36bc5ab111d))))) (q (q (q (q (w 0x87c349c8511126 0x1464387c6a50d3e 0x69c32d475581c6 0xad472982b5117a) (w 0x1b1a3b7cced00c6 0x1f0c25c87db01a2 0x1b1e14382ef1a7a 0x12523b9c0590929)) (q (w 0x1f6c024878f02de 0x14bc2d588d91a82 0x2d8c14382bd0cb6 0x222c447883d1052) (w 0xe5c2a1416f8ede 0xd43c786f10d8e 0x236425c8a330fb6 0xccc37d852f0b56))) (q (q (w 0xe5e14380bf17a2 0x1d54449816f10a1 0x38c352869f043e 0x31646f48bf282df) (w 0x1c3e38780e28df7 0x20f41998aa30e55 0x196c14284ad00de 0x1243f580fc8e57)) (q (w 0x33f41d3849507da 0x214c42b852f0b56 0x35b432d82850e56 0x150426e84e51126) (w 0x87c38784ad183e 0x3c07186a50d3e 0x23fc40440fd82de 0x2f4405f839710a6)))) (q (q (q (w 0x3c544a6808908f6 0x87c352869f0ede 0x3c32d82bd01c6 0x324205fc0fd02de) (w 0x378a07ec8131a22 0x3014653416f8776 0x1c3e0148caa872f 0x3a609680e91bcd)) (q (w 0xc4e28e86130625 0x98438783bb005a 0xe9c4da8d768e1f 0x96c4458ead1c4a) (w 0x3ae440b472b84c6 0x2a823aacc33105e 0xd3c41647d18baa 0x2af43aa87d1102a))) (q (q (w 0xd3c07e882a869f 0x3ab4395876f191a 0x1a7c10f870f058e 0x214405f80e30d4a) (w 0xa1c60240bf843e 0x3f641482ff194e 0x21421a7c2ff09bd 0x7dc25540fd81fa)) (q (w 0x1a7c05f889283ef 0x16746bb40bf81c6 0x137e6188d1881c7 0xe5a395ca911021) (w 0x1d56414839785fe 0x24923b7c2631c49 0x185c4f447d18c06 0x138c1d1855c91ff)))))))) (q (q (q (q (q (q (w 0x249634e8115198a 0x102c662801d1af5 0x38ec247494d8a82 0xb4131891e9303) (w 0x9842b6851d0a3e 0xf141f1491f817e 0x13d40068467136b 0x181c519cefd091e)) (q (w 0xa430b8a069543 0x1c3c48f87011542 0x2fc2b68e0304c2 0xfb43f5820e923f) (w 0x139427a804908ce 0x83e142848f092a 0x1141ec81811e39 0xb46b0855f04be))) (q (q (w 0x1eaa3f5c56d0f76 0x3a43f54aa1981e 0x1eec756820f12c6 0x51c2af47eb8ada) (w 0x83c1d887eb001a 0x87c28e851f0d1a 0x380c756891f0f76 0x2fc2b686550d3e)) (q (w 0x29c33588508fd7 0x42c12e856107b2 0x2aec5198d85028e 0x258c1d88cc5129a) (w 0x15b43dd8ead041e 0x83c1d88cc5008e 0x3ab448f87bb043e 0x15b432a869f1c06)))) (q (q (q (w 0x1fac47f87eb017e 0x42e48f80bf043e 0x26ec08780a70d25 0x124c1ec87bd1c6e) (w 0x340208045092a 0x157c1e283c9028e 0x247c085860d0aba 0x195434f8e03043e)) (q (w 0x2352085c0bf0ada 0x2fe05f810b0a32 0x224441487831021 0x30cc49f87c28217) (w 0x22ba107c8af1062 0x2a6a10fc8a30b4a 0x287c463466b824e 0x1a4c50f882c8d27))) (q (q (w 0x1fae78b883c8d27 0x20c2463cad710a1 0x22bc40c884515be 0x39635080e491ff) (w 0x20dc4038d13103d 0x116c75d416782ce 0x334a40fc9ad12ee 0xd5c35d491f8d52)) (q (w 0x18646d9893f8d2a 0xe1c0cd82009467 0xa4492419b849a 0x28cc56386ba924b) (w 0x2fc6f484f714fe 0x2a6e30686951c6e 0x206a551c0c31989 0xb23c1c8330f06))))) (q (q (q (q (w 0x30e433c481b9596 0x22ec1368cee958f 0x16f635185bc9597 0x207c0b386631595) (w 0x59e4d6897715b6 0x198e1aa86a90d31 0x6ca22dc4e508b5 0x2062565c24f02c6)) (q (w 0x1ffe4bd899d0ffe 0x19124bdcba91661 0x2dda56fc59703da 0x170c7c04ae18d46) (w 0x285c3b04b3189ee 0x2ce60a684dc942f 0x2bcc34a83590d75 0xc4c48e869c96c7))) (q (q (w 0x2c547a34b918bfa 0x136c26e83ff017a 0xed43b44bd19a0a 0x984697800c980b) (w 0x303e6278c0b84c6 0xf8c1f280130af5 0x305e1e283a4982b 0x396a60fcf191139)) (q (w 0x3ab45af8e5d14fa 0x243c33288f6984b 0x3ba43e387cd12ee 0xfb41dc85711116) (w 0x20a4612801307ca 0x1394618cb2d1d5a 0x397467e8782986f 0x33ac61ccb2d0026)))) (q (q (q (w 0x345088c4f957a 0x30dc1d383b1034e 0x119c2728519017e 0x3ab42e4851d09ea) (w 0x14740168c0f09ee 0x27347234c378a3e 0xa1415b814b1dba 0x60400981b1035a)) (q (w 0x2cb44148c250486 0xe9c0d38c4f074e 0x2401688f91862 0x146405f8c37000e) (w 0x119c6f484e50a3e 0x3ab42e4851d09ea 0x386a121cc0f09ee 0x90c47cc0bf0a32))) (q (q (w 0x27341d88e0c939b 0x90e121825f0486 0x19e460281ff0b99 0x3d424e6c4f70cea) (w 0xec45d2800d04c2 0x2fc7ae848f180b 0x27346184c378a32 0x30e426f4c3189ca)) (q (w 0x119c61883a7034e 0x146461b84e509ea 0x273475685c90a3a 0x90c30c8abd0d1a) (w 0x385c47c8243817e 0x147c28e802d0486 0x2a72121c0bf1122 0x123a4e6c4b515c6)))))) (q (q (q (q (q (w 0xb2618c2431f22 0x24ac7604c398e02 0x7b41c3492b8b0a 0x72c1878127014a) (w 0x331435d83a3165e 0xd7406289b109c6 0x2ad430b84671872 0x13dc27a8de9017e)) (q (w 0x227451188f6814b 0x227655e8ead0f06 0x256247bc14b122d 0x2276419889d051a) (w 0x194445d88f70a89 0x22744f6878f133e 0x119c55e8ead0b92 0x13e427a84f70056))) (q (q (w 0x30c40528c3109ca 0x187c55a489d8486 0x30c427b82430c3f 0x113460a48f7817e) (w 0x13dc47b8ab508ae 0x227405f82431862 0x30c41218495014a 0x185c07040a58ede)) (q (w 0x2fc3808ab51cca 0x22ac74888328edf 0x181c6da4833914a 0x241c5b0489d8056) (w 0x390c43684e2920f 0x36c44838013171e 0x13e444e88f70052 0x12341d883a71d5a)))) (q (q (q (w 0x17240d3876f157a 0x90c61884f7014a 0x187e05f861e90db 0x227430f8db11659) (w 0x2941d8876f10da 0x30c427b8243017e 0x386a052c0bf1122 0x96c052461f91aa)) (q (w 0x1dbe15b8b00814b 0x15c4126832d1c49 0x99435d8143184a 0x139405f8cf90d32) (w 0x90c05284f71bd2 0x9920a1c719091e 0x113c73f4265814a 0x82e005840b0416))) (q (q (w 0x37ac2b8819d0401 0x1aec612837d06ee 0x102c34a869d089e 0x754132800914ca) (w 0x13d46f484e50416 0x13dc51980a50b92 0x138c6b680bf091e 0x36120a1c2430286)) (q (w 0x90c271814312f6 0x2e3c085419d814a 0x30c01f84ad165a 0x2fc2718541033a) (w 0x3ab427c80a50486 0x50c55e848f09ee 0x113c1d18cc4807f 0x35b426b83e30217))))) (q (q (q (q (w 0x90c0a1800f007e 0x2fc448848f014a 0x50e4b18b8c807f 0x357a0cec03f014a) (w 0x2aec0ce85c9034e 0x75612184db007e 0x20cc0ea8b370fd5 0x67401f8ead074e)) (q (w 0x27141af41d5814a 0x69c492869d0d2a 0x23546128a330b92 0x13940ce80a50486) (w 0x80605f803f03aa 0x5fc1c083d90ac1 0x30c34c800d0d76 0x185c0168cc51e26))) (q (q (w 0x69c1d88c250402 0x7546f484e50b92 0x2fc0ce8a33007e 0x30bc60842018486) (w 0x80455e8ead1066 0x2940ce81d509ca 0x389a0eac03f074e 0x14c42cf819d185e)) (q (w 0xe9c0ea88a31152 0xfe05280bf007e 0x2fc01f82430c3d 0xb42008cc8833b) (w 0x1aec1ab835904ba 0x75605f86950d3a 0x32408584ab1c35 0x7545d48ab11b0a)))) (q (q (q (w 0x29401f86910486 0x123c27a80bf0ed2 0x141c4e6419d833a 0x80627b84dd09b6) (w 0x99626d8d5f1575 0x138c4e780c31c19 0x82c12f8ee486bf 0xec413284f906be)) (q (w 0xed410085c9034e 0x11c12e8ee48417 0x3612023c4db09ba 0x7547328ba91562) (w 0xed4100804709f2 0x294121819d0416 0x18543de403f807e 0x20c2023c03f1bc6))) (q (q (w 0x2cb2052cb731176 0x123a0cec0bf0a32 0x12b41e94047808e 0xfb402c809714ee) (w 0x756007849507c6 0x1854100c93f0d39 0xfc27b80bf0417 0xfc18981988487)) (w 0x243c4e48c1e8333 0x9963e387cd12ee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(2,222655534088210),(7,1049465171914481850),(12,224855228514332),(18,222656339492894),(29,136904634491092),(31,1148549862080078037),(33,8634076146023695310995),(35,9408920464112685326532),(39,11363460092572981239833),(40,8670969634170376511647),(41,382843905034723349),(45,1117025214377279707),(52,1153061707239137467),(54,126039298403418813481074747),(56,1396185707231567897),(59,1396163717603172383),(60,6287821825815522278888666686488594),(71,72544035489891958981124155),(78,1058466323385319619),(79,58035302341014279319945298),(82,136352328220729),(95,140204444442837),(102,1053947874042003513),(103,139650057699387),(107,11806208975238511067165),(108,53175285961242823747539360430483111965),(112,8191340770308690239662),(113,195728975388740),(114,1148557009375420629),(116,117110874579102),(122,14295802043),(123,29231214808626033813761762493379106538569716686866),(124,1297054836503805975),(125,210015244001311),(126,7084360440964119756820),(130,314474551308705532734333165588),(133,8634076146023494377626),(134,71939609590682877617750162),(145,193141618117375920195154198553),(146,1148557008100139198),(149,1144051209248342203),(153,22971509232241996432949276),(154,195720317820963),(158,1342132618984276011),(160,11476992165),(161,9335106464020656857274),(166,8117526766917053014168),(169,7870307809691761916345654851108888),(172,1603343596663513133),(179,567632863736609589071224153560139342749716),(183,1148547112562811067),(184,1612358492499599401),(186,1612350795918204963),(198,6490680577825688097965428208623653),(199,8670969634171584471212),(203,89464679908407982143356936),(204,9408920461913259204782),(205,4787126568747871563520468321624224),(206,1148540515224559768),(209,9445872506752915439803),(210,6369414459848786694576364610297875),(211,129758010237125),(213,75264192600698495897510052),(222,777516413555760094552778883098),(226,77682376290324982141395107),(229,7527140881267734954138),(231,1071986469458370723),(232,14094366441083625267294),(234,319903644713798186117770613978495368544409),(237,1342130966160039973),(239,1148547113099509926),(242,126941897095516477280682037),(251,14899929275),(256,77078319276470424458477743),(258,1914091971288031279),(259,435613608105202313630284802313653013930037),(261,77078319276470424257151151),(263,5111781296414787421490508458369044),(264,1720571878760570927),(265,1148550412104114351),(267,126941269622481847776002086),(268,208922913775708),(269,38387453542908282603651134),(271,1135043461243666541),(273,1153061708111864023),(274,1396242341208473768),(287,33852800929542432855785502),(289,77077876437508618482000047),(300,1148554810351927471),(306,933482960803285534473488023622),(308,5192923331458492681681280641237179),(313,15704498285),(314,42373990440961600873145397552233218222),(315,1144042955796766823),(316,986405429604475035),(336,1612349146650714147),(340,1697979119738273848),(365,1396221449681223718),(368,1896051181412065302),(376,11363460092572981370921),(377,11363613216609780801565),(388,22971952030670855738851356),(391,112163139592379),(393,9408897943915122516155),(397,112163139592373),(398,869294245160394905),(405,1135012671898730676),(406,8560158541697680441497),(419,1396185707433099286),(422,1720545490481119263),(423,563000535318700052),(432,139650863194298),(433,14429970591),(434,1711473419906547771),(438,86871620378773),(442,959366237774938265),(444,1080992568865448047),(449,1157564208227508411),(459,37782916774043986577235988),(469,229256563843149),(470,69827377897575),(477,1148547112294113455),(486,136903896236219),(499,3481963),(523,9335174003719872667816),(524,3431499767861364490268),(525,195719647174733),(526,1085496717511139533),(534,131957301846222),(535,138553297895597),(538,210019204194398),(541,1657386792527847503),(542,13577312606038266601520),(557,14020579459840985219197),(558,14228324473),(559,27985068067),(566,12212032834112997130280),(578,1711473424000327772),(580,107605761581450898117664804),(590,563006582632587305),(592,1711436583582212125),(593,1153061708514205871),(594,96718677547956825762406441),(601,8523395679381676605592),(602,1139540462862434485),(604,563009331411771418),(611,2535573579910046760885642238582844),(620,4686036005155095937084),(623,72544109502073527579746440),(632,1711496514147663997),(633,3431499767861028945948),(641,138553297944788),(645,1044962120968954014),(650,1482810),(658,1148549312391143611),(660,139652943757487),(669,9482770506747238727873),(670,229255355785283),(672,999919527357005975),(681,15906611389),(682,9408956501156041490622),(704,208915598319661),(705,90069069184355891866329122),(709,13909408017268712341533),(723,1071986469458632909),(727,1884259),(729,1711436585461260333),(732,89470250784581447735083032),(734,9408979010358085329089),(738,139104395894977),(740,138554573168874),(741,37783101322573157069447209),(744,131956228104398),(751,1135039063399309524),(757,1085496717511090332),(762,945824577541351404649922805790),(768,136905372278937),(771,8634076146023695605907),(781,112161730027669),(782,195720250826797),(792,113262651236539),(798,4612172463815952605225),(803,9445818463006825767088),(804,9445881516150992003248),(806,28991832146),(809,1715931938080702534),(811,1153058409979633848),(814,1148554809747972280),(815,1121528813937238169),(817,1148550411030372539),(821,58337681405927365620785305),(822,1400688210837250107),(825,9335106466220082897082),(829,1139543211641413805),(836,115461271246285946663985246),(839,1153061707239121071),(841,940909391891646132524013297756),(845,1148550411030372527),(858,954855486892179495),(862,213859441066002),(863,207266331328604),(864,216058464321554),(865,26374594578),(866,218257487577106),(867,2535568620894821920024141880295442),(868,220457182003228),(869,224855362748446),(870,544994935116857380),(871,1062978719575662779),(872,3481897),(873,3547457),(874,873797844385079445),(875,16107151469),(877,3252489),(878,3285257),(879,213310356422684),(880,167680623869980),(881,217708402933788),(882,1004406083547381919),(883,222656205258780),(884,28454961234),(885,213860246470686),(886,1144042961098834023),(887,217708537167902),(888,28253634642),(889,3137883),(890,3505286745255513014302),(891,3547451),(893,8191340774155504418968),(895,122060556427291),(896,1148544913472184495),(897,210015244378174),(900,128651384184935),(902,25692736060538478311809058),(903,1148547112294326459),(904,2711845),(906,105563317280821),(909,3547433),(910,1711473423597674604),(911,3219755),(913,968387181260497043),(915,3350827),(916,3383643),(917,1603373833904807989),(918,59380205240388),(919,3285297),(922,20737630264),(923,3449141),(924,1612417324895051814),(925,3547445),(926,136905372786872),(928,3449143),(930,3547447),(931,3383611),(932,3416379),(934,3416411),(936,37479504601416623416770588),(938,54406274055116081903108116),(939,881445952768691939758376714258),(943,1148557009375559900),(944,27985199186),(945,508965587268313129),(946,3252549),(948,139102919499972),(950,3219787),(951,869287647553724566),(953,117111142949011),(954,9445881522748665856181),(955,3449173),(956,3449175),(957,70126183868677649702600840),(958,3800322046149255364649),(959,130857655943341),(960,34154552760098472675680297),(961,76168968220261088685293666),(962,136904768299161),(963,131957100691567),(964,11806479219254303875113),(966,1153058409979224233),(967,3449189),(968,3481957),(970,13245271212161738743849),(972,197370860912702),(973,233653603721286),(975,139103053766828),(976,3416427),(978,93701122929992491997315134),(979,1071985918628880557),(980,71335294173751263377039523),(981,1387144423317872681),(983,563012083210747952),(984,108207494967681380520935510),(986,3481969),(987,15906545853),(988,27716763730),(989,16711999672),(990,8781708647608557986005),(991,11363757331797856657449),(992,9298240007917838893258),(993,4612172440176251281428),(996,11363739320698083385380),(997,4612194957624632320041),(1000,1148554810352263390),(1001,14295793821),(1003,4686036004055584063548),(1004,1135026967160651972),(1008,8117526766917455691931),(1009,92369177813049),(1013,1711470125062791276),(1023,6288161064911564118405957034713147),(1024,1058472919582498986),(1031,995415378645057725),(1037,999917328602226862),(1038,139650862145595),(1039,1032518163724583890795063738460),(1043,206716306628649),(1053,119860593516741),(1056,13245762164445647061099),(1059,9372081028507381481530),(1086,594275298567006647295790243896),(1090,38386272807148185243189276),(1091,1612358492768493609),(1114,14362288213),(1115,14363033721),(1116,16644751572),(1117,105565196853305),(1118,117111143178393),(1119,117111143178387),(1120,1071986469458452675),(1121,66527030820920),(1122,66527030820929),(1123,1396221441561002022),(1124,1441187618846318624),(1125,215509513912350),(1126,4685981960860928131134),(1127,3800380596241603739666),(1128,130857454854339),(1129,122060488286283),(1130,15503966423),(1131,1711436585125814325),(1132,1711436585461358645),(1133,210015244632123),(1134,945882908765365463143800045599),(1135,1148547112361484495),(1136,139104127639708),(1137,3383607),(1138,3088695),(1139,563012080190791721),(1140,1342104577746755623),(1141,2804202360970796040210),(1142,1062978719374139562),(1143,210472778704296257388619726869),(1144,10201260055),(1145,216059135492124),(1146,11585118262331840045098),(1148,9408843900719593980085),(1149,1589435),(1150,1139541013624758459),(1151,76171477058550695956775025),(1152,118211057582275),(1153,1396172513494892585),(1154,1396163717401870361),(1156,594281948913501241401764855894),(1157,113261375922331),(1158,1148548761293119647),(1159,3481959),(1160,2941239),(1161,98966247743509),(1162,544968544019193876),(1164,1148557009375576286),(1165,1148557009375445199),(1166,140201558532283),(1167,1148550411634352303),(1168,140754468577483),(1169,128658296414319),(1170,631421359755932199252561453215),(1171,16040845503),(1172,3383659),(1173,4868357698597777092816961115078716),(1174,136904701288601),(1175,15385584476995955048555),(1176,132507192058014),(1177,1121523314097201315),(1178,1630365194897940522),(1179,1121523315171295425),(1180,1080956276861394984),(1181,9298217480572712231082),(1182,195720318345252),(1184,3383655),(1185,11363757331797856657444),(1186,15503909014),(1187,1148557009039663285),(1188,127008022798502),(1189,1121528813937238197),(1190,70730351788226114873671831),(1191,1148557009039884481),(1192,208915598368813),(1193,864793391559860282),(1194,1148538315932745878),(1195,4464621033075992297528),(1197,3383679),(1198,3137913),(1199,4686017992406457630776),(1200,1144019869743587431),(1201,8634062631925674623125),(1202,136904768397481),(1203,139104932602040),(1204,544966344794472468),(1205,139101912703165),(1206,108205502440041064025571380),(1207,127558852329583),(1208,127558852796623),(1209,495452590436925481),(1210,2548021),(1211,3416445),(1212,3121529),(1214,1153061708514517182),(1215,1139547610426122409),(1216,1053963273782337690),(1217,968380583385440407),(1218,20737441874),(1219,4685981960860928294960),(1220,1148554809949536449),(1221,1697926884815806523),(1222,1121523315171295413),(1223,1603350194404778020),(1224,16711590057),(1225,28253823032),(1226,544992184458739750),(1227,4686035995257544810518),(1228,25703686200),(1229,69827109437505),(1230,1396163717603221529),(1231,3449209),(1232,99517346414757),(1233,14765695181),(1234,17181909233),(1235,139104396091548),(1236,3416421),(1237,572023680512278584),(1238,3416373),(1239,140754200043701),(1241,210015244394575),(1242,1044962121103212739),(1243,229263879749714),(1244,139104932995303),(1245,113262516822174),(1246,130857454854359),(1247,1153061707843354831),(1248,1153061707843297487),(1249,2924841),(1251,196819494158374),(1252,196819964190790),(1253,1612358493171146822),(1256,4686036005156035461182),(1257,1720444883556876367),(1258,9372081028507381694548),(1259,208915598811228),(1260,11585118262331840045082),(1261,1053964373293981848),(1262,1711436585461309493),(1263,1711436585461358651),(1264,4169459615448154292292),(1265,136904768397465),(1266,140754199945369),(1267,210015244501057),(1268,9408911456362869293242),(1269,8634040095783649157205),(1271,3137917),(1272,1153060608667246779),(1273,17181909049),(1274,27918278712),(1275,1085495069049020623),(1276,210015244632129),(1277,130857387474983),(1278,122060220784790),(1279,70124486727690471777525896),(1280,7859141737248246145174),(1281,28455149624),(1282,140203907670182),(1283,1071984270166573214),(1284,1153060607593291933),(1285,139104395944129),(1286,1139547609687924923),(1287,98966247579705),(1288,1071984270166581411),(1289,10604445847),(1290,1139543212782493909),(1291,1878214906202480674),(1292,8634067138824910708922),(1293,11364149218091686330520),(1294,1711436584052072501),(1295,208915598762076),(1296,1720444883825385537),(1298,1607853793696243765),(1299,195728774144068),(1300,572017629976789030),(1301,208915598762044),(1302,195720251088973),(1303,13209012797536503578694),(1304,1396151622572638230),(1306,140204713124072),(1307,14316384837781590286364),(1308,13134590733973505613865),(1309,9298240003518382465110),(1310,572015983460925502),(1311,59380205240356),(1312,1148557009375559868),(1313,140754200043689),(1314,195720318378020),(1315,140754602934383),(1316,1720444884228071518),(1317,13577312605488510672937),(1318,860288694569083016),(1319,11584848046354197815322),(1320,196819964190755),(1321,3449191),(1322,11275280441),(1323,572008833682440214),(1324,139654890127590),(1325,572008834085093414),(1326,1612349146651181097),(1327,17181909161),(1328,1720444884228038750),(1329,968362990930952338),(1331,1612350796187099206),(1332,9150666052578041192616),(1333,6936804533563573993620),(1334,25569468472),(1335,563016480049299512),(1336,563016481123303480),(1337,209465488818270),(1338,4686036005156035477596),(1339,71032583243123724316295314),(1340,1715904447135522852),(1341,9372026982013318004830),(1342,563016481458847800),(1343,1071985918628978861),(1344,1711436584052023349),(1345,1062978718233239739),(1346,115461271264321236297048158),(1347,1396237944704450616),(1348,4612231004564197146677),(1349,210019204194414),(1350,1058473471284469929),(1351,1711436585461702748),(1352,1603343596931948585),(1353,1720444884026400827),(1354,4685981958111276613694),(1355,1148557009375518942),(1356,14899929159),(1357,631421964255730986167071105237),(1358,102265185861787),(1359,1657393389933281360),(1360,4169446081556575068201),(1361,70730351788226114873450643),(1362,136905372475573),(1363,136905372786881),(1364,140204444229816),(1365,77077802650516378510278814),(1366,1153061708111864030),(1367,1148557009912447198),(1369,16644735063),(1371,120960574791837),(1372,8892389109847899226268),(1373,128656686538949),(1374,15705358435),(1375,107214867431570),(1376,13087752372),(1377,1153061706769350815),(1378,9445881501855595847854),(1379,9445872497405590020283),(1380,1148540514956066990),(1381,72846340749793457857699976),(1382,140201558548671),(1383,9445881516149851144379),(1384,140204444623079),(1385,14131205879983705538667),(1386,140204444623080),(1387,1396151622572638246),(1388,1396172513696243753),(1389,76171477256715677839196284),(1390,139103053717676),(1391,596759038729742039197922443437),(1392,1148557008972718273),(1393,131957302050973),(1394,1414200106009714714),(1395,13135541006139734458404),(1396,196819964190758),(1397,981901272838471763),(1398,140754199945385),(1399,1486237360290619461),(1400,16711614633),(1401,1148548761561784510),(1402,58337681405931763935813792),(1403,14899929283),(1404,1873615651009814631),(1405,14430003350),(1406,8670825501939333439642),(1407,1396151622773940246),(1409,128107467669673),(1410,1153060608667033787),(1411,170428060803119),(1412,22971951976621062603735068),(1413,136905372475561),(1414,14020088508102268690485),(1415,11437553330685313744921),(1416,170431751847983),(1417,1711436584051974173),(1418,132507057873052),(1419,1896048432230342692),(1420,828755250907390100),(1421,136904701313193),(1422,1071985918628815018),(1423,77378373745326615895974041),(1424,1058467972988494031),(1425,1148554808875557023),(1426,1139547610761666747),(1427,1121489226686472342),(1428,140754199847065),(1429,122609909031058),(1430,16644751512),(1432,9335110967620284145837),(1433,76775645036632211583303848),(1434,210015244501051),(1436,67103500542409780936212632),(1437,1720480623255085150),(1438,140202431144143),(1439,1396185709312221209),(1440,5192923323599847615346438571368604),(1441,139104932995241),(1442,1035950524204638402),(1443,132507124949190),(1444,1058468521871622306),(1445,1085498367852232860),(1446,767592345487634868557002227768),(1447,1855518784631513124),(1448,92369178271801),(1449,109411956125732189210689578),(1450,11806479192865622130736),(1451,127558315794568),(1452,140202699579566),(1453,1085496716369977517),(1454,139652608213087),(1455,98967321780281),(1456,206720266993785),(1457,5172638445673232115006259456565407),(1458,1387144422915153961),(1459,27985240146),(1460,126458065084500),(1461,60480052412457),(1462,25703497810),(1463,572011035054719035),(1464,140754200043673),(1465,136352327213109),(1466,1153060608600146113),(1467,1153060608600088769),(1468,4169428067158132744233),(1469,17181909223),(1470,7121289988698977624212),(1471,1144041864204861655),(1472,11363487115820214427668),(1473,229254751805507),(1474,15385543878074224255017),(1475,1693459025088544889),(1476,218259165700130),(1477,14429184023),(1478,139102919499924),(1479,6235711151427128836244),(1480,77077913389544110812733627),(1481,1720444884228038715),(1482,15385025956970251067428),(1483,1139539913106489500),(1484,131956831412335),(1485,314474552268048828302413512757),(1486,132507124949207),(1487,5213208217849618200798406569754784),(1488,1085496718383702214),(1489,132506923622615),(1490,128657827389637),(1491,1153060608599883932),(1492,1080995317913796767),(1493,9372026984762365960366),(1494,195726291075108),(1495,66524480446500),(1496,113812339941562),(1497,11363577191111296720925),(1498,11363577187812761837597),(1499,1044949476652441736),(1500,1071986469458256035),(1501,8781505959783715618859),(1502,8855491103255029473344),(1503,1040449724778659998),(1504,76776087758510870125051998),(1505,1144019870951653439),(1506,1144031967324389459),(1507,1873615651009445944),(1508,102266125508775),(1509,139654084771951),(1510,8855473082259450224692),(1511,6166585413865649138679527527186440),(1512,72846562340428466511110303),(1513,508965588677836870),(1514,7121258459103539544200),(1515,14020939695025891532845),(1516,50516668086735677091855618646626041880),(1517,1153058397630144553),(1518,126455917600820),(1519,1720444884228071486),(1520,1720444884227596335),(1521,13020446871),(1522,120960977551519),(1523,990909029164490907),(1524,98966449619093),(1525,8523400185181669712063),(1526,1080991467609555080),(1527,8117553791813352095893),(1528,9372081033455855263936),(1529,990909028090732696),(1530,8191345281055881330840),(1531,1720444882952659003),(1532,28253675602),(1533,1765458338164301890),(1534,136905171460311),(1535,136904701386905),(1536,229254751805527),(1537,7084378473507591471240),(1538,70730388686225010020884626),(1539,122610245099694),(1540,16712081592),(1541,14765695163),(1542,572019282264440900),(1543,128657626194133),(1545,14056842373115293614154),(1547,127007150604483),(1548,14765695045),(1549,1044943978355826841),(1550,120410818715801),(1551,114857251103393288100937830),(1552,140204444229785),(1553,9408825884121323061434),(1555,14294949957),(1556,20871659602),(1557,231453775061079),(1558,626468994619286449688080244892),(1561,98967321321529),(1562,120960574496820),(1563,9408893442514988261589),(1565,3615931169354604281878),(1566,139101912670389),(1567,122608432717980),(1568,864796144299262107),(1569,120960977592474),(1570,25569280082),(1571,3136257265096450080786),(1572,14094393464880412745822),(1573,1148554809076883643),(1574,7084378472408079827080),(1576,26106159122),(1577,1396185707835752486),(1578,1071986469458370735),(1579,1720545490481119279),(1580,999919528095088794),(1581,227057674731585),(1582,207266465431617),(1583,1080995314088116392),(1584,508965588677836841),(1585,25300918354),(1587,231461560680546),(1588,10182981076687983411221),(1589,14021128846211247677481),(1590,1720444880804896791),(1591,1720514708517929019),(1592,136905372475545),(1593,115457101651563058035015710),(1594,9408897943914652590239),(1595,20871700562),(1596,1144045709878091934),(1597,16980582641),(1598,13208364209366475989071),(1599,1121528812729434305),(1600,96725429056287803458363437),(1601,1711436583985127484),(1602,229254751756307),(1603,11806208974138999431207),(1604,11363464596172608692259),(1605,37782916652445147639250992),(1606,16711491737),(1607,1144050657679835199),(1609,1720444882751512638),(1610,1720444883825385534),(1611,1153061708111552687),(1612,1720444882751307807),(1613,3984960626420970070057),(1614,14093884491596361850967),(1615,208915598417965),(1616,38387859294705713217495081),(1617,1153061708111863998),(1618,1062978720179380399),(1620,121506840690840),(1622,16711491636),(1623,1711473419906588731),(1624,1720444884026613847),(1625,995399983804268701),(1626,34155032438498081972142108),(1628,70730646706404276883505217),(1629,136905372401833),(1631,1396151622773940262),(1632,544997684500004920),(1633,11363685296194319745077),(1634,8634076146023695663258),(1635,633900563900765432433706762409),(1636,13020602530),(1637,1589429),(1638,127008022659218),(1639,1148554809680863401),(1640,1058466873409659034),(1642,1148557008704118959),(1643,1153061707239137439),(1645,1153060608600146101),(1646,8818115693112566972478),(1647,4685968447310246903849),(1648,136904701288617),(1649,108208232855467524713939002),(1650,1630365194897940554),(1651,77380144857966264442167465),(1652,1612415117818609734),(1653,8560325195777231667336),(1656,9408902456310238666908),(1657,11678318759),(1658,3615953696698791297049),(1660,995400533492850834),(1662,563012082405703748),(1664,195721459228708),(1665,13355938164705535516714),(1666,1058467972988494019),(1668,11437846119091481804822),(1669,1711436585125814331),(1670,1720444883556638767),(1671,210015244656687),(1674,11437526296993122795542),(1675,14899929269),(1676,1080991467743789192),(1677,136905372377257),(1678,1153060609002922204),(1679,572017632728326185),(1680,1747458785142210588),(1681,206716306726953),(1682,1720444882952658975),(1683,11216124833512066236456),(1684,16712081601),(1685,878300893853974677),(1687,14765695171),(1688,116561924366499),(1689,1148557007965921461),(1690,1153061708312879291),(1691,23958855736),(1692,140204444549313),(1693,1396185707835727910),(1694,1711436585125765173),(1695,1387155418501259289),(1696,4612172439626495467540),(1697,810737553594581141),(1698,1387144423384981540),(1699,1396185707433099302),(1700,1153060607593291963),(1701,574473698252238837059125788808),(1702,127557241962632),(1703,139649251500085),(1704,98967321829435),(1705,1121493075581255833),(1707,1044949476652441796),(1708,1153061707239186583),(1709,1044951675071643784),(1710,127558852665510),(1711,127558852665547),(1712,1044962120969011358),(1714,1153061708111732943),(1715,7084378479555442360470),(1716,122060220391577),(1717,1135029166586626245),(1718,16107839691),(1719,9298239999120672194769),(1720,8560118005452542083121),(1721,119860995530845),(1722,126452360929387),(1723,195720318345284),(1725,102265051635863),(1726,16107020395),(1727,1121523314097250473),(1728,115461787800176897928716382),(1729,70126184003807081819365572),(1730,8191340768108593004690),(1731,864796144299262103),(1732,76775645036654204835971270),(1733,837768498012176421),(1735,563009333626634322),(1736,1396151622572613654),(1738,136904701386921),(1739,4686035996358868475963),(1740,75264229323048209081565344),(1741,4685968444563615531070),(1742,13208868674099338895463),(1743,70126220762172394527023240),(1744,127008492937423),(1745,873787398823288983),(1746,9335174024610794946747),(1749,1153061708514443471),(1750,66527634800696),(1751,8892159402627806052505),(1752,14899929295),(1753,1148544913472209071),(1755,1121527164602491046),(1756,119860459299015),(1758,1121523314768601284),(1761,986400480124199067),(1762,1720444884026638401),(1763,986405430141468826),(1764,210563859537958),(1765,4685968447312394436646),(1766,1044962120431894690),(1769,1139541563380416668),(1770,1121523314768527556),(1772,1067454278904684692),(1773,15436415015),(1774,227052909543446),(1775,1058466873409495194),(1777,140202699612334),(1778,544989436485050421),(1780,121510733455532),(1782,58337459986447837324140680),(1783,120960574496915),(1784,8707723493685574607012),(1785,120960574849045),(1787,139101912670395),(1788,1153061707843092655),(1789,3800398610091699773481),(1791,1139547610694721729),(1792,1153060608667197621),(1793,17114800369),(1794,1720507014487425151),(1795,19647332235249631598346276),(1797,1080961228892078247),(1798,13020602514),(1799,1044931881915932808),(1800,140203773452446),(1801,1071983719336976550),(1802,7708093142835769205414487828955195),(1804,131407411994782),(1805,136353804746933),(1806,9371783728248738258997),(1807,1071983719337189542),(1808,1040449724778561682),(1809,14295670937),(1810,959374484850278546),(1814,4169459615445604016169),(1815,105014636109986),(1817,6936804533563641110676),(1818,1148547113166889175),(1819,1148547113099706558),(1820,563016481458626613),(1821,1053963273782206618),(1823,72846303896839356083912840),(1825,14362566807),(1829,10201260117),(1830,14363033752),(1834,76776124715054914449670331),(1835,118210855977106),(1836,1603350194001715241),(1840,3431499767861029085228),(1841,76170812948735844625711162),(1842,131407344656581),(1843,7748766872050261587590893558546460),(1851,1139540462862434497),(1853,1612349146919657510),(1854,64079857652126527008161928),(1855,130857387475107),(1857,113949892610832177403240516),(1858,25703686209),(1859,614090803521092561401153519676),(1868,210023767326782),(1869,108314982973596),(1871,129758144225455),(1872,1720507014486941758),(1874,76775940211582078846746692),(1877,139104932602009),(1878,138554573144173),(1879,1135006073419169829),(1883,120960977461407),(1886,71939794188732401953521810),(1887,139650460450984),(1893,102265185853589),(1895,1612350796187099177),(1897,75264413970655471931343010),(1899,70730278001244872233148578),(1901,990909028493410459),(1903,1139531116543434899),(1906,111613651992722),(1912,1612420623699329192),(1913,14020390289414376366172),(1914,8191345281054807646370),(1916,1062978718233256111),(1919,1148554259388391636),(1924,25233924161),(1928,140204444229813),(1929,1053962722549948575),(1937,140202431144134),(1938,544994935116955704),(1941,118210789105823),(1942,1062978718233223341),(1948,986394981894971547),(1949,990912328102264988),(1950,1148547663123570861),(1952,7859231816388424515733),(1953,13020446869),(1956,120960574529689),(1960,990912328840593594),(1961,1062978718233108643),(1962,8781713157804248031390),(1963,106663500767381),(1964,14094393464880010092638),(1965,633892100386947408757582594206),(1968,27918278709),(1972,106663500800151),(1974,1035933475935141951),(1976,4686036005154961498171),(1979,1148549312391266462),(1980,1121513969188085945),(1981,127008559980710),(1985,1053947874444656703),(1987,1117010368553910428),(1989,105564391546937),(1990,8634112146777865838632),(1991,71938207566063035659657379),(1993,1148554810351902895),(1995,14094366420188542091358),(1997,12080586809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222a1afc8ff1151 0xd7c5b087cd0f36 0xf4c203877f0ba6 0x33ac1f180130772) (w 0x36121bbc00f08ce 0x7521bec029080a 0xdf423383771ad2 0x13d46f480bf0332)) (q (w 0x90c01f8a9b09ee 0x6667128047091e 0x6640eac7731659 0x1c8c2564377817e) (w 0x90c0cc83771b62 0x1992023c047091e 0x6662d5852f0ca6 0x90e02380bf1c35))) (q (q (w 0xfc121809d1c19 0x11e02388bf008e 0x378c00683d71421 0x147c28e860d021a) (w 0x19d43468ebc813b 0x147c28e8c1d11c2 0x2cb427b803f0762 0x90e05f8519008e)) (q (w 0x6a43c882851405 0x222c016817d1aee 0x28946bb417d801a 0x20c442288af1136) (w 0x7f40fc817d06ef 0x69c1f0857b0b3a 0x90c0b7851f0a3a 0xfc1d383b1013a)))) (q (q (q (w 0xed460e8021017e 0x35dc60f417d808e 0x16743e389a912ee 0xb41af8f3d16c2) (w 0x840be84df0026 0x147428c83b5183a 0x274121816f0a3e 0xfc02383a70762)) (q (w 0x43204ec19d017e 0x237c75b850b07ae 0xfc54d8e370c1a 0x2cc4064410d8762) (w 0x307437d416f8042 0xed401f816f0036 0x27427b84dd008e 0x24540098e8682df))) (q (q (w 0x12b40248b7309be 0x3c27b8493186a 0x238433e82e717e6 0x5bc06280bd0226) (w 0xfc27b84dd0b7a 0x2fc023809d021a 0x5be105802c817b 0x2f404e803f017e)) (q (w 0x38e0718bb882fb 0x24546c582f51d5d 0x2d7c297896d0a8e 0x1f3448787c71352) (w 0x275c40b419d96c2 0x25b42a381571d5e 0x124c27281a78a5e 0x38c2e9819d0092))))) (q (q (q (q (w 0x26a44bb890f183e 0xd7c5b087c70f9a 0x307426f80210026 0x38e00783b5074e) (w 0xb0a0cecdc318b1 0x5740d681af049a 0x22bc2d583768417 0x35a407142439152)) (q (w 0x31d404e810d017e 0xec40be800d017a 0x2d82071c03f008e 0x174c0a3820b04ca) (w 0x12ac5b183b907b2 0x67412180e3165a 0x5f463a800d001e 0xec41d3803f017a))) (q (q (w 0x11c04e810d076a 0xc4c1be40bd817e 0x27601f809d017a 0xb430a87bd1bdd) (w 0xfc28e809d0a3e 0x2f628c80bf165a 0x26ec28583d70ac9 0x13dc76f84dc81c7)) (q (w 0x38a086c0bd013a 0x38dc30688df1d6e 0x802071c03f1536 0x185408680bf017a) (w 0x10142a04147807e 0xdec1bf802d0152 0x1a7434a86bb06b2 0xfc38780bf00b2)))) (q (q (q (w 0x2fc05e809d165a 0x307a0bec147021a 0x26a44bb890f034e 0x6765b087c70f9a) (w 0x137c0ce80131659 0xb406184dd09ca 0x3c0be85d30c26 0xfc04e870f0486)) (q (w 0x2f407183a7021a 0x30e0a380bf008e 0x36c4256808102dd 0xfc05f810d0186) (w 0x383401fc0bd013a 0xfc12f80470762 0x11e1078858807f 0x305c50281830019))) (q (q (w 0x59c3e38b86813b 0x30e4ca888a817b 0x20c4457821f0f85 0x2b402482850186) (w 0x19141ed8e25092a 0x154c0b5805b0772 0x8b460b83a505ce 0x70447d8b2b05ca)) (q (w 0x146407280bf06b6 0x91c26984d50c16 0x30e01f848f1bd2 0x4c1f48abf1689) (w 0x2f624a8049017a 0x38e5c782c10151 0x4365c3881f0f8d 0x2f604e80bd1659)))))) (q (q (q (q (q (w 0x1f6c3a0899d0d8d 0x287c04f847308ea 0x22bc43d821f10b2 0x2f44518831108a) (w 0x39423d8c3f0186 0x16c28c84f909ca 0x134c04e8abd017e 0x182c109803f091e)) (q (w 0xb0204ecde3007e 0x2f605480a70026 0x301404e40c39656 0x30fc0618b2c828f) (w 0x2d8435f87828187 0x206431e889a82cf 0x59c4188845115e 0x16c55e86430b3a))) (q (q (w 0x247c35483571f1e 0x91c0df82610186 0x139427c8de9091a 0x1464305800d028e) (w 0xec405f803f01ca 0x158a04ecde3013a 0x272061c6030ad2 0x383404e414791f2)) (q (w 0x75204ec1470762 0x51e04e8519017e 0x216444d8c9b1031 0x16a0b3c831108a) (w 0x114071405b8ad2 0x147c0a3848d017e 0x30dc27c8c3f013a 0x84c05f8519165a)))) (q (q (q (w 0x147428f802d0c16 0x27604e825f007e 0x1f820a3c21f02cd 0x9c26e869d06b6) (w 0x59e04e803f0c16 0x87c42c8b73072d 0x1a720b7c831115e 0xfc04e860b06b6)) (q (w 0x436086814682fb 0x306c04189551659 0x139434d80e5021a 0x13e4064810b0aba) (w 0x9c04e817d1b0a 0xfc02d860b02ce 0x4b407140c9817e 0x4b64ed8b2c81c7))) (q (q (w 0x3314765814781c6 0x5f406480090086 0x9c34d816709f2 0x2fc01f809d0056) (w 0x3262318d568087 0x136c26e80c5005a 0x5f61ae869c82cf 0x224c32889790d25)) (q (w 0x38c5b9804902de 0xfb404388290026 0x39401684631b62 0x10c0b384f909ca) (w 0x27401f80bf00b6 0x31c06484e282cf 0x18cc1f140c78c0e 0x5f427186990216))))) (q (q (q (q (w 0x31c0b380c506ba 0x27405f803f00b6 0x198c04e80bf025a 0x360a063c09d007e) (w 0x1a6434e86330c06 0x3b2c6bd8115095a 0x53424880c900c2 0x2fc02d84db09ba)) (q (w 0x326063803f013a 0x138a0a6c09d0d39 0x306c0a681150216 0x3945558925021a) (w 0x27405f803f00b6 0x32427280c70086 0x18cc13a86988217 0x1824086801307da))) (q (q (w 0x16c072810b0c06 0x10c04e80bf007e 0x31e06484e5018e 0x2fc064c09d0259) (w 0xb2063c0c70217 0x1aa434a414d9546 0x335c0164167807e 0x1aa40b3860902df)) (q (w 0x27401f8043018e 0x22ec74186508087 0x31c10f8046818f 0xfac02480131cc6) (w 0x36c47218b2d01c6 0x357c06280c108c6 0x136c26e8abb089e 0x2fc01f80e500b6)))) (q (q (q (w 0x2741638043074e 0x98c5798086808f 0x36c413180868183 0x51c060835b005a) (w 0x11c27c848d02fa 0x11e02180bf013a 0x3994305860901c1 0x10c04e803f008e)) (q (w 0x3060218a19008f 0x3c4c5d8894d01c5 0xec404e80bf0d3a 0x30427c804712c6) (w 0x29a060c10b0086 0x1394086810b0026 0x136c27185411216 0x180c732860b0c12))) (q (q (w 0x2fc02389630182 0x10c04e803f01ca 0x306331803e808f 0x192432082510b9d) (w 0x1aa47328abb08c6 0xb47898698818f 0x136c6f482510c92 0x11c34d86a9018e)) (q (w 0x16c0728043076a 0x10e04e80bf007e 0x2fc02188bd0191 0x331427c8a9c808f) (w 0x3c4c34e40c98762 0x303c023825b0192 0x96c4f4809d0086 0x2162064c09d0086))))))) (q (q (q (q (q (q (w 0x2d3432888450ffe 0x116c3ed8741133e 0xa141ec8adb1846 0x242c50080a706ea) (w 0x182c30484e30a82 0x39406486031cca 0x123412d80bf007e 0x2740218c0f008e)) (q (w 0x29e04e80bf025a 0x5344858cf90719 0x138c6f482510c92 0x30418d80c709b6) (w 0x1aa402383b1076a 0x27402180a70d36 0xfc07280bf00b6 0xe3405183888087))) (q (q (w 0x134c5ad8de2808f 0xfc021848f1bd2 0x307455c800c813b 0x10c05f8b2d1bde) (w 0x2741d8851f0a32 0x2c54678409d807e 0x37a42698b5a814f 0x10c01f8de3013a)) (q (w 0x3061288642813b 0x9c015850b1c6d 0xeec0138eda818f 0x32604e84dd0086) (w 0x107406484f9014d 0xb2053c03f0086 0x27401f85fd17a2 0x32602188df014e)))) (q (q (q (w 0x2b7a071cb91007d 0x2c540168463080a 0x3242fe8de909f2 0x2fc01f805b014e) (w 0x16405e40e58086 0x1a740878d87165a 0x2f404084ac817b 0x2fc07180e5001a)) (q (w 0x2ee43d380a7013a 0x10c2fe84f9162a 0x33240648de9007e 0x13e458a8bb90f4e) (w 0x37a401f80430bfa 0x1aa4060409d8192 0x13e46f48b15013a 0x17f405f805b0192))) (q (q (w 0x20a201fc03f0086 0x2eea021c88d0e56 0xfc77f405b845e 0x29e463883c813b) (w 0x218a05ec03f1171 0x32344f540bf807e 0xec28c898d1c9a 0x223c05f803f013a)) (q (w 0x1bac18086de817f 0x274568803a8183 0x325a05fc03f017e 0x15b428540c98d46) (w 0xfc01d851f0a3a 0x3962b78a8c81c7 0xccc3c4806d0eb5 0x224c428888f1022))))) (q (q (q (q (w 0x1a9c34f80e5107a 0xec07182591946 0x2fc1dd8615013a 0x147428f802d007e) (w 0x27611c85b880db 0x242b283a31b09 0xdbc0ec82ca817f 0x182c48c40e385d6)) (q (w 0x4361ad81248217 0x1542092c03f1565 0x4b63e6890f1532 0x51e03687011115) (w 0x248c32885370259 0xeec439888f111a 0x49445d806d0e02 0x1b412d810b021a))) (q (q (w 0x2a64533410b828e 0x248c449892f0f2e 0x494439888f111a 0x1b408587010776) (w 0x182c2aa410b828e 0x42e01f835b0216 0x3c8c25683c31299 0x20f41998850821b)) (q (w 0x1b408680bc824b 0x20a2086c10b0056 0x29dc006412d949e 0xaa47844147804e) (w 0x53601f884b0526 0x21420b3c10b1079 0x19443e38749025a 0x137412e80b11176)))) (q (q (q (w 0x9c0158f550cde 0x2bcc19886950192 0x1fe2096c06d0c2a 0x51c25d84ad00fa) (w 0x2bcc198814d025a 0x4340648615017a 0x3260b3806d0216 0x223442885a50971)) (q (w 0xbbc70a412d9126 0x18540648200828f 0x2a1a0a6c06d021a 0xcc434d885b0526) (w 0x1f14471861515e6 0x59c0a3885082cf 0xcc43e389770e92 0x1b434d88b915e6))) (q (q (w 0x4340a686150192 0x32601f810b107a 0x324085cf0910a1 0x2244036814d0d36) (w 0x2c4096883c8193 0x2abc1ab810d998a 0x89c01383cd017e 0xec30c806d1b66)) (q (w 0x2fe015803f0192 0xec05f856d018d 0x2fe036803f0192 0x18a2063c17915d1) (w 0x622064c2370b46 0x612096c32d027e 0x1784063413f828a 0x536092827e818f)))))) (q (q (q (q (q (w 0xb401f8d6908b9 0x59e03680bf017a 0x2f20bec9391029 0x12aa05ec167167a) (w 0x2f4448416788ae 0x26742988c28817b 0x21cc44688510ff2 0x2abc2ac86548307)) (q (w 0x2f4036869f0076 0x2fc016419d807e 0xec036869f137e 0x37520d3c03f017a) (w 0x2a5c78984e31ada 0xfc01d8aaf0c1a 0x1a640d38115033a 0x45603680bd0d3e))) (q (q (w 0xb46b58d6f1b79 0xec05f806d0d4a 0x67608a80bd007e 0x2fc03689bf0059) (w 0x67405e803f0076 0x4342b689b4833b 0x2c8c01483cd0076 0x4546b78d6b033a)) (q (w 0x2f4352806d007e 0x2f401f803b16f6 0x177c5e48594821b 0x21f441c419d885e) (w 0x157c0ce84dc834f 0x4543e88c410ada 0x38dc30686950d4e 0x2fc036803b021a)))) (q (q (q (w 0xfe01f80bd079a 0x3c22036c0531229 0x1c5413e40bd933e 0x13dc5638768817f) (w 0x45601f86b9021b 0x229442d8e851491 0x4540cec8b3115e 0x22aa08ac50d007e)) (q (w 0xfc35c8115021a 0x228c62e8f08821b 0x4567528bbd0bae 0x2154784895d1b89) (w 0x3a9408a8c0d1146 0x19cc0ce88aa822b 0x436286803f021a 0x23ec1b38beb0a51))) (q (q (w 0x154c0f986e505ca 0x6fe01f84d50f3e 0x21bc41a805304d9 0x1f144d6895b1492) (w 0x22ec32886cd0f8e 0x120c13640538a62 0x1f9c3f287610e6e 0x22c44188a4916e6)) (q (w 0x14e298805310d6 0x334416806d175d 0x14e02988671146 0x1ae433c82e7022a) (w 0x16740df8679062a 0xfc35c850d13e2 0x217470e883480db 0x1f14029895b1eb2))))) (q (q (q (q (w 0x167c45d86511982 0x30341748052819b 0x22c442c8831108a 0x14e446859f019a) (w 0xfda066c03f1129 0x6e421b815b0e22 0x64441e8413072a 0x16142c3862703c2)) (q (w 0x1e3c3d087b50a8a 0x1f9c3f287e91356 0x3d642eb8c0d130e 0x14c428684bd019a) (w 0x11f45b741158b3e 0x21ac4588845181a 0x99c4468531022a 0x1b401f850d00a6))) (q (q (w 0x143401f819d021a 0xf2c6c44053911e 0x267c085406d8a2e 0x14340668a850fce) (w 0xbb4572410d80a6 0x1b2c00c88e90166 0x10441fb87710e4e 0x1e843da89350c4e)) (q (w 0x8dc21f83990e92 0x23343f287e902f2 0x2a1451e8dcb130e 0x216444d85d50b3e) (w 0x228c45888a9191e 0x143401f84bd021a 0x80c236401980a6 0x6440f0843715de)))) (q (q (q (w 0x151467289350c4e 0x261c3c787a10f6a 0x26ac3f387e50fd2 0x292460685310b3e) (w 0x143425e888d0bae 0x6444780cd06d6 0xfc03640199122 0x1b62eb8ce480a7)) (q (w 0x2cfc059c74103c9 0x314a086c29d067a 0x1d04369826b031a 0x28740f287df0e6e) (w 0x12aa08ac2ff067a 0x27bc779415b9ab2 0x1ab433b418d9676 0x11ac4444191863e))) (q (q (w 0x1b8c5c484f2833b 0x28ac20d83070ec2 0x18744bb8531143e 0x6fe4d48d0102a2) (w 0x7561e98009010d 0x7520ecca3b10fd 0x7560c4802b004e 0x78618d8e330041)) (q (w 0xfac1f481290852 0x7ce15b80131632 0x9240d889bb070d 0x8066a5802b004e) (w 0x6060c082490361 0x80e18d8af50041 0x17c1f583e90852 0x49c0068b19078a)))))))) (q (q (q (q (q (q (q (w 0x4c6cf807b0232 0x21a03dc571056e 0xfac02b844d137a 0x1ec01683c903e6) (w 0xadc00985710302 0x84126820080f7 0x8067ab83af0636 0xb404383c71ab5)) (q (w 0x82e005815f13fe 0x8041f483c3010d 0x17c04a820b1eae 0xadc009806300ae) (w 0x1f472b420180f6 0xcb40d8815f03aa 0x1ec15b80130492 0x58c7c341d583e6))) (q (q (w 0x21c1f680070ef6 0x75401683c70892 0x2c640f981291322 0x1ec15b80130402) (w 0xdd44c888b883ab 0x7560ea812700fe 0x7ce45c865d14b1 0x806235846910e1)) (q (w 0xa105cb0303a9 0x97c0434003807e 0x21e1058375024e 0x2964105c5210955) (w 0x3d5c0af8ded005a 0x2c6402f8203075e 0x1fc2bb82b70026 0x21c0ea83d700f6)))) (q (q (q (w 0x6245ea8020841f 0xac665800b075e 0x340af8dec8427 0x84c01681e1075e) (w 0x4c10780950252 0x1fc03e807b056e 0x254101420f810e 0x782101c2b700be)) (q (w 0xadc1018b190252 0x80e21083a483c3 0x332c1e183e503c2 0x7860438013041e) (w 0xe9421084470819 0x4a458c420f87be 0x622109c2b700be 0x840b18bd51be2))) (q (q (w 0x83c1f283af0636 0xc009800b0786 0x21c03d81d50af2 0x15dc2e48ccb0426) (w 0x82a107c1e103aa 0xd5c016820b878e 0x8be12d8368843f 0x341d783fd1201)) (q (w 0x6a45ea815f0042 0x87c1178249044e 0x1f410982b70026 0x784107808700fe) (w 0x19dc219850483c3 0xc7c3518d33041f 0xf945ea8e9a843f 0x626015844b0312))))) (q (q (q (q (w 0x87c03f80130a56 0x1f412e800d0786 0x21c711821303c2 0x1ec0ea85790006) (w 0x97400683c30956 0x19f203dc08700fa 0x15dc230842d0856 0x1f61d783e907ca)) (q (w 0x58c1268b030659 0xc7c258807d0042 0x18c109825d001a 0xadc03d80ab00ae) (w 0x1ab445c40878026 0x9241e1831f008e 0x3409383c1005a 0x2ac02b806304ba))) (q (q (w 0x1ec3b78013056e 0x26ec6a988b8808f 0xb412483c3008e 0x343b781270782) (w 0x2ac02b806304ba 0x21c03d8013056e 0x149c01f852c808f 0x7561e183c1010f)) (q (w 0x624001821f0a55 0x93419685710af2 0x75403e802102c6 0xc7c12e800d008e) (w 0x2ac02b80630426 0x1dbc0938013056e 0x12bc043404780f6 0x57c6f6802c80fb)))) (q (q (q (w 0x1dbc093807c82bf 0x21c0af8e5700f6 0x4c15b80ab00ae 0x1f603d876f024e) (w 0x15e452c85211171 0x1f45ab85770ae2 0x4c15b80ab00c6 0x22e203ec04700f6)) (q (w 0x4c15b80ab00c6 0x9746a5418980f6 0x6242bc8b29070a 0x1ec3b782b70026) (w 0x93419641898056 0xfac230802102c6 0x84c00985710792 0x1f403d89fd0312))) (q (q (w 0x78672b84b08313 0x58c010846503e5 0x341e28ceb0ef6 0x624093815f03c2) (w 0x84c031804700fa 0x4c15b80ab00ae 0x18c581807b0ede 0x49c0c4815f03c2)) (q (w 0x2ac02b807d0ede 0x11e03d8013056e 0x34642148acb0041 0x58e5818ceb07d2) (w 0xadc2b881810059 0x1ec3b781270026 0x78402381630312 0x49c03e818902be)))))) (q (q (q (q (q (w 0x84c3b7806300ae 0x1ec15b80130156 0x4c09681b0808f 0x5fc0b44057856e) (w 0x94c15b8e3f065a 0x66a03dc013008e 0x7f40f781fb149a 0xcb4016812700f6)) (q (w 0xadc0c082531c7e 0x8c4091407b8026 0x41203ec36f06e2 0x35cc449410585fe) (w 0x222c53088948247 0xe4c1df412d911e 0x654046826e82bf 0x238c38d873b0502))) (q (q (w 0x3482046c78b0f26 0x68470941638b5a 0x2e342958b5708b2 0x251446a803d0102) (w 0x13dc5f7403d999a 0xa745c04081971a 0x1f9c5298ce88313 0x207454a41959676)) (q (w 0x200c3fd87fd0fe6 0x6561bc81948337 0x20a4428833d15fd 0x1f9c0f9c74103c3) (w 0x20c13188950d12 0x1a7c356850d0236 0x1f9c545408380de 0x22541bc8d090e82)))) (q (q (q (w 0x124c3378f5304c2 0x1a7c356800d00ce 0xec4010804500de 0xed404184ab1b72) (w 0x9c12b8e0e80cf 0x14042498f5706da 0x12ac1ec80670036 0x297c3568b430106)) (q (w 0x259432d83b1050a 0xdb2033c5790f0a 0x2e3427b8bf50236 0x15e44b2878500ce) (w 0x62454a885680cf 0x1f9c39b881d1116 0x20fa041c19b0d12 0x20ba0c4c8431396))) (q (q (w 0x20744458083152a 0x1a243f38a530312 0x2e941c18083912a 0x1a7c5c680810092) (w 0x164a040c50d0d5a 0x20a0c4c4930cde 0x12b428684af0772 0x1ab40c4804911f6)) (q (w 0x188c1da8db90762 0xee4040852b004e 0x12bc1e3869f095a 0x229c13b89e08103) (w 0x6541d388ad113e 0x14340408abd11f6 0x19c25784ad0772 0x1a7c3568b430762))))) (q (q (q (q (w 0x15e43c2896514be 0x12540208e2480cf 0x25943c280670103 0x2e2c68440678af2) (w 0x256c3ae87411676 0xf403340838eb2 0x1a7c2bc865b0f0a 0xbd441b403d94be)) (q (w 0x19e414826d05fe 0x2cec3f387371126 0x6564f388508313 0x12424984e50319) (w 0x7cc3ed41898312 0x7844ba8066831b 0x3bcc27284930092 0x1434256806f031a))) (q (q (w 0xb843f340678312 0x24120c4c9e7067a 0x174c34287e70e82 0xabc428833d050a) (w 0x1fe44398ad5112a 0x332a0c6c65b056a 0x9f20c6c18d11a2 0x804575419b903a)) (q (w 0x7ee19e884e83e7 0x84e5e1881d12a5 0x7ce0f9820110bd 0x1652100cbc5007e) (w 0x17ec652855f027e 0x199450f859d111a 0x174c5ce421f890a 0x87c3ea895b0d0a)))) (q (q (q (w 0x214419e88930246 0x1bd2113c5671296 0x11143a080711622 0x87c6cb8f710fb6) (w 0x2512038c8510522 0xa443a0814d00de 0x1f2117c7f910a2 0x129459d87030206)) (q (w 0x1d2c3ae87e7059e 0xbbc03884ef045e 0x89c25e83cd107a 0x218c4498291067a) (w 0x214444a88110ff2 0x252c4c689e30936 0x48a038c9b90ace 0x139401f86a50eea))) (q (q (w 0x174666422780e2 0xad42b3818d0926 0x259427282270e7a 0x267441e405d8ace) (w 0x1d04113c8510ff2 0x1f542868c5a845f 0x21440c6821f11aa 0xacc02e85671296)) (q (w 0x6c284405d8e7a 0x17456a8894831b 0x17a42c2405d8ace 0x14cc477421f87e6) (w 0xbec17e8a3904de 0x5b43c787370de2 0x279c52d87e71c0e 0xa6c11c8157067a))))))) (q (q (q (q (q (q (w 0x12a408d8d6082db 0x8de159873c8463 0x90e00d81c91ba5 0x412123c4710ec5) (w 0x29ba124c33d050e 0x17042d3425789ce 0x5445c4876084b3 0x17c4220855684bf)) (q (w 0x7ac3a8426593a6 0x9d6137826b01b6 0x2b0a13bc3250ced 0x325c6b2802d06b2) (w 0x3462160c6a70553 0x15b446a82c396ae 0x1a7c44a42cb8796 0x124c218861a85c3))) (q (q (w 0x19447042eb891e 0xbee56e849280cb 0x1a62189c2af12cd 0xc565d8869708b2) (w 0x85634182150d0d 0x174c2b0816b1451 0xc962b581848637 0xe321afc1731329)) (q (w 0x66a1b3c30f06a6 0x16342ae419b8cda 0x10c4219848e86d3 0xdd62eb88a886db) (w 0xdde2af8d5d0c41 0xda62138db906d1 0x5921bcc9711ac1 0x1174448437b83fa)))) (q (q (q (w 0x12bc11884aa86fb 0xe0e1d883e28703 0x14e45c14385878a 0x105c2e08cc68727) (w 0xc445068b250d5a 0xc3c3568268872b 0xe5e15c8af084d3 0x17740b58db71115)) (q (w 0x238c3428cbf0ba6 0x2d621ccc33d12b6 0x37e456443bb8c2a 0x270448e89c10d32) (w 0xf6e57186768783 0x33aa1efc2bd1635 0x323472643e18ba2 0x1bc43f389f887d3))) (q (q (w 0x222c2ee83f38a5e 0x223c42882bd1636 0x2ff444543f7912a 0xcf434285d30bba) (w 0xfa44288895111e 0xe5c52f86ab0d3e 0x222a200c3cd0a06 0x1bc4297816b1292)) (q (w 0x10043f3874118a6 0x11ac1fb87f9053a 0x218c4408851112a 0x297c34f86ab072e) (w 0x20a41f483cd0a06 0xf4c68c429d84b6 0x2c9c0048d670052 0xfa600985791cfa))))) (q (q (q (q (w 0x10221fbcb6d13cd 0x10062ca859b084e 0x1d044ad868b0f49 0x1992208c7db0faa) (w 0x15cc35b441d9826 0x29aa210c65b0cb2 0x109e07782af15da 0xe2c1c7821d04a9)) (q (w 0x2ea422c8086843b 0x19da12ac6990d2e 0x12aa214c675101e 0x170c213442d8586) (w 0xc7c5ba8191174e 0xc9c1ed41918d5a 0x83e1078678864f 0x3cb412184531075))) (q (q (w 0x235422c838087b7 0x220a1c0c56d0796 0x21ba213c8750a1e 0x47434a419d833a) (w 0x11ac43244318d2e 0x33c40344379106 0x47418a8086887f 0x2eaa18acca3155a)) (q (w 0xa4259444196b2 0xf02220c4410c42 0xb8452f43c18d3e 0x283c38a882085c3) (w 0x12bc08d8a628893 0x2c00483c30956 0x11766be888c88b7 0x223a230c6131eed)))) (q (q (q (w 0x1196408888d18c2 0x452234c5211b55 0xcf466f41158536 0x201441a8bcd08db) (w 0x20b2239c54d1042 0x9a223ec80518c2 0x352459283550866 0x9e471d42698d3e)) (q (w 0x1da40a184f7091e 0x9e61e7855c8287 0x2352241cbdf1119 0x50c01d856d00a6) (w 0x3234599405398f6 0xfc0958bff125a 0x121663d81430076 0xe3c1c4810f1951))) (q (q (w 0x14c2428e4c8923 0x338401d40538286 0x24cc1e58e4c8287 0x1102242c03b001a) (w 0x15bc71082791afe 0xec2428e4d0016 0x283c53c4279807e 0x2a8a220c8d705fe)) (q (w 0xea242c0090052 0x3cea252c5171b42 0x7c00d842f0816 0xfc095805302d2) (w 0x5a600480070286 0x6ac016851b11a9 0x15bc72684a502d2 0x2fc20b4c2790076)))))) (q (q (q (q (q (w 0x5a4029803b007e 0x22342988c6682d3 0x4ac44984f10fb6 0x20a20d5c053007e) (w 0x13c43ed8741017e 0x84c029816b1126 0x2fe01f812b0286 0x2354709851b1261)) (q (w 0x5a401d81ab017e 0x26f205fc1691616 0xf7c01d412b8702 0x10424a40bf817e) (w 0x1d0413e4041801a 0x98c3f582130fb6 0x1041ea86450b3a 0x195402988930d6e))) (q (q (w 0x67c1e2800d007e 0x157c2ae816b02fe 0xae41428ce10ade 0x3bca020c0bf1636) (w 0x139447d82130822 0x338428681171302 0x24c41ef88930ba6 0xae435b8633070a)) (q (w 0x1954029803f1636 0x45e2b780bf0082 0x3471283d91c1d 0x33842b08117090a) (w 0xe0431a893107be 0xae435b8633070a 0x1954029803f1636 0x2fe2b780bf0082)))) (q (q (q (w 0x2fc0d0855b07d5 0x2c6c15c86b70c66 0x15bc32a8053007e 0x3b9471240418082) (w 0x1fe205fc48509c6 0x4c5db41178516 0x29620a1cabb088e 0x5a6020803f00a6)) (q (w 0x22520cfc0411ae9 0x186a0d0c88b0e12 0x123c2498e3b076a 0x47428541ab9bd2) (w 0xf2c18d89bc84c7 0xbfc58b42798ada 0x15b409541e583ca 0xe060ab8a3e8637))) (q (q (w 0xe160ab87b9169d 0xe021eac15703c9 0x1a1a1c0c4710a62 0x14045d343d9893e) (w 0x2b7433a44118cf2 0x1046208831711fa 0x32fa1eac28f07a9 0x99411f40b38166)) (q (w 0x1f940c9834d02e2 0x5cc38b873f0f2e 0x14bc1448b848327 0x99615d865a847f) (w 0xab47008dd915b9 0x19da031c0631a66 0x82242cd330866 0xe2c1c480eb03f2))))) (q (q (q (q (w 0x183c503449f8866 0x1ada252ca8d005a 0xe2a258cb7b17fe 0xd9441e44b38662) (w 0x143c19e884c86cb 0x1fd414a88088973 0x11404244d78fc6 0x2165ac84aa808b)) (q (w 0x140e427846b1095 0x32a003c0070195 0x2403540cb8012 0xbe017800c8013) (w 0x164a006c0590019 0x8dc03840598c1a 0x1c65bd88b880d7 0x360210fc537043d))) (q (q (w 0xa5404642378cfe 0x141e2be892a811b 0x2ca220c2670881 0xa9403e40b3850e) (w 0x145e34f869680fb 0x5ea28cc11b1c31 0x192c5ca417b8e26 0x147e026826e8a3b)) (q (w 0xb2a293c3ab1ccd 0x14a64c882cb802a 0x82622282090dd5 0x13dc73b86b90ce9) (w 0x54428e845e8a5b 0x11b614d846c8a3b 0x346c585844900cd 0x11b2033cc7b0c02)))) (q (q (q (w 0xe84247446d8bba 0xcec09083728a67 0x10b46ca80148677 0x144c692442d8796) (w 0x14e61d38df28a6f 0xa2a0c28d0699 0x17c463e45518ae2 0x44c065455593a6)) (q (w 0x44c00340cb9ed2 0x180c69a40078196 0x94401040cb8d52 0x12ac03f83788227) (w 0x2b540674557895e 0x118e23183ea8ab3 0x2c4a2b1c9851a7d 0x8fc0c9456b89da))) (q (q (w 0x11a4562419382ae 0x23722c2c6a51f26 0xf0c1c145a38682 0x150c61386648707) (w 0x20f22a1c9a912ee 0xa543f845a59aa2 0x11c467a45a78512 0x20ac61984728b73)) (q (w 0x150c3f244739042 0x11ce33f84728b7b 0x2d622e0c9111205 0x172634a869706b6) (w 0x69602a80010349 0x236a2e7c5fb0b29 0x166a2e8c8951796 0x15b449145d588a2))))))))) (q (q (q (q (q (q (q (q (w 0x239c41445dd911e 0x154c0fc84908bc3 0x91c414449195ba 0x91e4408811111a) (w 0x17a635b85dd0ca9 0x2232303c2af0cb5 0x28d45e5460b961a 0x1e1c2e98bfc8c2b)) (q (w 0x1a7408c850a8c2f 0x4662ae83d1095a 0x145a1e8c455155d 0x224a131caaf04c6) (w 0x17a222ac5dd0c2a 0x142e22a836b0cc2 0x143416183b9094d 0x1de448283310d3a))) (q (q (w 0x11c403987db0e82 0x223444087f9151e 0x11542ee803f0ba6 0x30433345dd911e) (w 0x1bc43ae87db0676 0x14c42ee84eb09da 0x1fe42ed85d908e2 0x223c11c888d1102)) (q (w 0xdac26b850b007e 0x11543308ead002a 0x30449685e08183 0x204422a888f0f0e) (w 0x21443538b7a8183 0x3063c380c11796 0x223430585311889 0x2144656888108e2)))) (q (q (q (w 0x223c5e5803f199e 0x30606084550f0e 0x306060861710e5 0x222a11fc23f0f2d) (w 0x114c204433b88ca 0x124a229c5950b32 0x23846164455801a 0x1196249848f00c2)) (q (w 0x83a0fdc4b903f5 0xc7c3568191064e 0x122c01886c28323 0xea41fc432799fa) (w 0x232c3b683270826 0x1a1c10a85e30202 0x256c3ed87770d06 0x13342d586650faa))) (q (q (w 0xec0c88a58842b 0x1e620c8c6070ada 0x5c60b885f3067e 0x7ee34181fb0d09) (w 0x1252193c00b08a5 0x274185433f801a 0x1b9c37187530db6 0x68e0d18674813b)) (q (w 0xcd42ed81b7042d 0x1b4c4cf8233190e 0x21c26d41b78f9e 0x2e94270421797ca) (w 0xbbc53742339dea 0xec46958494866b 0xfe62768a6e8753 0x223a209c4c50ec1))))) (q (q (q (q (w 0xea245c97711b2 0x11ec64188810b9e 0x285a25cc97705ea 0x250c66186df026e) (w 0x26b417a865b050a 0x235c20f88f517ae 0x1d2419b89d901aa 0x15d44398977143a)) (q (w 0x122c16380670916 0x19fc13382c7087e 0x218221fc9ad0f56 0x219401d852f0826) (w 0x9cc25c85cf087e 0x23d44ec81b50916 0x235c19b8a1d0b3a 0x2a020dac74912ee))) (q (q (w 0x104e4bb86610246 0x223a21fc0230171 0x2042245c97713ba 0x45a25cc1571616) (w 0x2f6c40885750cbe 0x214435884b904d6 0x6d44d682f50916 0x169c14587ee822f)) (q (w 0x45c06641b584ce 0x45c44a428b8826 0x34f470186d6822f 0x97a08bc11712ee) (w 0x26b41468baf1986 0x107c44884ed0dc6 0xbd469e86690b02 0x220412fc11712ee)))) (q (q (q (w 0x76c47a4413807e 0x276421f813c8917 0x1d8405c810111ea 0x34f43a48481009a) (w 0x25dc25082f50cd2 0x1c940d281bd09ce 0x1b2437387070dfa 0x107c3a4858108be)) (q (w 0xbd433480dd1a7a 0x26b417a827112ee 0x25dc69e82730afa 0x12c6288a36809b) (w 0x34f420f8761009a 0x9c44bb866901ba 0x1b22026c9ad05ea 0x34f420f86fd0b02))) (q (q (w 0x4f64bb82f50cd2 0xcc09e809100a9 0x374135804d0902 0xbd413889770cd2) (w 0x45c4484033935a 0x8c080848a809b 0x28ac0de80390172 0x1c9436487070e92)) (q (w 0xbd4334841f0dce 0xcc4bb8d3d03d2 0xb441a480b88047 0x8c0008137059a) (w 0x1c1c29f876104be 0xcc0f487490d92 0x34f417a8669083e 0xa34179402392ee)))))) (q (q (q (q (q (w 0x25dc17a86690046 0x2254011c04d135a 0x111c41d40338826 0xc0c2da86e68073) (w 0x1b9a026c6690cca 0x13602684ed09d6 0x12ba048cbe10475 0xf3c2b284ab0a32)) (q (w 0x40635886568173 0x4f612982b71b5d 0x224a0d2c2b912cd 0x1fe45988829021a) (w 0xf341ef818f04b6 0x126c33f850d16ba 0x6f667081e0821b 0x1d040de83df11e1))) (q (q (w 0x43442889e70fce 0x21ca086cd9510a2 0x4362b7810d0256 0x43444a860d11a1) (w 0x462086c56f11f6 0x98a08cc60d16b2 0x1cfa095c55d07a2 0x434140883d0826)) (q (w 0x21cc0398ce11052 0x5ac07281190522 0x1fe42b7860d0abe 0x4ac4498ccf10a2) (w 0x3961ef856f0c1a 0x4360938da30edd 0x65a08cc57719cd 0x214444788111bb6)))) (q (q (q (w 0x20bc23e882a8257 0x6f65ff842c832f 0xf2c2ab41e98ada 0x1a6c016423b8ae2) (w 0x98e023881084bf 0x9c61c781f90439 0x256c3948a490429 0x16ac20e86650faa)) (q (w 0x98a10ac4e708d6 0xc741074263852e 0xc745cb42978d5e 0x388c45b42d1863e) (w 0x19dc094827085e7 0xab43518297041e 0x9c413b431d863e 0x4b2138c31f043a))) (q (q (w 0xa04295816b1ef6 0x1bc03f895b11c6 0x143432884af0f8a 0x4b66658d170786) (w 0xbcc711831d04c6 0x388c0238297008e 0x3be41c34277863e 0x23843cf84d3048a)) (q (w 0xab400c8c0705a2 0xa5e505831f0cc2 0x6414b84fd05a1 0xbcc023864f1a2e) (w 0x6214bca0b0cc2 0x345c0a0837b11da 0x198413d825d1996 0x1b520a0ca0b063e))))) (q (q (q (q (w 0x345c16183c304ba 0x28404a89450006 0x9dc50582970282 0xbcc02382ad0c9e) (w 0x2861e18cca8007 0x1bc52b414185e6 0xfc44a84af107a 0x1434131814104b6)) (q (w 0x254257425d85e6 0xb4c0ee858284ef 0xd4392876115ca 0x111403c8025006e) (w 0xd141a38c57069a 0xde3a488db166a 0x77641f835f100d 0x1114000c00100f1))) (q (q (w 0x2cd41a28037069a 0x238c51781dd11b6 0x1f343e2890f12b6 0x2a203cc6510f8e) (w 0x12aa0eec6d51306 0x506179814104ba 0x225435984b30d0d 0x18fc1c3425d8c9e)) (q (w 0xcc474c42978716 0x15ea12ec25d052e 0x1a341228e0b0aca 0xd5c1c58387052e) (w 0x193c286825d16b2 0x1f144ad84ab055a 0xbcc13180470ca2 0x18dc359425d8006)))) (q (q (q (w 0xe1c1c78df106ae 0xb4010824502c2 0x2b4057807f00be 0xf0c1e383dd03ba) (w 0xbcc156864f04ba 0x61c11640ad8006 0x1e401681c50382 0x15a424d83b9078e)) (q (w 0x1c25740af8c5e 0x9ea0e0c2e5000f 0x6743b041c584ee 0x704671419d966a) (w 0x7bc2cb8abd033a 0x14342958451038a 0xdfc31780af1a2e 0x11c15680890c6e))) (q (q (w 0x1f1c0a081270252 0x1f144ad87cd121e 0x98c1798e230ca2 0x191a057c2510ad2) (w 0xf1c68b81c503fa 0x6742958d16833b 0xbcc1568251015e 0xe22057c1270282)) (q (w 0xf1c19881c503ea 0x345c286852b0d0e 0x256c05788950d66 0xab432786510f8a) (w 0x50400182f304c6 0x5ac14040af824e 0x12bc0f7806f045a 0x29a412282ad038a))))))) (q (q (q (q (q (q (w 0x1a3432887c511c6 0x9141ab83890d52 0x11c156864f16b2 0x2bc68b81290042) (w 0x98c05681290042 0x317c34e40ad85e6 0xfb404d8387048a 0x1a6c1ab83b708ce)) (q (w 0x2bdc25683c7005a 0x11c15684ab1ad2 0x34c40b240af9c46 0x9ec25483e302cb) (w 0x119c010805f0152 0xe2c1c386a9048a 0x14847118047055a 0xb0a0cecb5906ae))) (q (q (w 0x1aa405084af0136 0x4a401082450712 0x2bc5ac8357033a 0x44c359409b855a) (w 0x2a41c5838700be 0x14ac2548127023a 0x92c359405f855a 0xb41a8838b070e)) (q (w 0x22403c84ad00fe 0x1e6327849b055a 0x2544c1816104f5 0x1e40948021095a) (w 0xf2c1e183c700be 0x11c156864f0772 0x2b404d800304c6 0xbca02fc2f30282)))) (q (q (q (w 0x4b203cc05f0956 0x98c0fa8dd90c8a 0xab413d814105e6 0x25c1f1827b02ca) (w 0x14ac5ab844b08b2 0x388c02382ad00fe 0xbcc0a080ad0136 0xbcc257807900be)) (q (w 0x11a412f405f80be 0x1fc05440798d52 0x11c4d0409b824e 0xf92054c05f003e) (w 0x25c66583af0406 0x9ec02f82f3095e 0xbcc05082ad0152 0x48c537889280bf))) (q (q (w 0xc0a0805f05ce 0x1292001ce2304c6 0x1144200405f8ae2 0x15dc1f140978b36) (w 0x12d40328b8c8143 0x12c362406589ee 0x5b4409404b8dc6 0x7cc213886510a6)) (q (w 0x2b615e83e88153 0x2b4239852f0151 0x1bc378888f112a 0x1f9c3a081f303c2) (w 0x2a644a8b5d046e 0xc3c19740ad9c9a 0x1b941fd8df701da 0x37a40e98be5092e))))) (q (q (q (q (w 0x228a057c00b004e 0x7240e5411386ea 0x101c5f28dc71bd2 0x4761a988fb018a) (w 0x226c41881931031 0x2f041398a711162 0x1acc31283a90ede 0xfc29d803f06d6)) (q (w 0x1ac41bb4123850a 0xf142b041299b32 0x48c09486b30ad2 0xfc08d850d004e) (w 0x2cb2091c111070e 0x48c67982b90cd6 0x72c0f68367070e 0x13e427a81d7061a))) (q (q (w 0x96c27284f71bd2 0x4441a980c5004e 0x44628d88fb023a 0x444091c233091d) (w 0x47447d800b018a 0x2fc04c84948223 0x23ec005811f070e 0xa42718abb061a)) (q (w 0x72c62c81ed023a 0x31408884dd09ea 0x2fa094c35304b6 0x4740888129024e) (w 0x23ec00580c504b6 0x8642728d2e817f 0x2d1a088c7e512ee 0x74462485d3078a)))) (q (q (q (w 0x224c08888950d06 0xcf402481048223 0x2aec44a8829092a 0x1434449885109c6) (w 0x23ec06280290222 0x41601f80bf014a 0x72479681ff0dc9 0x1442038be51bd2)) (q (w 0x416082805191f6 0x9cc24a804901f9 0x138c2728abb1126 0x14405f802909ba) (w 0x159c4b74029818a 0x3124341819f030a 0xfc44a8f9703a2 0x139410c889281fb))) (q (q (w 0x3f43f289770246 0x9c08280290a1a 0x2fc47d800b018a 0x171c33e402980a2) (w 0xfec00c80af1bee 0x14c5f284dd0466 0x314014866109ee 0x96c02888fb0016)) (q (w 0x165406081128017 0x46c50940198ba6 0x14603080f28053 0x253c33b84ff12d5) (w 0xb43478698815f 0x1cc0f04087810e 0x2382039c7f910e6 0x166a05fc66f1e92)))))) (q (q (q (q (q (w 0x7c0c640c58c1e 0x4160ad84ac81fb 0x3b3a088c6e50a55 0x8c2089c3450b82) (w 0x23544a285690c0a 0x82436f411b973a 0x48e14a8902823b 0x2c22093c3a511f5)) (q (w 0x37243424129960e 0x5062f188ca825b 0x56e2d582391915 0x58633b8ae3041d) (w 0x5960d781f50361 0x118a0b6c15712d1 0x388c45c418d8792 0x2c620c9c64f165a))) (q (q (w 0x224a0cec06101d6 0x139445c8add1512 0x20a4428829f033f 0x25a20d7c64f0326) (w 0x64c414829f0296 0x15dc12781b28363 0x1f1c2978c008367 0x1544328888b1102)) (q (w 0x6c40d98bed0ae2 0x20a44398851053e 0x6bc00f80490326 0x22e40ce8c4d091a) (w 0x6be3278b2d0026 0x26a449e88ed04e5 0xee41e989c70f2e 0x222c0098c1b1a9a)))) (q (q (q (w 0xa340378ddc8363 0x12342a380ab0f16 0x224c07e81b1074e 0x20a4445852f0b8a) (w 0x4f40b588b90326 0x6cc0fe81ef0296 0x193c59685770026 0x63403d41b1835e)) (q (w 0x2cb400985770362 0x289a0d8c1af0c9e 0x111c22689a90b2e 0xf2414083eb0e7e) (w 0x434055802d00de 0xe9c1d8848d051a 0x7bc0ae81fd02d6 0x604196816517da))) (q (q (w 0x93400f80130ae2 0xac02b40ab911e 0x230a086c01307c2 0x596445852f051a) (w 0x4342a8888108e2 0x21cc12681b10156 0x22e459681931052 0x363a055c1af0c9e)) (q (w 0x222c086c52f0b56 0xfb42bb8571111e 0x224c1da842b08e2 0x37a456e80211102) (w 0x21cc45c819d0156 0x13943278b2d0026 0x2144142819e8157 0x20a459680ab056e))))) (q (q (q (q (w 0xf620c0c64f0326 0x1f5419e899712b6 0x3f401f8a1d112a 0x13940c988291126) (w 0x306a0cec87310a2 0x17ec5a5883b1b72 0x6362b88013031a 0x4944d681f1040d)) (q (w 0xf6c3e38453107a 0x6345f686510762 0x222c446857111c2 0x2144009852f0a62) (w 0x1d74462801b003e 0x214414280bd0e96 0x220423881931052 0xadc0c0819d09ee))) (q (q (w 0x193c45c8b2d0156 0x5ac39c40ab90e6 0x7f419681a90ae2 0x32743f38a530cfa) (w 0x223433c86a3112a 0x934190888f172e 0x2cb400982b70cf6 0x220432780ab0036)) (q (w 0x2fdc41e40bd90e6 0x19f444a8b5d1bee 0x60600f85c70ebe 0x6044478c191981) (w 0xa7c45c89930fce 0x60632781931052 0x123c24983b10019 0x2e5c47081f1064e)))) (q (q (q (w 0x22320c6c01b003e 0x2ac596818d0302 0x193c05e88511172 0x173c3198cea817b) (w 0x2ee433a852d0bd6 0x6c00f88e1038e 0x2d5c26d4181807e 0x340c08143042e)) (q (w 0x15443b48b8d0762 0x2ac5968013017a 0x136a05ec64f1172 0x4c6a68b570286) (w 0x2aec1d18c1a8287 0x50e0a182170816 0x6b4126824910a1 0x124006815d02fe))) (q (q (w 0x193c2a880130926 0xcb447d832a8303 0x124c006815d0f52 0x60452c824f0b7e) (w 0x64c4148217080e 0x2f401f88951126 0x2ac00f85510286 0x60632788b9165a)) (q (w 0x50c0c08b571641 0x193c59680130aa2 0x29620a1c01f0156 0x1dfc0628b150c26) (w 0x115400d81c71ea6 0x6060098d4d0762 0x22e40c6c0ab0925 0x156c0d6419d8c9e)))))))) (q (q (q (q (q (q (w 0x7e45f68d1909be 0x5747a9877f162a 0x6720aec01b003e 0x2f40c0815d001a) (w 0x2cb400988b90156 0x22e40558d2f0c9e 0xe41f5415d8c9e 0x4c0ae8db91836)) (q (w 0x50c00f864f165a 0xe42b881648073 0x220423881931052 0x3d8201cc8730286) (w 0x22d401c888d037e 0x2f444981931052 0x63440840399022 0xe41da802100c2))) (q (q (w 0x123c3278b2d1172 0x193c45c88110156 0x193c24988b88073 0x2ae151816c80c3) (w 0x12401c81931052 0x71c193406180c2 0x2f627f8add09ee 0x1cd43df82611079)) (q (w 0x270c2a241438546 0x1b2400885b5179e 0x1bf4628872f0dba 0xc1417f80550df2) (w 0xa8c137826b01b6 0x22439a801182ae 0x50c01786250546 0x20a459688b51126)))) (q (q (q (w 0xbe01c864f0326 0x7c46508a411129 0x22041ed8453107a 0x171405e8851067e) (w 0xbc27f8add09ee 0x193c4398b2d1172 0x36b2017c0610072 0xa8c27b888108e2)) (q (w 0x1cec23a801080ab 0x39643c587930f72 0x223402a88930a62 0x22445a88b9005e) (w 0x64c4148873165a 0x18431280390c9e 0x1cc436c8bd88023 0x1f3437388f30da2))) (q (q (w 0xc1c18282ff0b6a 0x224c5378a710ca2 0x18941518b2d0112 0x193c0c9882902ae) (w 0x4450a84e50072 0x4632788b900c2 0xec424a80490155 0x20a401c88b90022)) (q (w 0xbea008c64f0326 0x225465885d30486 0x193c45c8b8d1102 0x16b45d6402f90e6) (w 0x2d9456e809d0932 0x2b8430688510486 0x10c04482c7005e 0x223c0c58b2d1a6e))))) (q (q (q (q (w 0x1f3436886610022 0x9ac06d87c512b6 0x14bc4458157135a 0x1245c688811802) (w 0x19443e388b90156 0x64c41480390546 0x2142017c8730c9e 0x20f417480cf15c2)) (q (w 0x1f1c4d6826b005e 0x34dc02181570ca2 0x193c45c88290546 0x223c01c818b0326) (w 0x139429c402f8022 0x16ac53e80ab0a96 0x55c69b802f1126 0x64c41482a31172))) (q (q (w 0x4444780390c9e 0xf2c28d83788023 0xffc4b5402f91aa 0x13dc60e8f51172e) (w 0xb45a484ac8073 0x2b044c184530386 0x3202ac2b70136 0x13fc05e80551582)) (q (w 0x166201cc03915ba 0xecc211800d0292 0x19f4247849312d6 0x3954006cebf0072) (w 0x2ddc05f8ae11bfe 0x100c08884aa8073 0x72479684531b72 0x13fc27b8671001a)))) (q (q (q (w 0x2b8405f803915ba 0x1824566400d96ee 0x89a01cc6990d2a 0x204202ac225057a) (w 0x21441778b791322 0x1eba030c573111e 0x223c4088239148e 0x26e28685670ade)) (q (w 0x130437b8125059d 0x16bc030809f0c9a 0x2204238809b1116 0x20f41778873007e) (w 0xa3c0ad406190a2 0x15bc44788110137 0x225400783370ace 0x20f4177806116ba))) (q (q (w 0x20a2030c8510a1a 0x2044473809d84b6 0x1e54778409f8ade 0x15e405ec88f1022) (w 0x21c309888d0b42 0x1a6434a835d0ba6 0x2964447809f0a1a 0x27e330888f013e)) (q (w 0x2fe0c785bf0d9d 0x14345ae83cd0dda 0x182404341439116 0x50c34c869506ba) (w 0x18404f85670aea 0x18632a88510a1a 0x177c2178bc90031 0x143437f82ce8033)))))) (q (q (w 0x5ea043c67f16ba 0x143405f4005800a 0x179c5698c94813f 0xf3404f888d0a1a) (w 0xcf403086610d6e 0x50e01f889510a2 0x2144408833d07a9 0x1740208829112a)) (q (w 0xf3404f81431116 0x184330803f0d6e 0xcdc2868146813f 0x2b6439f89770e92) (w 0x2044067805d1116 0x225403086610d6e 0x27c41e803f10a2 0xa3c9910287))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287821825815522278888667022082072),(1,106115020038265),(2,30830043577578349324943378),(3,981902929555587227),(4,954870335467094165),(5,120410818961567),(6,626470204098517402523754987673),(7,1049465171914481850),(8,1753209),(12,5111761498140051720323522091745391),(17,1878070871990951989),(18,222656339492894),(20,14966522007),(23,127558852763863),(25,229256563482677),(27,8458710684609197477786517288271896),(28,1153061708514443457),(29,136904634491092),(30,1139547609352544425),(31,2089179),(32,1121524965579645097),(33,1603410122285318257),(34,14362542231),(35,106115020169369),(37,188186835202954492056443232277),(38,14943574136288721772588),(39,11363460092572981239833),(40,66498779238544706291056793),(41,139104932937947),(42,93700938534615948291678295),(43,70126183909213895310778521),(44,1148547663124029642),(45,8781505959233354866731),(46,1121528813870030973),(47,129208119795870),(48,9445854479707135778911),(49,77380661434341675719106713),(50,9335110967620284285109),(51,616566985277810478989200842877),(52,1153061707239137467),(53,9372067518258322505909),(54,1630372891680661578),(56,140752992256212),(57,11437945201585376395391),(59,1396163717603172383),(60,9408924967162288283806),(61,72846340961476385581637785),(62,53170702047532253050058395115204100121),(64,117111143170200),(65,11843778074807016349752),(66,140202162569390),(67,777492843487076090172586557499),(70,13171213981951409291289),(71,72544035489891958981124155),(72,945878073062303178507988336680),(75,8781708647608356454570),(77,4612194960923569913897),(78,1531956),(79,75263712908790836833001567),(80,1085481872694739113),(82,136352328220729),(83,1396221450083827750),(84,42208039780443128365986113177337102489),(85,66524010586132),(86,5152348606011124068113539206217908),(87,9445881522748330254529),(89,4686035980413936508966),(92,1058472920455078054),(94,72544183289024527207333953),(95,8892389111500925214907),(96,136905305702511),(97,1148550411634393254),(98,1058472919918264490),(99,196820165517359),(100,13577312605488443564077),(101,1148550411634352315),(102,1794174),(103,139650057699387),(107,11806208975238511067165),(108,53175285961242823747539360430483111965),(112,8191340770308690239662),(113,792376528217839109524144103450),(114,1148554809949610153),(116,117110874579102),(122,14295802043),(123,29231214808626033813761762493379106538569716686866),(124,1297054836503805975),(125,210015244001311),(126,138553297944749),(128,1121528813870129336),(130,140754602934487),(133,25234505849),(134,563012082741248082),(136,76775017775283808136290474),(137,38387564218866923592941609),(138,4686035995257544810537),(139,1878137942200246325),(140,9445818464107209695401),(141,16175128791),(142,33551196717980477080977436),(145,1396172513494769689),(146,12886425663),(147,111063963566267),(148,767545796308943918346719789084),(149,89469366124571418199261192),(150,572017632728301606),(153,22971509232241996432949276),(154,195720317820963),(158,1085473624411127961),(159,95668988608679),(160,14462819373070820950046),(161,75263712908790835557933151),(163,75263712908790836430348383),(166,1396221450083827734),(169,7870307809691761916345654851108888),(172,1603343596663513133),(173,37783101119885884734767145),(175,1468220762757849157),(176,77380587588830132275151036),(177,213312839983132),(179,131406539448527),(180,1121528264315855017),(183,9445881505703886594222),(184,572013781887344681),(186,1612350795918204963),(190,1080992564704550952),(193,8634040102379644928059),(196,572008834085068822),(199,8670969634171584471212),(200,9372067517707291467957),(202,210019606847582),(203,72544183289031128169201716),(204,4612194985665333264454),(205,628931573008487124774372704294),(208,139653682085999),(209,1153060608600146107),(210,139104932602025),(211,594275298788421643018084974648),(213,128657559036076),(218,92369177747509),(219,933440945723476839287056957487),(222,9187559540176778354881),(223,1878069771271569461),(231,1071986469458370723),(234,122608902758558),(236,9372081028507381710934),(237,1342130966160039973),(239,1148547113099509926),(240,1396221449681756182),(242,38388006751550968082898980),(244,1121528264114495681),(249,119861130461267),(251,14899929275),(253,14094294374693494317166),(256,117661972283475),(258,1914091971288031279),(261,17114521807),(264,1720571878760570927),(265,139650863153215),(266,4686036006804363370581),(268,208922913775708),(269,38387453542908282603651134),(270,633897842784581568847280406688),(271,13355929156956256428111),(273,1153061708111864023),(274,1396242341208473768),(275,1396221450084614231),(279,1896121008722739287),(283,14094393462681389490270),(285,127008022798489),(287,1616909371127013417),(289,1139541563380555949),(291,8634058110182158639191),(292,572025876515299348),(298,77380661375806427918680254),(299,4612231004015783542840),(300,1139541563380818125),(306,136904768495769),(308,1148557009912078523),(312,633901773527511777319536885920),(313,15704498285),(314,6247289200000490042744042988937252),(316,9187518998427302608952),(325,15385706070337602936885),(334,1121517817478733993),(336,1612349146650714147),(340,1153061708111732929),(352,1148554809949479105),(357,9187559539625948414104),(365,1396221449681223718),(368,139104932405374),(373,1067474072261460123),(376,11363460092572981370921),(388,22971952030670855738851356),(393,139104932602037),(394,77380661353286779440464058),(397,16711999703),(402,8892380109246452523170),(410,4612231004564197171256),(413,1080992568865783890),(419,1396185707433099286),(422,1720545490481119263),(423,563000535318700052),(432,139650863194298),(433,14429970591),(434,1711473424000327788),(436,8744815164409612288203),(438,15906545869),(446,16644735128),(448,3984978655115009761321),(449,1044953325345833155),(450,3615931169354671366185),(457,229255087349827),(458,9335174026809818202299),(459,16711688361),(460,124830778114937333242929205),(468,959373935094497432),(469,229256563843149),(470,69827377897575),(477,1148549312391405783),(480,9408979025202297626811),(486,136903896236219),(495,136904701190297),(499,3481963),(505,572017632728465473),(507,572011035054719041),(508,4612231004014105788445),(512,8781708644858772078762),(520,1153060608600088763),(523,9335174003719872667816),(524,3431499767861364490268),(525,195719647174733),(528,1144052860528885944),(532,9445872506202018709708),(536,140754603065503),(538,210019204194398),(539,1035947775290556499),(541,1657386792527847503),(542,13577312606038266601520),(544,5608373207739115413540),(548,105565197107257),(557,14430003352),(558,16108044397),(560,140203773485214),(562,76473229051248967887052953),(564,1153061708514386127),(566,4685981958109330317353),(569,72544035543941752653078580),(577,1720503709039730750),(578,77380661434337277672652981),(580,107605761581450898117664804),(584,633901773416957429610569990296),(590,563006582632587305),(591,77379997207428838781845688),(592,1711436583582212125),(593,1153061708514205871),(600,9372081033455855263897),(611,2535573579910046760885642238582844),(620,4686036005155095937084),(632,1711496514147663997),(633,3431499767861028945948),(641,981901279884894272),(643,594249001847615632919595925564),(650,1482810),(651,1148557009912447166),(654,1878047777616207907),(655,11363577186163292930067),(658,1148549312391143611),(659,69293758047160790948467864244087668764),(660,9187559539625948520600),(665,120960574906563),(667,1720444882751332383),(670,229255355785283),(672,14094708658025691258911),(673,1878118150991347810),(681,15906611389),(682,14094924830806597451855),(684,9187564043772982788155),(689,3615944689499402313753),(693,1711436583984865309),(704,208915598319661),(706,1148554810352132283),(709,13909408017268712341533),(721,115464222261397151128420383),(722,102266662355071),(729,1711436585461260333),(732,3615971713846079848473),(734,1724995763660750946),(738,139104395894977),(740,1153061708313059515),(741,37783101322573157069447209),(744,1720514711740301371),(746,1071985918897414314),(762,945824577541351404649922805790),(768,136905372278937),(773,14020579407059124494389),(782,195720250826797),(792,113262651236539),(858,954855486892179495),(862,213859441066002),(864,216058464321554),(866,218257487577106),(868,220457182003228),(869,224855362748446),(872,3481897),(873,3547457),(879,213310356422684),(880,167680623869980),(881,217708402933788),(883,222656205258780),(884,28454961234),(885,213860246470686),(886,1144042961098834023),(887,217708537167902),(888,28253634642),(889,3137883),(890,3505286745255513014302),(897,210015244378174),(902,25692736060538478311809058),(910,1711473423597674604),(911,3219755),(918,59380205240388),(923,3449141),(925,3547445),(926,136905372786872),(928,3449143),(930,3547447),(931,3383611),(932,3416379),(934,3416411),(938,54406274055116081903108116),(939,881445952768691939758376714258),(944,27985199186),(945,508965587268313129),(946,3252549),(956,3449175),(958,3800322046149255364649),(960,34154552760098472675680297),(962,136904768299161),(964,11806479219254303875113),(966,1153058409979224233),(967,3449189),(968,3481957),(976,3416427),(979,1071985918628880557),(981,1387144423317872681),(984,108207494967681380520935510),(986,3481969),(987,15906545853),(988,27716763730),(989,16711999672),(992,9298240007917838893258),(993,4612172440176251281428),(996,11363739320698083385380),(997,4612194957624632320041),(1001,14295793821),(1003,4686036004055584063548),(1004,1135026967160651972),(1013,1711470125062791276),(1024,1058472919582498986),(1037,999917328602226862),(1038,139650862145595),(1043,206716306628649),(1056,13245762164445647061099),(1059,9372081028507381481530),(1090,38386272807148185243189276),(1091,1612358492768493609),(1116,16644751572),(1117,105565196853305),(1120,1071986469458452675),(1124,1441187618846318624),(1125,215509513912350),(1127,3800380596241603739666),(1129,122060488286283),(1130,15503966423),(1132,1711436585461358645),(1133,210015244632123),(1136,139104127639708),(1137,3383607),(1138,3088695),(1139,563012080190791721),(1141,2804202360970796040210),(1142,1062978719374139562),(1144,10201260055),(1145,216059135492124),(1149,1589435),(1150,1139541013624758459),(1156,594281948913501241401764855894),(1158,1148548761293119647),(1159,3481959),(1161,98966247743509),(1162,544968544019193876),(1165,1148557009375445199),(1166,140201558532283),(1168,140754468577483),(1169,128658296414319),(1171,16040845503),(1172,3383659),(1174,136904701288601),(1175,15385584476995955048555),(1178,1630365194897940522),(1179,1121523315171295425),(1181,9298217480572712231082),(1184,3383655),(1186,15503909014),(1187,1148557009039663285),(1189,1121528813937238197),(1192,208915598368813),(1195,4464621033075992297528),(1197,3383679),(1199,4686017992406457630776),(1200,1144019869743587431),(1202,136904768397481),(1203,139104932602040),(1205,139101912703165),(1209,495452590436925481),(1211,3416445),(1214,1153061708514517182),(1215,1139547610426122409),(1220,1148554809949536449),(1221,1697926884815806523),(1223,1603350194404778020),(1224,16711590057),(1226,544992184458739750),(1228,25703686200),(1229,69827109437505),(1233,14765695181),(1234,17181909233),(1235,139104396091548),(1236,3416421),(1238,3416373),(1239,140754200043701),(1241,210015244394575),(1243,229263879749714),(1245,113262516822174),(1247,1153061707843354831),(1248,1153061707843297487),(1252,196819964190790),(1253,1612358493171146822),(1256,4686036005156035461182),(1258,9372081028507381694548),(1262,1711436585461309493),(1263,1711436585461358651),(1265,136904768397465),(1266,140754199945369),(1267,210015244501057),(1273,17181909049),(1274,27918278712),(1275,1085495069049020623),(1276,210015244632129),(1277,130857387474983),(1282,140203907670182),(1284,1153060607593291933),(1286,1139547609687924923),(1289,10604445847),(1293,11364149218091686330520),(1294,1711436584052072501),(1296,1720444883825385537),(1300,572017629976789030),(1301,208915598762044),(1302,195720251088973),(1304,1396151622572638230),(1306,140204713124072),(1312,1148557009375559868),(1313,140754200043689),(1314,195720318378020),(1315,140754602934383),(1316,1720444884228071518),(1317,13577312605488510672937),(1319,11584848046354197815322),(1320,196819964190755),(1321,3449191),(1322,11275280441),(1324,139654890127590),(1325,572008834085093414),(1326,1612349146651181097),(1331,1612350796187099206),(1334,25569468472),(1335,563016480049299512),(1336,563016481123303480),(1337,209465488818270),(1338,4686036005156035477596),(1341,9372026982013318004830),(1342,563016481458847800),(1343,1071985918628978861),(1345,1062978718233239739),(1349,210019204194414),(1351,1711436585461702748),(1352,1603343596931948585),(1353,1720444884026400827),(1359,1657393389933281360),(1360,4169446081556575068201),(1362,136905372475573),(1363,136905372786881),(1364,140204444229816),(1367,1148557009912447198),(1371,120960574791837),(1374,15705358435),(1376,13087752372),(1382,140201558548671),(1383,9445881516149851144379),(1384,140204444623079),(1386,140204444623080),(1387,1396151622572638246),(1389,76171477256715677839196284),(1390,139103053717676),(1392,1148557008972718273),(1393,131957302050973),(1394,1414200106009714714),(1395,13135541006139734458404),(1400,16711614633),(1404,1873615651009814631),(1405,14430003350),(1406,8670825501939333439642),(1410,1153060608667033787),(1412,22971951976621062603735068),(1413,136905372475561),(1415,11437553330685313744921),(1416,170431751847983),(1418,132507057873052),(1422,1071985918628815018),(1423,77378373745326615895974041),(1426,1139547610761666747),(1430,16644751512),(1434,210015244501051),(1436,67103500542409780936212632),(1437,1720480623255085150),(1440,5192923323599847615346438571368604),(1444,1058468521871622306),(1448,92369178271801),(1449,109411956125732189210689578),(1450,11806479192865622130736),(1452,140202699579566),(1454,139652608213087),(1459,27985240146),(1460,126458065084500),(1461,60480052412457),(1463,572011035054719035),(1464,140754200043673),(1469,17181909223),(1470,7121289988698977624212),(1471,1144041864204861655),(1476,218259165700130),(1477,14429184023),(1481,1720444884228038715),(1483,1139539913106489500),(1484,131956831412335),(1485,314474552268048828302413512757),(1487,5213208217849618200798406569754784),(1488,1085496718383702214),(1489,132506923622615),(1495,66524480446500),(1497,11363577191111296720925),(1498,11363577187812761837597),(1503,1040449724778659998),(1507,1873615651009445944),(1508,102266125508775),(1509,139654084771951),(1513,508965588677836870),(1518,126455917600820),(1519,1720444884228071486),(1521,13020446871),(1523,990909029164490907),(1524,98966449619093),(1526,1080991467609555080),(1528,9372081033455855263936),(1531,1720444882952659003),(1532,28253675602),(1533,1765458338164301890),(1537,7084378473507591471240),(1540,16712081592),(1541,14765695163),(1552,140204444229785),(1557,231453775061079),(1561,98967321321529),(1565,3615931169354604281878),(1566,139101912670389),(1569,120960977592474),(1570,25569280082),(1571,3136257265096450080786),(1573,1148554809076883643),(1576,26106159122),(1578,1071986469458370735),(1579,1720545490481119279),(1582,207266465431617),(1585,25300918354),(1588,10182981076687983411221),(1589,14021128846211247677481),(1590,1720444880804896791),(1591,1720514708517929019),(1592,136905372475545),(1593,115457101651563058035015710),(1595,20871700562),(1596,1144045709878091934),(1597,16980582641),(1599,1121528812729434305),(1600,96725429056287803458363437),(1601,1711436583985127484),(1602,229254751756307),(1604,11363464596172608692259),(1606,16711491737),(1609,1720444882751512638),(1612,1720444882751307807),(1615,208915598417965),(1617,1153061708111863998),(1618,1062978720179380399),(1623,1711473419906588731),(1625,995399983804268701),(1626,34155032438498081972142108),(1628,70730646706404276883505217),(1629,136905372401833),(1633,11363685296194319745077),(1637,1589429),(1640,1058466873409659034),(1642,1148557008704118959),(1643,1153061707239137439),(1645,1153060608600146101),(1646,8818115693112566972478),(1648,136904701288617),(1650,1630365194897940554),(1665,13355938164705535516714),(1666,1058467972988494019),(1669,1711436585125814331),(1670,1720444883556638767),(1671,210015244656687),(1674,11437526296993122795542),(1675,14899929269),(1678,1153060609002922204),(1679,572017632728326185),(1681,206716306726953),(1683,11216124833512066236456),(1684,16712081601),(1685,878300893853974677),(1687,14765695171),(1689,1148557007965921461),(1692,140204444549313),(1693,1396185707835727910),(1695,1387155418501259289),(1696,4612172439626495467540),(1697,810737553594581141),(1698,1387144423384981540),(1699,1396185707433099302),(1703,139649251500085),(1716,122060220391577),(1720,8560118005452542083121),(1721,119860995530845),(1723,195720318345284),(1735,563009333626634322),(1736,1396151622572613654),(1738,136904701386921),(1741,4685968444563615531070),(1742,13208868674099338895463),(1746,9335174024610794946747),(1750,66527634800696),(1756,119860459299015),(1766,1044962120431894690),(1769,1139541563380416668),(1773,15436415015),(1775,1058466873409495194),(1778,544989436485050421),(1780,121510733455532),(1787,139101912670395),(1789,3800398610091699773481),(1791,1139547610694721729),(1793,17114800369),(1794,1720507014487425151),(1795,19647332235249631598346276),(1800,140203773452446),(1807,1071983719337189542),(1809,14295670937),(1814,4169459615445604016169),(1815,105014636109986),(1818,1148547113166889175),(1820,563016481458626613),(1829,10201260117),(1830,14363033752),(1836,1603350194001715241),(1840,3431499767861029085228),(1853,1612349146919657510),(1855,130857387475107),(1871,129758144225455),(1872,1720507014486941758),(1877,139104932602009),(1878,138554573144173),(1887,139650460450984),(1893,102265185853589),(1897,75264413970655471931343010),(1899,70730278001244872233148578),(1914,8191345281054807646370),(1924,25233924161),(1928,140204444229813),(1938,544994935116955704),(1941,118210789105823),(1942,1062978718233223341),(1948,986394981894971547),(1952,7859231816388424515733),(1953,13020446869),(1965,633892100386947408757582594206),(1974,1035933475935141951),(1980,1121513969188085945),(1985,1053947874444656703),(1989,105564391546937),(1990,8634112146777865838632),(1995,14094366420188542091358),(1997,12080586809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a408b873f00e5 0x20f444a8785028e 0x1adc0a18575013e 0x27e0308661007e) (w 0x220425f8531098d 0x27c5ae86a50182 0xf9c672888d00c2 0x168417f860b0fba)) (q (w 0x304428888f1052 0x2d74072888d0d4a 0x15bc4b28061013e 0x14bc62286668287) (w 0xbbc28a41478b56 0x11c4447814702bb 0x2d74352885110e6 0x222c04f888100c2))) (q (q (w 0x30ac43941478286 0x223c41488d90fb6 0x1a94428852f028e 0x27c440806116ba) (w 0x14520a1c1431116 0x239c41485ab0b96 0x2d74352888f10a2 0x27c0a1881100c2)) (q (w 0x26c0ae8850828f 0x51c2e9869d0662 0x214447388290a1a 0x1845ae86a5111e) (w 0x1860a18811013e 0x18204dc71f1195 0x1f9446d409f8322 0x2234060850d125e)))) (q (q (q (w 0x19920a1c67f16ba 0x24a43ee806d11a6 0x20a4548878b0f22 0x20440a1883d04b6) (w 0x2d74286888d0082 0xeb444585ab0cfe 0x2004070406d911e 0x38647d8407018a)) (q (w 0x222c1d680bf111d 0xf340c781c901c2 0x2fe33f8b5d0a1a 0x252c070cb0b019d) (w 0x222c00783ad111e 0x19fc5ae80610a1a 0x36542d2400f907a 0x3e03080bf001e))) (q (q (w 0x13d41a28cdd0f81 0x332c2038d0509ca 0x34a444785ab001e 0x2d7403086610a1a) (w 0x3e05f883d0cfe 0x14340308989013d 0xbd41a28086813f 0x2d7444a83cd107a)) (q (w 0x21e28680611312 0x21c2e980190abd 0x15bc3ea874711b6 0x193c33085a513ba) (w 0x8c3f2888f0076 0xf3441e809f1052 0x14344c4889516ba 0x1ac070401980c2))))) (q (q (q (q (w 0xec1e6883d0032 0x1434030898916ba 0x14344c48895001e 0x3bd459c400f80c2) (w 0x1e443ee821909ca 0x1b43588b711cb2 0x2044067883d04c2 0x3c44680610a1a)) (q (w 0x6601f88951052 0x18400c8b0b02d1 0x34a40304019801e 0x141c25f84c68047) (w 0x9cc2988023148e 0xbd4440800f111a 0x2d743538069107a 0x20a4030850d0032))) (q (q (w 0x6478880608033 0x1b6007806c80d3 0x2d72034c069112a 0x19fc2f388871082) (w 0xe444a40878a1a 0x404408888b010e 0xabc03486b10f1a 0x2234030850d0032)) (q (w 0x8043dc4019801e 0x646b98a8f0faa 0x2234447803f0a62 0x8c0368895001e) (w 0x8e21285928033 0x100401cc221027d 0x157c2ae83c9078a 0x2fea034c03f0c1a)))) (q (q (q (w 0x8fc52e406d8d82 0x31442a340878a5e 0x2fe6a7883c813f 0x2fc2070c5d30ab9) (w 0x87c036410183d2 0x250449489c90542 0x1e2c238847708f2 0x1b62cf8a910ec6)) (q (w 0x203443a81b50225 0x44e412887710f2 0x20f209fccb506dd 0x2fdc42841438ba2) (w 0xa2c3f28c7f028f 0x2254035883d1052 0x11ec00c803f079a 0x225419e8b9a82bb))) (q (q (w 0x31c4414885115a2 0x5744408e4b125a 0x11ec726415d90e6 0x204408a882882cb) (w 0x30246468851056a 0xec6b9816518e2 0x225208ac47b02ba 0x45608a815d9c06)) (q (w 0x244c64682791bb5 0xa1413382490166 0x34a4428833d0cb6 0x15cc08a8ad5112a) (w 0xcf463b81228167 0x1fe444a8d2910a2 0xacc408888b13c6 0xec440846b0cb6)))))) (q (q (q (q (q (w 0x2b54059882900d6 0x1fe2035c47b0ae6 0x25dc25b87eb125a 0x21cc00c84350fca) (w 0x11ec1e6888f0b56 0x404035803f112a 0x2ce0358661007e 0x8ec15989130ea9)) (q (w 0x1f743da8a4b1022 0x199442880c1050a 0x4043538e350cb6 0x223c2d5866116f6) (w 0x394034411580d6 0x22342988d8e80d3 0x1ac44785ab00d2 0x2cc6b9888108d6))) (q (q (w 0x85444a406988f6 0x223c08a801900d2 0x220423d8d7300d6 0x43444740698166) (w 0x22046b9846b00d6 0x1a4035c03b1116 0x15b4035406988f6 0x862034c47b00d2)) (q (w 0x2da035c0c114e6 0x2872018c03101a2 0x9840c340b3988a 0x924024849281a3) (w 0x45c3f28b3a821b 0x23ea08ac895058e 0x1adc44a806708b6 0x45e33085790caa)))) (q (q (q (w 0x1f9c091c74100e5 0x287409187da82cb 0x45441e8c0b09ca 0x214413381170032) (w 0x4560348863112a 0x1cc208bc2b7163d 0x239468a4123804a 0x5b615381730ca2)) (q (w 0x5ee0bc833904f9 0x2b3a061c3cb0185 0xb5c33b418188d2 0x16ec48d84510b2e) (w 0xd741ad802d0c12 0x124c1da8f40830f 0x4d413e418d891e 0x14bc2aa8526826b))) (q (q (w 0x646364870a831f 0x16a0c9c98b0ca1 0x2b5c5aa82cd02d6 0x1f1c3a4833305de) (w 0x1f3c36987c511c6 0x636697818c80b7 0x1e207cc19101f1 0x2d6203cc6a919ae)) (q (w 0x1e635480790946 0x1a8c15441918022 0x33544df816e833b 0x33545ac416f8d46) (w 0x1a840c38696833f 0x72456e41878bfa 0x35da0d4c67d0b2a 0xda0d6c48f074e))))) (q (q (q (q (w 0x9b2000c7030002 0x2b740c6403785fa 0x220423889b6831b 0x38b440841af80a6) (w 0x223c4288829111a 0x224c03488628363 0x224c03489d48367 0x7062a18af8836b)) (q (w 0x377c6f487a711f5 0x70e005803f18f2 0x37a4271892714fd 0x70c3188cd1080a) (w 0x7162308c788387 0x166c06285ff14b1 0x37fc318840305ba 0x1042062c8fb06aa))) (q (q (w 0xd3c42841c78d3e 0xff41d087d88397 0x1c720e8c8fb0386 0x22540fd87e512ee) (w 0x174c0e2859d06ba 0x224c0e8859b0b32 0xb74062825b0386 0x3a608780e883a3)) (q (w 0x1d045cb805100e5 0x71c44a86870fce 0x132c238887280a3 0x1394337859907de) (w 0x1f943a680e900a2 0x71c5ae88950d0e 0x220419881d10822 0xb54062825b0386)))) (q (q (q (w 0x2474295405185ba 0x166c1d184030956 0xb740288363038a 0xb7c0e180c511f6) (w 0x10cc212859680a3 0x16544708508818b 0x3160288cb3018a 0x31447d85330b35)) (q (w 0xb8c62140c5963a 0x7240058de9005a 0x1f4c010400b839a 0x3a62c988c107fa) (w 0x840e1c3b10fa5 0x72447d80e906da 0x32cc17540c5818a 0x2e7c32c40e98036))) (q (q (w 0x12ac04c80950776 0x124c1cf8be9095e 0x135407e4095891e 0x49a04cc39f0956) (w 0x25404c80fd8786 0x844708b1503f2 0x96c47d82e501d2 0xdb42c7858d0f6e)) (q (w 0x1a04ac0c500a2 0x23ec79688ed0746 0x1422003c1c905ca 0x72400f88fb11da) (w 0x14404a8007062e 0x23ec1d08f2c800f 0x254003848f0133 0xecc1fe80fc800f))))))) (q (q (q (q (q (q (w 0x1e47d80070042 0x1c04ac1c311f5 0x2b72074c873000f 0x1044232867115fa) (w 0x2e00588ec8387 0xb942cc893b0a65 0x1d406988ea838b 0x7ac25384cd0a6a)) (q (w 0x13643bc86f10e9a 0x1a0c3f387e514ea 0x174c44a84711126 0x66441540758772) (w 0x1834610888f0396 0xee427280750bfa 0x103c1d98127091e 0x7140e485910042))) (q (q (w 0x70c449800f01d2 0x1c2e980491a56 0x220404a825b0722 0x14406288fb0016) (w 0xecc04c802080eb 0x23ec04a8075092a 0xecc55b802080eb 0xb940ff8553091e)) (q (w 0x14447d80750b1e 0x29d40664075818a 0x224c272800f0a12 0x167400380c50ba6) (w 0x34bc65988e10866 0x3e028807505c6 0x2d7426786f30d05 0x139428481c7112a)))) (q (q (q (w 0x220400380c50ba6 0xfbc00580b1091e 0x3c2cc83a107fa 0x2f9a003c07505c6) (w 0x16641d080071966 0x1d402882e3001e 0x24079400791f6 0x159425580a9025e)) (q (w 0x3b4c2ae400b9376 0x3cc00480a9001f 0x2c013810f1e56 0x652005c3cd05be) (w 0x2d74268874d0fca 0xb9405884ab03e6 0x166c1f783a30016 0x96c63d84010222))) (q (q (w 0x1ab447088fd04c2 0x220434f88950cde 0x3a005c007079a 0xfca013c0ad078a) (w 0x218c428888b08d6 0x14644088951732 0x9c02883cf001d 0x1a7c12d8c7b079a)) (q (w 0x73447d800f8d5a 0x2e13080070016 0x115c30784ab0159 0x32346e6407588b2) (w 0x3cc00483c50ada 0xb405d82e5021e 0x23f447080ad0c22 0x1d42c7866f04c2))))) (q (q (q (q (w 0x96c34f86ad11f6 0x2600383cd18f6 0x44400488d500a1 0x96c63d858f00ea) (w 0xf3434f86ad11fa 0xac0074009800e 0x1c47d80090016 0xe54028400984c2)) (q (w 0x100c2cd82dd0017 0x31ec00383cd11f6 0xae29584aa801f 0x3c0158f2b0015) (w 0xf0c63d8007079a 0x38bc172400b91f6 0x387c005400f8072 0x2384073800f0b92))) (q (q (w 0x1c00481a3053a 0x2e47d826111fa 0xb746d28517004d 0x15941d1859b039a) (w 0x3c12d8c7b079a 0x68c14e88e101ce 0x98447e80070012 0x166a007c00b11f6)) (q (w 0x105c16e86310806 0x175448e402791f6 0x2b434b8aaf05ba 0xf34005800f004e) (w 0x1c14e825b18f6 0x872005c0090346 0x96c63d80ad1ef2 0xa742e18071079a)))) (q (q (q (w 0x163c172852501d6 0x240d180e711fa 0x3e003800b11c2 0xf34311811111a9) (w 0x59a013c58f000e 0x1494007802708b2 0x2c2c782e50456 0x68c07388fd18f6)) (q (w 0xe12004c8e10012 0x7cc42888110a5e 0x3e2a680ac8017 0x2abc34f85250d31) (w 0xf342868b5d004f 0xb9c005402b800e 0x31ec007869f0cee 0x24592825b1052))) (q (q (w 0x2da005c007079a 0x1b143828031006e 0x132c01a80ff073a 0x4ec39b874d099a) (w 0xfdc52d87e70fca 0x3e14389e70312 0x3c0048b2510a1 0x7cc44082c7112a)) (q (w 0x2740158007079a 0x16449084288063 0x2c018869f1116 0x2e0048007079a) (w 0xb1c428800f1051 0x22541e681f31102 0x2c14e81a30d3e 0x1c0048b2504b6)))))) (q (q (q (q (q (w 0x15bc6b8400b8056 0xaf40b5814b06de 0xb6c6a282870152 0x1cdc19e882900e6) (w 0x1fb436987e70e82 0xc644a885113ce 0x30cc1b782391021 0x223c3f686d30062)) (q (w 0x2254428833d13ce 0x19f40d182e70d3e 0xf34015800b09ca 0x2c9412d8c7b000e) (w 0x3e41b8400b8012 0x34fc27482871902 0x1b4c431882903c2 0x1f9c3f687370e82))) (q (q (w 0x374a015c851067a 0x1a14018c5d305b2 0x103c44a833d0056 0xb9c18c8df70d3e) (w 0x1394428867d0346 0x96c00383cd1102 0xc2015c009164a 0x2ecc09f40318632)) (q (w 0x1f9c3f687370da6 0x37dc20780310d0a 0x31ec447886305ce 0x20a414385130a22) (w 0x2204428833d04b6 0x245928007079a 0xd60c280b88063 0x11b44458ca511f6)))) (q (q (q (w 0xc433e829d1022 0x1c447882910a2 0x24592825b18f6 0x2252018c2610016) (w 0x9e2868031004e 0x172429283bb0d31 0x61470f40318d3e 0x1a0c65285d311f6)) (q (w 0xff45414037846e 0xe600488fb1bee 0x34ec23586b5086d 0x214a007c881001e) (w 0x11cc007850317f2 0x96c3a08895058e 0xd2007c3cd18f6 0x1f9c47d800f194a))) (q (q (w 0xe433e829d006e 0x245928c7b004e 0xc444a802b04c2 0x2002004c0070016) (w 0x2e0e68ca506d2 0x1e00380090365 0x2dec2b686b10379 0xf0434f80708013)) (q (w 0x1bc4a28072801f 0x1f9c3a081e1191a 0x30412d833d0d0a 0x224c4bf800718f6) (w 0x25fc428886300d2 0x225443180691126 0x9c0038042804f 0x31ec12d888f0f1e))))) (q (q (q (q (w 0x1f9c43180691126 0x1c060833d0d0a 0x1a44498c7b112a 0x1d8c404402b90c6) (w 0xac410885510ae 0xf34440846b000e 0x1a4449825b18f6 0x582013c02710c6)) (q (w 0x1c01386ad0622 0x1a44498c7b079a 0x91c439402790c6 0x224c00780268057) (w 0x1952007c86300d2 0x5940fd40278ade 0x1c63d80c100a6 0xf4013869f112a))) (q (q (w 0x21ca013c00f07be 0x1d04140803191e2 0x9cc38e87db0892 0x129a01ac0071126) (w 0x11c42b083b90062 0x1de4030856f10e6 0x1c7401a816b0fb6 0x224c003888104e6)) (q (w 0x1c02083df004e 0x9e6708d950636 0x228443c8381102d 0xae440802b105e) (w 0x1c06080270361 0x14c4378403184b6 0x21cc44687e708e2 0xc435388950d06)))) (q (q (q (w 0x6400380c11102 0xc65bd831b1126 0x2fb41d484e51dad 0x7c00d806b002a) (w 0x6ac44a84b104c2 0x642b68031007e 0x9c00780071126 0xaa007c31b04b6)) (q (w 0x14c18d825b004e 0x2142007c007001e 0x20440ab8441154e 0x224c12d8829004e) (w 0x79200ac00f18f6 0x2b444288895067a 0x55c144801504ca 0x96c01388291022))) (q (q (w 0x3c63d88930ace 0x96c59281b0801f 0x167463d80c1004e 0x1c00782731126) (w 0x1f945108850801f 0x3c55e88950ec2 0x1c1e6888108d6 0x1a4449829d141a)) (q (w 0x9e33f82e0802b 0x222c0348893002a 0x218c003888d001e 0x12424a80f5002b) (w 0x214414382ff0f86 0x5401e889304e6 0x2aa452c402b800e 0x3c01582b90063)))))))) (q (q (q (q (q (q (q (w 0x452015c015007a 0xac58586010b0a 0x27400a803d1126 0x284c0ea84ae802b) (w 0x312c610852311f6 0x23ec5098afa8057 0x3c0158a58806b 0x105c1b180348057)) (q (w 0xae00a802b1d56 0x54015825b0361 0x2694015c0070182 0xac63d81b2806b) (w 0xac3588034806f 0x3db42de8684806b 0x3c2c28895157a 0xd401b800704e6))) (q (q (w 0xe60158c7b1126 0x152406f81370265 0xe9c3338c9f0b0e 0x4343c789770f42) (w 0x1f9c3f28415091e 0x2744342821b09ca 0x2af419e8d1f1972 0x3c2c28895002a)) (q (w 0x224c01b800704e6 0x10601c802b18f6 0xe402081c110a9 0x161444a800f157a) (w 0xac63d889304e6 0xe601a8037000e 0x1f941418b8b1f2d 0x3e0c2a1828f0e7e)))) (q (q (q (w 0x2af42f3817310aa 0xdc63d889304e6 0x3c01c8f8d006a 0x1c0158585112a) (w 0x150c5e34041802a 0x224c01b8273157a 0x214c1478f6d18f6 0xe47c680350082)) (q (w 0xac2c28895001e 0x1f9200ac015000e 0xcf463d8ea1035e 0x222a015c007001e) (w 0x30405e4035801e 0x5f201bc00f000e 0x2204484847112e6 0xdc756805304b6))) (q (q (w 0x3c55e836b002a 0xde00380c1006a 0x167c43b802b05c1 0x1c7568037002a) (w 0x26c0dd402b911e 0x32403b8a510073 0x1e5c10283bd1a06 0x2f4c3d187b30e7e)) (q (w 0x20a437887610dd2 0x2af4163825b111a 0x223c01580c1001e 0x5a44408471006a) (w 0x544398007006e 0xdac70186ec8057 0xd60158007006a 0x1f5c4c882ff1051))))) (q (q (q (q (w 0x640038273067a 0xac00a8c7b1126 0xae015803502ba 0x1c353835504a9) (w 0x1c53d8015001e 0xde0158850806b 0x214415c8b0b0061 0xc6015800f0cc2)) (q (w 0xc444981a510a1 0x2af46cd402b8056 0x1f9c52987b108e2 0x22545ae83310d16) (w 0x9a420b80c11102 0x540038c7b00a6 0x1e01b802b001e 0xdc015800f0069))) (q (q (w 0x5400388930032 0x1cfa003c0371a52 0x223a007c8290066 0xad432d857313be) (w 0x20f44bb80331052 0x563fc8851000e 0x1c00a873f0449 0x1fe2015c8930a9a)) (q (w 0x159c2ac4031991a 0x1c41e8789111e 0x1d6c445892d1022 0x224c01880150056) (w 0xc5200ac7f910a2 0x1e0441e402b8446 0x2144414829b000e 0x204400a8c7b111e)))) (q (q (q (w 0x1a7c4b04031824a 0x223c44587f913ca 0x1fe4496801518f6 0xd60038ebe802b) (w 0x323400380150061 0x3ac09840158ff2 0x5fc79c811f09ba 0x384286855f078a)) (q (w 0x2a4c5fb88810ba6 0x1143a087e71926 0x22402f8361044e 0x214419b856f002a) (w 0x21cc44a8007107a 0xde11787e68063 0x31ec44780310906 0x214419b80150112))) (q (q (w 0x21cc44a8007107a 0x6401b81468063 0x20f444a80311126 0x21cc00a8089000e) (w 0x25dc67087ea8063 0x223c2d082270e7e 0x21cc00a8089000e 0x224c01880e5111a)) (q (w 0x28d4018856f15aa 0x16e2018c56f0062 0x49444588730a5e 0x220442880150522) (w 0xc4020c007007e 0x10c75088948087 0x49411387410fce 0x21cc00a8089000e)))))) (q (q (q (q (q (w 0x11665d80438062 0x20f4159800f00a9 0x224c0188873000e 0x3e022804318f6) (w 0x23246a0808b1b21 0x54428888f0b56 0xcc3ad873f050a 0x1c41e82b31052)) (q (w 0x2b5403388948063 0x1a443180310aea 0x2252018c00f000e 0x223c42888290732) (w 0xf450d873318f6 0x1c00780311126 0x9c00a80890566 0x3e57880311126))) (q (q (w 0x224c177812502b5 0x1964352869f111e 0x20441528007107a 0x9e00a8851001e) (w 0x54044873d0a51 0x8e439e888e8063 0x20a417481571c0e 0x3c40882a50062)) (q (w 0x9c44a8337002a 0xc6003883d10a2 0x1baa019cc7b0841 0x35c0b184390242) (w 0x272c525862b06e6 0x1fb452987b50da6 0x8e454987e70fd2 0x5c4019888f1732)))) (q (q (q (w 0x204415280311116 0x225419b8015001e 0x1c41e8851004e 0x5404480368063) (w 0xc6003803110e6 0x21cc00a8089045d 0x1eec7504037800e 0x214419b86250062)) (q (w 0x9c44a8007107a 0xc4019888e8063 0x31bc41e4027804e 0xdc3f38e03000e) (w 0x6663d88930032 0xafc63d805d1125 0x3c01380150112 0x4842da807c804f))) (q (q (w 0x8d41b8819b0be2 0x376c3be80831452 0x225419b80271116 0x224c17780191c06) (w 0xa94003883d18f6 0x54428800f1022 0x22400782ca8033 0xdca013c019002a)) (q (w 0x1b443ae812b0126 0x9c11287430e82 0x223c11c8015054a 0x3c40888510032) (w 0x222a013c007024a 0xcc434f8ca31bf6 0x239c703888d1126 0xba411c81571542))))) (q (q (q (q (w 0x11c4003883d1052 0x2044152803f1102 0x9c4398019111e 0x33c428800f002a) (w 0xc60078007107a 0x174c12c80651c99 0x2cd446d848316ba 0x224c3f38125112a)) (q (w 0x89c3a0875d0f12 0x54044802710e6 0x20f4428800f1022 0xc400c888f000e) (w 0x220423881828063 0x10434f802b007e 0x1d043ae87891126 0x540448873044e))) (q (q (w 0x20f4428800f1022 0x9c00c888f000e 0xa4257400f8062 0x566658d170786) (w 0x220200ccb6b0fdd 0x259c52c4027807e 0x2252014c00f1552 0xaec15c883d011e)) (q (w 0x34a40148007055e 0x263c449402b801e 0xcec0ab808d1bfe 0x20446ed88290ff2) (w 0x2204238888f1116 0xabc15d802b007e 0x3c69480290572 0xae41578ebe8053)))) (q (q (q (w 0xa45bd87bb0d4e 0x12a014c00f000e 0x13c1fa83f10372 0x339449a82f104de) (w 0x1e2c3c989290e76 0x204c44b81571522 0x20f444c87fb1056 0x3d0a015c0c1000e)) (q (w 0xf5c3e984951a86 0xa0403784af0786 0x29740b9879d0e8a 0xac55e80c10caa) (w 0x2dec55482850582 0x308478886a71486 0x3c694803f1102 0x3c4461080808063))) (q (q (w 0xd0c4674033801e 0x238c13f8e7b043e 0x11dc03789411252 0x1cb4257878b08f2) (w 0xcc1d383d71aee 0x20f401888150b3e 0xac55e80c10caa 0x2dec55482850582)) (q (w 0x3c4400386a71486 0x34a401f88811842 0x21c4174031801e 0x3040158031102e) (w 0xfc4408d290582 0x2dec5218f111842 0x3c3538aa9050a 0x2a446ff88768063))))))) (q (q (q (q (q (q (w 0x55c3e5808d1126 0x1fdc406887502e6 0xa14018882510f2 0x3c445548a4316f6) (w 0x1c41e86a71842 0x44a018c00f1a52 0x20f46ff8eab034a 0x7641898007001e)) (q (w 0xc444a800f1a52 0xae415785a48067 0x3c00380330f76 0x402019c031112a) (w 0xde0078b7b0d5a 0xd601a8397001d 0x34a401b831314b1 0xc4019800f006a))) (q (q (w 0xc4c06740298052 0x1c41e81b5034a 0x33a004c00f0012 0x20f40048b0b154a) (w 0x2dba004c00f000e 0x224c5ae806916d2 0x2254003883d18f6 0xc6004803b03e6)) (q (w 0x6d4019ceab1c99 0xc6004800f0062 0xc40148937001d 0x69a004c0290012) (w 0x34e4007403180d2 0x1c0188892806b 0x21a40368866800f 0x62018c80b1046)))) (q (q (q (w 0xc423581970ac6 0xac003816105ce 0x15e401f8881050a 0x15b455e86a7135e) (w 0x15cc00782c10182 0x2aa40148009006a 0x3c610800f0012 0xcc00340198012)) (q (w 0x15e400786a713e6 0x2400c80350ae6 0x3c0048f110052 0x260cf816e800f) (w 0x2242007c0071171 0x9cc38e4019800e 0xae0c888508053 0x19dc66d80231879))) (q (q (w 0xc62dd86a10bfa 0x3c419481f11ba5 0x347401881870bfa 0x8c4b540318d42) (w 0x16ec68e8a410062 0x2242011c5fd0d42 0xb2015c0070056 0x62005c00b13ee)) (q (w 0xe8405040318022 0x25c2cd80d10746 0xb434e81cd045a 0x17f4486803f123a) (w 0x18ec31c800b0416 0xc448681810c6e 0x20f2019c5fd007e 0x1c1be40359a16))))) (q (q (q (q (w 0x25dc1b28892806f 0x22441b58f090f8e 0xcc2ce80230056 0xc945d04033800e) (w 0x8840a2801f1b72 0x165401f8a051792 0x7e01980590bfa 0x2efc005832503bd)) (q (w 0x73c6528031121a 0xcc2fe803f003e 0x2141e3881a8017 0x7e2fe8b590d3a) (w 0xee00f80331d3d 0x3e2c328805b1079 0x1c1b58adb1122 0xac005801f0076))) (q (q (w 0x7c62a85fd0046 0x224a00fc0330bfa 0x5ec11e40338046 0xbbc149873106de) (w 0x16dc41e8125009a 0x1b4c4458033006a 0x1f143e7897711c6 0xfc4408f090f8e)) (q (w 0x7c00c818b06d6 0x7e312802b0016 0x29444ca84430bed 0x1d840bd8b8902ee) (w 0x1f1447187cd121e 0x13437187ad0ca2 0xc045ee85b50067 0x19fc2be82ff0606)))) (q (q (q (w 0xd64bb803f1102 0x20a42db8cc30065 0xd433484ed09d6 0x1c744d6867f0afa) (w 0xdac01f888112ee 0x1c1b580a51116 0x1894052889313ea 0x2c011802b06d6)) (q (w 0x7c12d80070032 0x1c162400b8062 0x8e00386b8803f 0x3da003c0071659) (w 0x13fc4d1402b8272 0xd635180628067 0x121201dc553093d 0x15c403d403d863e))) (q (q (w 0x1063378490807f 0x52017c02f16fd 0x13ec44040159c46 0x11627b88808087) (w 0x2202024c4fd1101 0x12f4204404b89ba 0x13e25e840c809b 0xf2028c4bd0a09)) (q (w 0x1a8c057403d8d46 0x156048824080a7 0x1662358c451905 0x37dc0c685c30351) (w 0x1b2a02dc03304c2 0x1d9c3b586c102ea 0x38444fd405d877e 0x17e037807f0502)))))) (q (q (q (q (q (w 0x25aa030cb890dc5 0x18e33b86750086 0x10e02480430041 0x204201cc20d0071) (w 0x181401f40498546 0x15dc129822900ae 0xc8c08b403f827a 0x1967cd801880af)) (q (w 0x94c4d386af00ad 0xfe01f811880af 0x4b2033c5e50281 0x1a61a585f302f2) (w 0x2b7424980ed0cf9 0xe9c79240218042 0x1b609a8b8880d7 0x225442881a11335))) (q (q (w 0x222c5a9888e80e3 0x540034073911a 0xe449a40079c46 0x98400d818c8073) (w 0x350c0c6401b972e 0x124c00d80ed062e 0x1d60c9883c8037 0x1de4458d9d1119)) (q (w 0x18bc319838311f5 0x8c2dd80210486 0x1f3448780770822 0x1c45d88d50ca2) (w 0x652010c0110066 0x22ec01089990a1a 0x8644a8019000e 0x12c7658d6917d1)))) (q (q (q (w 0x1142498021000e 0x143459d40238022 0x1c45d80211332 0x132452740238046) (w 0x19443e387490ec2 0x20a4109888b0a5e 0x143446a8851107a 0x22ec03a40459176)) (q (w 0x840088023008a 0x225400c8851000e 0x23ec1d880fc8043 0xcc1058027009e) (w 0x16c34681f68047 0x8401880230822 0x6dc64480048047 0x29c44787ab05d2))) (q (q (w 0x238c428883d111a 0x163e389ad0f8a 0x22ec018cdad1119 0x11dc0028650808b) (w 0x20a4013804508f2 0x30a002c54d1176 0x180c4e084311376 0x1401086a112fa)) (q (w 0x1c01180210022 0x74227804c800b 0x52473f8dd30b36 0x251200ec60d004e) (w 0x2b04008801d17c6 0x1400380230042 0x1be40458c68800b 0x1af40a688c9016a))))) (q (q (q (q (w 0x238c3698a4f08f2 0x1f3c3a487610a7a 0x19440a887c70f8a 0x4941748915175e) (w 0x11ec55e883d111a 0x22ec0108829004e 0x760118007000a 0x5dc0ed8b890e41)) (q (w 0x5ec29782cd1bca 0x49405382e90f92 0x1d24471883d1116 0x19443e387c5135a) (w 0x20a4013801d0afa 0x1c00288bb0042 0x1600c88510046 0x175c21d81090071))) (q (q (w 0x2b5a003ca4917be 0x349c1b8401d8526 0xf2c2b2402186e6 0x14dc62b85f48047) (w 0x1ee201cc95b11c6 0x1bbc0bb854f1712 0x1c0c29b8d0d04fa 0x256c47180391516)) (q (w 0x1e2c3998488808b 0x29c12d82da8097 0x1340b58022809b 0xa4c3e288e30022) (w 0x174c428833d1e12 0x1f144ad89f9112a 0x13644a88510216 0x1f144ad8a930a29)))) (q (q (q (w 0x13444a8b990216 0x222c19e895e809f 0x13402788bb111e 0x13600c8851112a) (w 0x6e4623870d0a91 0x38c69182ed0afe 0x1d743e78ae505a6 0x1d043a289a90e92)) (q (w 0x30ec1a3846f0e7e 0x1a0437a8103020e 0xa4c29885ed0bde 0x99c12d883d1336) (w 0x13e24d8863111a 0x41c3e288e303c1 0x126c2f685ef0dea 0x1f144ad885113f2))) (q (q (w 0x214402788bb0ca2 0x13e0088005111a 0x204202dc46b18c5 0x12ec69187f90476) (w 0x2144439886300b6 0x13c002888d0a1e 0x5542a2404f80e2 0x21440278c5c80b7)) (q (w 0x16a027c8511e12 0x225202dc5310b52 0x31ca027c019009e 0x1c64ad88e3069a) (w 0x1f1203ac00510c5 0x222c784806900e2 0x2e8c4288293067a 0x1400788950936))))))))) (q (q (q (q (q (q (q (w 0x1a600c804f009a 0x1f143b0852f0071 0x11ac784833d0f8e 0x15f4312885110c6) (w 0xe600c889500ca 0x214478480450f89 0x116163857d0c4a 0x114038c29310a1)) (q (w 0x145400c881d112a 0x13402780050072 0x11ac018403980d2 0x9c428829300ea) (w 0x239400e40318072 0x8c41e816b1e12 0x2144007860d04b6 0x7601c8031000a))) (q (q (w 0x4c60185231a2d 0x28c403782250562 0x1f14471825b107a 0x3c01b801d1e12) (w 0x1401c88510526 0x17c25740138032 0x238c297888b0796 0x19443e387c50ec2)) (q (w 0xdc007886308d6 0x22ec01c8027000a 0x12a002c0190026 0xab413840138f72) (w 0xea447d401d800a 0x6e00d80238a02 0x3812017c571005d 0x19443e2895b0036)))) (q (q (q (w 0x4400a8065005e 0x50c0118c0a805f 0xbc32887c512b6 0x8e008801500ca) (w 0xbe41e8b931115 0x6a011c023006d 0x1a00dc03704b6 0x1174522805b029e)) (q (w 0x6c1638811111a 0x1ed43e387a11352 0x19443e2895b0f9a 0x6e447802316a2) (w 0x5ac2e98e1f1995 0x2c3c6a388db10e6 0x256c3fc883d005e 0x1f1400d8ebf11c6))) (q (q (w 0x223c0118b510ca2 0x15541cd805c8037 0x14bc4e58761190a 0x34431823b1116) (w 0x243c3e380050936 0x256c41485410f9a 0x4432887c511c6 0x192006c25b0036)) (q (w 0x36006802384b6 0xc2c0f1801702a5 0x1bac5d780db0e9e 0x19842a081570156) (w 0x1f34368800506d6 0x1f144ad8d0f11c6 0x16b413a40178ca2 0x5c2f189b312ae))))) (q (q (q (q (w 0x204412d882902ae 0x224002836b0cc2 0x256c3e389ad058e 0x3400d86510f8a) (w 0x4dc003400d8046 0x20a430e8935148a 0x256c4468bcb08ba 0x1e843e687b50f8a)) (q (w 0xb1c32887c71352 0x223c12d800d00ca 0x236c24d8000800f 0x20f4008834d068a) (w 0x1f1c3e2895b11c6 0x6c04480650ca2 0x6c0028003000e 0x240084001912a))) (q (q (w 0x1732003c001000a 0xcc56681051682 0x2b8c35180110416 0x40028ae100a6) (w 0x23cc5da81ba8013 0x29440af87670e3e 0x87c0398a2d14ce 0x248c0638d7702b2)) (q (w 0x1ccc3d1845d111a 0x126c0ce87970f16 0x443b087b90de2 0x218c445846b0a5e) (w 0x40028829004e 0xaa4008400d80ca 0x3200bc0050d46 0x2004c009000e)))) (q (q (q (w 0x244474017802e 0x28c03584948013 0xd5c01d838d003e 0x17345ac867903f2) (w 0x1a8c1b6810512d6 0x2af441480090092 0x34029859d002e 0x440008005000e)) (q (w 0xd40204007911e 0x2600289471a66 0x2b8c5a484610d29 0xd5418f80ef16fa) (w 0xec1ab8359005a 0x34cc35189470556 0x1440028001000e 0x34cc01382ab0012))) (q (q (w 0x140008007007a 0x148c1ab8f5a8013 0xc7c351810516b2 0x251c6998add03f2) (w 0x4400380050002 0x3ac00e8036801b 0xf4013800d00a2 0x1400086a31a66)) (q (w 0x64000c0070012 0x269c0218a088013 0x12006c0630b8e 0x15c01f401780f2) (w 0x1400486af006e 0x2600280090b8a 0x3600286af0019 0x11ac0ab85310025)))))) (q (q (q (q (q (w 0x16ec58280be8027 0x20a44318013111a 0x1abc03280091022 0x440038017000a) (w 0x142e28007001a 0xda003c019000e 0x1400380098006 0x171400040078032)) (q (w 0x600c8007000a 0x147c36f8c47013d 0x14742c084a118d6 0x1f1c4d48977135a) (w 0x224a002c157104e 0x37448a40078002 0x2ca006c30714de 0x2042009c48708fe))) (q (q (w 0x3c11d8893000a 0x5e0008829006e 0x12842aa834d0a4d 0x243c4ad88e30b02) (w 0x1f1c3e687c512ee 0x14bc44988950ca2 0x3c44580790002 0x92200dc829002e)) (q (w 0x8ec445852f0026 0x3c01b80051022 0x16000889310a2 0x1444a8257004d) (w 0x6c428889305fe 0x19443180011052 0x29f444740058032 0x19400b400f89ce)))) (q (q (q (w 0x9c52c401390c6 0x1c0328001001e 0x1643180050026 0x232c03389b3153d) (w 0x62007c34d1a1e 0x46c0084005800a 0x204200bc88f0027 0xc1c279401b98d6)) (q (w 0x29c200dc6670036 0x3a00ec5b109d6 0x256c47185b311e6 0x1f343e289770f6a) (w 0x194400e84ed0f8e 0x5c414800714fa 0x16ac00d8a7c801f 0x26a4007800508f6))) (q (q (w 0x19443e389770b66 0x6e4148017000e 0x178c02a85410245 0x106454f862d0bca) (w 0x16cc2d58e390316 0x256c4718667060e 0x1f343e289770f6a 0x16ac53e86510f8e)) (q (w 0x3c003801b08f6 0x3e0028829002e 0x2c44584843d0bf1 0x18a200bc6e70f5a) (w 0x225200bc0170252 0x32c3f5400f801e 0x223c00582730052 0x3c32887c712ee))))) (q (q (q (q (w 0x55c573401b800e 0x62c00b401f9022 0x6fc3718765003e 0x16ac00e85b30ad6) (w 0x1ed447180071c72 0x1f343e289a912ee 0x11ec00d86510f8e 0x9c33f854d000a)) (q (w 0x3262007c00f1052 0x15541d58527110a 0x5e4bb89510a5e 0x1f1c00b82f907f1) (w 0x1f144ad87cd121e 0x79c2a240178ca2 0x29ba00dc5b70cce 0x94181873101b2))) (q (q (w 0x14bc2aa8211031e 0x162c3708020803b 0x1b4c00e80fb0682 0x26a44bb801b0f9e) (w 0x8443e383ab0a5e 0x1f144ad87cd121e 0x184730401d8ca2 0x199c20d815101be)) (q (w 0x16ac53e8b67131e 0x1f1c4bb85811352 0x222a00fc52f0ca2 0x15040c74021801e) (w 0x25dc00d88e3001a 0x256c3e3852f1352 0x19443e6890f0f8a 0x1c0108829112a)))) (q (q (q (w 0x224c0df888c801b 0x1423d86510f8e 0x4006800b1052 0x11ec00f888e801b) (w 0x224c0068829000a 0x16007888b0002 0x12000c001108d 0x99c002c01900ca)) (q (w 0x2124312801c801b 0x2b92000c001107e 0x199c20f84f301aa 0x25dc4a8874914de) (w 0x63a007c6510f8e 0x256c3e6890f069a 0x25dc4a887c511c6 0xbe444586510f8e))) (q (q (w 0x3e44a847b001e 0x3c44a80171115 0x6b2007c007107a 0x7653e85ab09ca) (w 0x2a4c2d1811d06dd 0x256c369895117ee 0x1f3c2c584ef12ee 0x194419a87c70f8a)) (q (w 0x1bd200fc86505de 0x3c0044021869a 0x1c0c0104009800a 0x256c4718b3518ae) (w 0x31b40c74021868a 0x1f142c5890f12b6 0x12740b687c70f9a 0x20fc41b80010ca2))))))) (q (q (q (q (w 0x5c01040018426 0x424d86510f8a 0x214a00bc0070012 0x3c0008017003e) (w 0x600380090426 0xb34167802b04f9 0x238c369801b1456 0x26a44bb8749190a)) (q (w 0x1f1c3e287cf0b16 0x14bc17780590ca2 0x227c437884910ba 0x24109800f0002) (w 0xc22000c011000e 0x26da004c00d0036 0x1b8c006c9a900da 0xe24198800905ee))) (q (q (w 0x25dc471866705ce 0x1f1427584ed1352 0x9c3288a710f8e 0xdac0058abd04e6) (w 0x94c15580010d52 0x1d5c40a400f800a 0xe4c23c84c30b12 0x1e844d482c90ec2)) (q (w 0x2417b86e3001a 0x26a44bb88e30cce 0x1f1c3e284eb09da 0x9c007865114e2) (w 0x40058abd04e6 0x13c2004c88b06d6 0x2432887c712ee 0x600380010016)))) (q (q (q (w 0x2641e8caf111d 0x25dc00480030009 0x1c00086510f8e 0x222c00e888e8017) (w 0x432887c71352 0x22000c00b006e 0x4003400994da 0x5400240018026)) (q (w 0x1400180370022 0x600380010012 0x2001c2990ff1 0x2954000400780e2) (w 0x600180008013 0x2400080470009 0x64002825b000e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,Z1889,Z2836⟩,⟨⟨Z513,(R (R Z4132 u48 48) u112 112),Z513,Z513⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2124,Z3231⟩,⟨(R u7 Z700 7),Z1496,Z2374,Z3441⟩,⟨Z931,Z1626,Z2707,Z3746⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4050,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2856⟩,⟨⟨Z564,Z4158,Z564,Z564⟩,Z1389,Z2181,Z3292⟩,⟨Z745,Z1522,Z2425,Z3521⟩,⟨Z985,(R u65 Z1673 65),Z2755,Z3803⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4085,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R Z1189 u8 8),(R u7 Z1976 7),Z2906⟩,⟨Z616,(R Z1423 u91 91),Z2280,Z3319⟩,⟨(R u65 Z824 65),Z1544,(R u50 Z2560 50),Z3575⟩,⟨Z1032,(R u100 Z1773 100),Z2787,Z3841⟩⟩,⟨⟨⟨Z460,Z4114,Z460,Z460⟩,(R u121 (R u89 Z1260 89) 121),(R u100 Z2038 100),Z3158⟩,⟨(R u70 Z661 70),Z1468,(R (R Z2327 u105 105) u125 125),Z3373⟩,⟨Z876,(R Z1582 u91 91),(R (R Z2644 u113 113) u123 123),Z3620⟩,⟨(R u6 Z1069 6),(R u100 Z1841 100),Z2813,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2840⟩,⟨⟨Z527,Z4139,Z527,Z527⟩,(R u27 Z1377 27),(R u44 Z2132 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z706 7),Z1502,(R Z2379 u112 112),Z3469⟩,⟨(R (R Z950 u67 67) u91 91),Z1635,(R Z2725 u61 61),Z3763⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4055 u48 48) u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z576 u108 108),Z4162,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1395,Z2214,Z3299⟩,⟨Z777,Z1528,(R Z2431 u112 112),Z3539⟩,⟨Z998,(R u50 Z1701 50),(R u50 Z2760 50),Z3816⟩⟩,⟨⟨⟨Z421,Z4089,Z421,Z421⟩,Z1194,(R u71 Z1991 71),Z2910⟩,⟨(R Z627 u69 69),Z1430,Z2289,Z3325⟩,⟨(R u89 (R u65 Z835 65) 89),Z1550,(R (R u50 Z2566 50) u58 58),Z3591⟩,⟨Z1039,(R u100 Z1778 100),(R Z2800 u114 114),Z3860⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4119,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1286,(R u57 Z2067 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z670 70),Z1482,Z2336,Z3380⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1586 u91 91),(R u100 Z2679 100),Z3645⟩,⟨(R u6 Z1076 6),(R (R u100 Z1849 100) u108 108),Z2818,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4040 u48 48) u112 112),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1127 7),(R u6 Z1909 6),Z2845⟩,⟨⟨(R u44 Z543 44),(R (R Z4144 u48 48) u112 112),(R u44 Z543 44),(R u44 Z543 44)⟩,(R u27 Z1381 27),(R (R Z2165 u105 105) u108 108),Z3247⟩,⟨(R u71 Z721 71),Z1511,Z2396,Z3495⟩,⟨Z962,Z1640,Z2742,Z3780⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4060,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,(R u70 Z1950 70),Z2892⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,Z1415,(R (R Z2221 u108 108) u123 123),Z3308⟩,⟨(R (R Z791 u72 72) u112 112),Z1534,(R u57 (R u50 Z2493 50) 57),Z3550⟩,⟨Z1002,(R u100 Z1721 100),Z2767,Z3827⟩⟩,⟨⟨⟨Z437,(R (R Z4094 u48 48) u112 112),Z437,Z437⟩,Z1204,(R u71 Z1999 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z638 6),(R (R Z1453 u25 25) u61 61),(R Z2302 u61 61),Z3335⟩,⟨(R u50 Z854 50),Z1562,(R (R Z2615 u52 52) u59 59),Z3602⟩,⟨(R Z1051 u69 69),Z1789,(R Z2805 u114 114),Z3866⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4123,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1294 u25 25) u58 58),(R u57 Z2076 57),Z3200⟩,⟨(R u70 Z679 70),Z1486,Z2348,Z3386⟩,⟨Z905,(R Z1610 u64 64),(R u100 Z2683 100),Z3670⟩,⟨(R u70 Z1091 70),Z1860,Z2823,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4045,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2850⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,(R u27 Z1385 27),(R (R Z2169 u108 108) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1517,Z2420,Z3512⟩,⟨(R Z977 u52 52),(R u1 Z1653 1),(R (R Z2751 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4079,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1181,(R u7 Z1965 7),Z2899⟩,⟨(R Z602 u5 5),Z1419,(R u44 Z2233 44),(R Z3315 u112 112)⟩,⟨(R u1 Z804 1),(R u27 Z1539 27),(R u57 Z2502 57),Z3568⟩,⟨Z1022,Z1746,Z2777,Z3833⟩⟩,⟨⟨⟨Z451,Z4099,Z451,Z451⟩,(R Z1214 u72 72),(R u71 Z2004 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z648 6),(R u89 Z1459 89),Z2317,Z3352⟩,⟨(R u50 Z863 50),Z1570,Z2626,Z3614⟩,⟨(R u6 Z1060 6),(R u100 Z1829 100),Z2809,Z3875⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4128,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u89 Z1303 89),(R u57 Z2083 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z691 7),Z1491,Z2362,Z3412⟩,⟨(R u27 Z916 27),Z1618,(R u100 Z2693 100),Z3719⟩,⟨(R u70 Z1099 70),(R Z1875 u5 5),Z2832,(R (R Z4024 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4031,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),Z1890,Z2837⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4134,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R u27 Z1347 27) u59 59),Z2126,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z701 7),Z1497,(R Z2376 u112 112),Z3443⟩,⟨Z937,Z1629,Z2713,Z3754⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4052,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2857⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1390,Z2185,Z3294⟩,⟨Z751,Z1523,Z2427,Z3522⟩,⟨Z993,(R u65 Z1679 65),Z2757,Z3805⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4086,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u7 Z1977 7),Z2907⟩,⟨Z619,(R Z1424 u91 91),Z2281,Z3320⟩,⟨(R u89 (R u65 Z826 65) 89),(R u27 Z1546 27),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3577⟩,⟨Z1034,(R u100 Z1774 100),Z2788,Z3854⟩⟩,⟨⟨⟨Z463,(R (R Z4115 u48 48) u112 112),Z463,Z463⟩,(R u121 (R u89 Z1261 89) 121),(R u100 Z2043 100),Z3178⟩,⟨(R u70 Z664 70),(R u89 Z1471 89),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨Z882,(R Z1583 u91 91),(R Z2645 u123 123),Z3633⟩,⟨(R u6 Z1071 6),(R (R u100 Z1846 100) u108 108),Z2814,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R Z1901 u69 69),Z2841⟩,⟨⟨Z528,(R (R Z4141 u48 48) u112 112),Z528,Z528⟩,(R u27 Z1378 27),(R Z2142 u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z714 71),Z1505,(R Z2381 u112 112),Z3472⟩,⟨Z951,Z1636,(R Z2726 u61 61),Z3775⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4057,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4163,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1412,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3301⟩,⟨(R (R Z787 u72 72) u112 112),Z1529,(R Z2432 u112 112),Z3545⟩,⟨Z999,(R u50 Z1710 50),(R u50 Z2764 50),Z3823⟩⟩,⟨⟨⟨Z424,Z4091,Z424,Z424⟩,Z1198,(R u71 Z1993 71),(R u57 Z2926 57)⟩,⟨(R Z628 u69 69),(R Z1449 u25 25),(R Z2297 u61 61),Z3328⟩,⟨Z845,(R u27 Z1552 27),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3593⟩,⟨Z1043,(R u100 Z1780 100),(R Z2801 u114 114),Z3861⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4120,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1291 u25 25) u58 58),(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z674 70),Z1483,Z2337,Z3382⟩,⟨Z898,Z1587,Z2680,Z3651⟩,⟨(R u6 Z1077 6),(R (R u100 Z1850 100) u108 108),Z2819,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4042,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2846⟩,⟨⟨(R u44 Z545 44),(R (R Z4145 u48 48) u112 112),(R u44 Z545 44),(R u44 Z545 44)⟩,(R u27 Z1382 27),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3257⟩,⟨(R u71 Z723 71),Z1512,Z2398,Z3505⟩,⟨(R Z973 u52 52),(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125),Z3783⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4061,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1172,(R u70 Z1951 70),Z2893⟩,⟨⟨Z583,Z4167,Z583,Z583⟩,Z1416,(R (R Z2222 u105 105) u123 123),(R Z3311 u112 112)⟩,⟨Z792,(R u27 Z1535 27),(R u57 (R u50 Z2496 50) 57),Z3563⟩,⟨Z1003,Z1724,Z2768,Z3828⟩⟩,⟨⟨⟨Z440,Z4096,Z440,Z440⟩,Z1207,(R u71 Z2000 71),Z3096⟩,⟨(R u6 Z641 6),(R (R Z1454 u25 25) u61 61),Z2304,Z3339⟩,⟨Z856,Z1563,(R (R Z2616 u52 52) u59 59),Z3603⟩,⟨(R Z1053 u69 69),(R Z1798 u67 67),Z2806,Z3868⟩⟩,⟨⟨⟨(R u27 Z484 27),(R (R Z4124 u48 48) u112 112),(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1295 u58 58),(R u57 Z2078 57),Z3204⟩,⟨Z682,Z1487,(R Z2351 u48 48),Z3388⟩,⟨(R u27 Z907 27),(R Z1612 u64 64),(R u100 Z2690 100),Z3689⟩,⟨(R u70 Z1093 70),Z1866,Z2824,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4046,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2853⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1386,Z2170,(R Z3262 u123 123)⟩,⟨(R u71 Z730 71),Z1518,Z2421,Z3515⟩,⟨Z979,(R u1 Z1655 1),(R (R Z2752 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4080,(R Z391 u25 25),(R Z391 u25 25)⟩,(R Z1184 u8 8),(R u7 Z1967 7),Z2900⟩,⟨Z609,Z1420,(R u44 Z2239 44),(R Z3316 u112 112)⟩,⟨(R u1 Z808 1),(R u27 Z1540 27),(R u57 Z2503 57),Z3570⟩,⟨(R Z1025 u5 5),Z1760,Z2781,Z3835⟩⟩,⟨⟨⟨Z454,Z4100,Z454,Z454⟩,(R u121 (R u89 Z1249 89) 121),Z2005,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z650 6),(R u89 Z1460 89),(R (R Z2323 u105 105) u125 125),Z3353⟩,⟨(R Z866 u2 2),Z1575,Z2639,Z3615⟩,⟨(R u6 Z1063 6),(R u100 Z1832 100),Z2810,Z3876⟩⟩,⟨⟨⟨Z501,Z4129,Z501,Z501⟩,(R Z1321 u122 122),Z2117,(R Z3208 u125 125)⟩,⟨(R u7 Z694 7),Z1492,Z2363,Z3415⟩,⟨(R Z921 u3 3),Z1620,(R Z2695 u114 114),Z3733⟩,⟨(R u70 Z1100 70),Z1883,Z2833,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4032,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),Z1892,Z2838⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4135,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1375,(R u44 Z2128 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z703 7),Z1499,(R Z2377 u112 112),Z3445⟩,⟨(R (R Z945 u67 67) u91 91),Z1633,(R Z2721 u61 61),Z3756⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4053,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1152 71),(R u70 Z1940 70),Z2859⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,Z1392,Z2188,Z3295⟩,⟨(R (R Z761 u8 8) u48 48),Z1525,(R Z2429 u112 112),Z3524⟩,⟨Z994,(R (R Z1687 u105 105) u113 113),(R u50 Z2758 50),Z3806⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4087,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1191,(R u7 Z1978 7),Z2908⟩,⟨Z622,(R Z1425 u91 91),Z2283,Z3321⟩,⟨(R u65 Z830 65),(R u27 Z1547 27),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3579⟩,⟨Z1035,(R u100 Z1775 100),Z2793,Z3858⟩⟩,⟨⟨⟨Z466,Z4117,Z466,Z466⟩,(R (R u89 Z1263 89) u91 91),(R u100 Z2049 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z667 70),(R Z1478 u125 125),Z2329,Z3376⟩,⟨(R (R Z894 u66 66) u114 114),Z1584,(R (R Z2646 u113 113) u123 123),Z3635⟩,⟨(R u6 Z1073 6),(R (R u100 Z1847 100) u108 108),Z2815,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4038,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),(R Z1902 u69 69),Z2843⟩,⟨⟨Z529,(R (R Z4142 u48 48) u112 112),Z529,Z529⟩,(R u27 Z1379 27),Z2161,Z3245⟩,⟨(R u71 Z717 71),Z1509,Z2382,Z3488⟩,⟨Z952,Z1637,Z2729,Z3776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4058,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1158,(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z578 u108 108),Z4164,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1413,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3303⟩,⟨(R (R Z789 u72 72) u112 112),Z1530,(R Z2433 u112 112),Z3546⟩,⟨Z1000,(R (R Z1715 u2 2) u36 36),(R u50 Z2765 50),Z3824⟩⟩,⟨⟨⟨Z431,Z4092,Z431,Z431⟩,Z1200,(R u71 Z1994 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨Z633,(R (R Z1450 u25 25) u61 61),(R Z2299 u61 61),Z3331⟩,⟨Z847,(R u27 Z1553 27),Z2594,Z3596⟩,⟨Z1045,Z1784,(R Z2802 u114 114),Z3862⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4121,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1292 u25 25) u58 58),(R u57 Z2072 57),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z676 70),Z1484,Z2339,Z3384⟩,⟨(R u27 Z900 27),Z1589,(R u100 Z2681 100),Z3663⟩,⟨(R u70 Z1086 70),(R (R u100 Z1851 100) u108 108),Z2820,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4043,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u6 Z1914 6),Z2847⟩,⟨⟨Z554,(R (R Z4146 u48 48) u112 112),Z554,Z554⟩,(R u27 Z1383 27),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1514,(R Z2404 u48 48),Z3508⟩,⟨(R Z975 u52 52),(R u1 Z1647 1),(R (R Z2748 u113 113) u125 125),Z3784⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4062,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,Z1952,Z2894⟩,⟨Z590,Z1417,(R u44 Z2226 44),(R Z3313 u112 112)⟩,⟨(R u1 Z795 1),Z1536,(R u57 (R u50 Z2497 50) 57),Z3564⟩,⟨Z1004,(R u100 Z1730 100),(R u50 Z2770 50),Z3829⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4097,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1212 u72 72),(R u71 Z2002 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z642 6),(R u89 Z1455 89),Z2306,Z3341⟩,⟨(R u50 Z858 50),Z1564,(R (R Z2618 u52 52) u59 59),Z3610⟩,⟨(R Z1056 u69 69),(R u100 Z1826 100),Z2807,Z3873⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4126,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u89 Z1298 89),(R u57 Z2080 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z686,Z1488,Z2360,Z3390⟩,⟨Z911,(R Z1613 u64 64),Z2691,Z3696⟩,⟨(R u70 Z1095 70),Z1869,Z2829,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4047,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2854⟩,⟨⟨Z559,Z4156,Z559,Z559⟩,Z1387,(R u44 Z2175 44),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z732 71),Z1519,Z2422,Z3517⟩,⟨Z980,(R u1 Z1659 1),Z2753,Z3792⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4082 u48 48) u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1186 u8 8),(R u7 Z1968 7),Z2902⟩,⟨Z610,Z1421,Z2276,Z3317⟩,⟨(R u1 Z811 1),(R u27 Z1541 27),(R u57 Z2505 57),Z3572⟩,⟨(R Z1027 u5 5),Z1763,Z2782,Z3837⟩⟩,⟨⟨⟨Z457,Z4101,Z457,Z457⟩,(R u121 (R u89 Z1251 89) 121),Z2011,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u6 Z651 6),(R u89 Z1465 89),(R (R Z2325 u105 105) u125 125),Z3355⟩,⟨Z872,Z1576,(R (R Z2641 u113 113) u123 123),Z3616⟩,⟨(R u6 Z1065 6),(R u100 Z1835 100),Z2811,Z3877⟩⟩,⟨⟨⟨Z504,Z4130,Z504,Z504⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u44 Z2119 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z695 7),Z1493,Z2365,Z3417⟩,⟨Z925,Z1622,Z2700,Z3735⟩,⟨(R u70 Z1102 70),Z1884,Z2834,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z1895,Z2839⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4138,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u27 Z1376 27),(R u44 Z2130 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z704 7),Z1500,(R Z2378 u112 112),Z3446⟩,⟨(R (R Z948 u67 67) u91 91),Z1634,(R Z2722 u61 61),Z3757⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4054,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4161,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1393,(R Z2196 u59 59),Z3297⟩,⟨Z771,Z1526,(R Z2430 u112 112),Z3525⟩,⟨Z995,Z1693,(R u50 Z2759 50),Z3810⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4088,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1193,(R u71 Z1988 71),Z2909⟩,⟨Z625,Z1428,Z2287,Z3323⟩,⟨(R u89 (R u65 Z832 65) 89),Z1549,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3589⟩,⟨Z1037,(R u100 Z1777 100),Z2794,Z3859⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4118,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R (R Z2061 u72 72) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),Z1481,Z2335,Z3378⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1585 u91 91),Z2678,Z3644⟩,⟨(R u6 Z1074 6),(R u100 Z1848 100),Z2817,Z3883⟩⟩⟩,⟨⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u7 Z1126 7),Z1905,Z2844⟩,⟨⟨(R u44 Z531 44),(R (R Z4143 u48 48) u112 112),(R u44 Z531 44),(R u44 Z531 44)⟩,(R u27 Z1380 27),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3246⟩,⟨(R u71 Z720 71),Z1510,Z2394,Z3491⟩,⟨Z953,Z1639,Z2730,Z3778⟩⟩,⟨⟨⟨Z368,Z4059,Z368,Z368⟩,Z1163,(R u70 Z1949 70),Z2890⟩,⟨⟨(R Z579 u108 108),Z4165,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1414,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3305⟩,⟨(R (R Z790 u72 72) u112 112),Z1533,(R u57 (R u50 Z2490 50) 57),Z3548⟩,⟨Z1001,(R u100 Z1720 100),(R u50 Z2766 50),Z3826⟩⟩,⟨⟨⟨Z433,Z4093,Z433,Z433⟩,Z1202,(R u71 Z1997 71),Z3052⟩,⟨(R u6 Z635 6),(R (R Z1451 u25 25) u61 61),(R Z2300 u61 61),Z3333⟩,⟨(R u50 Z849 50),Z1558,Z2607,Z3598⟩,⟨Z1048,Z1786,(R Z2804 u114 114),Z3864⟩⟩,⟨⟨⟨Z474,Z4122,Z474,Z474⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2074 57),Z3198⟩,⟨(R u70 Z677 70),Z1485,Z2346,Z3385⟩,⟨Z902,(R Z1609 u64 64),Z2682,Z3668⟩,⟨(R u70 Z1089 70),Z1852,Z2821,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4044,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1132,(R u6 Z1918 6),Z2849⟩,⟨⟨Z555,Z4153,Z555,Z555⟩,(R u27 Z1384 27),(R (R Z2168 u105 105) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z727 71),Z1516,Z2419,Z3509⟩,⟨(R Z976 u52 52),(R u1 Z1649 1),(R Z2750 u125 125),Z3786⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4077,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1178,(R u7 Z1962 7),Z2896⟩,⟨(R Z601 u5 5),Z1418,(R u44 Z2227 44),(R Z3314 u112 112)⟩,⟨(R u1 Z798 1),Z1538,(R u57 Z2499 57),Z3566⟩,⟨Z1019,(R (R Z1744 u66 66) u114 114),(R u50 Z2771 50),Z3830⟩⟩,⟨⟨⟨Z450,Z4098,Z450,Z450⟩,(R Z1213 u72 72),(R u71 Z2003 71),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z647 6),Z1456,Z2311,Z3351⟩,⟨(R u50 Z860 50),Z1569,(R (R Z2619 u52 52) u59 59),Z3613⟩,⟨Z1057,(R u100 Z1828 100),Z2808,Z3874⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4127,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u89 Z1301 89),(R u57 Z2081 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z688 7),Z1490,Z2361,Z3403⟩,⟨(R u27 Z913 27),Z1617,(R u100 Z2692 100),Z3710⟩,⟨(R u70 Z1097 70),(R Z1874 u5 5),Z2830,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2855⟩,⟨⟨Z561,Z4157,Z561,Z561⟩,Z1388,(R u44 Z2177 44),Z3291⟩,⟨Z735,Z1520,Z2424,Z3519⟩,⟨Z982,(R u65 Z1670 65),(R u50 Z2754 50),Z3801⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4084,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1187 u8 8),(R u7 Z1971 7),Z2903⟩,⟨Z613,(R Z1422 u91 91),Z2278,Z3318⟩,⟨(R u65 Z821 65),Z1543,(R u50 Z2548 50),Z3574⟩,⟨Z1031,(R (R Z1768 u3 3) u36 36),Z2783,Z3839⟩⟩,⟨⟨⟨Z459,Z4113,Z459,Z459⟩,(R u121 (R u89 Z1252 89) 121),(R (R (R Z2033 u8 8) u36 36) u48 48),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u6 Z653 6),(R u89 Z1466 89),(R Z2326 u125 125),Z3372⟩,⟨Z873,(R Z1581 u91 91),(R (R Z2642 u113 113) u123 123),Z3619⟩,⟨(R u6 Z1067 6),(R u100 Z1837 100),Z2812,Z3879⟩⟩,⟨⟨⟨Z507,Z4131,Z507,Z507⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u44 Z2121 44),Z3211⟩,⟨(R u7 Z697 7),Z1494,Z2372,Z3425⟩,⟨Z928,Z1623,Z2704,Z3739⟩,⟨(R u70 Z1103 70),Z1886,Z2835,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
