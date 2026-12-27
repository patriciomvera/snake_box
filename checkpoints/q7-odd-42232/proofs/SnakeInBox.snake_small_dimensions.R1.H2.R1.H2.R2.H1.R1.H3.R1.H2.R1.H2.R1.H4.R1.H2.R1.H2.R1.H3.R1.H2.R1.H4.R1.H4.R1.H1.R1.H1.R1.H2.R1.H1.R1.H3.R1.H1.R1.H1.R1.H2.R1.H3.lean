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
private def s2314683 : Store4 := (node (node (node (node (node (lf 286739) (lf 9445602264933595480224) (lf 140203907735783) (lf 2031736)) (node (lf 12684861595) (lf 15906611405) (lf 141304358969585) (lf 12684861595)) (node (lf 1400875) (lf 52233044189211) (lf 3408193) (lf 1400875)) (node (lf 1368215) (lf 130857454854310) (lf 3473791) (lf 1368215))) (node (node (lf 1695919) (lf 56630687899719) (lf 1657386792662171728) (lf 139654620758136)) (node (lf 12819112095) (lf 16040845519) (lf 3227907) (lf 12819112095)) (node (lf 12685025453) (lf 68725718605853) (lf 3440987) (lf 12685025453)) (node (lf 16711622825) (lf 1117020816129196200) (lf 117659019165736) (lf 16711622825))) (node (node (lf 14228357269) (lf 5436416069) (lf 17181909176) (lf 14228357269)) (node (lf 2886000675) (lf 6241820741) (lf 3211535) (lf 2886000675)) (node (lf 16040468655) (lf 69825364451359) (lf 3441003) (lf 16040468655)) (node (lf 1024061) (lf 7315742797) (lf 131954281152576) (lf 1024061))) (node (node (lf 828750302635262088) (lf 15772278987) (lf 210015244632158) (lf 828750302635262088)) (node (lf 15503532199) (lf 14899929238) (lf 3195179) (lf 15503532199)) (node (lf 106114751766697) (lf 843875) (lf 3424633) (lf 106114751766697)) (node (lf 8523341871) (lf 1135039063399415980) (lf 138552693194836) (lf 8523341871)))) (node (node (node (lf 11275534473) (lf 1663175) (lf 140203907735727) (lf 131956831289446)) (node (lf 14832378013) (lf 5302214727) (lf 141304224751809) (lf 14832378013)) (node (lf 129204361732267) (lf 12765570287955625001034) (lf 3195205) (lf 129204361732267)) (node (lf 4362543145) (lf 132506789404873) (lf 109961363914776) (lf 4362543145))) (node (node (lf 5570207763) (lf 15503794375) (lf 141303419347177) (lf 5570207763)) (node (lf 14966579355) (lf 132505178595529) (lf 3416479) (lf 14966579355)) (node (lf 8707709976289488486564) (lf 121510733455565) (lf 3514795) (lf 8707709976289488486564)) (node (lf 136902151184537) (lf 13355938164705535475754) (lf 128654135607336) (lf 136902151184537))) (node (node (lf 14429659287) (lf 128106595131529) (lf 208915598770268) (lf 14429659287)) (node (lf 303139) (lf 14765695172) (lf 3490067) (lf 303139)) (node (lf 16040452263) (lf 122610245099727) (lf 3408241) (lf 16040452263)) (node (lf 8389107741) (lf 7584194605) (lf 116561655005256) (lf 8389107741))) (node (node (lf 6107127827) (lf 6241755211) (lf 141304358887647) (lf 6107127827)) (node (lf 26940786663461) (lf 5839167561) (lf 3375413) (lf 26940786663461)) (node (lf 1080961229026328744) (lf 7315677221) (lf 3187075) (lf 1080961229026328744)) (node (lf 17114341567) (lf 62129856929895) (lf 128657222615126) (lf 17114341567)))) (node (node (node (lf 1417373) (lf 5704851525) (lf 140203773485263) (lf 131957099724906)) (node (lf 2214846491) (lf 14027448523) (lf 1157564759124410560) (lf 2214846491)) (node (lf 7315234859) (lf 121510733373595) (lf 3162443) (lf 7315234859)) (node (lf 8120639529) (lf 128108608430249) (lf 1245208) (lf 8120639529))) (node (node (lf 1677893651) (lf 14430101703) (lf 9445818464107209818288) (lf 1677893651)) (node (lf 1297054836638056472) (lf 6107603027) (lf 3383707) (lf 1297054836638056472)) (node (lf 7449485359) (lf 139103053766813) (lf 3457381) (lf 7449485359)) (node (lf 172627486801962) (lf 1071986469458493610) (lf 139649252048936) (lf 172627486801962))) (node (node (lf 3825410069) (lf 1044949476249747592) (lf 1711436585126035516) (lf 3825410069)) (node (lf 1376421) (lf 120960574849172) (lf 3195163) (lf 1376421)) (node (lf 35737416622121) (lf 140202699612319) (lf 3359091) (lf 35737416622121)) (node (lf 138551351550124) (lf 139104396091627) (lf 128656283091016) (lf 138551351550124))) (node (node (lf 2214830107) (lf 7315628109) (lf 140754603065566) (lf 2214830107)) (node (lf 10920724719606218129416) (lf 5839069209) (lf 3506485) (lf 10920724719606218129416)) (node (lf 169328549068820) (lf 195719646969892) (lf 3416479) (lf 169328549068820)) (node (lf 17114325151) (lf 62129856897071) (lf 139652339056726) (lf 17114325151)))) (node (node (node (lf 385055) (lf 14295867589) (lf 8855513644349823500462) (lf 136355548954736)) (node (lf 6375596059) (lf 14966972619) (lf 3162371) (lf 6375596059)) (node (lf 11879686315) (lf 120960977551514) (lf 3424597) (lf 11879686315)) (node (lf 12953526441) (lf 136904835670185) (lf 136349643374616) (lf 12953526441))) (node (node (lf 5704491029) (lf 1646665) (lf 25233924152) (lf 5704491029)) (node (lf 105563922088092) (lf 1744981) (lf 3260685) (lf 105563922088092)) (node (lf 4228243495) (lf 1135028616360984732) (lf 3424615) (lf 4228243495)) (node (lf 532541) (lf 7584194667) (lf 119859653066816) (lf 532541))) (node (node (lf 720660063086346376) (lf 1486237360290627659) (lf 140754468831420) (lf 720660063086346376)) (node (lf 1324083581899038754) (lf 52232641470535) (lf 3211559) (lf 1324083581899038754)) (node (lf 106114751783085) (lf 1004422578034032798) (lf 3539315) (lf 106114751783085)) (node (lf 4362592287) (lf 139104127639725) (lf 1736788) (lf 4362592287))) (node (node (lf 6241361941) (lf 14027432133) (lf 140203706269886) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 8120868889) (lf 3440955) (lf 6789194545579406164104)) (node (lf 1515671) (lf 1612345298024710182) (lf 3359103) (lf 1515671)) (node (lf 141300197744801) (lf 69826438324303) (lf 139652607492186) (lf 141300197744801))))) (node (node (node (node (lf 17314365458) (lf 9445602264933327044768) (lf 132507192058063) (lf 2064508)) (node (lf 14832345243) (lf 1695823) (lf 141304358969537) (lf 14832345243)) (node (lf 7181017131) (lf 51133398278171) (lf 3440961) (lf 7181017131)) (node (lf 12819161239) (lf 127558852591782) (lf 3539327) (lf 12819161239))) (node (node (lf 13825851550) (lf 1468220762757857351) (lf 1657386792662171696) (lf 139654889193596)) (node (lf 14966595743) (lf 1712209) (lf 3293443) (lf 14966595743)) (node (lf 12684992677) (lf 68725718556749) (lf 3277149) (lf 12684992677)) (node (lf 16711622809) (lf 1925227) (lf 119858042454056) (lf 16711622809))) (node (node (lf 47830433718291) (lf 128106595147973) (lf 16712007864) (lf 47830433718291)) (node (lf 6644129827) (lf 5704818709) (lf 3244303) (lf 6644129827)) (node (lf 12819226795) (lf 69825364418639) (lf 3457387) (lf 12819226795)) (node (lf 8389107757) (lf 7315742765) (lf 136352327729216) (lf 8389107757))) (node (node (lf 1269787) (lf 129207314800843) (lf 210015244632126) (lf 1269787)) (node (lf 15503581351) (lf 14430027926) (lf 3244331) (lf 15503581351)) (node (lf 132503030833321) (lf 876643) (lf 3449251) (lf 132503030833321)) (node (lf 8523341855) (lf 1080994218401956012) (lf 139652204838996) (lf 8523341855)))) (node (node (node (lf 13423018121) (lf 13557612740) (lf 140203773485287) (lf 136354877866086)) (node (lf 12684861589) (lf 6375989319) (lf 141304224686273) (lf 12684861589)) (node (lf 11678351531) (lf 12765570287955625000986) (lf 3342661) (lf 11678351531)) (node (lf 4362543129) (lf 132506789404841) (lf 116558433779736) (lf 4362543129))) (node (node (lf 5570256915) (lf 118211393167559) (lf 141303419314353) (lf 5570256915)) (node (lf 12819095703) (lf 114912791199944) (lf 3449251) (lf 12819095703)) (node (lf 1433647) (lf 139103053766869) (lf 3375461) (lf 1433647)) (node (lf 136901614182553) (lf 131407546245323) (lf 131952670539816) (lf 136901614182553))) (node (node (lf 14429708439) (lf 1044949476249747652) (lf 208915598770236) (lf 14429708439)) (node (lf 3020234789) (lf 120960574849172) (lf 3195157) (lf 3020234789)) (node (lf 16040583343) (lf 140202699612375) (lf 3441009) (lf 16040583343)) (node (lf 139101174472877) (lf 68727060930605) (lf 119860189937736) (lf 139101174472877))) (node (node (lf 10404368998033204142098) (lf 5436448837) (lf 141304358887615) (lf 10404368998033204142098)) (node (lf 31338833174565) (lf 8120885333) (lf 3391797) (lf 31338833174565)) (node (lf 1080969475564880044) (lf 7315431461) (lf 3219847) (lf 1080969475564880044)) (node (lf 140200686117039) (lf 69826572574827) (lf 131955757547606) (lf 140200686117039)))) (node (node (node (lf 1679517) (lf 5704884293) (lf 140203773485231) (lf 136355146301546)) (node (lf 4228128799) (lf 14027448519) (lf 1157564759124345024) (lf 4228128799)) (node (lf 7315267629) (lf 122060556427466) (lf 3195211) (lf 7315267629)) (node (lf 8120639513) (lf 136905372803273) (lf 126454038577176) (lf 8120639513))) (node (node (lf 5704425491) (lf 15503909063) (lf 811091) (lf 5704425491)) (node (lf 106113677910169) (lf 6107619411) (lf 3178765) (lf 106113677910169)) (node (lf 3154468903) (lf 139103053717709) (lf 3539301) (lf 3154468903)) (node (lf 172627486801946) (lf 129758144315562) (lf 109964048269376) (lf 172627486801946))) (node (node (lf 88520954929301) (lf 1044949476249731208) (lf 141304224653533) (lf 88520954929301)) (node (lf 1409189) (lf 120960574849172) (lf 3277083) (lf 1409189)) (node (lf 62126769446953) (lf 140202699579599) (lf 3391859) (lf 62126769446953)) (node (lf 138551351550108) (lf 132507057873101) (lf 131954818023496) (lf 138551351550108))) (node (node (lf 1946378261) (lf 14027432139) (lf 140754603065534) (lf 1946378261)) (node (lf 101716168335525) (lf 8120885273) (lf 3522869) (lf 101716168335525)) (node (lf 169328817504276) (lf 195720318058532) (lf 3441021) (lf 169328817504276)) (node (lf 1144019871287591070) (lf 69826572574799) (lf 1785946) (lf 1144019871287591070)))) (node (node (node (lf 148439304618014) (lf 117111747322053) (lf 9372026984762365821102) (lf 138554572243056)) (node (lf 6375858207) (lf 16040714443) (lf 3187075) (lf 6375858207)) (node (lf 11611234469) (lf 122060489179290) (lf 3359063) (lf 11611234469)) (node (lf 12953526425) (lf 1117024664621465800) (lf 105564391079976) (lf 12953526425))) (node (node (lf 10182981046451145187346) (lf 44535120453701) (lf 141303956185273) (lf 10182981046451145187346)) (node (lf 105563922088088) (lf 5704933445) (lf 3293453) (lf 105563922088088)) (node (lf 7449600047) (lf 1826911) (lf 3457383) (lf 7449600047)) (node (lf 8389140541) (lf 68727060930667) (lf 1572928) (lf 8389140541))) (node (node (lf 828750302635278484) (lf 1486246156383649867) (lf 140754468700348) (lf 828750302635278484)) (node (lf 1324114368627269666) (lf 12617996332616565440534) (lf 3227943) (lf 1324114368627269666)) (node (lf 132503030849709) (lf 1144036915530088606) (lf 3252619) (lf 132503030849709)) (node (lf 8523358271) (lf 139104396091597) (lf 126458065109076) (lf 8523358271))) (node (node (lf 6241624093) (lf 14832771277) (lf 141304359002361) (lf 6241624093)) (node (lf 8560081976655523119240) (lf 8120770585) (lf 3522875) (lf 8560081976655523119240)) (node (lf 12819308695) (lf 131407277777095) (lf 3383707) (lf 12819308695)) (node (lf 7121298999747529801888) (lf 69826438291535) (lf 1884262) (lf 7121298999747529801888))))) (node (node (node (node (lf 40134926082057) (lf 1630405) (lf 132507192058031) (lf 2080894)) (node (lf 10805813397) (lf 6376005711) (lf 141304358904001) (lf 10805813397)) (node (lf 7181000739) (lf 52232909905995) (lf 3522881) (lf 7181000739)) (node (lf 104465954029718) (lf 130857387475110) (lf 92369177608216) (lf 104465954029718))) (node (node (lf 1543675923) (lf 1468229558850879559) (lf 141303419363561) (lf 1543675923)) (node (lf 10671579287) (lf 62127843418185) (lf 3326211) (lf 10671579287)) (node (lf 15906218149) (lf 68725718556701) (lf 3318163) (lf 15906218149)) (node (lf 106115288604825) (lf 59930565173291) (lf 1376296) (lf 106115288604825))) (node (node (lf 10671562903) (lf 114912455614601) (lf 140754200363192) (lf 10671562903)) (node (lf 1351717) (lf 12544200348022960848916) (lf 3260687) (lf 1351717)) (node (lf 16040452267) (lf 69825364418591) (lf 3285391) (lf 16040452267)) (node (lf 4362575917) (lf 8389533805) (lf 138551351017536) (lf 4362575917))) (node (node (lf 6107144219) (lf 15772377291) (lf 210015244501054) (lf 6107144219)) (node (lf 126455515512999) (lf 122060220711062) (lf 3309867) (lf 126455515512999)) (node (lf 132504104607917) (lf 811043) (lf 3473785) (lf 132504104607917)) (node (lf 12953575599) (lf 1135039063399170220) (lf 1753174) (lf 12953575599)))) (node (node (node (lf 13423149193) (lf 1613893) (lf 131407411994831) (lf 138553901154406)) (node (lf 14832345237) (lf 7449731143) (lf 141303956250817) (lf 14832345237)) (node (lf 1417261) (lf 12765570287405265141786) (lf 3211591) (lf 1417261)) (node (lf 8120705081) (lf 136904835915977) (lf 117657945423896) (lf 8120705081))) (node (node (lf 10109185061857406386195) (lf 127007486189767) (lf 9445818464107210014896) (lf 10109185061857406386195)) (node (lf 14966579351) (lf 131955422773452) (lf 3482023) (lf 14966579351)) (node (lf 3288719399) (lf 121510733455517) (lf 3391845) (lf 3288719399)) (node (lf 4228358187) (lf 130857723322570) (lf 136350717116456) (lf 4228358187))) (node (node (lf 117658348617879) (lf 936859236700815496) (lf 208915598639164) (lf 117658348617879)) (node (lf 335909) (lf 14765695124) (lf 3277077) (lf 335909)) (node (lf 8781505959783715651750) (lf 122610245099679) (lf 3457393) (lf 8781505959783715651750)) (node (lf 139101174472861) (lf 8389501005) (lf 1638472) (lf 139101174472861))) (node (node (lf 10604478619) (lf 6241787981) (lf 141304358756543) (lf 10604478619)) (node (lf 10920724719606218145828) (lf 5839167513) (lf 3424565) (lf 10920724719606218145828)) (node (lf 169328817668132) (lf 195720318304324) (lf 3375485) (lf 169328817668132)) (node (lf 140200686117023) (lf 69826572574823) (lf 136353804124246) (lf 140200686117023)))) (node (node (node (lf 1679533) (lf 1459212463857270853) (lf 140203773452495) (lf 138554169589866)) (node (lf 6375612447) (lf 14966989007) (lf 1157564758855909568) (lf 6375612447)) (node (lf 4094009381) (lf 122060556427418) (lf 3178833) (lf 4094009381)) (node (lf 35737953443865) (lf 136905372803241) (lf 128653061865496) (lf 35737953443865))) (node (node (lf 1946361877) (lf 127008023109831) (lf 24831082578) (lf 1946361877)) (node (lf 106113677893785) (lf 5839151123) (lf 3195149) (lf 106113677893785)) (node (lf 4228243499) (lf 139103053717661) (lf 3359079) (lf 4228243499)) (node (lf 172627352436762) (lf 130857655943338) (lf 116561118134336) (lf 172627352436762))) (node (node (lf 84122774184073) (lf 1663051) (lf 141304224522429) (lf 84122774184073)) (node (lf 1368103) (lf 5839151175) (lf 3178785) (lf 1368103)) (node (lf 11215908654132681343016) (lf 140202699579551) (lf 3424627) (lf 11215908654132681343016)) (node (lf 138551150084252) (lf 132507057873069) (lf 138551887888456) (lf 138551150084252))) (node (node (lf 6241361947) (lf 14832738507) (lf 140754602934462) (lf 6241361947)) (node (lf 128104447402121) (lf 8120868937) (lf 3359035) (lf 128104447402121)) (node (lf 1387141674337337364) (lf 1612349146651181126) (lf 3473789) (lf 1387141674337337364)) (node (lf 11806208975238779568176) (lf 69826572574767) (lf 126458467762266) (lf 11806208975238779568176)))) (node (node (node (lf 1433759) (lf 116561924391109) (lf 9372026984762097385646) (lf 139654083887216)) (node (lf 10805829787) (lf 14966972615) (lf 3195139) (lf 10805829787)) (node (lf 12684992683) (lf 1810525) (lf 3359067) (lf 12684992683)) (node (lf 16711688377) (lf 1117024664621465768) (lf 109962437656616) (lf 16711688377))) (node (node (lf 117108525703317) (lf 4899528773) (lf 17181909224) (lf 117108525703317)) (node (lf 2617548835) (lf 51132995624981) (lf 3326221) (lf 2617548835)) (node (lf 11879702695) (lf 69825364451415) (lf 3359083) (lf 11879702695)) (node (lf 499757) (lf 62129722712141) (lf 126456722931776) (lf 499757))) (node (node (lf 828746454143238280) (lf 129207314784459) (lf 139104060407996) (lf 828746454143238280)) (node (lf 11745435815) (lf 122609976533143) (lf 3309863) (lf 11745435815)) (node (lf 106114751783081) (lf 1144036915530023070) (lf 3375481) (lf 106114751783081)) (node (lf 69823350956079) (lf 139104396091565) (lf 128657088397396) (lf 69823350956079))) (node (node (lf 10805813403) (lf 14832738501) (lf 141304359002353) (lf 10805813403)) (node (lf 8560118009301034123400) (lf 1794139) (lf 3350935) (lf 8560118009301034123400)) (node (lf 1564839) (lf 131407277777063) (lf 3408255) (lf 1564839)) (node (lf 9445602264933595545776) (lf 132507192090855) (lf 1917034) (lf 9445602264933595545776))))) (node (node (node (node (lf 110512261243017) (lf 1663173) (lf 140203907735759) (lf 128658296356966)) (node (lf 12684894365) (lf 7449747535) (lf 141304224751857) (lf 12684894365)) (node (lf 10994736874783114616866) (lf 52232909905947) (lf 3547567) (lf 10994736874783114616866)) (node (lf 1515577) (lf 136905372803303) (lf 105563317338136) (lf 1515577))) (node (node (lf 1812111379) (lf 14430052551) (lf 141303419363537) (lf 1812111379)) (node (lf 12819095707) (lf 1513254010252525640) (lf 3350935) (lf 12819095707)) (node (lf 15906349229) (lf 12839352759550854397980) (lf 3342687) (lf 15906349229)) (node (lf 136902151184553) (lf 13355938164705535475786) (lf 126455112319016) (lf 136902151184553))) (node (node (lf 118208171548823) (lf 128107132035269) (lf 2072701) (lf 118208171548823)) (node (lf 2751766563) (lf 121510330671253) (lf 3326223) (lf 2751766563)) (node (lf 12819226791) (lf 12913148743045081579550) (lf 3375473) (lf 12819226791)) (node (lf 8389140541) (lf 7584194637) (lf 139650862661696) (lf 8389140541))) (node (node (lf 6107160603) (lf 5167996997) (lf 1720444884026638398) (lf 6107160603)) (node (lf 1384489) (lf 122060220711062) (lf 3211569) (lf 1384489)) (node (lf 132504104607913) (lf 7181492323) (lf 3539321) (lf 132504104607913)) (node (lf 12953575583) (lf 1957999) (lf 126458199326806) (lf 12953575583)))) (node (node (node (lf 147339658756124) (lf 5167980613) (lf 131407411994799) (lf 139653412798566)) (node (lf 14832607389) (lf 7449862223) (lf 1157564759124410608) (lf 14832607389)) (node (lf 3020251173) (lf 122610379350219) (lf 3227975) (lf 3020251173)) (node (lf 3825541145) (lf 136904835915945) (lf 119856968712216) (lf 3825541145))) (node (node (lf 1220629) (lf 127008023060679) (lf 8892402629997261095088) (lf 1220629)) (node (lf 14966841503) (lf 5839167571) (lf 3547567) (lf 14966841503)) (node (lf 4228259887) (lf 139103053766861) (lf 3424613) (lf 4228259887)) (node (lf 4228358171) (lf 130857723322538) (lf 138549740404776) (lf 4228358171))) (node (node (lf 1253401) (lf 1044945627757707400) (lf 1711436585126035516) (lf 1253401)) (node (lf 368677) (lf 14295793812) (lf 3162395) (lf 368677)) (node (lf 1450033) (lf 140202699612367) (lf 3482023) (lf 1450033)) (node (lf 105565801250972) (lf 8389500973) (lf 126457259802696) (lf 105565801250972))) (node (node (lf 1286173) (lf 6241755205) (lf 140203773386943) (lf 1286173)) (node (lf 10920724715757726105608) (lf 8120885321) (lf 3473717) (lf 10920724715757726105608)) (node (lf 169328817668116) (lf 195720318304292) (lf 3391869) (lf 169328817668116)) (node (lf 17114325167) (lf 62129856897103) (lf 138552827412566) (lf 17114325167)))) (node (node (node (lf 13691617436) (lf 14295834821) (lf 140203773452463) (lf 139653681234026)) (node (lf 4228112411) (lf 16040730831) (lf 1157563659344281792) (lf 4228112411)) (node (lf 7315234853) (lf 999920078253801626) (lf 3342673) (lf 7315234853)) (node (lf 66524816023593) (lf 132506789159081) (lf 131951596797976) (lf 66524816023593))) (node (node (lf 5704458261) (lf 1035945575865450695) (lf 2039929) (lf 5704458261)) (node (lf 88521290514584) (lf 6107586579) (lf 3244301) (lf 88521290514584)) (node (lf 7449468971) (lf 1135028616763637916) (lf 3408231) (lf 7449468971)) (node (lf 1548349) (lf 1941613) (lf 117660629778496) (lf 1548349))) (node (node (lf 101715094446217) (lf 58829979623499) (lf 140754468831452) (lf 101715094446217)) (node (lf 56628003266595) (lf 6376054855) (lf 3277089) (lf 56628003266595)) (node (lf 97318524526761) (lf 1144036915530088654) (lf 3473779) (lf 97318524526761)) (node (lf 1564735) (lf 139104127639757) (lf 139651399532616) (lf 1564735))) (node (node (lf 6241394717) (lf 15906480331) (lf 1153061708313116862) (lf 6241394717)) (node (lf 128105521225897) (lf 5704851481) (lf 3391803) (lf 128105521225897)) (node (lf 1515687) (lf 1612349146651181094) (lf 3539325) (lf 1515687)) (node (lf 11806208975238779568160) (lf 69826438324327) (lf 131956025983066) (lf 11806208975238779568160)))) (node (node (node (lf 1695903) (lf 1630279) (lf 1974385) (lf 138555109113976)) (node (lf 10805829783) (lf 16040714439) (lf 3219847) (lf 10805829783)) (node (lf 15906218155) (lf 68725718605909) (lf 3391835) (lf 15906218155)) (node (lf 12416524441) (lf 1080992019110232232) (lf 116559507521576) (lf 12416524441))) (node (node (lf 10470228117) (lf 5436416071) (lf 140754200363192) (lf 10470228117)) (node (lf 2885984291) (lf 46734814781461) (lf 3162383) (lf 2885984291)) (node (lf 12819243183) (lf 69825364451407) (lf 3391851) (lf 12819243183)) (node (lf 499741) (lf 8389501035) (lf 128655746220096) (lf 499741))) (node (node (lf 828750302635278472) (lf 14698537163) (lf 2089087) (lf 828750302635278472)) (node (lf 127005338443943) (lf 14899929286) (lf 3457321) (lf 127005338443943)) (node (lf 132503030849705) (lf 1144036915261587614) (lf 3408249) (lf 132503030849705)) (node (lf 69823350956063) (lf 1135039063399416012) (lf 131955623329876) (lf 69823350956063))) (node (node (lf 10537361557) (lf 15906480325) (lf 141304359002305) (lf 10537361557)) (node (lf 8560118009301034107016) (lf 52233044189259) (lf 3375425) (lf 8560118009301034107016)) (node (lf 1564823) (lf 130857454854342) (lf 3441023) (lf 1564823)) (node (lf 9445602264933595545760) (lf 140203907735787) (lf 1966192) (lf 9445602264933595545760))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1764312c2eb0bc9 0xbbc2e646278c02 0x3841c146298bca 0x18b602482e28c57) (w 0x1572317c2070759 0x10d421c85510af6 0x18ce25585728c63 0x130400d46358892)) (q (w 0x18e611782de8c6f 0xf1431dc1c70895 0x18fe1a783128c7b 0xf5c00b464184c6) (w 0x15a4259464387b2 0x1916001800f0932 0xa323c2650765 0xfa41bb44998932))) (q (q (w 0x3c24f84b48c93 0x11d2325c4c1096b 0xcbc00b464d88f6 0x194616f86268c9f) (w 0x14ea298c4ad0a61 0xdc2c8453b8a9e 0x19562b8855e8ca7 0x11f423846578a5a)) (q (w 0x9dc22b4659880e 0x196e1f485fa84ef 0x8a32ec48108e1 0x15ec29e465f8296) (w 0xefc1d346618ada 0x100c011466386c6 0xd8c1dc83a88ccb 0x199e14f865e8753)))) (q (q (q (w 0x127e24f849d0005 0xdba13bc27504ed 0x8441b8466986c2 0x19b62bd85348cd7) (w 0xb8a337c1c102d9 0x19542754671845e 0x143e2ad850e8cab 0x1102339c22f0705)) (q (w 0x11fc22b4675833a 0x13d625884f48cef 0x156c26d46798362 0x19ee1b0837089b7) (w 0x152a33ec34b05cd 0x157233fc5610ac6 0x15ec2bc46818cda 0x118c342c55d0d07))) (q (q (w 0x1a2629884ee8d0f 0x1224220468b86e2 0x15c427581708d1b 0x5a348c55f0d1f) (w 0x102401146938396 0x13ce25784f28d2b 0xb9a34bc2650635 0x15c42b74699869a)) (q (w 0x1a7619984568d37 0x1a7e1c781a7087d 0x1a861a482630635 0x10d4274857b0aa1) (w 0x12b625684de8d47 0x108a26fc1bb0899 0x1a962bc84b10a8e 0x1a9e258857908c9))))) (q (q (q (q (w 0x13a2342c68508c9 0xf1433446a78d4e 0x13042b584d08d53 0x118a260c01b00d6) (w 0x10e2268c465051e 0x10e2355c4ab0ac2 0x1ab62bc84b10aba 0x1192267c569099d)) (q (w 0x12ac2b046af8d5a 0x1ace1c9843c8d63 0x1a1e21c83ed0d0d 0x14b235ac3dd002d) (w 0x1ab423046b78ae2 0x1ae62b884ea8d5b 0x1182348c6910871 0x1ae42804287850e))) (q (q (w 0x1af610f83748d77 0x8a35fc3870879 0x8bc1bf46c1828e 0x1b1620a84708d87) (w 0xdda1c0c0e10701 0xde2363c36107da 0xd841ba46c986c2 0x13b2366c3ed0d97)) (q (w 0xf6c35a46cf8c66 0x1b46341852a8d6b 0x6ca369c3fb08c1 0x129c26346d58382) (w 0x131e29384a78036 0x112a142c285050d 0x8841ba4287878a 0xe5424946d786ce)))) (q (q (q (w 0x1b6e336852a8db3 0x197228dc57b0a35 0x1a0c2b6465d87fe 0x1b7e0c384408dbb) (w 0xfb4258857908cd 0x157c21c44678a56 0x1992275c4eb0952 0x7a423a4405880a)) (q (w 0xe9c18284348af3 0x15b4258853d0aa2 0xcc43274305889e 0x115c22c81cb089f) (w 0x5c0e6845a8a7b 0x14f41ee83db089e 0x193e0e6869287bb 0x664332c0e101f9))) (q (q (w 0x116419a86b48d27 0xf6c34e46e188b6 0xf6e24586e10c9e 0x7460e9801103a1) (w 0xdba0e9c5690a21 0x95c32245118d12 0xc2c184806500d2 0x14ba081c103020a)) (q (w 0x5ba082c36d0c6a 0xefc2244257806e 0x126624d84988d3b 0x158224dc21106d9) (w 0x12cc00745618c6a 0x6340dc816c8967 0x1b8e01a816e8c6b 0x1272325c64b0035)))))) (q (q (q (q (q (w 0x127600184d90ad6 0xd8c372c3b906d9 0x1ba61df844a8dcf 0x14ba375c3f706ed) (w 0x3a421146338c66 0x1bb631986e881d3 0x1412377c3f706e9 0x11f422b44af895e)) (q (w 0x1bc623e84588a0b 0xdba379c36306dd 0x12a62af84a90a5a 0x1182296c3e708e1) (w 0xf9c1ba46f587d6 0x1be60a984228def 0x93237dc0cd02e1 0x154421a46fd843e))) (q (q (w 0x6e40d945518962 0x1c06024805e8dff 0x1c0e024819b00bd 0x15fc382c5630a71) (w 0x1c2601b81708e0f 0x1182385c3b706d9 0x12ae29c84ab0afe 0xb3a29cc0cd0cd1)) (q (w 0x1bda386c02f041a 0xd9c1ba46f7843e 0x3340b6470f87d2 0x1240d1805e8e23) (w 0x1aae35585728e27 0x151a36ec6dd08c1 0xf142b047158af6 0x15b422445618872)))) (q (q (q (w 0x10e2258c5350962 0x7042264717831a 0x1c6e1e284508e33 0x189a355c6ab09bd) (w 0x11fc2bc471d8656 0x130e261801a8e3f 0x1b2a390c3b90de5 0x76c23146cb8442)) (q (w 0x15362a7854c8e47 0x11c2392c4ab0d99 0x7ea393c47d0802 0xf1424d4729834a) (w 0x12c4366449b86c2 0x123435f44b1878a 0x1cae24184408d9b 0x1462297c5630a5d))) (q (q (w 0x11ec23845198ac6 0x1cbe06286688e5b 0xdb2398c08b0d69 0x5b236dc3750db6) (w 0x15a425f47338d12 0xd841b18606897f 0x33439985388ad3 0x7c41aa84748e67)) (q (w 0x7ac01147358046 0x1ce60f780228e6f 0xb8239dc3550045 0x120435f473d8156) (w 0x154e2a984348e7f 0x16fa3a0c4810879 0xccc00b47438376 0x76c0fa4745866a))))) (q (q (q (q (w 0x16942ff860502a6 0x2ac05782e08e8f 0x20413b80168e93 0x116c18a8313024e) (w 0x441f1474b8656 0x541f0474d8026 0x1a6c2a443df87be 0xdda1f0c4230896)) (q (w 0x984105474f86c2 0x14d638a853484c3 0x110a1f0c3c507c1 0xfdc23047158732) (w 0x1d4e003805e8ea3 0x1112284c56b0a11 0xe542224755871e 0x1d661dd844a8eaf))) (q (q (w 0x15be2b8856f050d 0x12ee00785250975 0x5ba3adc07902dd 0x6a3aec0350392) (w 0xf5400b44bf897e 0x15c429f43d387a6 0x13b229fc55f07ab 0x1d7e0b684ed8ac6)) (q (w 0x150a3b0c00700c1 0xe3c22145438a9e 0x1d8e11d84208a9f 0xc4a3b2c2350709) (w 0x46c069476784c6 0x1dae0d587528ed3 0xf7236bc3e90dad 0xd8436d43dd8916)))) (q (q (q (w 0x128625080028db7 0xa251c4a30005 0x12e40074003894a 0x12de25b800e894b) (w 0x6a007c4bd001d 0x1324016401b898a 0x12e62ab8434805b 0x10d225ec5550869)) (q (w 0x14a401644358ab2 0x131628384fa805b 0x13da264c57b0a39 0x15c428f44f78ae2) (w 0x141e2b8855289f7 0x132a25ec5630979 0x15ac27044cb8ad6 0x144e2b5851289c3))) (q (q (w 0x1292250c55b0941 0x151400d44a58a8a 0x128e29284a28037 0x3a001c4fd0005) (w 0x47c1da400f89fa 0x99410544fd875a 0x147e0c487108a3b 0x5a292c38d0885)) (q (w 0x14a6187832d09fa 0x151616782cd04fa 0xf922a9c0cd0cdd 0x1b22aac3ad09fa) (w 0x1b3c22545578026 0x7041e285530ab3 0x81c10c85548ab7 0x14a619485288ac7))))))) (q (q (q (q (q (q (w 0x236167808d0591 0x15ae04683370591 0xbce2f282f30b21 0x18022b8c65b0bf9) (w 0x85c126457b85e6 0x173417d85908cb7 0x132388c60105f7 0x7c1ab404d815a)) (q (w 0x741af435786b6 0xb8a1adc2a1083a 0x74056841d06f6 0x1db61ab82a106ba) (w 0x1dbe1e283bf0c21 0xdb23b8c36306d9 0x1dd62b48773877e 0x1b23bbc7710c2d))) (q (q (w 0xfa41d347798152 0x1ddc1df86168ef7 0x1bae1b386ea8eef 0x1df61da84fd0215) (w 0xeb214cc0210532 0xa74128477f87a6 0xd4c39d4781852a 0x1e1610282e28f07)) (q (w 0x4241d84787859e 0x17cc19e85e48763 0x6e428f47898c0a 0x6340c8859a8a3f) (w 0x76c353851e8f17 0x1bee01b86fa8d4f 0x11023c6c5070af9 0x734321478f8352)))) (q (q (q (w 0x11023c8c45708b6 0xbb42c887938346 0x189c3cac5d90bca 0x190c32784588f2f) (w 0x1e4419a83330f33 0x1e6e1c385fa866b 0x17ea3cec38d0879 0x1bd41fb85ff0d7e)) (q (w 0xd8c283857d08c2 0x1a9c2dd83350bfa 0x161a3cfc6050b4a 0x161e220819d0346) (w 0x1e7e30182b30f3d 0x168c35386750b71 0x16da2fcc79f0bf2 0x17c42d086a70cea))) (q (q (w 0x141a2fcc7890bf2 0xcd42af85fd06c6 0xacc0c885bb0872 0x16942f986010d4e) (w 0x10e23cfc7890c0a 0x78432547a18322 0xf0425a464b83c6 0xd8c1fc836f0c6e)) (q (w 0x6fc0de81e303c2 0x5b423284610bd2 0x1adc35c8683066a 0x1a9c2af855d0b6e) (w 0x16840c887a1019a 0x1e243cf85ed0be2 0xf063cb85f90c06 0x7d21fcc57d08c1))))) (q (q (q (q (w 0x160a2fcc1530312 0xba42e64797895e 0x40c0d8479f8bb2 0x12ca081c4f90a42) (w 0x6e43a341d383a6 0x32c0b645218b76 0x54c0fa47a3837a 0x1e9e0dc816e8f4b)) (q (w 0x5c23d4c04905c1 0x1adc35c83710e1a 0x1eb63c584388f57 0x1abe0ed81970d5d) (w 0x1e6a3d7c2b70941 0x6e4231874707ee 0x16ea3cdc60503b6 0x14042be879b033a))) (q (q (w 0x169406683630f56 0xf441d7479b830e 0x118c3a3810107ce 0x13d434185010362) (w 0x147c0dc84e90d72 0x17f419a85bb03b6 0x110421e81870f36 0x1eaa3cdc5a50c0a)) (q (w 0x16ec19a85fd06c6 0x10e42af86b90a3e 0x3343cd86010322 0x3923cdc6030b4a) (w 0x8cc118835d003a 0xdc23d5c2e305c2 0xafe0b88433057e 0x17fa3d8c1910f45)))) (q (q (q (w 0x16423d9c5fb07da 0xdc2c347b58f1e 0x33436f81710a3e 0xbdc3ce85cc8f6f) (w 0x1afc0d485208f73 0x17ec3dc85910882 0x1ae42a8850106c2 0x169436f87b709d2)) (q (w 0x1afe26285828a43 0x17642f982b10a41 0xff41bf45218f36 0x17fc1fec22f0712) (w 0xdcc17a83c70b9a 0x17f424c84b30426 0xd8c01c80330bf6 0x1ec40b8836506c2))) (q (q (w 0x157c35b86b90a0e 0x64415880cd0872 0x16942f985210c02 0xf063cd83c10bb2) (w 0xc62290c32b0599 0x5c13b86df8ef2 0x49c3a585210116 0x9de195845b08ae)) (q (w 0x1e623a5c64308b1 0x1e463c8832f0662 0xdca3ccc1370981 0x13ac0b64373819a) (w 0xe40b744eb819a 0xabc25e479b837e 0x1eee11a80228f73 0xb9c3dec3490045)))))) (q (q (q (q (q (w 0x12433847bf8f76 0x61402486268f83 0x7f40a780ed01aa 0x1f0e15c81d70336) (w 0x1f162ff83eb0bf9 0x1f0c23183dd0f22 0x1a0c0b880370b22 0x15942ae86b9095a)) (q (w 0x13ac0db84390abe 0x5c606686010322 0xdbc29984f30f6d 0x1e441db85fd06c6) (w 0x5c606681710a7a 0x149c05882ed068d 0x1c425f84a709aa 0x7dc04c8137051e))) (q (q (w 0x6cc0d8846308ca 0x1ae427a86830a02 0x6240dc81db09d2 0xf761fb85fc80e3) (w 0x147a253c5710bfd 0x5c42dd807180e2 0x5c630285a505fa 0x180c0b882770bb1)) (q (w 0xd9424f41718782 0x13561c486c28783 0x9c406380330c89 0x1ec40b6879b02de) (w 0x1a6c35c87190896 0x10e40c881c10abe 0x169430081910a4f 0x14f627685528a67)))) (q (q (q (w 0x76c29986750b75 0xcc035453382e2 0x13aa2b8c79b02de 0x70430086458322) (w 0x15c40d947918b4a 0x15cc2b684ed09ea 0x44433c84e88f6f 0xc9425986798f46)) (q (w 0x1edc38c844b0646 0x70400d84bf09a6 0x15c426784b28f6f 0x1e8c38c81b30646) (w 0x13b434d84f70f36 0x1344267c57f0afa 0x5ca2b8c1c10f6e 0x63c2c347c38066))) (q (q (w 0xbf42b887c78312 0x13e22b8c7910b4a 0x4dc0d887c98a7a 0x133c23147cb8382) (w 0x15c43e381c10f96 0x133e3c885a505fa 0x70404c87c90365 0x119429e857e8ae3)) (q (w 0x1e4426787c70ae2 0x18140b885330b4a 0x9c269806a899f 0x14ce3d1816f094a) (w 0xb221d2c3a5020d 0x14f602482e3040a 0x13aa065c0cb02e5 0x129429144eb8382))))) (q (q (q (q (w 0x19d43004327864e 0x13ae0ed85bb09d6 0x6440c787b50c01 0x148e0ed85bb09d6) (w 0x13e60b784ed09f1 0xc9c03a80790366 0x1c6422582710cf2 0x26426045718382)) (q (w 0x134403980270f96 0x5bc0d9846308ca 0x15b427684f50d06 0x1ce0e085710ae6) (w 0x6240c785870c01 0x148c03984c18322 0x133c17e81710b4a 0xc0438c44cf8c0a))) (q (q (w 0x1a0c2bb81b308ca 0x154c27484f309ea 0x5c40e085f309d6 0x6120b8c5a5099e) (w 0x13ae02484cf8f56 0x1c620b8c4c102e1 0x5c42d244c18d36 0xf3c22541718c0a)) (q (w 0x78431b41c38386 0x8cc34c43cf83c6 0x1240c280e30f7e 0x15c60df86e28a47) (w 0x12d233cc4e1020d 0x6fc3ad46e384e2 0x1d6e3d48624837f 0x6c401980990f31)))) (q (q (q (w 0x17623c8c16f0366 0xbe42c8833b0eb6 0x148c267475b8bb2 0x66c31284cf8092) (w 0x1ae437d85fb0b22 0x17fc21c83ed0abe 0x75c0ed85bb0916 0x6443ad846508c2)) (q (w 0x180c2d286010bb2 0x190c22e462582e2 0x1d6e10383128df7 0xfa3ccc32b0592) (w 0x38c1c247ab80fe 0x6e00d84d68f6b 0x8cc1ae80ad05c5 0x2a418c44d78532))) (q (q (w 0xa64132835f0f7f 0x1f363d583188f93 0x99418c87ab0a89 0x135c1ab45458656) (w 0x99418943578a8a 0x15ea2a2c32b09af 0x1f242a247cf809e 0xb6a291c32b0a46)) (q (w 0x9601d8025044a 0xd5c3e786390e21 0xc32112c5fb009e 0x5bc0d7830b04d2) (w 0xacc26584b5004a 0x6fc032830a804b 0x179415982ef004a 0x66c29184eb0be6)))))))) (q (q (q (q (q (q (q (w 0x146c3d882250b22 0x157428786b909f6 0xf3c26185fb0abe 0xfcc1f684390bfa) (w 0x16ec24585ff0dea 0x78c0f081db07ce 0x5c4232846103ae 0x18042d281910572)) (q (w 0xc543d582cc804b 0xb7a032c04f0656 0x180417d81af844e 0x1943c4833b009e) (w 0xef421040658676 0xfac2ff41bf854a 0xcec3cc8602844b 0x9a43d4878884d3))) (q (q (w 0x9419d80650b22 0x1802012c6250c06 0x15fc35885a50f42 0x19142d24025804a) (w 0x9630080250382 0x32a032c7bf0625 0xa4c15640cb837a 0x9a60ed8464837b)) (q (w 0xa960ed81b90bf1 0x149216dc0d50d8d 0xacc28342fb8352 0xa1e0e08286861b) (w 0x41a1abc18f0ab5 0x32e00080270196 0x95a1dec6cf02dd 0x1b3c38c44cb831e)))) (q (q (q (w 0x13ee2b7857c89d7 0x4dc31b83eb0cf1 0x134423180c70132 0x5b40d981b108ca) (w 0x13b427b86830f46 0x1d1c281850109fe 0x17fc0ed81b90312 0x169424484870b76)) (q (w 0xdcc3868172818f 0x112c2b9852f09da 0x7042d280cd078a 0x5c406385ff0c06) (w 0xf2c3254137804a 0x112c1f98323064a 0x1a0c2bb84610e32 0xdce0e084e909e6))) (q (q (w 0x12f406687c30781 0x14062ec84ff855e 0x17ec28084cf0bc9 0x11841f983ed079e) (w 0xa1c2b9856d0d06 0x16941b984cb0b22 0x5c406386030382 0xdce2ec802503ae)) (q (w 0xd0e3d483430bc9 0xc8c19283cb0c96 0xcec0e087190896 0xd0e19d83428797) (w 0x17641e781c109fd 0xd0c3d484ed0bca 0xd5c2c883cb0ae6 0x4dc2ec83730676))))) (q (q (q (q (w 0x17fc30185a5033a 0x5c401280c70926 0x70427d8464826f 0xdce276816e86af) (w 0xb340d9802f09f1 0xdba180c31d0602 0x3341e280cb0782 0xfd41f5863709c2)) (q (w 0x1a0c0d981b108c6 0x15b429784ed09ea 0x17941a282870ae6 0x63c2c883430f52) (w 0x7041ab833b0ab6 0x30e06183a48197 0x1c6404c831f0f6d 0x13cc27a85770366))) (q (q (w 0x7040c784cb09d2 0x17fc09b80ca8687 0x9406386030b4a 0x13b428f40cb82e2) (w 0x1cc18087190ae6 0x76c0e082b90d4e 0x24429940738312 0x6cc0fb831f0646)) (q (w 0x13dc257879b0e32 0x15f42c184ed0d36 0x2460c481c10afe 0x1c638c831f00e1) (w 0x7dc04c801b0161 0x13d4257879b0366 0x15cc2b6857709da 0x118c3e5834300e2)))) (q (q (q (w 0x1764048846509a2 0x16ec0ed818900e6 0x180c0e080cb091a 0x5c401285a5018e) (w 0x19a2012c6050037 0x1c636383c501d2 0x1e92039c3870885 0xbac2da40918372)) (q (w 0x6440c485c28133 0x31e1b385068163 0x1b9a065c3eb08c5 0xfd423140e98422) (w 0x14c425c413783c2 0x78636886f482e3 0xfb430342118dce 0x1c82180c4610dea))) (q (q (w 0x131c1a34323819a 0x13bc29883228687 0xd1e09381ce868b 0x15da12bc18b04ad) (w 0x13241844357898a 0x43c08343098ada 0x19540b7410f817e 0xf2e0b28430874b)) (q (w 0x192219fc33f0da5 0x1c12743cf86ce 0x1316018816e8973 0x131e145809b0c6d) (w 0x108a265c4830f1d 0x4e409786c70a6a 0xb22097c3ed078a 0x12d426344cf863a)))))) (q (q (q (q (q (w 0x454107807b025e 0xdb4224844b08c6 0x14bc34d86830cd2 0xf142a585490a8e) (w 0x1082107c3ed06c2 0xfb41e2820f047e 0x15343b1836c841f 0x11842bf85810a5e)) (q (w 0xfb41b083c5041e 0x139c31d8154841f 0x9bc096807b096a 0x11242258423022a) (w 0x19a41b686c700e2 0x14bc382869b0a9a 0xf142bf857d0b02 0xa9a038c3ed06c2))) (q (q (w 0xa9a0aac28b04d6 0x14c42ba844904da 0x12fc28a815506da 0x26c1b083c50842) (w 0xa2c1078463025e 0x4be1f6807108c2 0x9bc28482c10429 0x143416b822282ab)) (q (w 0x1a6c1b6844902aa 0x4bc2a585490a5e 0xd841e2820f0516 0x4be1f6807108c2) (w 0xa1428b8241054d 0x108403d8115001e 0x1a6c2a586690896 0x14dc382826f0d6e)))) (q (q (q (w 0x4bc1ba86db0962 0xf141b083ed00e2 0x1c61b28506801f 0xc8a097c2670429) (w 0x15220aac36302e2 0x1d7a0b8c6f90d6e 0x83e0e38189019a 0x856210867f0871)) (q (w 0xdb211fc2b30979 0x1bca120c5730a5e 0x28c05c426d819e 0xa9e2a8856c850b) (w 0x6f612781bd04a5 0x18402e809f0171 0x5be2ac816e813f 0x1262160c1ab0881))) (q (q (w 0x12a421c42d786ca 0x7140b644a9819a 0x7940c241c5819e 0x5040b444b181ba) (w 0x13862a8855c898f 0x1122273c3510625 0x71c0fa44f984de 0x13fe145837489f7)) (q (w 0x1132280c2dd0499 0x4b40fa4509863e 0x7a423941398272 0x109423a450d890a) (w 0x254232442588f2 0xd3c23c40938126 0xa841d640958822 0x11f423a45158626))))) (q (q (q (q (w 0x146e1fb84628a2f 0x7fc0fd842b091d 0x148e0dc873283ff 0x19ba299c40b08e5) (w 0x6843ab44eb89d6 0x151e0cc81848a6b 0x1b2228c1c708a1 0x195c37345498102)) (q (w 0xda40b6454b8872 0x24c09886368ab3 0x11ca049c46309a2 0x11fc20b813183d6) (w 0x15de0f684748adf 0x160e140808f002d 0xe9a2fcc3690a0d 0x144428f46258772))) (q (q (w 0x8141294511819a 0xf14082464584a2 0x19561df836e8c93 0x5d2337c1db0d09) (w 0x3940c24175806e 0x19e60d1844281cb 0x115a192c3250899 0xf24259467f87a2)) (q (w 0x1a9e0cb84388d0b 0x36a367c1df08c9 0x123435940db89b2 0x127624e80d88de7) (w 0x2f61b280bd06dd 0x5b2386c2170591 0x1af412647218d72 0x1d1e241843c8d7b)))) (q (q (q (w 0x5ba3afc1c10895 0x654078416f8382 0x6242ad40f1800a 0x93c14982528ec7) (w 0x30e08880c28527 0x1bba088c1990961 0xa8414c44b186ce 0x148e0c485228533)) (q (w 0x12a2312c3630c49 0x117c00d44a98322 0x9b61e1826c8037 0x6a1e1c3a30ee9) (w 0x12c17046ef81ce 0x1e860a480228eeb 0x3fa3d1c00701f9 0x62439947a5800e))) (q (q (w 0x1684399c1c7078a 0x199a3d5c5b70bd6 0x52c20c47b18156 0x1efe20984728f6f) (w 0x1f0e1a9841108e1 0x2423dfc1ef0f7d 0x172048c51f0d76 0x2e405d8085000e)) (q (w 0x20c13e83388177 0x1f26103831b0626 0x9ce14882730559 0xc4c041827b0671) (w 0x17ca148c2730636 0xdb23e5c5d9063e 0x1ec423847cf86c2 0xdc0b747b188ea))))))) (q (q (q (q (q (q (w 0x1f4e00883388fa3 0x1b23eac2090495 0x1f5e18d83130106 0x1dca3ecc2a70891) (w 0xfdc36d477386c6 0x1f6e12a86628db7 0x10c236ec6dd0d39 0x101c23847dd82b6)) (q (w 0x1f860f887388fbf 0x1e8a270c36309c1 0x8ac16f47a3872e 0x296052806c8fc7) (w 0x19ca3f2c41708f1 0x12343ab46738722 0x5140854757834e 0x292085c3b3075a))) (q (q (w 0x19f418987e78106 0xeba3f4c29b0636 0xe3412547eb8c86 0x1fbe1a880228fdb) (w 0xd8c32a47f1869e 0x18c60c686308cab 0x5a3f9c0890599 0x1c023fac32d0652)) (q (w 0xd843514701833e 0x122419a46a38a3e 0xfdc25586ea8fef 0x1bae0f787e48957) (w 0x154e19186890aa5 0x110a3fcc3930e81 0x1ff61cc87fb8342 0x1ffe0d181a10011)))) (q (q (q (w 0x20060fa86bb02d9 0x44c04980770dc5 0x13ec0fb863b09be 0x71c28185730afe) (w 0x10ac214812880ef 0x4f609e81688227 0x11c20b4c78305cd 0x105c011442b892e)) (q (w 0x99408544fb882a 0x103c20680228217 0x79c0f28022881f 0xa84057865e8a07) (w 0x1b8e09f84308cbf 0x13ea401c2330709 0x1140c248058096 0x5a2404c1f1100f))) (q (q (w 0x2022405c0230462 0x8a4315480d833e 0x3740c2480f8722 0x67c409c7831023) (w 0xfa40ac0490f52 0x8a40bc2cf011a 0x66c0c2481983e2 0x199c172481b8092)) (q (w 0x11d423881f1100a 0x60e0c18384903b 0x7c423587bb1016 0x8cc0b447bb83de) (w 0x1eec23c87e5100a 0x105c39d4169903a 0x11ca3ddc16906a6 0xd4c1aa87bb0e72))))) (q (q (q (q (w 0x38c401435582d2 0xd4c1aa84690e76 0x5c20b4c16901c7 0x8a191c3230772) (w 0x102c3614353808e 0x1ce6205847886ab 0x2da39dc2070631 0x2de0fe82010336)) (q (w 0x1eee0b3838b01f9 0x1a063a786810871 0x3be066818901dd 0x756009801503a9) (w 0x1642405c63b0b75 0xbb62f285d905da 0x17a62f586e70bd1 0x178c2ee82110bbd))) (q (q (w 0x188c10886148bbb 0xd2431346e78c36 0x207e00785fa903b 0x1194410c6d106d9) (w 0x18641b184a89047 0x1812412c6110b56 0x8842e948239046 0x18442f586db0c12)) (q (w 0x1b6e3b7861d0c12 0x1b6c30288210601 0xc0630185690ede 0xf0a32bc6570eed) (w 0x182c30f851b0da2 0x1dcc30f46d18c26 0x3342d446db8c26 0xb7a2d4c3710786)))) (q (q (q (w 0x7a421542438486 0x177c15785ea8857 0x17c04280408ee7 0x18a4300404180ba) (w 0x208603f806c80bb 0xc5e05780a7062d 0x159423284390c41 0x209e29585310d06)) (q (w 0x1812368c6d10c41 0xdc4295868308ca 0x6ec1f043718676 0x171c30e815307d2) (w 0x16c4311860f0c2e 0x52c0a183ae8c1f 0x18763d98462875f 0x195c2d886a70b8d))) (q (q (w 0xee430d45b18c46 0x183a32bc76f0c2a 0x29c18a460f83ca 0x91c13c821c9053) (w 0x155e2ab821c9057 0x20b62e2851f0b5d 0x112a3bbc7770c45 0x1b9430d482f8ede)) (q (w 0x207c2ff48318c2a 0x1242419c603103f 0x10c41c981e508da 0x155c09f814b1056) (w 0x15d431d4835803a 0x208a41bc36d0a62 0x1b9c3b783850ad2 0x8140eb820d0676)))))) (q (q (q (q (q (w 0x552411c1470296 0x7bc4114839855e 0x81c18c8313106a 0x20d623684569047) (w 0xb8c052808108b9 0xbac310483b86be 0x1b9430c483d8be2 0x14bc2f482eb0c26)) (q (w 0x15a441e84650afe 0x84102883a8bd3 0xc644118313106a 0x1172372c01d040e) (w 0x122c21848238a92 0x81c31f80228917 0x20d61cc80248c7f 0x155c0118313103a))) (q (q (w 0x81c18b863f0e76 0x941c885e88c7f 0x18fa2eec1d70bba 0x10e436d45e98dca) (w 0x1ddc232857f0d62 0x2084166463f904e 0x17a439d80a70d63 0x91c13c82aa8bd3)) (q (w 0xaae1fb860c848f 0x19d236dc1a10881 0x7943de46e5891a 0x20ee10b805c904f) (w 0x16602c817b00c1 0x17c20bdc7070961 0x175e2f185d705d2 0xc4a2f1c14b0759)))) (q (q (q (w 0xc5c2f180230532 0xe9421c4299840e 0xa6614c85e8862f 0x8a1d2c6b10629) (w 0xd2c31345e98ece 0x1ac615080228be3 0x1b2383c34f0045 0x20c23b3c083014e)) (q (w 0x20f635b869b0892 0xc6c41fc34f0fc1 0x1d9c18d48418ece 0x211610382991087) (w 0x195c082c5690209 0x10c40f28490908f 0xc741c281050ede 0x41609f81470296))) (q (q (w 0x12ac31f80eb06e1 0xe241cb860d0b5e 0x185431186e706c6 0x3ae19d81d7020a) (w 0x186c41884670c19 0xe343078569108e 0x75c07583930732 0x180a075c33b063a)) (q (w 0xe4c1c68105908e 0x2bc0758023103a 0xc741068841108a 0x8744158205040e) (w 0xb8a075c29904fa 0x841af817f82fe 0x59424541e5815e 0x7cc15083490bba))))) (q (q (q (q (w 0xcec22781e50046 0x19d20b2c83f015e 0x840f981e58912 0x20fc0b2817f06be) (w 0x1d9c075831b015e 0x81c102882b043a 0x3ae14c827d041a 0x59605382070635)) (q (w 0x180a1b8c6571079 0xdb429885750892 0xe142b444678cae 0x4fc21884668917) (w 0x122c237846d0fe2 0xd3c10286c1048e 0x83442280af08de 0xa64075832b063a))) (q (q (w 0x119e24683ca8863 0x85c10282df00b9 0x12440a586e28917 0xd24123882703e6) (w 0x3ac1958845015e 0x1dda248c4310532 0x15b4297868308ca 0x195c37384490ae6)) (q (w 0xf2c0fc80588a63 0x15ec02e81f30492 0xd7c01082950542 0x75c10685310922) (w 0xcac3fa82c7063a 0xcec218829901d6 0x5fa02cc845015e 0xe14180417f840a)))) (q (q (q (w 0x119c10b820d02fa 0x8414a82a103e6 0x2bc02c817f06be 0x1fd421888450676) (w 0xa6410280eb0656 0x3ae10282de80b3 0x8a0bec5e30045 0x1ac4317417f8822)) (q (w 0x2114057830f0bc6 0x186a02cc29900b2 0x17542f7860d0dae 0x99442141f98c2a) (w 0xa561a582de8493 0xd2c14a866708e1 0xc063de82de8533 0x4a2057c0af02c9))) (q (q (w 0x18420b2c143027e 0x181a1e5c60907ee 0xf2e1e583ed07d6 0x10c6226869d0e85) (w 0x16fa233c34b00b9 0x76c368449183b6 0x18cc34e45318b86 0x175630b86230eee)) (q (w 0x1182177c2ef0b11 0x1adc34183c30556 0x10e4248855f0aba 0x612155c78b0c7e) (w 0x2a44104589809a 0x177639d85210153 0xc622f1c6df0625 0xb34303c3130152))))))))) (q (q (q (q (q (q (q (q (w 0x18ce0e081b48c1f 0x1cec16683511041 0x2a4166463f8eb6 0x1812358c75b0e76) (w 0x1b0619d86e7103e 0xec2368c01d0839 0xc3c01183b18826 0x5141d946d78fea)) (q (w 0x4d40834145875a 0x61209ac1b50366 0x98c28a43b38f42 0x1b7e01e82cc8a2b) (w 0x3de0ff80f70401 0x16da0ffc1db0b79 0xfdc0ff40998132 0x1c8a248c4650922))) (q (q (w 0x137c2e046e38f2e 0x113422487430776 0x1e7c2f241f983f2 0x1d0e3b185ba89bf) (w 0x1d9e301875b8b4a 0xd84066868b0a3d 0x1d9e3b385fe8d17 0x1cce2cf87330b69)) (q (w 0x1dbe2f282f10b21 0x11cc1a8834f0d29 0x169c28f85bc8eef 0x1e7e10386068f2f) (w 0x10723dec8330c09 0x188220ec3ad028a 0x1bb41e145b18b62 0x1bb60e387588c43)))) (q (q (q (w 0xe123acc0cd0b5d 0x1a9240ec29d0542 0x11821f5c6f507d6 0x188431146a58796) (w 0x51401146178c2e 0x173228ac0650a2a 0x53217ac5d905ea 0x7843b8462181ba)) (q (w 0x189a0f0c6130c32 0x207e1a587719076 0x184c30c83b903c1 0x1246248846083c3) (w 0xe840b3819903f5 0xe841c580248743 0x209e1cb80248743 0x6ec2e343a18742))) (q (q (w 0x8722e3c6230c2e 0xc643bc80130d62 0x14c2311c2070c2f 0xe5c2e382ab8556) (w 0x8341d086230712 0x1f403285490676 0x81c28a83190ef2 0x123c07b453180b2)) (q (w 0x131c09e838481ef 0x3dc1ce848f0402 0x1f40088549040a 0x18b438840f78ef2) (w 0x123e102805d027b 0x7842d286af0b75 0xe4436041e18b62 0x14c407b848f03c2))))) (q (q (q (q (w 0x19419d8059041a 0x207c10383190a2a 0xc64032882281ef 0xc4c10380f700cb) (w 0x155c18c40f7840e 0x3dc1c9861683c3 0xe6426f448f840e 0x106e150841a8a63)) (q (w 0x8a180c34d0601 0x922abc349069a 0x1ac42ab85318a62 0x20d400e81e08b63) (w 0x81c07b85b10d62 0x4c31f821c83c3 0x11ca2d8c73b0ef2 0x1d9c2418201098e))) (q (q (w 0x1f42d882018732 0xd443bc85490022 0x3dc02c81e10e76 0x81c0328313091e) (w 0x5142ab883a80cb 0x155c3138065061e 0x1f6032830f028a 0x85c102813d1075)) (q (w 0xe5c1d082aa81ef 0xd2c10e85d50712 0xc7402c820d0ee2 0x23c044807d0676) (w 0x19413e80f70672 0x1a0c3e28460827b 0x1b9c2ea84490ada 0x4f4313834b0cae)))) (q (q (q (w 0x19419d831d041a 0x1f7209ec0f700fa 0x11f412380230812 0x4f4227834f06a2) (w 0x209c10e413d80ca 0x4f403280f704fa 0x17fc10885fc81ef 0x3dc106833b0c0a)) (q (w 0x1f603e87710696 0x1f407bc3950049 0x4f42408776827b 0x15f209ec07d00b2) (w 0x1b720f0c6a506e2 0x180c30285fd0796 0xcec18e835b0c5e 0x92123c065027a))) (q (q (w 0x1f412382ab871e 0xd6e41a821c848f 0x19413e82470656 0x9040fc424780fa) (w 0xdc40d085370e56 0xe7c1d886570ad2 0xc7410682170046 0x1f41a8834f061e)) (q (w 0x4f412380650fea 0x90620b87b483f3 0x8141a881f90046 0x8720fcc247069e) (w 0x44044808f0402 0x19413e81f90672 0x91c02c807d027a 0xcac23d879483f3)))))) (q (q (q (q (q (w 0x1f4032824703f2 0x15a419d81e083f3 0x63c27541e18c0a 0x16ac30d8597019a) (w 0xe3c00d85d48403 0x814180814503c2 0x4f4187831d041a 0xcac03e81f90696)) (q (w 0x9f410e413d80ca 0xd2c41a813d00ca 0x87203ec07d03f2 0x1f4245413d871a) (w 0x4120fcc0f703c3 0xc6c036801f083a 0xcb418e820d040e 0x1f403281f90656))) (q (q (w 0x7e61ab8632820b 0x8763a784c10a6d 0x16f40e381f90e35 0x354301821d0c12) (w 0x40408c811b01f2 0x106402d86470016 0x1b400f801d013a 0xc6c1cf8063014a)) (q (w 0x120c1f38207042e 0x11d421284790876 0x1fd419581e1020a 0xc7402c832d058e) (w 0x1f2202dc07d00ca 0x194204ec05b00fa 0x16c082c07d040a 0x19413e835a8233)))) (q (q (q (w 0x464326811900b6 0x16e03e8059013a 0x1b434c883b0f91 0x81c18d8083014a) (w 0x27603e8065040a 0x19404e832b0209 0x41602d82ab013b 0x11e421d837d0309)) (q (w 0xc6c052810508ea 0x4f4196820700b2 0x9f402d809d00fa 0x543e9405980ca) (w 0x1f612f802280cb 0x186a04ec2550625 0x82a052c6150e1e 0xd3c3ef4105844e))) (q (q (w 0x4f60e081b08233 0x1740f0c7a90e21 0xc743ed831283f3 0x8761ea869b0d3a) (w 0x88a123c0590591 0x143c283828b05b2 0xa2c0ee809b0986 0x14ec34184b10a36)) (q (w 0x10e42af85650aba 0xa240e982588137 0x198c137811500f6 0x1b7432a83c30dd2) (w 0xf5434d857f0a5e 0x16a03dc4610afa 0xc9202dc20d0e16 0x13e43e741158392))))) (q (q (q (q (w 0x72634d86b7079a 0x4120e9c7a90b21 0xcac164410584ca 0x9561cb82f48447) (w 0x99427e4259804a 0x7e61cb81f884df 0x1dfa13ec33b004a 0xa26132820b0dee)) (q (w 0x1802145c1c30965 0x14a429e425984b2 0x941cb871103c2 0x9f423083e704b2) (w 0x786012839700ba 0x1c64193806f0511 0x70c0e4836100b6 0x1c1434d86030bf6))) (q (q (w 0x7842bf857d0a5e 0x1be12c82b905fa 0x5ea0e4c3dd08c1 0x17441fb846100f6) (w 0xf0c11e84b080f7 0x15fc29787050bfa 0x9f4037807b0392 0x17ec17e8025072e)) (q (w 0x6340fa406f8c06 0x1e6412c407b8372 0x1774164417b80de 0x1bc12c832b02f6) (w 0x1ae415f850680df 0x1cec168417b8d6e 0x115c35a87310102 0x1812040c32b0dc2)))) (q (q (q (w 0x3c2f7406f80de 0x3c2f041c98bd6 0x3c2ff41e18bbe 0x1814037883283eb) (w 0x26e04d86ac847b 0x116a04ec09d0c49 0xcc43a54259892a 0x9f6037823d092a)) (q (w 0x9f4144c11d0c8d 0x9f611e844f07b2 0xd841f6805b0d79 0x14ec151c4210546) (w 0x157c2b286b70a9a 0x1c5c04c42bf87da 0x8f403782588133 0x1bc2ff425984fa))) (q (q (w 0x1194268879085b3 0x1ae427b86830e46 0xc5c2af855d0072 0x176c0ff818d0872) (w 0x48407c41ff8b7a 0x115c11e41218246 0xc06037849504fa 0x26218bc007057d)) (q (w 0xe7400383170e02 0xb340ff806f0736 0xedc32180870116 0x9640db82d90602) (w 0x21e11e82fd04fa 0x14bc382854d0545 0x1272045c57f0b02 0x6c401580c10266))))))) (q (q (q (q (q (q (w 0x12f427b86c70366 0x1c8c2bf857d0e0a 0x6dc1f6836103b6 0x182c30c85c304b2) (w 0x1bc1ce80e7010e 0x18440c6809a810f 0x2661e586090b82 0x1c5c15f83b90bf9)) (q (w 0x8e404c80070b76 0xe6c04385690bf6 0x21e300806f073a 0x189c03781050735) (w 0xcac22783d900b2 0x117411e4099847a 0x81c280409b8132 0x1a841568319062a))) (q (q (w 0x17c01e807f0c4e 0xf5c32180b500c2 0x69400380990136 0xe741cd823d010e) (w 0x9742f1406180de 0x18432781cd065e 0x74a030c23d010e 0xee404587510676)) (q (w 0x1c02783ed0bfa 0x22e38e823c80ff 0x16404582c90c4d 0xe6c16c806100fe) (w 0x3e204cc06f073a 0x584092866d05b6 0x86c02d83e30a56 0x1c04586270592)))) (q (q (q (w 0x26403f8361034a 0xe6c04382d900c2 0x1862fd806f073a 0x3e203fc50707f1) (w 0x3540a7852f0e5e 0x1a9425583eb0afe 0xbe42c840878772 0xcac04cc5d90117)) (q (w 0x26c38680988137 0x1bc1cd823d00c2 0x181c16840618c02 0x1d3c096842280df) (w 0x26e29d854d07e2 0x1fba030c0610c09 0xd4423b40b5812a 0xd2c23840c183da))) (q (q (w 0x109441485e8825b 0x34408981090fe2 0x44e030806503a2 0x11cc1a881650045) (w 0x744089811908e2 0x34603083ff01a2 0xd440be830f0a09 0x11f408c847108e6)) (q (w 0x42c03083ff01a2 0x46439b847281a3 0x3441ff84850182 0x1452060c25500c2) (w 0x92421240d184ca 0x2084168410b80c2 0x42e08584d68227 0x3441a8834f0dad))))) (q (q (q (q (w 0x30603080c10216 0x189a068c4850261 0x10a409683d3065a 0x42e03083ff0182) (w 0x11c41a887bf0045 0x1841ff84290c82 0x1eb2060c10b0182 0xefc2fe410b83f2)) (q (w 0x180c098c75f025b 0x304085855f0d36 0x202a085c06108fa 0x5b2099c5fd077e) (w 0x16a43af81c106d6 0x1e2c2af86b90d6e 0x15a402e83970f5a 0x1642678430829f))) (q (q (w 0x1eb20b2c0c10852 0x180a0bec05d072e 0x5f42af869b02ca 0x184085834b08fa) (w 0x184085834b0c4e 0x5961a5873c8217 0x6de1a584250532 0x3042af869b029d)) (q (w 0x5f4030810b036e 0x180c030810b036e 0xd2c3d882e08183 0x11ca0a7c627052a) (w 0x2040a7417d83de 0x306030810b0182 0x143408c83510d29 0x18406084850af2)))) (q (q (q (w 0x102423940c18c02 0x44e08983148217 0x190418d832d00d9 0x53e1318061003e) (w 0xeb2032c0650c81 0x6de13180610822 0xf920e6c2810625 0x53c0db81cd00ca)) (q (w 0x196060806104c6 0xbca0a7c46b0855 0xa7c0dbc24d000e 0x53c3f18479052e) (w 0x1641cd839d00c2 0x196060806507be 0x4120e6c0070df9 0x49c14441058486))) (q (q (w 0xbcc0d280b303f6 0x104c01187f502c2 0xeac12341d188f2 0x104c01181d109ce) (w 0x7ea082c10508f2 0x53c08241d182c2 0xe741cd8065092e 0x8a082c0610182)) (q (w 0x7e60f5814f83da 0x11e20ffc0a708f1 0x194030802303d6 0x11e211ec0c1092e) (w 0x125c030823d03da 0x89c14a41ed8182 0xbcc0e68374844f 0x15cc38282270bf6)))))) (q (q (q (q (q (w 0xc741948449055a 0xf7c02c86570ad2 0xf9c20c801d0226 0xe6c1ce806103da) (w 0x4141ef805900ca 0x11e2082c6030182 0x44e24b806103f2 0x264313835305c1)) (q (w 0x41403081ed0826 0x73404c41ed80ca 0x17f20e6c70506ea 0x112418e85ff013a) (w 0xa440e685410ae6 0x44c2fd83e70cae 0x414032839b073a 0x7b41ef80590ad2))) (q (q (w 0x17a032c6030182 0x8a02fc0a10156 0x52c0b286670fd2 0xf7c02c81b6813b) (w 0x2742088297053e 0x11c40a5839d1032 0x3041cd806508ea 0x10ac23c406580c2)) (q (w 0x28613184fc813b 0x7ea082c3670ef5 0x7420c41138242 0x6e42e04121803e) (w 0x2643d486268297 0xc6a0b2c0650a8a 0x6de00f825f00da 0x11e20e6c1f108f1)))) (q (q (q (w 0x89c31341ed83de 0xcac060839b00c2 0x1d3422e423d80ca 0xc540e6854900da) (w 0x5940328061047a 0xe9431340658182 0x4841cd823d035e 0x1804060816500ca)) (q (w 0xc4c3f3831a80cb 0x11c4204881880db 0x19424084750232 0xb7c104806c8233) (w 0xe5408c802480db 0x1b4170411980ca 0x1941c984df00db 0x3c17485d282cb))) (q (q (w 0x15e20d7c1c903c2 0xd843dc41c98906 0x11c420881f883c3 0x18120fcc48308ea) (w 0x6bc2eb41f583ea 0xa041f241af8c06 0x46403681ae847b 0x7c36841af8732)) (q (w 0x1940d780248487 0x95639985de835f 0x1d7c2b981e10f55 0x9542ff83c50732) (w 0x78626f86030732 0x19408c81c900da 0x4640fa41af835e 0x4642ff41f58c06))))) (q (q (q (q (w 0x130c0ec813c84ab 0x88414681070b66 0x3641bc8377079e 0x128424f84e309b2) (w 0x32406784bd056a 0x1c1404d84f50d52 0x15cc2ba856d0a5e 0xf141b080e70ebe)) (q (w 0xe7c2f281c901cf 0x95403281f50232 0xc741db8246820f 0x41e083860283b3) (w 0x62429181d909d5 0x16ac0e480cd0b82 0x36416a837883b3 0x12f415a84a309ba))) (q (q (w 0x26c35485390192 0x15cc2ba852f0e0a 0xd841cc875f0f56 0x76403281c9078a) (w 0x6bc0838399004a 0x1b430180650232 0x1efc0f8817e8137 0x17ea083c47508e2)) (q (w 0x20e42fe409b8136 0x179208cc5a50bca 0x1920d7c5cd05d2 0x1f820ecc06d0a62) (w 0x10443f041f58cb2 0xa6c42183128443 0x59423a81070f6e 0x26c032872d08f6)))) (q (q (q (w 0x1e7c164406583b2 0x5961958107859a 0x10f4032c09b00ca 0x76603284448137) (w 0x110a123c0650885 0x12340ec42558356 0xdcc03b41d9833a 0x164201bc18b006e)) (q (w 0x6ec01280370356 0x176430285bb03b6 0xde0ec82470c06 0x1ef203bc7b90afd) (w 0x1943a04037806e 0xa9c31e41d9806e 0x17941b082af04b3 0x9f62ec85ff0b76))) (q (q (w 0x17fc2c883c50fa1 0x9f43d485d9030e 0x180c0ec82470bf6 0xde03280370e8e) (w 0x10f20ecc1ab087d 0xde01b806508f6 0xbb213ec4870879 0x954012428180da)) (q (w 0xde01b80650502 0x16ec39180770bc9 0x1c8c35f86fe80ef 0xa9c38c428183b6) (w 0xa3601381348513 0xdda14ac3ef0c6d 0xdda09cc3f10272 0x1e9206bc3f101ae)))))))) (q (q (q (q (q (q (q (w 0x35c24c4297834a 0x35e25a84b30c6e 0x135a14cc1270b05 0xcb436f42498492) (w 0xa7e163879e8537 0x19a2147c28f0f21 0x189a067c3c9019e 0xabc2f242a3806e)) (q (w 0x15cc25e85d9054f 0x95c2c842bf8266 0x16941ca842c85a3 0x202c28f813f076e) (w 0x15b427485bb0046 0xffc23982a70aa2 0xd3c1a885d90902 0x9a4302413f857e))) (q (q (w 0xabc25e857f0b76 0xcec09f85d90bca 0x17fc2b6863c827f 0xaec41b42698aa2) (w 0x16ec1348773078a 0x76209fc13f0bb2 0x1fe426f41d9872a 0xa9e1ca827c84d3)) (q (w 0x4fc1348603004a 0x1aec28f413f8546 0x68c0f0844284d3 0xabe23d879283c3) (w 0x78609f82ed03c2 0x18142ff83ed00ed 0x2b4051876a80ef 0x1c1cc878106be)))) (q (q (q (w 0x78403b42bb89be 0x42a03bc13f0bb2 0x132c176410b8902 0xbb415d8024827f) (w 0x17ec1518077027e 0x4fe1b085fa80ef 0x67c408407780ee 0x1de03b862683c3)) (q (w 0x15f2151c1ef0215 0xe6412a421d843a 0x5c60b885388577 0xafe011835108e9) (w 0x10f216ac3950885 0x87c28e42d98732 0x14bc382805b06ea 0xfb41b084610afe))) (q (q (w 0x110c30285ff0bf6 0x940d080370676 0x17fc04385fc80b7 0x12400586050bf6) (w 0x1c141ba821f05c6 0xf2c2fd86a50afe 0xdc19d85690c0a 0x1ff40d0805b00ee)) (q (w 0x3a42fe405b804a 0x21e2ec85ff0b9a 0x16ec2c881b904ad 0x3a62bf84ed0bb2) (w 0x94412782790559 0x95e0d082d4849f 0x9e62c882f70b99 0x176216ac2f70b21))))) (q (q (q (q (w 0x95c01242db84f2 0xe5412a405b80b6 0x57c06e80fc85c3 0xbce3ab802485d3) (w 0x1dc02d834b006d 0x17140b885ae806f 0xdfa02dc60d0c36 0x181203bc3830f42)) (q (w 0x1f143024171844a 0xbde1dc85fe844b 0x1fb2180c1a70a9d 0xa841bf4317845a) (w 0x9ec1564325853a 0xc4c04181b6865f 0xd442bb40838636 0x1341d943318906))) (q (q (w 0x7a40ce834b08e6 0x132c19884830392 0x72612f87d6809b 0x136198804d069e) (w 0x205a12fc3df00b1 0x9dc21e83df00b2 0xafa13bc2a30f26 0x26a13bc2771032)) (q (w 0xed204dc277069e 0x1c1a13bc2c9040e 0x5fc23842bf83e2 0x5fe3df81f1057e) (w 0x1efc0bf80b508e9 0xf142ff409b8136 0x4240ab814c816b 0x5361de84508213)))) (q (q (q (w 0x21605c80850fe5 0x18ec2b9820f0b49 0x3742c440b98cae 0xd3c1a8846d0046) (w 0x2e40d0824702af 0x13423d84810b76 0x8dc10540b98136 0xb24032834f061e)) (q (w 0x2e40d1844300b2 0x26c240847b07be 0x37408487f48173 0x11a413280230c1e) (w 0x1941a7835108da 0x12040d18443073e 0x55c03241098136 0x26c2408443073e))) (q (q (w 0x1f3a0abc0b90212 0x18cc0808647076e 0x14bc27684f50f2e 0x71c22685730ada) (w 0xc6c18e80630b76 0x205c106820709ae 0x4260d08109009a 0x11a413285290c1d)) (q (w 0x2e404d81570212 0x26c23d86028173 0x14e424e40b98172 0x87c15a8379017a) (w 0x1e5c3d5820b0512 0x13b4297812b0ad2 0xc7421885730e0a 0x1ff41ef80590592)))))) (q (q (q (q (q (w 0x16a084c6570886 0x183430d861507d2 0xd4418780230212 0x1641648065069e) (w 0x2e43fe804d0886 0x120423d83df0cae 0x15a4324405b8136 0x171429185ae8213)) (q (w 0xc7410081090c1a 0x205c106829f059a 0x13432b805b0346 0x1ff404d848108f6) (w 0x14a4164405b8172 0x85c40b4109842e 0x19423481088257 0x26c05c805b0886))) (q (q (w 0x55e0d188168213 0x814127417f8212 0x15b427a86d4841f 0x166a11bc1c7089a) (w 0x16ba11bc2370ab6 0x8da048c5c50122 0x2441a7831b00c6 0x98c18e81d70402)) (q (w 0x5fc1078641012a 0x61c0d1843b0ffe 0x2e43fe805b0212 0x26c240847b009a) (w 0x16c1a5806c80b7 0xdf4404802280b7 0x1f5a048c6eb082a 0x24423c81f100fa)))) (q (q (q (w 0x6240b7407d8dd6 0x1442048c5bb0b4a 0x17142d7861506c6 0x164167802f0122) (w 0x110c23d865707be 0x1343c980730a9e 0x97a026c81700b6 0xa7c03984430a42)) (q (w 0xe0a026c05b009a 0x1f8423a81770876 0x20e10382050106 0x20c10282410fe1) (w 0x136026805b02ae 0x1fd423d856300dd 0x1df427e87bf0546 0x16c026840b04ca))) (q (q (w 0x16e0e3814c809b 0xab4037c2290495 0x20e10b82c90652 0xdfa048c3450a3d) (w 0x12a42d240958452 0x13402e409b8c02 0x184c1df861e8173 0x53605987288213)) (q (w 0x20b20b7c47d0101 0x5de35c869b0862 0x5fe23881eb092d 0x4a20f5c4170fca) (w 0x3ce0b081fb01e6 0x2840f5814f092d 0x1ce402687f50656 0x16ba050c40b08e2))))) (q (q (q (q (w 0xd2c0e441298952 0x7260268466829f 0x7820f5c74d068d 0x4840ff41fb83de) (w 0x80623f833483ff 0x2e211bc6cb0bc9 0x88a036c1c900da 0x8a410540b98436)) (q (w 0x14ec22480a48393 0x2962af85650d36 0x78406e80530225 0x26c0ac819b000e) (w 0x11cc24b81c90ad2 0x15ec32b82cf03de 0x209432481288137 0x26a089c57b000e))) (q (q (w 0xd2c036804d042e 0x41c195830f0fea 0x26e1a8834f0046 0x116c05c812707c5) (w 0x1b205cc32b08ae 0x1c3ac41078e1a 0x87c1b78719049a 0x157c05286b70d36)) (q (w 0x14dc26085c4814b 0x87c02983750406 0x6340c2820b059e 0x17ec0528439030e) (w 0x15a405c86570af6 0x83a052c30f063a 0x29410680590226 0x41c18e8329055a)))) (q (q (q (w 0x1e8423783e70696 0x195c1ef8351069e 0x50403684690172 0x13404d84170ad2) (w 0x18041a8834f0046 0x19844174059809a 0x1f8c2bd409b874e 0x2e60d28752814b)) (q (w 0xb2418881c900d9 0x20c02b807c8227 0x8a4167865b102e 0xb24196806d036e) (w 0x164089831b04e6 0x1f40ff87d680fb 0x1f52041c0590636 0x1f4032808304e6))) (q (q (w 0x1b410b805900da 0x4c132855480b3 0x1fc420985288027 0x11e203ec2c900b2) (w 0xcac026841302fe 0x924072408380b2 0x191402a800700ae 0x1f5a02ac065055a)) (q (w 0xb3c02a801f04c6 0x164050832900da 0x205c03e82c90106 0x15410b806c80ab) (w 0x15e003864480ab 0xba202cc15f0c41 0x157a03ec19f000e 0x82a041c7ad02ee))))))) (q (q (q (q (q (q (w 0x47c07d842f048a 0x7bc06e80590ed2 0x56c18e84090106 0x16b403e857a80b3) (w 0x4242e1860b0a46 0xd2c3fa816f00b2 0xc3c0e4804d0182 0x34403680550592)) (q (w 0x85c3f880550812 0x148c2d6405980da 0x302050c5c30c16 0x42405040c18712) (w 0x10240f640838106 0x1f52050c05500b2 0x29c23a8479084e 0xc4c18a82cb1042))) (q (q (w 0x164026806d0182 0x82418d40d180aa 0x1c116808281bb 0x3ee15482530496) (w 0x100421380570105 0x8c0f8847908ea 0x154060816f01f6 0xc740508059009a)) (q (w 0x8a02bc06d01a2 0x16403681f1014a 0x20e02b80a1009a 0x101c01187750af5) (w 0x154026808308f2 0x13602b80a100b2 0x15e02a848508e1 0x101c041c5770045)))) (q (q (q (w 0x284026848500ae 0x1b410b805900aa 0x1341ff826e809b 0x13608387f500aa) (w 0x15622d81eb08ad 0x189a02bc04d0be1 0x1342ec4059809a 0xbb415d811880db)) (q (w 0x13402b834b09be 0xda036c5ff00da 0x13403680570e7e 0x50c13283b480db) (w 0x8f42f140a18826 0x9941378013028a 0x14cc23d810b0826 0x15c02680370142))) (q (q (w 0xd3c1a8802300da 0xe1410487d68027 0x13411382f480af 0x15a02cc60100b2) (w 0x4c3f28147003a 0x13402c8037082e 0x2014119867c803b 0x29c06e867c80af)) (q (w 0x7c0a7406d8156 0x1cb41bd843c803f 0x164009847b006e 0x7401140a1809a) (w 0xdc009847b0d8a 0x137a052c04d00b2 0x2bc18d82730fda 0x28402680370e4e))))) (q (q (q (q (w 0x11ec23a80a5014e 0x137a050c01300b2 0x1b405040a7809a 0x4c23d8475014a) (w 0xa4418b406d80b2 0x120405380230f92 0x13401b801d0026 0x8a050c06d00b2)) (q (w 0xdc00e80130d8a 0x8a052c059009a 0x7405280a1003e 0xa441c6806e803b) (w 0x13401b80130f92 0x29c03680590902 0x7c3ce80a6803f 0x7e02c804d006e))) (q (q (w 0x7400f80570399 0x13402c80370026 0x76204817c8027 0x3f200fc0130c09) (w 0x182026c0df02ba 0x4c1af40578026 0x34c14b405986b2 0x17c079406182ce)) (q (w 0x184092811b0246 0x1eec14b80230166 0x1c0d2804d02ce 0x17e0568058809b) (w 0x180a030c46d1025 0x384339406d8f96 0x2861e3868480df 0x3aa052c48d0f1d)))) (q (q (q (w 0xcac3e640a7815a 0x60407c40ab8a42 0xfc008816b01a6 0x62c3d340af8016) (w 0x306248857f09da 0x3462df82110b81 0x17f403381bf01ad 0xc401a85f30bfe)) (q (w 0x1c142a685cd0502 0x304248857f0b02 0xd61e585690bf6 0xd42cb82110b29) (w 0x434317860501a2 0x2bc166874508a6 0x1db41ae80210506 0x122423d82a70676))) (q (q (w 0x12c10686db0876 0x81c055838f0f0a 0x8640b80eb0732 0x1c4c3a480f50309) (w 0x234111828506ba 0x1ea43168785053a 0x11ec21d80210092 0x863fd86db0912)) (q (w 0x1da008c011066d 0x110a01ac2dd015a 0x552046c4410db2 0xb427840ab8566) (w 0x1a40218031098a 0x1ebc283402d8566 0x1e0412740438192 0x2be23d8604815b)))))) (q (q (q (q (q (w 0x306230813b08c9 0x12438080a30175 0x1da05dc0070f52 0x2643004077864a) (w 0x34e1dc821481a3 0x35e171803505bd 0x191206ec1ab0a9d 0x71c0ba40df865e)) (q (w 0x3ce359827881d7 0x112207ac40d0ec9 0x33434740f98612 0x67c40340fb8312) (w 0x166150805881fb 0x1cd2056c0ad05bd 0x35a083c7c30f7e 0xe3411786390542))) (q (q (w 0x121c040803681af 0x16d2040c27d070e 0x4262cf85db0d46 0x16742d986a30b9d) (w 0x168435185e68217 0xbc42c7410d8b6e 0xe4c2f282b30b96 0x121c3c9808104fa)) (q (w 0x11040bc87848227 0x121c3c98119902e 0xac42c741138226 0xac42cf411f8b16) (w 0xac42e441238b46 0x44c2ec41278b96 0x19ac34487088253 0x10cc0c780cd0252)))) (q (q (q (w 0xe4c09383950246 0x121c3c9811f04fa 0xb52089c0810226 0x42a08fc4870f26) (w 0x47c1c383950226 0x39208fc27d0726 0x116011804503ce 0x47c243878f01e5)) (q (w 0xe1c1ca810a81cb 0x3ce089827d0726 0xbc42c286a30b0d 0x3cc08684870f26) (w 0x9f41ca83870226 0xf040a880da8217 0xb407780f106ca 0x13cc0dc84ad086a))) (q (q (w 0x14066818f09de 0x169c2c985bd0f2e 0xe1c1ca810d0216 0x121c3c9811304fa) (w 0x1a8c2dc400581e6 0xe5400285a30bea 0x44c040827d070e 0xe5408c8108800b)) (q (w 0x394089827d070e 0x19d424380050f26 0x1e0c20d4005890e 0x20605782d8805b) (w 0x1d52057c2f70bf9 0x8cc1bf40db8356 0x3be009802481cb 0x17f2078c1a10a9d))))) (q (q (q (q (w 0x3402040f38196 0x4c06e80248083 0x3ba084c165006e 0x12240b280370d3e) (w 0x4360ed85ba8217 0x17fc08680e901e5 0x42c084800502ca 0x8cc31540e9803e)) (q (w 0x3ce01b82ed071e 0xda06bc0d70d85 0x124a079c0f301ba 0x42621e8443034e) (w 0x3c400980e90f79 0x44e119862c821b 0x10206bc38d01ad 0x19d2020c0490346))) (q (q (w 0x62c07541198906 0x26e1d1809a81d7 0x11ca08fc79b051d 0x10cc0bd412388f6) (w 0x2ee0cf80ba824f 0x4a61fa81dd08c5 0x4ee0f4819903f9 0x49e064812700e1)) (q (w 0x220a1c1a10119 0x2611780ad0602 0x1b3a056c1c70a11 0xe4402b41478682) (w 0x1b4c1fd84fe80af 0xb7c0238076829f 0x1204012407785c6 0x556154825082a3)))) (q (w 0x2cc3d487810045 0x1f6003807d0e06 0x1e4c221848101ed 0xe3c1c040f78346) (w 0x56e1f8829482b3 0xaec3910701 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27447803922),(2,16980582641),(4,616566683673625954576391217304),(7,69827377897575),(8,1135028616763637933),(9,2089179),(13,1376383),(14,140754603090095),(15,1794174),(16,1139547609352544425),(18,2080936),(22,8855513644349353812142),(26,8560329704325131124887),(27,136904634491092),(32,9187446939188897054873),(33,1878219304249024549),(34,69520835555695440711450777),(38,596757225156414555084433989785),(42,9445872508402115772608),(43,1117020815391006889),(44,131406606549150),(45,4612172457769041330196),(46,16644751560),(47,122609909481623),(48,77682892754138443099218070),(50,128108541493467),(54,138553096568925),(55,127008023060649),(56,27985068067),(57,136905372786872),(59,1044962121572991129),(61,1441218405574623280),(62,72846340889416042764640409),(63,572017632393019474),(64,1139547608412659838),(65,9445881505703886594222),(66,117110874579102),(67,1603413424444440776),(69,10201538645),(70,9372081033452633653417),(72,62129588150313),(73,14463967798669093511201),(74,130857454854345),(76,14228324473),(77,594249001847615632919595925564),(78,9408974521053518610654),(79,7084378472408079827080),(80,213312839983132),(82,136905372475545),(83,118210721734807),(84,14966546581),(85,508965587872571433),(86,1711436583985127489),(87,16108044397),(88,136352327213097),(90,16107151469),(91,77378373754336014173978780),(92,7416460405278793474198),(93,968384433689534617),(94,195720317820963),(96,210015244501039),(97,1342132618984276011),(99,229255355883602),(101,1720444884228071486),(103,195720653889581),(104,16644735128),(105,4464621033075925188664),(107,136904701567177),(109,1153058409308037273),(110,136904701190297),(111,8855482112003995672712),(113,140203236516055),(114,130857454854359),(115,60453375291632827289624663),(116,139104932937947),(117,11363757346092111659033),(119,1794216),(120,16711999657),(121,136903896236201),(122,1058472920455176358),(123,16712081561),(124,37782916783066031587999818),(125,229252536803348),(126,855776849074315417),(129,1039901975233796389302084026428),(130,13355951675504417628234),(131,140754603040983),(132,9372081033455855272105),(133,139104932815041),(134,1121528264315855017),(135,1342130966160039973),(136,106114617516182),(137,15503909017),(138,208915598581789),(140,17114800321),(143,6369439220162021088419439046000696),(144,1080995317913796767),(145,1148557009912447166),(147,229253879103523),(148,1720444884227727407),(149,14295834776),(150,15704498285),(151,1459212463790161989),(152,25503285373),(153,208922914324605),(154,94911671576630869910372378),(155,210015244656687),(156,7261894953888395529930011390181423),(157,9445881489759759892649),(158,172631714676778),(159,1884259),(161,1144052860528885929),(162,129758144315567),(163,1720444882751332383),(165,131954281152573),(166,58337681405927365620785305),(167,14094924830806597451855),(168,141303956250792),(170,8892375592454497812616),(171,136903493451961),(172,136905171460265),(173,1765473183786131486),(174,130857387499689),(180,17114652887),(184,139654083764331),(190,140754603065519),(193,1071983718196306071),(215,14362935381),(222,8855482102657811251336),(225,25502392365),(226,169329153212461),(232,58337681405931763935813792),(233,14899929112),(234,16913113277),(236,1153058409979125913),(242,16980582593),(250,1148557009375445183),(252,1148554809949536449),(253,1148514123589558422),(256,1148557008972718273),(266,4464621033075992297528),(270,14131205879983705538667),(272,140203773485247),(274,139654084771951),(283,1612406321725628489),(287,231453775061079),(289,1144046262788341919),(298,136904768299161),(299,16712081577),(300,563012082405621825),(304,129206509420740),(308,21542477865),(310,23891632173),(315,1071985918696136874),(316,13423018069),(320,69826370871322),(323,25502392433),(325,1747605571018260508),(326,777516413555760086305770479635),(329,1044948926493917320),(332,15906611389),(333,120410818715801),(338,1441221707330756649),(341,139654688743655),(343,140204713123993),(349,136902687924377),(352,140754199847065),(360,1387192253818609724),(363,26106159122),(365,14228717720),(368,136905372278937),(372,8892375579808369025160),(374,14363033752),(375,900803496478695448),(377,139654688809153),(378,14228717689),(381,1121523314298724505),(386,2535573579910046760885642238582844),(390,229254751805527),(401,508967238213574697),(403,3431499767861028945948),(410,1153060608600088769),(415,1720444883556851791),(417,3505286745255513014302),(426,9408897951063156121801),(448,130857454854313),(468,1630365194897940522),(471,129758144225455),(480,26374594578),(490,3416427),(493,139104395894977),(496,563012083210747952),(510,1085496718316462281),(514,132507192058014),(519,131407411994782),(589,13134644792563941941321),(591,26374062098),(592,26642497554),(593,27179368466),(594,220457182003228),(595,131957100691567),(596,66527702040617),(598,3481897),(599,3547457),(602,216059135492124),(603,217708402933788),(604,8560194582591139291289),(605,222656205258780),(607,213860246470686),(609,217708537167902),(610,1387141674337247251),(612,3383643),(613,140204444229785),(618,1085498367583903945),(621,3252519),(624,25300918354),(630,3449141),(635,3416379),(637,140203773452446),(641,13826007231),(643,27985199186),(646,140203907727553),(648,59380205101097),(649,3219787),(651,1148557009375445182),(652,3449173),(653,1720444883825385534),(655,20670062633),(658,136904701452472),(659,563016479579504681),(662,140754602934383),(663,3449189),(665,1153061708111863998),(666,140754200436905),(669,3481959),(670,120960709206169),(671,3088747),(673,3481963),(675,869299193029902486),(677,544997684500004920),(678,3481969),(679,136904701313193),(680,27716763730),(681,563012083009388585),(684,1387168615258095672),(685,68727060496425),(688,563016481458847800),(689,9298240007917838966981),(692,15705358435),(693,1135026967160651972),(695,1148557008704118959),(696,169328549011481),(700,140754602934465),(701,16644751512),(764,229255489929253),(775,120960977641674),(782,1720507014486941758),(786,1630365194897940554),(787,16644751572),(788,14362935417),(790,14430027929),(792,66527030820929),(793,172631714512922),(794,169332911382564),(795,215509513912350),(796,127008492937417),(798,208915598811201),(801,139104127639708),(803,129758144454826),(804,563012082405703748),(805,4685824317278831083548),(807,139101912703165),(809,10201243669),(811,138554573144173),(814,1148554810352296158),(815,16040845503),(818,8560329682882036834440),(820,195720318345252),(823,207266465431617),(824,127008023060630),(827,1148557009039884481),(828,16712007833),(829,195719982514212),(831,1153060609002922204),(832,544996034964029478),(833,3383679),(835,4686017992406457630776),(837,56629412765737),(838,139104932602040),(840,66524211871764),(841,8560329687829839159432),(843,129207516225690),(845,3416445),(849,56630352289833),(851,206716306726953),(853,563016480049340472),(859,3416421),(860,3416373),(866,1153061707843354831),(867,1612358493171146790),(868,196819494158374),(870,136905372786881),(874,172631714676762),(877,17181909161),(879,120960574529689),(881,176480139984961),(882,16712081601),(884,208915598762044),(886,1711436585461702721),(887,1040425),(888,1148557009375559868),(889,136905372541121),(890,1720444884228071518),(892,13577312605488510672937),(893,1139539913106489500),(898,3449191),(902,14765695177),(903,1612350796187099206),(904,16644636824),(905,1121514515453911176),(906,136902688047273),(907,25233924161),(908,25502392412),(911,140204712902849),(912,229252201381924),(913,210015244632129),(914,4685981961960171487302),(917,140204444229816),(918,1148557009912447198),(924,1148547113099706558),(927,140204444623079),(928,140204444623080),(929,105561505800233),(930,139103053717676),(931,140204444549313),(934,131957302050973),(936,1720444883825385566),(939,136905372475561),(941,105564391579761),(942,1387177408465182745),(943,25502392428),(944,7416419872882147139732),(945,68727060570153),(947,138554572800168),(951,14362542153),(958,130857655943342),(961,140202699579566),(962,14430019734),(963,118211795402900),(964,139652608213087),(966,25703497810),(969,17181909145),(974,140754200355017),(977,72845197051658138817970329),(980,14899929241),(982,206721072300153),(983,218259165700130),(985,131956831412335),(990,139654890127590),(991,140754603040943),(992,127008023060633),(995,140754198929449),(997,119860995530845),(999,195720318345284),(1004,563009333626634322),(1008,17114448063),(1013,1139541563380416668),(1018,121510733455532),(1019,1139547610694721729),(1022,16711753897),(1024,2398355985748246003748),(1025,130857387614374),(1026,1148549312122904727),(1030,1148510824853397657),(1031,15503794345),(1034,1148536115231531161),(1035,14295793816),(1037,968380035508781209),(1038,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314683,get4 s2314683 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314683 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x57e01d80010519 0x1d9a0b2c3910cc9 0x154a0b5c4a7071e 0x16420b7c5ff031e) (w 0x5c40b781758996 0x129c1c785a502d6 0x16da0b5c5fd0c06 0x5be04885b90156)) (q (w 0xd8c0b785110b81 0xacc276810282df 0x17042f5814b0a3e 0x16940b783b90bee) (w 0x3a402a831d0bfa 0x1e0c0f481d70676 0x1cb423d817d0246 0x11ec36d816b07ce))) (q (q (w 0x17f202ac22502d6 0x2ae2f985a50156 0x392074c6ed0bf9 0x1dbc02a84a707ce) (w 0x3962e680550cf2 0x39402a83e70129 0x124c3ce4055894e 0xb1401383c0812b)) (q (w 0x99c12d40278c92 0x25c31b8513004e 0x118423280c107e6 0x15b434185730a32) (w 0x9e18583c50892 0x95c34d863d0bfd 0x1c62060c45f004a 0x39634d844700da)))) (q (q (q (w 0x17fa081c01900d5 0x1692091c69b050e 0x16920a5c0cd0eae 0x52c0b687c70a6a) (w 0x70409185bb091a 0x7c060c0c10d72 0x304302401f81ca 0x4f408082768183)) (q (w 0x12041ff847303ae 0x704226831d016a 0x1d7c09684f7003e 0x10a00fc0c10d36) (w 0x7040c686350ab2 0x14342dd40438d72 0xc841ff84b70086 0x70c09682710c02))) (q (q (w 0x1a6c0e0875f089a 0x4c2f98123003e 0x1ebc05f86328087 0x43c09e40b58606) (w 0x13dc05a85f88183 0x1a6c0e0844d0ebe 0x1b5408180c2816b 0x141c0358097027a)) (q (w 0x1d7c27b82bd0066 0x1a6c08a81c1089a 0x13940af8135063e 0x129425d84d3099a) (w 0x9c427b81c300e2 0x70422680790ebe 0x1ae40e081730d36 0x1a6c3af812d0746))))) (q (q (q (q (w 0xc416b828a8067 0x1d7c13885070066 0x5cc34d844d00f2 0x1292018c6b90382) (w 0x1d7c13884cd0386 0xce34d81c1089a 0xa401980510075 0x1e40b68031057a)) (q (w 0x7040b9869b089a 0x2d425b40298d72 0x70422682710642 0xa434d875f022e) (w 0x7e00f86008063 0x1ae40c9875d064d 0x11341388029022e 0xce34d875f0382))) (q (q (w 0xae400f82fd0b22 0x22c019858a8077 0xee17e801f0076 0x1b415c80330b1d) (w 0x1a6c0e08447089a 0x7e00f803b0062 0x141c27282b50945 0x1a6c3748369026a)) (q (w 0x302019c11709ee 0xac0358019012e 0x134c27b86e9026a 0x9c425d84e5094a) (w 0x1d7c08b81c1089a 0x1aa00cc0290d36 0x2fc0d881b503c6 0x141c01880190002)))) (q (q (q (w 0x13dc25284d306d2 0x11341388029022e 0x634d875f0382 0x176429e80330bc9) (w 0x45403a8633017e 0x1d7c226831d0002 0xa427b869b0382 0x60218605003e)) (q (w 0x1ea438980a30109 0x59c0d287a28033 0xa61f48214803f 0x1e0a015c40b02b1) (w 0xc62bc801d803a 0x261c682fb0011 0xce1c8822f00ed 0x9a01dc7c105e9))) (q (q (w 0x15b434184c90dea 0xac41e280f90892 0x7ec3c14027863e 0xccc32740518092) (w 0x190a035c67708b2 0x42036c4530dbe 0x90c0f94011802a 0x1d6053878480e3)) (q (w 0xd2038c22100e1 0x18e433883890806 0x136c06c403589aa 0x1c423a40798986) (w 0x1c632e87bf08e2 0xa4a042c5630591 0x1a42045c007042e 0x8b40aa4097819a)))))) (q (q (q (q (q (w 0xf404487608147 0x1d1435586028113 0x16ec0c6831d0c4e 0x31434840a7886e) (w 0x58c07f40b5831a 0xd8418640bf872e 0x10e42fd85f30abe 0x2fc0de839100ae)) (q (w 0x17942dd818d016a 0xb1c0538015005e 0x1c3138089013e 0x5621b857b0c52) (w 0x1adc33486470259 0x12e410f86c90a6e 0x180c00882170bf6 0x7c06a862707b6))) (q (q (w 0x2fc092811b018a 0x10dc2bd8397000e 0x13200fc0150c52 0x1c1cb801f0146) (w 0x5421b857b0c52 0x5840038164803f 0x1c04580de809b 0x27e23f813a8117)) (q (w 0x18143c483ed00fd 0xd842ff8161013e 0x72c2f285f30566 0x17ec04580570022) (w 0x189c2bd801f009a 0x4600a8629086e 0x561b083c50fb1 0xe5c1c885ff0bf6)))) (q (q (q (w 0x86c13d82b304a6 0x1d1400b85f30c06 0x189c04480110fea 0x15ec31480070bca) (w 0x15ec0cf831d086e 0x18a4313870d086e 0x17fa003c5a5086e 0x64404b40118a96)) (q (w 0x189c10b82cf005e 0x1e21b80070c52 0x183c37d825d0c9d 0x18b200bc32b0536) (w 0x98200fc2cf040a 0x79c0a6402f8462 0x82402982e4809b 0xd741d7814503a2))) (q (q (w 0xb1c017804d0046 0x1d1422a8161003e 0x69400b8201066a 0xb2410c864e802f) (w 0x804012801708ba 0x17ea00bc33500da 0x164200fc5cd046e 0xe4c2e682f101ee)) (q (w 0x14b41f0402f8bca 0xe3c2ff85a502a6 0x3a2026c33b070e 0x17fc2a8856d00e2) (w 0xacc026813f005e 0x179419d80130be6 0x192017c5bb0376 0xcec01787890556))))) (q (q (q (q (w 0x87428d402f887a 0x4c302833b07ee 0x13407885fa809b 0xf9c140404d8bfa) (w 0x1a5c13280630efa 0x13400986050676 0x9543fe800b05d2 0xe542dd860503b6)) (q (w 0xbc22380130926 0xc12026c0ef0342 0x1542f982ff06c6 0xbc02687890902) (w 0x15d42a186250bfa 0x17fc1dd81c701d2 0x17f424080550b76 0xbc02687890056))) (q (q (w 0x15cc11f85e480a7 0x16ec1b085ff0c7a 0x17cc01787890902 0x14e02985fb009a) (w 0x1e2424087430bfd 0x14c2d2804d005e 0x117c0788024805f 0x3c17985fe809b)) (q (w 0x13422f802f0bf6 0xbc19d81f90c0a 0x3bc3ab810c801f 0xba026c00f005e) (w 0xbfc18240538dca 0xd8c029852d0136 0x17cc00785fd025a 0x1343c484830382)))) (q (q (q (w 0x15aa007c02f0676 0x9d41d6402f8ac6 0x4c042802f009b 0x205a017c657076e) (w 0x1044209802300ea 0x1c92017c657005e 0x1ea4316833b043e 0x15e1c7810880a7)) (q (w 0x18e33d82c301f5 0x25200dc0f30035 0xac2fd40098012 0x21c3b1849b0b4a) (w 0xae20f85cd0572 0x124c3de80db05a1 0x15cc29784ed0056 0x71c3b1863d0b4a))) (q (q (w 0xae2dd841f088e 0x111c0d781430081 0x76402040658572 0x17fc03281af0902) (w 0xae416d82b90056 0x117c08987bc8057 0x1812020c279088e 0xac0d480410e56)) (q (w 0x9e401580a504f2 0xae4176402b835e 0x10601583930cf2 0x15cc27680cd01d5) (w 0x16442dd85f3015a 0x50c2d284430346 0xe4c3a084470de6 0x35c01b40658056))))))) (q (q (q (q (q (q (w 0xac15c804100ca 0x181415c801a8083 0x194c02d401b8026 0x153437c85a50066) (w 0x16ec02a81870aea 0x120c1aa84430892 0xac223879d0012 0x2602085ff078a)) (q (w 0x16943b187470b75 0x1042ff802b101e 0x16c013860480b7 0x1042ff8009001e) (w 0x6c2f982b90f96 0x10400a85fe8013 0x17ec2f987cb0562 0xae4004800f806e))) (q (q (w 0x241c6800e8013 0xb9a004c2b90056 0x3e3f082350306 0x56402823305cd) (w 0x6e22381430049 0x10e2013c1f50a2d 0x207402f402b8cde 0x1c24280308083)) (q (w 0x12c20788028063 0x38407a85030a8e 0x15bc36280828097 0x15bc3c1405b88fe) (w 0x12dc06484a080bf 0x1b6115802280cb 0x7a038c18d0389 0x169200fc57f0e0a)))) (q (q (q (w 0x17fc2dd85fd0646 0x2ac2f2405580aa 0x17ec34585a480eb 0x1fe2dd8157041a) (w 0x176403f81510881 0x1fe00286030012 0x180c041c36104b1 0x4c2f982b30b76)) (q (w 0xabc2c840858bca 0xe4c3ad85fe810f 0x120404285fe8113 0x22400680190036) (w 0x242ec87930cf2 0x182006c5910c06 0x39c2f287a90092 0x3742fd82c10356))) (q (q (w 0xb8404685ff0576 0x662c886030356 0x68c039855b0bfd 0x169400685fb0312) (w 0x16442dd86030032 0x1e4c23d8024801b 0x1b8a00cc591001a 0x1c8a00dc2a507da)) (q (w 0xd8415887b30f1a 0x176423d85f30c0a 0x8416085fb006e 0x142c885bb01ba) (w 0x187201bc019001a 0x18140ed87b3003e 0xaec00285bb010e 0xdc00685910032))))) (q (q (q (q (w 0x162c8801901ba 0x1417887fd0b99 0x20416d400d8bca 0x6622f804f0042) (w 0x14bc1b6820d102d 0xbc1b0844b0ae6 0x110c2a783950bf6 0x180c00481bb0bb2)) (q (w 0x34002804f0b76 0x3400280190342 0x66010808c8013 0x68400c871505b5) (w 0x340048005009e 0x363b186028013 0x24012873f00fd 0x3c39c80548033))) (q (q (w 0x2400c80e3002a 0x181413482a4801f 0x16ec00c85ff001e 0x152007c0090b4a) (w 0x6c302847b020e 0x17fc2dd85a50bf6 0x3400780090032 0x242d280190bfe)) (q (w 0x1a8c2fd400d8b76 0x180c0eb847b0a66 0x2443b188010bfa 0xacc0dc8153019a) (w 0x16940ca80130be6 0x342f280190bfe 0x942dd8009000a 0x4c2f940058012)))) (q (q (q (w 0x11c40be87828013 0x1cac34687bc801b 0x14379819d000a 0x120c0d38024801f) (w 0x14007879d0a4a 0x464002400f8b9a 0x79437287bc8027 0x181200ac00508be)) (q (w 0x5600280150232 0x9b4262857100c9 0x6635b86b90e42 0x9400286cd00ad) (w 0x1408c8447002a 0x7e02f805a8037 0x6c3018021004a 0x180a00dc015000a))) (q (q (w 0x1fdc03a40218ab6 0x6c00280210216 0x5d4012401b8b4a 0x6c00285a5031e) (w 0x1b34002401b8bfe 0x5407880150036 0x4e0098024800b 0x5400980dd05b5)) (q (w 0x16002800f0472 0x14300400f8c4e 0x5601885ba8027 0x23c0e7811d0fd5) (w 0x6e23e867f07fe 0x1bc400d804d0c9d 0xffc23e83d10cfe 0x1400a86008037)))))) (q (q (q (q (q (w 0x860038012802b 0x1e1a017c00501a1 0x157c38b4037807a 0xbd201ec6030086) (w 0x10e00280d10176 0x6c00a803d0025 0x6e0888024802b 0x166201ec0050c15)) (q (w 0x142f6404d800a 0x156002861e809f 0x170a02bc0050c31 0x142d6405b800a) (w 0x186002871080bf 0x172032c0050161 0x1404e405d800a 0x1540c685c4800b))) (q (q (w 0x1d61c5838080e7 0x8cc401865f05cd 0x16ea03fc0e1030a 0x12403f4081831a) (w 0x1d6202807480ff 0xb203fc19f00fd 0xe5c03e402d8292 0x10e021800e80fb)) (q (w 0x17ca022c19b0089 0xd342f940858692 0x22619585f2810f 0x17ca045c3130be5) (w 0xbf419b408d8632 0x1ae23f806a811f 0x7623e801d004d 0x9e04580a90119)))) (q (q (q (w 0x8a045c503016d 0x206a042c087010a 0x1c7c0f4800d005a 0x1443d4400d88fe) (w 0x1460708546805b 0x21e02781930b19 0x2e2046c1910b49 0x8cc03b4047808e)) (q (w 0x5e00b800680ef 0x17f2023c0b3008d 0x8ec01440118022 0x17342ff85fb0e1e) (w 0x1812014c0110bfa 0x16ea048c5bb03b6 0x81c013402b8056 0x9e04482cd0592))) (q (q (w 0xc1c04983c10a0d 0x6cc03d81f700d2 0x159c27b8683095e 0x6e421c855f0aba) (w 0xac04085bb0122 0x181400980270102 0xa60578028804f 0xae0138169000d)) (q (w 0x142c11c812f0209 0xa42ff8011015e 0x1794064801d0006 0xc3429d8635056e) (w 0x159435c83d50a0e 0x17f42fd84390abe 0xe15c85690012 0x364033815b0d01))))) (q (q (q (q (w 0x127c27184d9026a 0x18c406482b70f5e 0x147c31a83610272 0x17ec2ff80710372) (w 0x14ec2af84f70d72 0x10e42b384af0aca 0x2400183a3002a 0x16ec0158081004e)) (q (w 0x14fc21c40038026 0xa6407805e804f 0x12d405082130f9d 0xa2015c637097e) (w 0x334031402980ca 0x19e117838480c7 0x51c19f812900f1 0x1c60dc811e80d3))) (q (q (w 0x1692019c03305e9 0x10e40cb807b8086 0x3b2049c5bb0113 0x1a9c2b284ad019a) (w 0x3542d2819702a6 0x1c17a806702ba 0xf9c2ff80030b76 0x1a9c40785a480cf)) (q (w 0x74a04ac5bb05ea 0x118419d800705f2 0x2542ae868300ce 0x19e30280030bb2) (w 0xac034803901f5 0xbac06781df0686 0x1a04343814f08c2 0x1ecc094812706c2)))) (q (q (q (w 0x14ec2ec85ff0bf6 0x1adc2ae86830aca 0x19c04084390abe 0x4c2dd80030c0a) (w 0x24403887228057 0x157435c84f70d06 0x16ec04084390abe 0x138201cc0030bb2)) (q (w 0xcc2d240678562 0x19c17c86a70b22 0xba019c5e50bb2 0xcc2dd403b8076) (w 0xe400185fd067a 0x24c063855e8067 0x176415880330bf6 0xce00180390bfa))) (q (q (w 0xc01cc03b000d 0x157434187510bf6 0x222019c0330bfa 0x18142dd80330006) (w 0x18c2fd40338026 0x157c35b85d90b4a 0x10c2dd87ad0077 0xc17a800f07fa)) (q (w 0xae009802b0066 0x10c0b4803b0871 0xc040800f0b76 0x5c001c0130056) (w 0xea40c98026802f 0x9e2fe8591044a 0x78c03c83c70179 0x1a1c363814f0c96)))))))) (q (q (q (q (q (w 0x157c35b80cf06c2 0x1a0c09b85650a76 0x1a015c4390aba 0x15c401585fb0096) (w 0x1bbc21c855f0d72 0xc2c880250326 0x640d680ca8057 0x157c2ae826b0d06)) (q (w 0x64c21c801101a6 0x17f42c88225004e 0x6603780608023 0x5c008c02b0021) (w 0x11c088806c802f 0xbd4013c0490c5a 0xc00b8025001e 0x14c2fd40178022))) (q (q (w 0x12a42d2800700fe 0x17f411280af06c6 0x18142ff80170022 0xc00f80068023) (w 0x41c00340178022 0x7e001801108fe 0xa6413f803f05a5 0x1ac3a6808b0c9e)) (q (w 0x3415084190282 0x11cc090871f00b2 0xbc001847f03d2 0x48438f8059001a) (w 0x11fc00b81e908e6 0x4c00f80030022 0x9c17a8012801b 0x341ed8003005e)))) (q (q (q (w 0xf6c00740118006 0x9400680110006 0xe0068021003a 0x360b3838b0d25) (w 0x1692008c0030c05 0x3c017852700fa 0x1ea00bc0030c06 0x5c00186030a4e)) (q (w 0x1f400740178bb2 0x5c040808d005e 0x79c07e401785ea 0x3400580e100ea) (w 0x3600b80128017 0x17fa00bc80f0119 0x1ef200ec31f0ac2 0x76001801d0012))) (q (q (w 0xbd404c8027001d 0x4400e8081011a 0x4c2ec800d0072 0x2e407800a801b) (w 0x10e400880010abd 0x157c34d875e8003 0xd4003400f8872 0x1c03b8060803b)) (q (w 0x17fc012801d0716 0x441e2800e803b 0x4c200ec01d001f 0x157c34d85ff002a) (w 0x3c008801d0872 0x460018054801f 0x1200ec00303a9 0xc3de40058006))))) (q (q (q (q (w 0x860018072803f 0x4a001c003011d 0x6c04040278002 0x59c00e814c8037) (w 0x21402280230006 0xa7428180370036 0x1243d4853d0c5a 0x1642001c0270102)) (q (w 0x3400180270326 0xe00980070026 0x13a006c0130062 0x15cc026802d047e) (w 0x16c099805f0316 0x34040802100ca 0x5400480270ad2 0x2c04640038006))) (q (q (w 0xe0098003004e 0x9c00180810025 0x2052005c01f0007 0x36005800703d2) (w 0x36006808d0001 0x34017812b00c1 0x3403f8018801b 0xbbc0434015804a)) (q (w 0x5400340198326 0x13ec0208004800f 0x2340708051101a 0xc0f481690002) (w 0x32002c00d000e 0x2003c00702d2 0x3a00ac00d002e 0x3400380150032)))) (q (q (w 0x2002c013000a 0x132000c0050102 0x1940c5805f005a 0x402d800b004e) (w 0x20c02d4007800a 0xc02b8011000a 0x1c02782b3007a 0xe00580090002)) (q (w 0x62c026807f00b9 0xa4032805f00b6 0x140018001004e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h89 h91 h105 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1322 91)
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
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
  have u29 := (R (R (R Z4082 u48 48) u93 93) u112 112)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2314683 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1637,Z2837,(R (R Z4144 u48 48) u112 112)⟩,⟨(R u70 Z667 70),(R u70 Z1951 70),Z3295,(R u70 Z667 70)⟩,⟨Z1004,Z2280,Z3615,Z1004⟩,⟨(R u91 (R u89 Z1362 89) 91),(R (R Z2642 u113 113) u123 123),Z3884,(R u91 (R u89 Z1362 89) 91)⟩⟩,⟨⟨(R u71 Z313 71),Z1754,(R (R Z2880 u52 52) u64 64),Z4166⟩,⟨(R u71 Z720 71),(R u71 Z2004 71),Z3321,(R u71 Z720 71)⟩,⟨(R u70 Z1097 70),Z2339,Z3737,(R u70 Z1097 70)⟩,⟨(R u91 Z1410 91),(R Z2697 u114 114),Z4038,(R u91 Z1410 91)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u44 Z1810 44),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R u1 Z804 1),(R u44 Z2128 44),Z3384,(R u1 Z804 1)⟩,⟨(R u71 Z1146 71),Z2398,Z3805,(R u71 Z1146 71)⟩,⟨(R u29 (R u26 Z1488 26) 29),(R u50 Z2759 50),Z4098,(R u29 (R u26 Z1488 26) 29)⟩⟩,⟨⟨(R Z579 u108 108),(R u97 Z1890 97),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z579 u108 108)⟩,⟨(R u91 Z933 91),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3519,(R u91 Z933 91)⟩,⟨Z1200,(R u57 (R u50 Z2490 50) 57),Z3860,Z1200⟩,⟨(R u29 Z1549 29),(R Z2801 u114 114),Z4121,(R u29 Z1549 29)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u97 (R u65 Z1679 65) 97),Z2841,Z4154⟩,⟨(R u70 Z674 70),(R u7 Z1971 7),Z3303,(R u70 Z674 70)⟩,⟨Z1034,(R Z2297 u61 61),Z3633,Z1034⟩,⟨(R u26 Z1386 26),Z2679,Z4020,(R u26 Z1386 26)⟩⟩,⟨⟨(R u1 Z377 1),(R u97 Z1775 97),Z2896,(R u1 Z377 1)⟩,⟨(R u71 Z727 71),Z2043,Z3331,(R u71 Z727 71)⟩,⟨Z1105,Z2360,Z3763,Z1105⟩,⟨Z1420,(R Z2722 u61 61),Z4043,Z1420⟩⟩,⟨⟨(R u91 Z510 91),Z1841,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u91 Z510 91)⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3408,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1155 71),Z2419,Z3827,(R u71 Z1155 71)⟩,⟨(R u26 Z1500 26),(R u50 Z2766 50),Z4102,(R u26 Z1500 26)⟩⟩,⟨⟨(R u29 Z599 29),(R u6 Z1914 6),Z3245,(R u29 Z599 29)⟩,⟨Z952,(R u44 Z2225 44),Z3563,Z952⟩,⟨(R Z1212 u72 72),(R u50 Z2548 50),Z3866,(R Z1212 u72 72)⟩,⟨(R u91 Z1567 91),Z2807,Z4127,(R u91 Z1567 91)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u50 Z1707 50),Z2846,Z4158⟩,⟨(R u7 Z688 7),(R u71 Z1988 71),(R Z3313 u112 112),(R u7 Z688 7)⟩,⟨(R u6 Z1067 6),Z2311,Z3661,(R u6 Z1067 6)⟩,⟨(R u26 Z1390 26),Z2683,(R (R Z4024 u48 48) u112 112),(R u26 Z1390 26)⟩⟩,⟨⟨(R u26 Z424 26),(R u97 Z1783 97),Z2909,(R u26 Z424 26)⟩,⟨(R (R Z761 u8 8) u48 48),(R u57 Z2070 57),Z3341,(R (R Z761 u8 8) u48 48)⟩,⟨(R u7 Z1120 7),Z2365,Z3780,(R u7 Z1120 7)⟩,⟨(R (R u29 (R Z1450 u25 25) 29) u61 61),(R Z2750 u125 125),Z4047,(R (R u29 (R Z1450 u25 25) 29) u61 61)⟩⟩,⟨⟨(R u44 Z543 44),(R Z1850 u108 108),(R (R Z3184 u58 58) u64 64),(R u44 Z543 44)⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),(R (R Z2168 u105 105) u122 122),Z3443,(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114)⟩,⟨Z1168,Z2424,Z3833,Z1168⟩,⟨(R (R Z1529 u90 90) u93 93),Z2781,Z4108,(R (R Z1529 u90 90) u93 93)⟩⟩,⟨⟨(R u6 Z635 6),(R u6 Z1925 6),(R (R Z3258 u123 123) u125 125),(R u6 Z635 6)⟩,⟨(R Z977 u52 52),(R u44 Z2232 44),Z3569,(R Z977 u52 52)⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3875,(R (R u26 (R Z1293 u25 25) 26) u58 58)⟩,⟨(R u91 Z1579 91),Z2813,Z4131,(R u91 Z1579 91)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u97 Z1724 97),Z2855,Z4162⟩,⟨(R u7 Z701 7),(R u71 Z1999 71),Z3317,(R u7 Z701 7)⟩,⟨(R u70 Z1086 70),(R (R Z2327 u105 105) u125 125),Z3710,(R u70 Z1086 70)⟩,⟨(R u91 Z1406 91),Z2693,Z4029,(R u91 Z1406 91)⟩⟩,⟨⟨(R u26 Z440 26),Z1799,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u26 Z440 26)⟩,⟨(R (R Z789 u72 72) u112 112),Z2117,Z3376,(R (R Z789 u72 72) u112 112)⟩,⟨(R u7 Z1127 7),(R Z2381 u112 112),Z3787,(R u7 Z1127 7)⟩,⟨(R u29 (R u26 Z1482 26) 29),(R u50 Z2754 50),Z4093,(R u29 (R u26 Z1482 26) 29)⟩⟩,⟨⟨(R Z575 u108 108),(R (R Z1874 u5 5) u33 33),(R (R Z3206 u122 122) u125 125),(R Z575 u108 108)⟩,⟨(R (R Z919 u3 3) u27 27),Z2181,Z3500,(R (R Z919 u3 3) u27 27)⟩,⟨Z1191,(R Z2430 u112 112),Z3841,Z1191⟩,⟨(R u29 Z1537 29),Z2788,(R (R Z4115 u48 48) u112 112),(R u29 Z1537 29)⟩⟩,⟨⟨(R u6 Z651 6),(R u70 Z1944 70),(R (R Z3263 u123 123) u125 125),(R u6 Z651 6)⟩,⟨Z998,(R u44 Z2239 44),Z3593,Z998⟩,⟨(R u91 (R u89 Z1351 89) 91),(R (R Z2618 u52 52) u59 59),Z3880,(R u91 (R u89 Z1351 89) 91)⟩,⟨Z1623,Z2820,Z4139,Z1623⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1638,Z2838,(R (R Z4145 u48 48) u112 112)⟩,⟨(R u70 Z668 70),Z1958,Z3297,(R u70 Z668 70)⟩,⟨(R u29 Z1013 29),Z2283,Z3616,(R u29 Z1013 29)⟩,⟨(R u91 Z1365 91),(R (R Z2644 u113 113) u123 123),Z3886,(R u91 Z1365 91)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1768 u3 3) u33 33),(R (R Z2881 u52 52) u64 64),Z4167⟩,⟨(R u71 Z721 71),Z2011,Z3325,(R u71 Z721 71)⟩,⟨(R u70 Z1100 70),Z2346,Z3746,(R u70 Z1100 70)⟩,⟨(R u91 Z1411 91),Z2700,Z4039,(R u91 Z1411 91)⟩⟩,⟨⟨Z478,Z1828,(R (R (R Z3102 u108 108) u122 122) u123 123),Z478⟩,⟨(R u1 Z811 1),(R u44 Z2132 44),Z3385,(R u1 Z811 1)⟩,⟨(R u71 Z1150 71),Z2399,Z3806,(R u71 Z1150 71)⟩,⟨(R u29 Z1490 29),(R u50 Z2760 50),Z4099,(R u29 Z1490 29)⟩⟩,⟨⟨Z580,Z1892,(R (R (R Z3233 u59 59) u61 61) u64 64),Z580⟩,⟨(R u91 Z942 91),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3521,(R u91 Z942 91)⟩,⟨Z1202,(R u57 (R u50 Z2493 50) 57),Z3861,Z1202⟩,⟨(R u29 Z1550 29),(R Z2802 u114 114),Z4122,(R u29 Z1550 29)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2843,Z4155⟩,⟨(R u70 Z676 70),(R u7 Z1976 7),Z3305,(R u70 Z676 70)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R Z2299 u61 61),Z3641,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨(R u26 Z1387 26),Z2680,Z4021,(R u26 Z1387 26)⟩⟩,⟨⟨(R u1 Z386 1),Z1777,Z2903,(R u1 Z386 1)⟩,⟨(R u71 Z729 71),(R (R Z2059 u72 72) u112 112),Z3333,(R u71 Z729 71)⟩,⟨Z1110,Z2361,Z3775,Z1110⟩,⟨Z1421,Z2729,Z4044,Z1421⟩⟩,⟨⟨(R u91 Z519 91),(R Z1846 u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u91 Z519 91)⟩,⟨(R u26 Z856 26),(R (R Z2165 u105 105) u108 108),Z3413,(R u26 Z856 26)⟩,⟨(R u71 Z1156 71),Z2420,Z3828,(R u71 Z1156 71)⟩,⟨Z1522,Z2768,Z4104,Z1522⟩⟩,⟨⟨(R Z602 u5 5),(R u6 Z1918 6),Z3246,(R Z602 u5 5)⟩,⟨Z953,(R u44 Z2226 44),Z3564,Z953⟩,⟨(R Z1213 u72 72),(R u50 Z2560 50),Z3868,(R Z1213 u72 72)⟩,⟨Z1569,Z2808,Z4128,Z1569⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u50 Z1710 50),Z2847,Z4159⟩,⟨(R u7 Z694 7),(R u71 Z1991 71),(R Z3314 u112 112),(R u7 Z694 7)⟩,⟨(R u6 Z1073 6),(R (R Z2323 u105 105) u125 125),Z3663,(R u6 Z1073 6)⟩,⟨(R u26 Z1391 26),Z2690,Z4026,(R u26 Z1391 26)⟩⟩,⟨⟨(R u26 Z431 26),(R u97 Z1786 97),(R u57 Z2926 57),(R u26 Z431 26)⟩,⟨Z771,(R u57 Z2076 57),Z3372,Z771⟩,⟨(R u7 Z1122 7),Z2372,Z3783,(R u7 Z1122 7)⟩,⟨(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R Z2751 u113 113) u125 125),Z4090,(R (R u29 (R Z1451 u25 25) 29) u61 61)⟩⟩,⟨⟨Z554,(R Z1851 u108 108),Z3198,Z554⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),(R (R Z2169 u108 108) u122 122),Z3446,(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114)⟩,⟨Z1181,Z2425,Z3835,Z1181⟩,⟨(R (R Z1530 u90 90) u93 93),Z2782,Z4109,(R (R Z1530 u90 90) u93 93)⟩⟩,⟨⟨(R u6 Z638 6),(R u70 Z1935 70),(R (R Z3259 u123 123) u125 125),(R u6 Z638 6)⟩,⟨Z979,(R u44 Z2233 44),Z3570,Z979⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3876,(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩,⟨(R Z1584 u93 93),Z2814,(R (R Z4132 u48 48) u112 112),(R Z1584 u93 93)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1730,Z2856,Z4163⟩,⟨(R u7 Z706 7),(R u71 Z2000 71),Z3318,(R u7 Z706 7)⟩,⟨(R u70 Z1089 70),(R (R Z2328 u105 105) u125 125),Z3716,(R u70 Z1089 70)⟩,⟨(R u91 Z1407 91),(R Z2694 u114 114),Z4035,(R u91 Z1407 91)⟩⟩,⟨⟨(R Z443 u2 2),Z1800,Z3096,(R Z443 u2 2)⟩,⟨(R (R Z790 u72 72) u112 112),(R u44 Z2119 44),Z3378,(R (R Z790 u72 72) u112 112)⟩,⟨(R u7 Z1130 7),Z2382,Z3789,(R u7 Z1130 7)⟩,⟨(R u29 Z1485 29),Z2755,(R (R Z4094 u48 48) u112 112),(R u29 Z1485 29)⟩⟩,⟨⟨(R Z576 u108 108),(R (R Z1875 u5 5) u33 33),(R (R Z3207 u122 122) u125 125),(R Z576 u108 108)⟩,⟨(R (R Z924 u3 3) u27 27),(R Z2196 u59 59),Z3501,(R (R Z924 u3 3) u27 27)⟩,⟨Z1193,(R Z2431 u112 112),Z3854,Z1193⟩,⟨(R u29 Z1538 29),Z2793,Z4117,(R u29 Z1538 29)⟩⟩,⟨⟨(R u6 Z653 6),(R u70 Z1946 70),Z3291,(R u6 Z653 6)⟩,⟨Z1000,(R u44 Z2243 44),Z3596,Z1000⟩,⟨(R u91 Z1354 91),Z2626,Z3881,(R u91 Z1354 91)⟩,⟨Z1634,Z2823,(R (R Z4141 u48 48) u112 112),Z1634⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u97 (R u65 Z1670 65) 97),Z2839,(R (R Z4146 u48 48) u112 112)⟩,⟨(R u70 Z670 70),(R u7 Z1967 7),Z3299,(R u70 Z670 70)⟩,⟨(R u29 Z1022 29),Z2287,Z3619,(R u29 Z1022 29)⟩,⟨(R (R u91 Z1373 91) u123 123),(R (R Z2646 u113 113) u123 123),Z4015,(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1769 u3 3) u33 33),Z2890,(R u1 Z370 1)⟩,⟨(R u71 Z723 71),Z2023,Z3327,(R u71 Z723 71)⟩,⟨(R u70 Z1102 70),Z2348,Z3756,(R u70 Z1102 70)⟩,⟨Z1418,Z2707,(R (R Z4040 u48 48) u112 112),Z1418⟩⟩,⟨⟨(R u91 Z506 91),Z1832,(R (R Z3103 u108 108) u123 123),(R u91 Z506 91)⟩,⟨Z845,(R Z2142 u58 58),Z3386,Z845⟩,⟨(R u71 Z1152 71),Z2401,Z3823,(R u71 Z1152 71)⟩,⟨(R u26 Z1492 26),(R u50 Z2764 50),Z4100,(R u26 Z1492 26)⟩⟩,⟨⟨(R u29 Z590 29),(R u97 Z1895 97),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u29 Z590 29)⟩,⟨(R (R Z947 u67 67) u81 81),(R (R Z2221 u108 108) u123 123),Z3524,(R (R Z947 u67 67) u81 81)⟩,⟨Z1204,(R u57 (R u50 Z2497 50) 57),Z3862,Z1204⟩,⟨(R u91 Z1565 91),(R Z2805 u114 114),(R (R Z4124 u48 48) u112 112),(R u91 Z1565 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1693,Z2844,Z4156⟩,⟨(R u70 Z677 70),(R u7 Z1977 7),Z3308,(R u70 Z677 70)⟩,⟨Z1057,(R Z2302 u61 61),Z3644,Z1057⟩,⟨(R u26 Z1388 26),Z2681,Z4022,(R u26 Z1388 26)⟩⟩,⟨⟨(R Z391 u25 25),Z1778,Z2907,(R Z391 u25 25)⟩,⟨(R u71 Z730 71),(R (R Z2061 u72 72) u112 112),Z3335,(R u71 Z730 71)⟩,⟨(R u7 Z1116 7),Z2362,Z3776,(R u7 Z1116 7)⟩,⟨(R u29 Z1430 29),(R (R Z2747 u113 113) u125 125),Z4045,(R u29 Z1430 29)⟩⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z1847 u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z522 u67 67) u73 73)⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3417,(R u50 (R u26 Z860 26) 50)⟩,⟨Z1158,Z2421,Z3829,Z1158⟩,⟨Z1523,(R u50 Z2770 50),(R (R Z4105 u48 48) u112 112),Z1523⟩⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R u6 Z1920 6),Z3247,(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨(R Z973 u52 52),(R u44 Z2227 44),Z3566,(R Z973 u52 52)⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3873,(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩,⟨Z1570,Z2811,Z4129,Z1570⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1715 u2 2) u33 33),Z2849,Z4160⟩,⟨(R u7 Z695 7),(R u71 Z1993 71),(R Z3315 u112 112),(R u7 Z695 7)⟩,⟨(R u6 Z1074 6),(R (R Z2325 u105 105) u125 125),Z3689,(R u6 Z1074 6)⟩,⟨Z1392,Z2691,Z4027,Z1392⟩⟩,⟨⟨(R u26 Z433 26),Z1789,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u26 Z433 26)⟩,⟨Z777,(R u57 Z2080 57),Z3373,Z777⟩,⟨(R u7 Z1124 7),Z2374,Z3784,(R u7 Z1124 7)⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R Z2752 u113 113) u125 125),Z4091,(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩⟩,⟨⟨Z555,Z1852,Z3200,Z555⟩,⟨Z898,(R u44 Z2172 44),Z3469,Z898⟩,⟨(R Z1184 u8 8),Z2427,Z3837,(R Z1184 u8 8)⟩,⟨(R (R Z1532 u90 90) u93 93),Z2783,Z4111,(R (R Z1532 u90 90) u93 93)⟩⟩,⟨⟨(R u6 Z642 6),(R u70 Z1940 70),(R (R Z3260 u123 123) u125 125),(R u6 Z642 6)⟩,⟨Z987,(R u44 Z2237 44),Z3589,Z987⟩,⟨(R (R u26 Z1295 26) u58 58),(R (R Z2615 u52 52) u59 59),Z3877,(R (R u26 Z1295 26) u58 58)⟩,⟨(R Z1609 u64 64),Z2815,Z4134,(R Z1609 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1745 u66 66) u114 114),Z2857,Z4164⟩,⟨(R u71 Z714 71),(R u71 Z2002 71),Z3319,(R u71 Z714 71)⟩,⟨(R u70 Z1091 70),Z2329,Z3733,(R u70 Z1091 70)⟩,⟨(R u91 Z1408 91),(R Z2695 u114 114),Z4036,(R u91 Z1408 91)⟩⟩,⟨⟨Z460,(R u44 Z1801 44),(R (R (R Z3099 u108 108) u122 122) u123 123),Z460⟩,⟨(R u1 Z795 1),Z2124,Z3380,(R u1 Z795 1)⟩,⟨(R u71 Z1142 71),Z2394,Z3801,(R u71 Z1142 71)⟩,⟨(R u29 (R u26 Z1486 26) 29),Z2756,Z4096,(R u29 (R u26 Z1486 26) 29)⟩⟩,⟨⟨(R Z577 u108 108),Z1886,(R (R Z3209 u122 122) u125 125),(R Z577 u108 108)⟩,⟨(R u91 Z929 91),Z2214,Z3505,(R u91 Z929 91)⟩,⟨Z1194,(R Z2432 u112 112),Z3858,Z1194⟩,⟨Z1543,Z2794,Z4118,Z1543⟩⟩,⟨⟨(R u70 Z661 70),(R u70 Z1949 70),Z3292,(R u70 Z661 70)⟩,⟨Z1002,Z2276,Z3613,Z1002⟩,⟨(R u91 (R u89 Z1359 89) 91),Z2627,Z3882,(R u91 (R u89 Z1359 89) 91)⟩,⟨Z1635,Z2833,(R (R Z4142 u48 48) u112 112),Z1635⟩⟩⟩⟩,⟨⟨⟨⟨Z187,(R u97 (R u65 Z1673 65) 97),Z2840,Z4153⟩,⟨(R u70 Z673 70),(R u7 Z1968 7),Z3301,(R u70 Z673 70)⟩,⟨(R Z1027 u5 5),Z2289,Z3620,(R Z1027 u5 5)⟩,⟨Z1375,Z2678,Z4019,Z1375⟩⟩,⟨⟨(R u1 Z373 1),(R u97 Z1774 97),Z2893,(R u1 Z373 1)⟩,⟨(R u71 Z726 71),(R (R Z2033 u8 8) u48 48),Z3328,(R u71 Z726 71)⟩,⟨(R u70 Z1103 70),(R Z2351 u48 48),Z3757,(R u70 Z1103 70)⟩,⟨Z1419,(R Z2721 u61 61),Z4042,Z1419⟩⟩,⟨⟨Z507,Z1837,Z3158,Z507⟩,⟨(R u26 Z847 26),Z2161,Z3390,(R u26 Z847 26)⟩,⟨(R u71 Z1153 71),(R Z2404 u48 48),Z3826,(R u71 Z1153 71)⟩,⟨(R u26 Z1494 26),(R u50 Z2765 50),Z4101,(R u26 Z1494 26)⟩⟩,⟨⟨(R u29 Z596 29),(R u6 Z1912 6),(R (R Z3237 u59 59) u61 61),(R u29 Z596 29)⟩,⟨Z951,(R (R Z2222 u105 105) u123 123),Z3546,Z951⟩,⟨Z1207,(R u57 Z2499 57),Z3864,Z1207⟩,⟨(R u91 Z1566 91),Z2806,Z4126,(R u91 Z1566 91)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u50 Z1705 50),Z2845,Z4157⟩,⟨(R u70 Z679 70),(R u7 Z1978 7),(R Z3311 u112 112),(R u70 Z679 70)⟩,⟨(R u6 Z1063 6),Z2304,Z3645,(R u6 Z1063 6)⟩,⟨(R u26 Z1389 26),Z2682,Z4023,(R u26 Z1389 26)⟩⟩,⟨⟨Z421,Z1780,Z2908,Z421⟩,⟨(R u71 Z732 71),(R u57 Z2067 57),Z3339,(R u71 Z732 71)⟩,⟨(R u7 Z1118 7),Z2363,Z3778,(R u7 Z1118 7)⟩,⟨(R u29 Z1431 29),(R (R Z2748 u113 113) u125 125),Z4046,(R u29 Z1431 29)⟩⟩,⟨⟨Z527,(R Z1849 u108 108),(R (R Z3183 u58 58) u61 61),Z527⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3441,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1163,Z2422,Z3830,Z1163⟩,⟨(R (R Z1528 u90 90) u93 93),(R u50 Z2771 50),Z4107,(R (R Z1528 u90 90) u93 93)⟩⟩,⟨⟨Z633,(R u6 Z1923 6),Z3257,Z633⟩,⟨(R Z975 u52 52),(R u44 Z2231 44),Z3568,(R Z975 u52 52)⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3874,(R (R u26 (R Z1292 u25 25) 26) u58 58)⟩,⟨(R u91 Z1578 91),Z2812,Z4130,(R u91 Z1578 91)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u97 Z1721 97),Z2850,Z4161⟩,⟨(R u7 Z700 7),(R u71 Z1994 71),(R Z3316 u112 112),(R u7 Z700 7)⟩,⟨(R u6 Z1076 6),(R Z2326 u125 125),Z3696,(R u6 Z1076 6)⟩,⟨Z1393,Z2692,Z4028,Z1393⟩⟩,⟨⟨(R u26 Z437 26),(R Z1797 u67 67),Z3052,(R u26 Z437 26)⟩,⟨(R (R Z787 u72 72) u112 112),(R u57 Z2083 57),Z3375,(R (R Z787 u72 72) u112 112)⟩,⟨(R u7 Z1126 7),(R Z2379 u112 112),Z3786,(R u7 Z1126 7)⟩,⟨Z1481,Z2753,Z4092,Z1481⟩⟩,⟨⟨Z567,Z1860,(R (R Z3205 u122 122) u125 125),Z567⟩,⟨Z911,(R u44 Z2175 44),Z3472,Z911⟩,⟨Z1190,(R Z2429 u112 112),Z3839,Z1190⟩,⟨Z1534,Z2787,Z4112,Z1534⟩⟩,⟨⟨(R u6 Z648 6),(R u70 Z1941 70),(R Z3262 u123 123),(R u6 Z648 6)⟩,⟨Z995,(R u44 Z2238 44),Z3591,Z995⟩,⟨(R u91 (R u89 Z1350 89) 91),(R (R Z2616 u52 52) u59 59),Z3879,(R u91 (R u89 Z1350 89) 91)⟩,⟨(R Z1610 u64 64),Z2817,Z4136,(R Z1610 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1746,Z2859,Z4165⟩,⟨(R u71 Z717 71),(R u71 Z2003 71),Z3320,(R u71 Z717 71)⟩,⟨(R u70 Z1093 70),Z2335,Z3735,(R u70 Z1093 70)⟩,⟨(R u91 Z1409 91),(R Z2696 u114 114),Z4037,(R u91 Z1409 91)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u44 Z1804 44),(R (R Z3100 u122 122) u123 123),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R u1 Z798 1),Z2126,Z3382,(R u1 Z798 1)⟩,⟨(R u71 Z1144 71),Z2396,Z3803,(R u71 Z1144 71)⟩,⟨(R u29 (R u26 Z1487 26) 29),(R u50 Z2758 50),Z4097,(R u29 (R u26 Z1487 26) 29)⟩⟩,⟨⟨(R Z578 u108 108),(R u97 Z1889 97),Z3211,(R Z578 u108 108)⟩,⟨Z931,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3512,Z931⟩,⟨Z1196,(R Z2433 u112 112),Z3859,Z1196⟩,⟨Z1544,(R Z2800 u114 114),Z4119,Z1544⟩⟩,⟨⟨(R u70 Z664 70),(R u70 Z1950 70),Z3294,(R u70 Z664 70)⟩,⟨Z1003,Z2278,Z3614,Z1003⟩,⟨(R u91 (R u89 Z1360 89) 91),(R (R Z2641 u113 113) u123 123),Z3883,(R u91 (R u89 Z1360 89) 91)⟩,⟨Z1636,Z2834,(R (R Z4143 u48 48) u112 112),Z1636⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
