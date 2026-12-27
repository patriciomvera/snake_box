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
private def s1821721 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 114362498449544) (lf 3359031) (lf 141841429446674)) (node (lf 2080595991) (lf 999919527894007962) (lf 128655343566906) (lf 2080595991)) (node (lf 7315365933) (lf 129207851638955) (lf 7315365933) (lf 7315365933)) (node (lf 105016045559963) (lf 17181769912) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 1812111379) (lf 15906480331) (lf 3490145) (lf 1812111379)) (node (lf 15235063971) (lf 1040479) (lf 131957099724906) (lf 15235063971)) (node (lf 12819243183) (lf 139104396091597) (lf 12819243183) (lf 12819243183)) (node (lf 8389107771) (lf 210015244632158) (lf 8389107771) (lf 8389107771))) (node (node (lf 12282159251) (lf 7583965261) (lf 3391859) (lf 12282159251)) (node (lf 56628540153895) (lf 15504007363) (lf 56628540153895) (lf 56628540153895)) (node (lf 3959873587) (lf 140203907735787) (lf 3959873587) (lf 3959873587)) (node (lf 105015911309487) (lf 3187075) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 837756402579759250) (lf 680007) (lf 3441023) (lf 837756402579759250)) (node (lf 6789194545579406164104) (lf 1044962122311188646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015777091735) (lf 8855513644349823500462) (lf 105015777091735) (lf 105015777091735)) (node (lf 15235342531) (lf 3227925) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 13020446866) (lf 129206509478091) (lf 3359035) (lf 13020446866)) (node (lf 12819112095) (lf 6241869853) (lf 1785946) (lf 12819112095)) (node (lf 15906218155) (lf 1062978719843958954) (lf 15906218155) (lf 15906218155)) (node (lf 105015911276715) (lf 2072701) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 10403111059) (lf 6375989319) (lf 3424613) (lf 10403111059)) (node (lf 12013887651) (lf 140202699612367) (lf 139654083887216) (lf 12013887651)) (node (lf 12819226791) (lf 1080994218401956012) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021037) (lf 141304358887647) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 101165808402580) (lf 680003) (lf 3449251) (lf 101165808402580)) (node (lf 100617059377319) (lf 1053968771877191842) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550824099) (lf 132507192058031) (lf 12550824099) (lf 12550824099)) (node (lf 140200551866527) (lf 3416479) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 4093878299) (lf 12765570287955625001034) (lf 1376296) (lf 4093878299)) (node (lf 129204361732267) (lf 1908967) (lf 129204361732267) (lf 129204361732267)) (node (lf 828762948696850582) (lf 1657386792662171728) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1614019) (lf 3178785) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1679533) (lf 129207314768067) (lf 3277119) (lf 1679533)) (node (lf 12819095703) (lf 16980353243) (lf 2064508) (lf 12819095703)) (node (lf 15906349229) (lf 68727060930667) (lf 15906349229) (lf 15906349229)) (node (lf 855787295844221098) (lf 1711436585126035516) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 7748434236364146507923) (lf 13893198023) (lf 3408231) (lf 7748434236364146507923)) (node (lf 3020234789) (lf 778333) (lf 3020234789) (lf 3020234789)) (node (lf 62125695688745) (lf 69826572574827) (lf 62125695688745) (lf 62125695688745)) (node (lf 138551150198940) (lf 140754603065534) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 10404368998033204142098) (lf 1728659) (lf 3391869) (lf 10404368998033204142098)) (node (lf 819750800968704162) (lf 195720318058532) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1387141674337452052) (lf 131407411994831) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1144019320927797406) (lf 3383707) (lf 1144019320927797406) (lf 1144019320927797406))) (node (node (lf 12684861595) (lf 122610379350227) (lf 102266795671606) (lf 12684861595)) (node (lf 129204361715875) (lf 1908905) (lf 129204361715875) (lf 129204361715875)) (node (lf 12416639145) (lf 9445818464106941382832) (lf 12416639145) (lf 12416639145)) (node (lf 15503777987) (lf 3522857) (lf 15503777987) (lf 15503777987)))) (node (node (node (lf 1433759) (lf 6241755205) (lf 3359067) (lf 1433759)) (node (lf 10805821596) (lf 1135028616763637916) (lf 128658296356966) (lf 10805821596)) (node (lf 7449485359) (lf 132507057873101) (lf 7449485359) (lf 7449485359)) (node (lf 855786745484361882) (lf 140754468831452) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 10537312403) (lf 16040714439) (lf 3285391) (lf 10537312403)) (node (lf 1368103) (lf 876643) (lf 1368103) (lf 1368103)) (node (lf 131953275027624) (lf 69826572574799) (lf 131953275027624) (lf 131953275027624)) (node (lf 69823216705583) (lf 17249067249) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 102815008776339) (lf 14765670596) (lf 3539325) (lf 102815008776339)) (node (lf 10920724719606218145828) (lf 1612349146650951718) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11437260579666835947558) (lf 140203773452495) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 13356277955) (lf 3293453) (lf 13356277955) (lf 13356277955))) (node (node (lf 12684861589) (lf 122610245001371) (lf 138550679928886) (lf 12684861589)) (node (lf 1053937981860438178) (lf 130307900334251) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 11584834534455804051498) (lf 1728691) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 13356277897) (lf 3391797) (lf 13356277897) (lf 13356277897))))) (node (node (node (node (lf 1335443) (lf 127557309071496) (lf 3408183) (lf 1335443)) (node (lf 4228112407) (lf 1810525) (lf 131953878499386) (lf 4228112407)) (node (lf 11879686315) (lf 1071986469458690250) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648939) (lf 2097336) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10134659219) (lf 14832738501) (lf 3514795) (lf 10134659219)) (node (lf 11476983971) (lf 8523604047) (lf 138554169589866) (lf 11476983971)) (node (lf 11745452199) (lf 139104396091565) (lf 11745452199) (lf 11745452199)) (node (lf 8389107757) (lf 210015244632126) (lf 8389107757) (lf 8389107757))) (node (node (lf 12416376981) (lf 131955422773452) (lf 3424627) (lf 12416376981)) (node (lf 10846928735012546469922) (lf 15504007331) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12550856883) (lf 132507192090831) (lf 12550856883) (lf 12550856883)) (node (lf 105015911309471) (lf 3195139) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 981871590655615122) (lf 581655) (lf 3473791) (lf 981871590655615122)) (node (lf 1400875) (lf 1071984270166769830) (lf 1400875) (lf 1400875)) (node (lf 105015642742935) (lf 9372026984762365821102) (lf 105015642742935) (lf 105015642742935)) (node (lf 15235375299) (lf 3195163) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 147339658756124) (lf 129206375243971) (lf 3391803) (lf 147339658756124)) (node (lf 10671579287) (lf 8389369933) (lf 1884262) (lf 10671579287)) (node (lf 12685025453) (lf 1071985919098699946) (lf 12685025453) (lf 12685025453)) (node (lf 105015911276699) (lf 208915598770268) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 12013723795) (lf 7449731143) (lf 3457381) (lf 12013723795)) (node (lf 15235113123) (lf 140202699612319) (lf 139654889193596) (lf 15235113123)) (node (lf 16040452263) (lf 1135039063399170220) (lf 16040452263) (lf 16040452263)) (node (lf 139100906021021) (lf 141304358756543) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 101165808386184) (lf 679955) (lf 3187075) (lf 101165808386184)) (node (lf 127005875314855) (lf 195720318304324) (lf 127005875314855) (lf 127005875314855)) (node (lf 12550824083) (lf 140203907735759) (lf 12550824083) (lf 12550824083)) (node (lf 140200551833775) (lf 3449251) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 4093878293) (lf 12765570287955625000986) (lf 128654135607336) (lf 4093878293)) (node (lf 102815948431523) (lf 15638257833) (lf 102815948431523) (lf 102815948431523)) (node (lf 855784546461073558) (lf 1657386792662171696) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13758931139) (lf 3211559) (lf 13758931139) (lf 13758931139)))) (node (node (node (lf 13691617436) (lf 981897982156300482) (lf 3547567) (lf 13691617436)) (node (lf 14966579351) (lf 14832853149) (lf 2080894) (lf 14966579351)) (node (lf 8707709976289488486564) (lf 8389501035) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 855787295844221082) (lf 141304224653533) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1220629) (lf 14966972619) (lf 3424615) (lf 1220629)) (node (lf 335909) (lf 1585318752055590944) (lf 335909) (lf 335909)) (node (lf 1369121227842879528) (lf 69826572574823) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 138551150084252) (lf 140754602934462) (lf 138551150084252) (lf 138551150084252))) (node (node (lf 120407194837147) (lf 14698569923) (lf 3416479) (lf 120407194837147)) (node (lf 1035923583082487970) (lf 1892455) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1387139474911428628) (lf 131407411994799) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9371806279240076607646) (lf 3178765) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 14832345243) (lf 122610379350219) (lf 1490998) (lf 14832345243)) (node (lf 129205167055019) (lf 1925227) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515703) (lf 203416228479026) (lf 1515703) (lf 1515703)) (node (lf 15503843527) (lf 3309867) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 1695903) (lf 14027432139) (lf 3391835) (lf 1695903)) (node (lf 2617548835) (lf 1826911) (lf 131956831289446) (lf 2617548835)) (node (lf 7449468971) (lf 132507057873069) (lf 7449468971) (lf 7449468971)) (node (lf 1548349) (lf 140754468831420) (lf 1548349) (lf 1548349))) (node (node (lf 1286293) (lf 16040845519) (lf 3457393) (lf 1286293)) (node (lf 30239321546787) (lf 811043) (lf 30239321546787) (lf 30239321546787)) (node (lf 1466419) (lf 69826438324327) (lf 1466419) (lf 1466419)) (node (lf 69823216705567) (lf 17249050865) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 120407194820755) (lf 14765670548) (lf 3359103) (lf 120407194820755)) (node (lf 101716705222823) (lf 131407143297191) (lf 101716705222823) (lf 101716705222823)) (node (lf 11437260579666835947542) (lf 140203773452463) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 13624713411) (lf 3162383) (lf 13624713411) (lf 13624713411))) (node (node (lf 14832345237) (lf 999920078253867210) (lf 139650191573046) (lf 14832345237)) (node (lf 3020251173) (lf 130307900137643) (lf 3020251173) (lf 3020251173)) (node (lf 11584834534455804051482) (lf 15168323762) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15638077637) (lf 3424565) (lf 15638077637) (lf 15638077637))))) (node (node (node (node (lf 1597587) (lf 1663051) (lf 3424567) (lf 1597587)) (node (lf 6375596055) (lf 6241869901) (lf 138550948364346) (lf 6375596055)) (node (lf 11611234469) (lf 1071986469458690218) (lf 11611234469) (lf 11611234469)) (node (lf 103916399648923) (lf 1900728) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10403094675) (lf 15906480325) (lf 3375461) (lf 10403094675)) (node (lf 12013854883) (lf 8523603999) (lf 139653681234026) (lf 12013854883)) (node (lf 12819226795) (lf 1135039063399416012) (lf 12819226795) (lf 12819226795)) (node (lf 8389107741) (lf 210015244501054) (lf 8389107741) (lf 8389107741))) (node (node (lf 12416360585) (lf 1728595) (lf 3473779) (lf 12416360585)) (node (lf 100616656707747) (lf 15772442819) (lf 100616656707747) (lf 100616656707747)) (node (lf 12282388643) (lf 132507192090799) (lf 12282388643) (lf 12282388643)) (node (lf 140200551866551) (lf 3219847) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 981886983818403986) (lf 1540282755110715414) (lf 3506559) (lf 981886983818403986)) (node (lf 10994736874783114616866) (lf 1071983720075411622) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 855785096552530086) (lf 9372026984762097385646) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8338874188302428700867) (lf 3244315) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 1417373) (lf 129207314784459) (lf 3522875) (lf 1417373)) (node (lf 12819095707) (lf 8389369885) (lf 1917034) (lf 12819095707)) (node (lf 15906250925) (lf 1941613) (lf 15906250925) (lf 15906250925)) (node (lf 105015911211163) (lf 208915598770236) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 12013756563) (lf 100949364644900102929465414) (lf 3539301) (lf 12013756563)) (node (lf 8338730055520019054755) (lf 122610177917086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1957999) (lf 16040583343) (lf 16040583343)) (node (lf 103916332482716) (lf 140203773386943) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 1269787) (lf 1794259) (lf 3219847) (lf 1269787)) (node (lf 100617059360931) (lf 195720318304292) (lf 100617059360931) (lf 100617059360931)) (node (lf 837769598262853778) (lf 140203907735727) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 140200551833759) (lf 3482023) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 6241624093) (lf 12765570287955624935450) (lf 138549740404776) (lf 6241624093)) (node (lf 129204227498147) (lf 1974505) (lf 129204227498147) (lf 129204227498147)) (node (lf 1515577) (lf 9445818464107210014928) (lf 1515577) (lf 1515577)) (node (lf 1679557) (lf 3309863) (lf 1679557) (lf 1679557)))) (node (node (node (lf 385055) (lf 1053955576194228418) (lf 3457359) (lf 385055)) (node (lf 14966841503) (lf 16980353229) (lf 138553095848026) (lf 14966841503)) (node (lf 1433647) (lf 8389533805) (lf 1433647) (lf 1433647)) (node (lf 855787295844155546) (lf 141304224653501) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 151734483853330) (lf 16040714443) (lf 3457383) (lf 151734483853330)) (node (lf 11275640994) (lf 1859683) (lf 11275640994) (lf 11275640994)) (node (lf 1369155862660497452) (lf 62129856897103) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1564735) (lf 140203706269886) (lf 1564735) (lf 1564735))) (node (node (lf 102814874558611) (lf 14698569875) (lf 3441021) (lf 102814874558611)) (node (lf 1035927981531660455) (lf 1612349146651181094) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1387141673934684180) (lf 140203773485263) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1597507) (lf 3195149) (lf 1597507) (lf 1597507))) (node (node (lf 10805813397) (lf 122610379350171) (lf 126456051843126) (lf 10805813397)) (node (lf 129205167022243) (lf 13355938164705535475754) (lf 129205167022243) (lf 129205167022243)) (node (lf 1515689) (lf 1859795) (lf 1515689) (lf 1515689)) (node (lf 126457663250626) (lf 3178801) (lf 126457663250626) (lf 126457663250626)))) (node (node (node (lf 1695919) (lf 13758980293) (lf 3490139) (lf 1695919)) (node (lf 2885984291) (lf 778331) (lf 138553901154406) (lf 2885984291)) (node (lf 7449468967) (lf 139104127639757) (lf 7449468967) (lf 7449468967)) (node (lf 4094124077) (lf 140754468700348) (lf 4094124077) (lf 4094124077))) (node (node (lf 3691175955) (lf 8781650092566125297862) (lf 3482023) (lf 3691175955)) (node (lf 30239724216359) (lf 7181492323) (lf 30239724216359) (lf 30239724216359)) (node (lf 450611) (lf 69826438291535) (lf 450611) (lf 450611)) (node (lf 69823216672799) (lf 141304291885296) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 120409073901723) (lf 14094467220) (lf 3383707) (lf 120409073901723)) (node (lf 101716168319113) (lf 1071984270166999238) (lf 101716168319113) (lf 101716168319113)) (node (lf 11437233557518980268054) (lf 9372026984762366017742) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15235326147) (lf 3211535) (lf 15235326147) (lf 15235326147))) (node (node (lf 14832607389) (lf 999920078253867162) (lf 1523770) (lf 14832607389)) (node (lf 4094042157) (lf 131407411962027) (lf 4094042157) (lf 4094042157)) (node (lf 105016045559987) (lf 17248886969) (lf 105016045559987) (lf 105016045559987)) (node (lf 15637979273) (lf 3473717) (lf 15637979273) (lf 15637979273))))) (node (node (node (node (lf 1597603) (lf 50033081278531) (lf 3473719) (lf 1597603)) (node (lf 10805829787) (lf 8389369947) (lf 139650460008506) (lf 10805829787)) (node (lf 12684992683) (lf 1071986469458493610) (lf 12684992683) (lf 12684992683)) (node (lf 103916399583387) (lf 17181769912) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12013707411) (lf 15906611405) (lf 3391845) (lf 12013707411)) (node (lf 15235080355) (lf 8523604059) (lf 138554572243056) (lf 15235080355)) (node (lf 16040452267) (lf 1135039063399415980) (lf 16040452267) (lf 16040452267)) (node (lf 11658900734477227884572) (lf 1720444884026638398) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 87970997764232) (lf 745555) (lf 3252619) (lf 87970997764232)) (node (lf 127004935774371) (lf 15772442787) (lf 127004935774371) (lf 127004935774371)) (node (lf 12282388627) (lf 140203907735783) (lf 12282388627) (lf 12282388627)) (node (lf 140200551866543) (lf 3293443) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1946378261) (lf 1794139) (lf 102265856147496) (lf 1946378261)) (node (lf 102816082665643) (lf 16175145191) (lf 102816082665643) (lf 102816082665643)) (node (lf 855785096552530070) (lf 1974385) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1613893) (lf 3277083) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1679517) (lf 129207314800843) (lf 3178813) (lf 1679517)) (node (lf 14966579355) (lf 14832853197) (lf 1966192) (lf 14966579355)) (node (lf 12684992677) (lf 7584194667) (lf 12684992677) (lf 12684992677)) (node (lf 102816351084699) (lf 208915598639164) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14161240211) (lf 14966989007) (lf 3359079) (lf 14161240211)) (node (lf 303139) (lf 139652943691934) (lf 303139) (lf 303139)) (node (lf 8781505959783715651750) (lf 62129856929895) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 138551150198956) (lf 140754603065566) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 50031738724379) (lf 1728707) (lf 3375485) (lf 50031738724379)) (node (lf 127005875298467) (lf 195719646969892) (lf 127005875298467) (lf 127005875298467)) (node (lf 1387141674337452068) (lf 140203773485287) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 860289795624386718) (lf 3547567) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 10537361557) (lf 12765570287405265141786) (lf 139649252048936) (lf 10537361557)) (node (lf 129205167038635) (lf 16175145129) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825655849) (lf 9445818464107209818288) (lf 3825655849) (lf 3825655849)) (node (lf 1630279) (lf 3408169) (lf 1630279) (lf 1630279)))) (node (node (node (lf 148439304618014) (lf 1679437) (lf 3424599) (lf 148439304618014)) (node (lf 158331889238044) (lf 16980353181) (lf 139652607492186) (lf 158331889238044)) (node (lf 3288719399) (lf 8389500973) (lf 3288719399) (lf 3288719399)) (node (lf 846779546229620890) (lf 141304224522429) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 1220755) (lf 14966972615) (lf 3391851) (lf 1220755)) (node (lf 11544101029) (lf 843875) (lf 11544101029) (lf 11544101029)) (node (lf 97318457409704) (lf 62129856897071) (lf 97318457409704) (lf 97318457409704)) (node (lf 69823216705591) (lf 17249067261) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 120409073885339) (lf 14832672917) (lf 3473789) (lf 120409073885339)) (node (lf 26940786663461) (lf 1612345298024710182) (lf 26940786663461) (lf 26940786663461)) (node (lf 1499191) (lf 140203773485231) (lf 1499191) (lf 1499191)) (node (lf 6644392003) (lf 3260685) (lf 6644392003) (lf 6644392003))) (node (node (lf 14832378013) (lf 121510733373595) (lf 131953610063926) (lf 14832378013)) (node (lf 837765199746654370) (lf 131407546245291) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1531963) (lf 1859763) (lf 1531963) (lf 1531963)) (node (lf 15637995717) (lf 3211569) (lf 15637995717) (lf 15637995717)))) (node (node (node (lf 13825851550) (lf 14832738507) (lf 3318163) (lf 13825851550)) (node (lf 11476967587) (lf 8523604059) (lf 139653412798566) (lf 11476967587)) (node (lf 11879702695) (lf 139104127639725) (lf 11879702695) (lf 11879702695)) (node (lf 4094124061) (lf 139104060407996) (lf 4094124061) (lf 4094124061))) (node (node (lf 3691241495) (lf 7583965263) (lf 3359091) (lf 3691241495)) (node (lf 56628003282983) (lf 15772475619) (lf 56628003282983) (lf 56628003282983)) (node (lf 483379) (lf 69826438291503) (lf 483379) (lf 483379)) (node (lf 11732696719070832476190) (lf 3162371) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 120409073868947) (lf 120960373522580) (lf 3408255) (lf 120409073868947)) (node (lf 128105521160357) (lf 1071984270166999206) (lf 128105521160357) (lf 128105521160357)) (node (lf 105015777091751) (lf 9372026984762366017710) (lf 105015777091751) (lf 105015777091751)) (node (lf 13624729795) (lf 3260687) (lf 13624729795) (lf 13624729795))) (node (node (lf 8117414157133615939732) (lf 990912328639266970) (lf 126456320278586) (lf 8117414157133615939732)) (node (lf 4094009381) (lf 131407411765419) (lf 4094009381) (lf 4094009381)) (node (lf 105016045559979) (lf 2097384) (lf 105016045559979) (lf 105016045559979)) (node (lf 127557309087940) (lf 3522869) (lf 127557309087940) (lf 127557309087940))))))
set_option maxRecDepth 65536 in
private def p1821721 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a256c06f0025 0x1152257c1dd03b6 0x12ce1c584b18796 0x4a25ac3dd002d) (w 0x100218ec31f063a 0x112c1df440188ba 0xb141088308896f 0xefe1df80008973)) (q (w 0xf5225dc32f05a9 0xf741e2c00b078a 0x444110801287ab 0xc7225ec3050616) (w 0xafc1bd44bf8356 0x130e06081588983 0x9f21e6c3cd0855 0x25413e442b80be))) (q (q (w 0x10f421a44c58326 0x9f2203c407086b 0xe62263c379030a 0xee41d744c98442) (w 0x1336096801e8997 0x133e15c830f05e9 0x1332268c0f50615 0x87c26444cd8472)) (q (w 0x87c11383088993 0xb32269c07d0532 0x117421744d5856e 0x4fc0d0814e885f) (w 0x1366224846089af 0x116a204c3d10811 0xf341fe445b88ba 0xffe1e783fe87fb)))) (q (q (q (w 0x10c226dc32d05bd 0x114c22843c98792 0x13761a383b088a3 0xf8a26fc31509a9) (w 0x5c02883dd089a 0xc8e191801287bb 0xfe21f1c453084d 0x103c0d343f988a6)) (q (w 0x103e173837e834f 0xeba213c129003d 0xa841d244e186b2 0x50c0e2819289c7) (w 0xadc19982d489cb 0x13a625883fa89cf 0x1092190c3210645 0xcf41d0432388b6))) (q (q (w 0xf3e1e783f089d7 0xc121f8c05f0501 0x10e420844ed86ee 0x112420b43df87be) (w 0xd061a084ca8823 0x9f220bc45b089d 0x340d744ef849a 0x12cc21441af8362)) (q (w 0xe2a259c2cb0363 0xf041df44f18626 0xf061e9800a877f 0xf0a1e9c3d5002d) (w 0xf0e00083eb089a 0xae41eac30f0595 0x1136189838c87d7 0xb52279c30d073d))))) (q (q (q (q (w 0x12c421444f58676 0x35e06b836a8963 0xe8227bc4b10899 0x13ee19884f98542) (w 0xb3227ec2150501 0x33c17044ff8572 0x140e06782e48a03 0xe82282c19b073d)) (q (w 0x2841bd45078662 0xc00282c88a13 0xf4421f83728a17 0x10fe224843287a3) (w 0x1124202450d88c2 0x1102287c461080b 0x3041b982d50792 0xf2c23083a08793))) (q (q (w 0xbf40cc43cb8866 0x144605984d48867 0x972285c50b06f5 0x1342289c03303ce) (w 0x105c1d044d1858e 0x105c1c745158716 0x425b83e88a2f 0x12de0d0838e87d3)) (q (w 0x13f6002805f09f9 0x13fa210c4230841 0x10f421d44ff861e 0xe8426c84428877) (w 0xc040cc44d986e6 0x10a622484288a33 0xeba28dc14306f5 0x4fc0a7451d869e)))) (q (q (q (w 0x148603c825a8a3f 0x53a291c1db0429 0x112c1ed43fd87fa 0xadc15c849887b7) (w 0x2cc1fe85108897 0x4fc09e847087fb 0xd340e383b08a4b 0x110622083728a4f)) (q (w 0x6b2294c3b906fd 0x80a0d6c00f0022 0x4a06ec0df01ba 0x3e206fc297052a) (w 0xb0c280452b824e 0x1c426480128a03 0x14b6277827b0222 0x14be1268291073a))) (q (q (w 0xca6007800d0651 0x592298c0cf02d5 0xbc28545338196 0xc940088326805f) (w 0x64403884bc864b 0xadc16a43278332 0xe1e1788386897b 0x652285c0f50321)) (q (w 0xf7c0df453581de 0x6fe19a8337002e 0xe2a19ac4170719 0x28c0c843df850e) (w 0x13b40c84537814a 0x2c20f83d889db 0xa340d2838e87b3 0x5e1ed8016834b)))))) (q (q (q (q (q (w 0x4a146c0ef0321 0x64a18cc3190636 0x114c21b43db811e 0xfee22483fa886f) (w 0xe1229cc20f0479 0xd44181453b85d6 0xc221a8c20f057e 0x440d9453d841e)) (q (w 0x15060a185328a7f 0x14c2291c21d0a45 0x5d41c34531828a 0x13f612a84fc870f) (w 0x6fa016c02d005d 0xf1c000402f8666 0x2e1eb800a8003 0xdca0dfc4150459))) (q (q (w 0x110c1b9422d888a 0x6fe21e81be86e7 0x10321e3c4230839 0x117420c43d78826) (w 0x102e229840a881b 0x1102209c4530835 0x11241b9441588a6 0xf8622383e086e7)) (q (w 0x2005c4390015 0x4241854001883e 0xba41c241098606 0xa4c08480128833) (w 0x2cc26b441b84e6 0xc0c084832a883b 0x108e274838c883f 0x10e60d08315083a)))) (q (q (q (w 0x10f60ed81eb083d 0x96220dc28f0835 0x96203dc25d00f6 0xb72220c07b0532) (w 0xb141bd44438582 0x641574445849e 0xe92223c23b06ca 0xc4c2504449836e)) (q (w 0xae41654453862a 0x112c18982ca88bb 0x150e22e84a489af 0x12922a2c08f00c1) (w 0x11ca2a1c5430626 0x6dc23945478892 0x152e2a3847c8a93 0x7d227ac2bd09e9))) (q (q (w 0x42407b454d846e 0x153e00e82330616 0x8fe120823f07a5 0xc1a120c0f5064d) (w 0x5040ac40e981d2 0xa8414e84968283 0xf2615b83c8864f 0xe0a1e9c2e906fd)) (q (w 0xf4c245455182e6 0x151c2308373056e 0x91c249813f0aa2 0xe0617383808a8f) (w 0x151e19385470911 0x136615e833b09b1 0x14401a83e107c9 0x3042878140806b))))) (q (q (q (q (w 0x50622481b702de 0xf860ce80b1029d 0xfe4167851302a5 0xf821f2c0b307c6) (w 0xa4412d43e1827e 0x942a24449849a 0x1e400984c904fe 0x444126852f0892)) (q (w 0x1326148839d0732 0x1322287c2330a45 0xc741cd451382ee 0xe7429683988a5f) (w 0x46e08d83dc8a5b 0x11e41e981410939 0x12ac150846d0aa2 0x96a0a0c5470a26))) (q (q (w 0x2cc16843dd8066 0x25e04b82b285a3 0xace0a8806702f5 0x144e16380ed0609) (w 0x4c411f4545863a 0x123a098c36b06d2 0xc741b4c48d0662 0x47406c43218642)) (q (w 0x28c07b41198232 0x151e1fd841c823b 0xe340d283170789 0x12d425b828b0342) (w 0x11d20dcc1b90376 0xce42a88477081e 0x6dc1d081b909d6 0x115423084b70562)))) (q (q (q (w 0x2c40aa41b98a8e 0x2cc1ee81548163 0x103e0b6838287bb 0x6e623481410372) (w 0x113c1fd84090565 0x12da0d2c1a508aa 0x6840d242b18562 0x8408d41a5827e)) (q (w 0x5440bd81790746 0x113c1fd840908b6 0xa9415182b108aa 0x46e0d2813f0342) (w 0x144226801501c9 0xf6400583f307ce 0x3ec04e80210516 0x54425b817b02f2))) (q (q (w 0xfec228840b0a3e 0x46c1d2846108be 0x103c09f81a1034a 0x124c13381410372) (w 0x12dc20b83a48017 0x122200ac287053e 0xffc22c84b7050e 0x11a40058141083a)) (q (w 0x1bc12f400b881e 0x276066816480a3 0x9fa04bc23f012d 0x84415780e5811e) (w 0x84400440fb8a9e 0xdec13d8147028a 0x46e15f824d0522 0x9aa0a0c41304dd))))))) (q (q (q (q (q (q (w 0x66c279404f809e 0xb1c1bd41a585a2 0x6fa145c1450373 0x12d41df8339040e) (w 0xfa20dfc3c50782 0xa14134809703ae 0xf401f823f037e 0x5640ad80bd04c6)) (q (w 0x11842028463036e 0x1194210845f0826 0xa24027403f848e 0x9540a3837a809f) (w 0x2f6072827a812f 0x51c0a280fb0011 0x122c15f811b06f6 0x141c072c333091a))) (q (q (w 0x12442a583bb091e 0x3ee1d0832d049a 0xa8407d82910921 0xcc407240fb82ee) (w 0x396148824d065a 0x2c609f819d0161 0x67c1cf830d0261 0x2c405981550336)) (q (w 0x123c12d803301ca 0x5dc1dd82910a92 0x12440dd824d027e 0x118423183fb0876) (w 0x123a058c00b01f6 0x148a072c17701ca 0x18400d80090a8a 0x76c01d8037095a)))) (q (q (q (w 0x13bc12d8259043a 0xa441d2829b04f6 0xc8428240fb849a 0x96c019803b02a2) (w 0x11841fd847302de 0x5dc19680e501f6 0x2c1dd824d027e 0x6940aa40e58522)) (q (w 0x96401981e70166 0x118421483fb04b6 0x4fc14880e50746 0x2c624880b1049a) (w 0xccc0b984190915 0x122414f83a10a96 0x2c1dd848f02ee 0x91c15b837281cb))) (q (q (w 0x3ee0b984190916 0x91c1b9804f007d 0xa7c22f841308c2 0x5bc0ac83e10176) (w 0x122407d854908e6 0xfec2478405027e 0x2c07283bb08c2 0xfe23480b10922)) (q (w 0x15240b982ed0709 0x93414183dc809f 0xfec2288489096e 0x541d2846108be) (w 0x560d0813f009e 0x52027c24d064d 0xe2400583bd0542 0x13a40a8400b807e))))) (q (q (q (q (w 0x124c0058468802b 0xfe126825a8017 0x139c18a80d709a9 0x2ee1c483bc8163) (w 0x8b204ec1450139 0xc8c28340d7879a 0x2cc27f40e587d6 0x46e1eb845881f7)) (q (w 0x4c6227840d04d1 0x4ca0aac2bd0975 0x45c03683c507ee 0xe341b580ff0432) (w 0xb2c27380b10716 0x10fc228843b09aa 0x118422f84630852 0x13e419982b7062a))) (q (q (w 0x7140c8406d8666 0xae406b80fa8163 0x564041802e81af 0x10bc20082d502ba) (w 0xadc28880c1084a 0x41c0cc402f827a 0x10a416540ff8326 0x15c13f413388aa)) (q (w 0x6ac1128012833b 0xa441ce83990352 0x8cc13f419f8992 0x6de1e8844e834b) (w 0x3420a8c42302a1 0x6ee16e82e10692 0x6fe04a808f0329 0xe920ebc0f30609)))) (q (q (q (w 0x2160de815b010a 0x6f607981c70331 0x662103c12d03a1 0x4ac069421981e6) (w 0x4a609480d2845b 0x8fe1aa82a90769 0x98e13d823b0605 0x75a142c34f0761)) (q (w 0xb520ebc2bf06a6 0x3da08cc0bf0232 0x8741094105820a 0xa8e15383a08513) (w 0x652017c16f005d 0x13ba152c07d00e6 0x220d2c24d034a 0xb7c16e81f1019e))) (q (q (w 0x89c03e80128563 0xaf61e384648567 0x52416ac14b0011 0xce607a83088643) (w 0x4a60b4812902cd 0x135a1a4c05f04fd 0x12ca0d8c3130362 0xc4c1664353862a)) (q (w 0xf1e02f8196878b 0x9ea0f0c1e103e9 0x95421541f58422 0xf46129837a879b) (w 0xe8a1ebc0b70159 0xf0c06143a38a2e 0xaec04d82cc8787 0xf660f482588137)))))) (q (q (q (q (q (w 0x592017c315005d 0x3d418240c5818a 0xf8605280d087bb 0x5421f3c1a10719) (w 0x7140b241518342 0x27c08243e98286 0x416091811c813f 0xce2058c1430161)) (q (w 0x8ec2a7411d858e 0xfae0ee843c8673 0xd761ae801d06bd 0x7a179c2f309ad) (w 0x244266435f8256 0x66405180d287e7 0x1e40d943f782e2 0x326064816487f7))) (q (q (w 0x182204c02900c1 0x102e140827b00e6 0x11c2207c091039d 0x120c233847f005e) (w 0x107610f8214882f 0xeba210c1e706a5 0x22c20444238696 0x10ae1ad83b48813)) (q (w 0xc1c163812501ed 0x143425e40f78606 0x4ac06843a7874e 0x1ac00b81a68257) (w 0x54c115808301fa 0x57408c80d9029e 0xffc25e82d702b2 0x10b42178401079e)))) (q (q (q (w 0xadc05982cf084a 0xf6a035c16f0182 0x1cc2044083812a 0xb841f982de81fb) (w 0xc74182411982d2 0x56617481fe82a7 0xdd4112822704bd 0xec41af816a82bb)) (q (w 0x89615c83c4834f 0x8ae149828f0025 0x96a1e2c1f305c5 0x3ac0c843cf806e) (w 0x4c04681a907b7 0x6a400943f380c6 0x7a200c1ab07ff 0xc541ef40f181e2))) (q (q (w 0xcec1e584f4884b 0x10b617685288797 0x10be17881710709 0x4a146c1a90519) (w 0x13bc13d8057041a 0x7a226c24d087b 0xd2e29383b10696 0xf7a22cc1c50769)) (q (w 0x43409b446588a2 0xdba086c37106da 0xd641e2436d8242 0x11d60ee8258878b) (w 0x6841f3811b02f5 0x20c08380f882f7 0x20e04781430332 0x9fa083c34f0769))))) (q (q (q (q (w 0x11de12681a50a46 0x6620fac25303e9 0xb2a25ac0910116 0x12ee1d283238646) (w 0x44a266c2c306f5 0xdea26ac01d0272 0x35405644d78292 0x139e15084a881ab)) (q (w 0x11bc24f802f08f5 0x12aa274c2a1093f 0x139e27384e90542 0x11e4035c13d00d5) (w 0x135224ec49d08da 0xbc40f680130a12 0x6940c08057031a 0x135a26ac149049a))) (q (q (w 0x2cc23544d78586 0x10a422582cf05e6 0xb3c23083a4859f 0x135617684d4859f) (w 0x13a6030806f04b5 0x135400d8003034a 0x2c24244d5849a 0x13d6037806089e7)) (q (w 0x121c23f806d0905 0xc12243c4f30016 0x129a279c12d024a 0x13e622984a3061e) (w 0x71c27fc1c9003d 0xc27484768a0b 0x13ca274c019049a 0x13a62748509858e)))) (q (q (q (w 0x143604a808d09dd 0x135428684e9003d 0x1274167849289d3 0x114c25d8492859f) (w 0xe9418783228977 0x12ec25584a3094e 0x133422582cf05de 0x5dc0e081b503ce)) (q (w 0x148c13d829b0292 0x11dc0c0839f049a 0x1354286801f038e 0x143400f850909d2) (w 0x150c25542cf89aa 0xc8e229838c861f 0xe3625183d5094d 0xaba1eac02509e9))) (q (q (w 0x2225dc019003a 0x55226ac25304aa 0x17c00441558182 0x13d60d7811289d3) (w 0x11dc04683d5007d 0x14261ea825a807f 0x2228fc1db0011 0x62c126837b03ba)) (q (w 0xfc167847700be 0x77600e81ce807f 0xc4624083110905 0xd220bdc13f02f5) (w 0x7c119834984aa 0xf3428f827a8907 0x4b407480f68a53 0x2412683ce81d3)))))))) (q (q (q (q (q (q (q (w 0xb3c01f812d095e 0x934284827c81ef 0x150e0f48008879f 0x14240d24545859e) (w 0x3dc286824d003e 0x2412a827c8a13 0xba41b24255811a 0x7d4004454785da)) (q (w 0xfc28481f5879a 0xf34004403f859e 0x127e24f84a8859f 0x1512254c2a9003d) (w 0x142401f80f70906 0x234030403f8a1a 0xe2c1c640f780e6 0xa02241c3e308a2))) (q (q (w 0x13e425940f781ee 0x12ce22584b28a13 0xa0403082e90059 0x93400e80190a46) (w 0xa02016c03f0526 0x18600d808d0a46 0x22241c4f90905 0x13d20a3c145028e)) (q (w 0xdec16480ab0142 0xba40e78139028e 0xa4401682ed05e2 0x934030803f0456) (w 0x140ed80f6805b 0xb6126803f005a 0x18615a82e50895 0xdbc0f385090921)))) (q (q (q (w 0x7ec00f80610242 0xeb415481f7084e 0xa0c01680950756 0x1212016c03f0522) (w 0xba400584810362 0xa4414181e705e2 0xdb2016c02d007e 0xd040164061825a)) (q (w 0x3de29c801e8157 0x72c07b8355003d 0xc400440f7839a 0x73604c804a8363) (w 0x68425b811b02f1 0xc140718491082e 0x2401883770276 0xdf40e68091011a))) (q (q (w 0xa0c0da8513075e 0x8ac1488293049a 0x5e604480468237 0x46c09681cf081e) (w 0x2ac07b82f105d2 0x95c0fd81fd03ee 0x2ae01f802d03d2 0x3b400f82c70a79)) (q (w 0xbc4174848681db 0xfc14880ab05da 0x3de04a84a88157 0x5840b180e1090d) (w 0xc1c018809f0206 0x241a8823b028e 0xbb407b82af03a6 0x95c13a827103fa))))) (q (q (q (q (w 0x25411580ed0522 0xfc055827301d2 0x8ec00f4031805a 0x9cc0748031095e) (w 0xfc01680ab012a 0xc60568008805b 0xe2a04fc12d075d 0xd92055c4b70622)) (q (w 0x3bc1828309041e 0xd5429c40e189e6 0xb1c0d840e98552 0x3bc18440ed86ee) (w 0x494090811281ef 0x46e259849c8207 0x117c27184b30955 0x112c27c81b50906))) (q (q (w 0x58622581328243 0x13e409081c50235 0x79c14882f105d2 0xbb401681770506) (w 0x3a400f411b807e 0x22074c1c70392 0x4b42a3823b07e2 0x145c2714121860e)) (q (w 0x74e24e849f039f 0x9c60e181c1003d 0x9dc0cb819b03a6 0xddc1638121041e) (w 0xba407780e901c2 0xa4411581fb05e2 0x6d40f381f7049a 0xbb401681770506)))) (q (q (q (w 0xb60f4811b007e 0xfe24d833b0941 0xfc19983310931 0x386278848c807f) (w 0x9ec1e7801b0a45 0xc3c25884f081d3 0xf5208dc4a50956 0x144c0044121811e)) (q (w 0x74e13e84ad004a 0xc3e13d812104fd 0x3a423b812104b5 0x1b6036848e81d3) (w 0x48616584b107cd 0x74c165c01906c9 0x9ec107825b079e 0xc0c093830883a7))) (q (q (w 0x8e01180088623 0xcc61bc80cd02d5 0x3c4182835f0061 0x3c610782628063) (w 0x5aa131c0290011 0x11f2021c1650086 0xcce1c781a18342 0x4821a8c357003d)) (q (w 0x122c24782b7062a 0x124417681e708fa 0xdb61db84c88243 0x4861b682e90241) (w 0x11dc291801b07a9 0x121a1b6c24d061e 0xba4176812105e2 0x51c0498128875b)))))) (q (q (q (q (q (w 0x4a622382af0a26 0x119c23f806b08e1 0x8cc00981290016 0xba4187807903a6) (w 0x93422480e905e2 0xe7c1be83bb035a 0xeb41c482910732 0xbca035c1e70242)) (q (w 0xc4c24640e989ee 0x51e07a81988253 0xb920d6c13d01ad 0x4a0e9c2370476) (w 0x9ec13e821d00ae 0xbce01f83a085cb 0x3a625280e90955 0x142a0a3c149028d))) (q (q (w 0x9e428c430f8292 0x9e40a3431386ee 0xb540c943ad823a 0xd24004427984f2) (w 0x1ac18782790693 0xb418782cf005a 0xb541bd427980d6 0x1ac1d6824d0626)) (q (w 0x1ac1d68349005a 0xb1c01842cf805a 0x174087820f0012 0x9ec13e843d098e) (w 0x1ac13c82cf079a 0x143c1a44031849a 0xb3e0f6801284f3 0x9e40a4819101d6)))) (q (q (q (w 0xeb6287827f00ae 0x14a4172814907b5 0x934035802d075a 0x146c06a43ad8062) (w 0x1144191838c81ab 0xe84230845f0852 0xbb422580e9007e 0x9e4266829b03ce)) (q (w 0x143c13f81850336 0x1ac12683ad0062 0x3a61dc8526807f 0x10c24e81330645) (w 0x66c0f382f104b6 0x3a40bb844b09f2 0xaa400f837b014e 0xb413c84cd007e))) (q (q (w 0x143c13f8185017a 0x1ac1d6824d0062 0xfc0d482ce807f 0x1ac287827f00ae) (w 0xfe1d68031049a 0x10c24e81610645 0xbc412d80d5014e 0x43c176801d09f2)) (q (w 0x148c0c384cd0352 0x9f429482e5098e 0xeb40cd803f04f6 0x5dc01681e70062) (w 0x7a018c24d00d6 0x94c05e80f10622 0x10e06881d2807f 0x123a06ac33b0915))))) (q (q (q (q (w 0x44a078c48d0a0e 0x7ac1ff411f823e 0x3542464133873e 0xb4423540d58742) (w 0x58622a842908ba 0x662018c1e90061 0x47a0c2c14901d6 0xb5407f411f8246)) (q (w 0xb40358187830a 0x8ac0f4803104ea 0x52c28f41d38062 0x616140818501fe) (w 0x9e607b8277030d 0xddc16384e901fd 0x12e213cc22b04f2 0x9e6115827901de))) (q (q (w 0x644066810b025d 0x524075801f09ce 0x117c004823d05e6 0xbc402f827700ba) (w 0x46c24181fb03d2 0x9e41ae844b030a 0xa0c01681e702ee 0xbb4148822b049a)) (q (w 0x42e0e9803103ee 0x1ae08581e900d5 0x7a40c3805d0399 0x8ac12b829303fa) (w 0x1ac01683b306fa 0x1ac09081d30062 0xc608f80d2805b 0x94c00f805d0501)))) (q (q (q (w 0xb6174802c80d7 0x5e00b83f50269 0x962085c0ff0455 0xf3208dc24d0456) (w 0xf1a08fc05f0216 0xaa421141218296 0x4d611584ee825f 0x892020c0410011)) (q (w 0xcfc25e41858166 0x8ac22640bf817e 0x47e0a5811e830f 0x73616381490481) (w 0x74e126829104b1 0x7de16282110211 0x65a062c1450189 0x6a407780f706ee))) (q (q (w 0x39e073819083f7 0x65a112c1250325 0x3d4056423d8292 0x9060848186815b) (w 0xe72129c20d0801 0x45c1b54277897e 0x10d421d8337097a 0xb14108803e822f)) (q (w 0x71c0e68008807f 0x42e13a810a84f3 0xec2167c1c50695 0x83c12042d1869a) (w 0xb9610f82808483 0x47e0e4811f0011 0xd82188c08d0769 0x772191c01b0032))))))) (q (q (q (q (q (q (w 0x3f414041dd8036 0xa4429640fd84f6 0x6c1654337849a 0xcee0b784388597) (w 0xfb4061826105ad 0xdcc124824b0002 0x137c09f8511015e 0x115c214843f022e)) (q (w 0xc5415b83e708aa 0xbb4247847d02ae 0x10a428884688003 0x420b83e708aa) (w 0xbb4178848f062a 0xdb2000c48b0922 0x964037802d063a 0x934148825b09de))) (q (q (w 0x1be1bf80018002 0xed2057c1750709 0x56c23940c383ba 0x11f41f38455080a) (w 0x56e1db837e822f 0xcca124c3bb06fd 0x44415941b7836e 0xa260ed828884c3)) (q (w 0x9e2159c2c30a05 0x4fc0a8427986ae 0x3b61ba80ec827f 0xdb20a8c09504a9) (w 0x64041425584ae 0x1961f980648107 0x7ea076c2c501d9 0x25404141fb863e)))) (q (q (q (w 0x19600180648107 0x95e0e583b905a1 0xb46234815508e5 0x732199c2c507a1) (w 0xe941d081b5065a 0x59c1fb816a867f 0x844185434b8286 0x3cc13c82c5069b)) (q (w 0x844035427986ae 0xbc617880ae80d7 0x64155806b023d 0x6f208fc05d028e) (w 0x6f613c814b00be 0x7a13cc0ff01f1 0x47e0de823f023e 0xe9a062c1c50189))) (q (q (w 0x541c741bd836a 0xd7608881b286af 0x322087c10f016d 0x1232064c1430382) (w 0x9f21b5c48b0796 0x6e21b6c281083a 0x8940cb41b98292 0x2be17780ae844b)) (q (w 0xbbe007800d0655 0x1ae00c801b00d5 0xe92036c06d0915 0x524004432b866a) (w 0x322090c2250242 0x8e417040c982e2 0x5c42a0433585be 0xe3618f839e86fb))))) (q (q (q (q (w 0x129c23c81ad08d9 0xb9617284fc871f 0xaca075c0eb032d 0x14fa1d3c2350462) (w 0xb941e643ad801e 0xc6c18242e580be 0x49c16f431b81de 0x9e40cc43bb8246)) (q (w 0xf1e28b83a084f3 0x10aa1e5c1d104f1 0x7c422143cd838e 0x14ca1e7c35b0012) (w 0x32e06581710232 0x112412e83250059 0x90a08cc37f049a 0xb408d82010022))) (q (q (w 0xe4208dc1e1064a 0x5340ca819b002a 0x90c100854d000e 0x964141828f04ea) (w 0x13e41928491005a 0x93408d837b0276 0xcc0b6855106fe 0x46401b8383008a)) (q (w 0x540cf81d2802b 0x5609681270766 0x96414181a106ad 0x149401982550922) (w 0x13241c1811902da 0x541d881c70396 0x7a00ac42d049a 0x10b41b083af0556)))) (q (q (q (w 0xaa40374015802a 0x28405a4033802a 0xcdc19281390226 0x6040c6837b070e) (w 0xa0411580330316 0xecc1d7823504f6 0x5400e82a9025e 0xaac1a84015849a)) (q (w 0xce1d983b1047e 0x19c01080810069 0xc540bd813f022e 0xe0c20b848f02da) (w 0x12442928267036a 0x54019842d0992 0xce1aa85048043 0xeba01ac2a90a09))) (q (q (w 0x5401080350066 0x154400a8021023e 0xcec2344015870e 0x123c23e847305e2) (w 0x541dc83b70922 0x1d403b825a8043 0xb1427440338132 0xd5410782410502)) (q (w 0x10a426f40358552 0xd6126803480cf 0xbc037c2f108d1 0xbe245847302ee) (w 0x6e408f80350a09 0xee4017848e806b 0xd2010c021002a 0x84248402f849a)))))) (q (q (q (q (q (w 0x8b2010c015076e 0x116428d83e9014e 0x50c08540018002 0x26c28883c2806b) (w 0x6dc0f7824b05ae 0x5941bb813b03ca 0x122c004803103aa 0x55c01b80b5035e)) (q (w 0x454115825d0896 0x115421f8429013a 0xb412c828301c2 0xe14217824d064a) (w 0x7c01a849109f2 0xaa415583ab04e6 0xe1401682590002 0xc94010842f049a))) (q (q (w 0x5cc00a83b9076e 0xb14004402d8042 0x96412e841b006e 0xdc0254031849a) (w 0xc40f481fd0012 0x415583a90066 0x10bc016828b070a 0x5cc00a8021049a)) (q (w 0xd1c26540018042 0x861dc8380802b 0x1022016c3590185 0x3f410a836d001e) (w 0xd623b82588063 0xf3c0a5805f0216 0xaa415583ab003e 0x426b82e906fe)))) (q (q (q (w 0x7fa025c02f049a 0xa3c004824303e2 0x17e2a1824d04b2 0x34203ac24d05ca) (w 0xd641e2845905e2 0xbc02583cd00ea 0xba4216824d09ae 0x114101402f8002)) (q (w 0x96412e828f0486 0x7e40234045849a 0x12440b080aa808f 0xa0c0f384f905e2) (w 0x1064022825504b6 0xbc154824d05d2 0xba41bf83b7085a 0x11c170404b8002))) (q (q (w 0xb0c26680a5010e 0xc4291805f0816 0x11412a81e906da 0x17e12682e90832) (w 0x10ac213804705c5 0x16c00f803306b6 0x9541b6803100be 0xbc20c804503d2)) (q (w 0x412682e9085a 0x57c1da40318096 0xc41ac802d078a 0x420c82e90096) (w 0x5e4213402d805e 0x96c0fc841b020e 0x24013802b04ba 0xb7c0f881f3014a))))) (q (q (q (q (w 0xafc1a784c105ba 0x4174824d005a 0x9e19183108003 0xdb2015c1c701cd) (w 0x5aa016c23103be 0xbe0e580cd028a 0xa02018c0f90161 0x1741b6402d805a)) (q (w 0x11e1ad83ae808b 0xaba025c1c50765 0x79202dc2ad0002 0x16a02fc37706f2) (w 0xbac06540758126 0x5240754077857e 0x21e11281d08103 0x26e07f83fb0325))) (q (q (w 0x27616081d90375 0xb82050c00d0531 0xc741cf40a58256 0xcf411482d88157) (w 0x740e840c389d6 0xec411d83b28197 0x424440cd83ba 0x1f414c40eb8926)) (q (w 0x9fa07ec25d0446 0x10c00f405380a6 0x41e09883de8087 0x2208ac0f50479) (w 0x5d429d40398072 0x4660e08218822f 0x7a08dc22304b9 0xebc1d88527012a)))) (q (q (q (w 0xc2c1108212823f 0x8d4184412b860a 0x32a096c375060a 0x8e41b140cb8036) (w 0x4be00185010562 0x4c61a18345003d 0xe141c182ed0779 0x89405482d4827f)) (q (w 0x8ec02d40a98242 0xecc1d883230243 0x29416e4145876e 0xec404a83ae814b) (w 0x53612384968297 0xaca0abc2ed0491 0x16c0668339046e 0xa141a7851d012a))) (q (q (w 0xd541a84161857e 0x6ac014806282cb 0x69c09380b10332 0xec411d832306c2) (w 0xa60a181c50096 0xecc270804709fd 0xa840f380e4808f 0x55c24780010926)) (q (w 0x1342072c1d3091a 0x71c021805b0466 0xa1428e81610296 0x14ba021c2bf069e) (w 0xe62093c39d052e 0x49c0d484bf01be 0x2fc0618016824f 0x10c422f80d9010a))))))))) (q (q (q (q (q (q (q (q (w 0x5e06083ef0806 0x4f415b816f07c9 0x2fe1de83d2810b 0x25e04b828b0011) (w 0x306248829d020d 0x18a001c00300c5 0x940044005800a 0x18e1288008804b)) (q (w 0x2201bc0370011 0x154004405980b2 0x15612780628013 0x14a2031c1430231) (w 0x23c01340c389aa 0x276003809c804f 0xa206cc1570289 0x1541bd40298002))) (q (q (w 0x4661db83b0820f 0x9620a2c3b707a5 0x5cc20c416183b6 0x25e15f809682db) (w 0x16131808b0009 0x16002808b0005 0xdb2045c00b08f9 0x8bc08f4177849a)) (q (w 0x212023c3b9008e 0x2cc00b8415048a 0x12d42984085827a 0x3d41d38271003e) (w 0x146c0eb8055023a 0x130a0bcc2bf0286 0x2cc166417b880e 0x14140c94181856a)))) (q (q (q (w 0x107c08283ad0642 0x61424681090616 0x7cc0f884690922 0x1340c082df05ba) (w 0xa74060826b040a 0x115421482e9048e 0x1224212844f081a 0x11a4248848f0002)) (q (w 0xa7415080ea8183 0x41602e84c481d7 0x9f413f8233003d 0xc4a082c105044a) (w 0x9fc0d2801f02a2 0xa2c0fa84e900c6 0x50c199824d0a36 0x54621481848213))) (q (q (w 0x122a0c0c2870921 0x67e247848d065e 0x5d41c281a185d2 0x128c178838e834f) (w 0xbc40d6846e8357 0x123c1b484a508f6 0x6ae0d081ab02b6 0x534123815b0929)) (q (w 0x5361b481a10356 0x56e00080e50955 0xda40ad816d0299 0x30405d414d833e) (w 0xe24196828707a6 0x2ee0a6819f0912 0x2ec060c0010925 0x69c0a6845306d2))))) (q (q (q (q (w 0x53613881908177 0xc1418482350425 0x67e046800282b7 0x4ca0d0c03704b5) (w 0x96c12c803b063a 0x19c22a4133849e 0x69e190837a80cf 0x1222033c0670849)) (q (w 0x4120d5c3a1054e 0x1354274827f04a6 0x1c163815a835b 0x6de01b825c835f) (w 0x1e402982110361 0xe62029c4d500fa 0x143c13f407984ee 0xc82061c4d50186))) (q (q (w 0x50c03b41bb8422 0xc2c119812a80ef 0xdbc03081368397 0x47410f81ae80c3) (w 0x74e1df83c0826f 0x6f2082c24d0209 0x5a60b481670172 0x8340a380530025)) (q (w 0x14e02e819301fe 0x254085805d0069 0x934190801b008a 0x42c02980bc806b) (w 0xc8412680950126 0xdc0d84045806a 0xd4048824d0372 0x11409a832101fe)))) (q (q (q (w 0x30c12c403580ba 0x14e0e18278808b 0x3bc07b8111037d 0x84416280bd0456) (w 0x1ae01a824d00d6 0x3c408b82e70149 0x3ac000849301aa 0x1244070844f08b6)) (q (w 0xb414181e30a36 0x1c12684ef0502 0xb602e806b006a 0xbc406882e709b5) (w 0x124c06a80f10742 0x38424840a58002 0x114402280bd8506 0x9e41bb80a508be))) (q (q (w 0xb414d80950106 0x1c02e8019049a 0x1ac072806b006a 0x50c029801e805b) (w 0xee01d807e806b 0x16c00f809f0765 0x14e08180e6808b 0x741bd83e10669)) (q (w 0x4600880a080bb 0x16a035c17b02a9 0xc8203fc01d0032 0x23c1a5409580be) (w 0x71412b82cf0126 0x33c07a83d68127 0xafc0bc8107063e 0xc5c00b409f8286)))))) (q (q (q (q (q (w 0x5bc0a783fd07f2 0x96a00bc0b3027a 0xdd412d40a180aa 0x10040328080814b) (w 0x19614a80df0522 0x15c0ce81bb0209 0x15e12682910156 0x9e2040c0710009)) (q (w 0xed2061c0190392 0x84c183407f80fe 0x18c107801e81a3 0xc6407784e9060e) (w 0xee4049804a80c7 0x123c033848a8127 0x3561dc84dc80cf 0x6ba070c19f032d))) (q (q (w 0x39e07a830f075a 0x122403380b300dd 0x19e03684930002 0x68c0b782b70109) (w 0x11a40338367002e 0x8aa00bc48b0926 0x424222829300c6 0xb412681b90262)) (q (w 0xbc400b40638286 0x5cc033842d08e6 0xe24033842d027e 0x15c1ca803e802f) (w 0xc840d6403f8522 0xfe0938291007e 0x96c0f680390025 0xd7a02bc05504b2)))) (q (q (q (w 0xc2418282cb046a 0x1be0a480ac80cf 0x534040c0810331 0xf6402b40858286) (w 0x23c061405780aa 0x19614b8064811f 0xe4c27680ef01bd 0xb1c1ee40ad824e)) (q (w 0x30e06f80568167 0xa203bc077013d 0x9aa014c157076e 0x27e244804d048e) (w 0x38c24784cf0919 0xa0c1cb809f032e 0x10dc20980bb0286 0x124c2a882f308be))) (q (q (w 0x394014832702ae 0x93c23a8106813f 0x3840c840f1800e 0x38c17a848c81c3) (w 0x50c1cf830d01c2 0x3860ab80bb01ca 0x1e61db80790051 0xd2025c3b70095)) (q (w 0x24a00cc01b0032 0x4fa00dc1c501aa 0x117a01ac38902e6 0xdac249409388ca) (w 0xcb40b4848a81ab 0x13413782050616 0xc3c08a816302be 0x19c22f84bf0826))))) (q (q (q (q (w 0x91402780d5067e 0x33c05380a306f6 0x122424981430172 0x19e01a849102ae) (w 0x55c1cf832901c1 0x29e225814300ca 0x1ba05cc33f05e5 0x29c18f82c7016e)) (q (w 0x10dc0a18065073e 0xb1c03740a788be 0x123c07d848c80df 0x43c03780d588d2) (w 0x2e422f80a707c6 0xd424881570926 0xe3405b40a780ce 0x29a05bc06f021e))) (q (q (w 0x10bc2498489053e 0xeec0428330814f 0xba409783350382 0xb0c03b806702ae) (w 0xd424880a709ae 0x44c029813880cf 0x14e0d4831f01de 0x14c164809f01e1)) (q (w 0x55c21780b50186 0x12440338143020e 0xdc0244053806a 0x6404c81730082) (w 0x117c209826b009a 0x122424982470546 0x50c03381070582 0x55c02980770176)))) (q (q (q (w 0x124414b8283064e 0x1540d04019806a 0x14c1608019006b 0x660a18067020e) (w 0x48403a85310105 0x12c03c812706b2 0x1060e283b70232 0x33c024c17307d1)) (q (w 0x20429b40538032 0x7140a180490146 0x9c00140498032 0xbc29b834b00e2) (w 0x50c029804902d6 0xbe00c801b038a 0x50c0e2817302cd 0x14ac03f40498032))) (q (q (w 0x19e0cc80ff04f2 0x154033847504c5 0x50c01781070092 0xd2017c019038a) (w 0x1260a1802f088a 0x51c038835d01cd 0xbc0248067861e 0xbe00c81c50082)) (q (w 0xc3c16380f509a5 0x12603e81b28083 0x139401380730005 0x4402080530092) (w 0x6c0e2814300ca 0x3e2001c02f0032 0x5ac09180d30982 0x2c42728073000a))))))) (q (q (q (q (q (q (w 0x4402481c50286 0xc02a802f0032 0x6a4015801e8037 0x37c093823b011e) (w 0x6c1db81190096 0x7140a1802f0006 0x49c01440038032 0x714001837d076e)) (q (w 0x3f412d401b8032 0x1114131802309ca 0x5c40b380c500aa 0x640e281430006) (w 0x1c4018401b8036 0x6c13c8005001a 0x5c406480c502ce 0x50c00c81c50006))) (q (q (w 0x394000813e8007 0x1242002c1730006 0x25c148806300da 0x124c00284450212) (w 0x50c0018001049a 0x2a40cd81ce8007 0x1244141822b03ee 0x124c12681b9007e)) (q (w 0xb402d40058002 0x744103800509de 0x40da80030196 0x5941034005805a) (w 0x122414383a2801b 0x66c24981570922 0x340cb81c90596 0x6d4001832d05fa)))) (q (q (q (w 0x69c15f8321000a 0x124043401980aa 0xd40d880110122 0xc8402a8003006e) (w 0x12fc1834011800a 0xc1a00dc125044a 0xe418e80ab02fe 0x6c00f809101da)) (q (w 0x32c00881fb01be 0x1540d383210006 0xedc093401b8032 0xc1c13080348047) (w 0x123a013c01902fe 0xe1c0f3806106a6 0xbe401a8283036e 0x8bc013819701de))) (q (q (w 0x69c15a8321075e 0x71c00f801900aa 0x6c01184910392 0x123c21081b68033) (w 0xa1c24882b500aa 0x124400c83b9004f 0x14244801b0046 0xd200cc055034e)) (q (w 0x9a00dc127072e 0xeb410982330682 0x65c00d84910022 0xc840d380190602) (w 0x4602a80050912 0x1410581db0881 0x6aa00cc01100aa 0xc340e484930126))))) (q (q (q (q (w 0xc2c184832d001a 0x122400184910032 0x11140c482c5000a 0x22401940198022) (w 0x9e01d80aa8037 0xc24102824704d1 0x6c01382830726 0x124c1d2845f0826)) (q (w 0x640938023064e 0x1540028489036a 0x11140c4817d058a 0x98409b40118022) (w 0xcac249401981ea 0xbba00dc49101d6 0x14141aa81cb0682 0x140da835d0036))) (q (q (w 0x66c07a82c7000e 0x4408a84bf061a 0xe1406e806e800f 0x56200dc0c705d6) (w 0xd9400d80b705b6 0x86c28283ad02ae 0x2cc279812d043a 0x6400381af023a)) (q (w 0x6e416380f5022a 0xbba002c0050022 0x72c06583410046 0x234001800d0256) (w 0xb1c0cf800f02b6 0x6e4126818b088a 0x132a003c005031a 0x97a007c0cb0466)))) (q (q (q (w 0x3c1098289043e 0x124a007c319060e 0x41c15f850500da 0x234006800f0922) (w 0x15427480250012 0x6340c58445000e 0xc1a007c003000a 0x3c14c820902ba)) (q (w 0x34052800909d2 0x940838003011a 0x634003818b088a 0x32c068400f800a) (w 0x3c011831d052a 0x41c004800d014a 0x111400384e9004a 0x140c5818d011a))) (q (q (w 0xa6405240058006 0x140098377051a 0xc6c1f5825c800f 0x4c00381a702a6) (w 0x1e00281cd00aa 0x3600281cd0141 0x1400682a5000d 0x89c10f8306800f)) (q (w 0x1e0068007001f 0xddc16280250135 0x73427683050802 0x3418e8298801b) (w 0x1c00282a5001e 0xc840b0830a801b 0x140e6805506ee 0x940cc400d801a)))))) (q (q (q (q (q (w 0x734003800d088a 0x13a40cc4007800a 0xd34190400d888a 0x734003800d06ee) (w 0x63c1994007800a 0x7c11981a50692 0x3bc01681870456 0x94052400d81e6)) (q (w 0x7340838445001f 0x94009811b000a 0x15422280ef0012 0x460038005039a) (w 0x1407780df0136 0x4c111825d000e 0x15400380ef00fa 0x140088193039a))) (q (q (w 0x73400380ef00ae 0x87c1814011800a 0x6612c8441044e 0x4419081e900bd) (w 0x6200dc00705f6 0x140e6800d00aa 0x6c0ec800706ee 0x4ca00cc0110642)) (q (w 0xc840028019015a 0x6600380110306 0x12bc105807b0025 0x3bc02a80190606) (w 0xc841bb8005039a 0x69a003c0070022 0x1ea008c3210866 0x14003801103d2)))) (q (q (q (w 0xe5c29a80de8033 0x12e200dc1270266 0x134c0b0400d801a 0x9616281950612) (w 0xaec01e806903a5 0x104c080826504d6 0x14541e3841106e6 0x12441d0846108be)) (q (w 0xcb42498473048e 0xd3c00b402783de 0x25412c8283004e 0xbfc009821703d6) (w 0x1244075802501de 0x4ec0ea80030036 0x342448019088a 0x6e400280070022))) (q (q (w 0x7ac29080128033 0x654088826104b2 0x14008801905ee 0x14540604011800e) (w 0x124414180eb0532 0x89c1868007065a 0x63c1ec82a5063a 0x4e0028011088a)) (q (w 0xc9c13682bd0741 0xa0c14c80230926 0x9642448007065a 0x8140dc800d009a) (w 0x4c18481db0416 0x44222818f058a 0x341528050801b 0x63c009830903b6))))) (q (q (q (q (w 0x440028445058a 0x3400781a6801b 0xa62007c1b90022 0xf1c24840138802) (w 0x124c1938013052a 0x64400782830336 0x13a402c82fd02ca 0x3419081a70012)) (q (w 0xcb400281b90022 0x9340334009800e 0x36002800900aa 0x6ac102814108bd) (w 0xc74249804f023a 0x1c4026800d0046 0x122402a830f028e 0xcb40048245049a))) (q (q (w 0xb8a002c005000e 0x841b8823701b6 0x3a408f8047021a 0xb9c1a380150772) (w 0xdcc15c848c800f 0xf7c1238455027a 0x1244002800308e6 0x405f40098912)) (q (w 0x10a406a40098012 0xc9c006c3a108c2 0x39405d81170926 0x240a280050012) (w 0x240ab81808013 0x12340c28468801f 0xe2c22a8429022e 0x240ab8491001e)))) (q (q (q (w 0x13a41e5400f800a 0x7402e83770582 0x13a425d81768023 0x93426b8011003e) (w 0xb400282e7000e 0x1232003c003022e 0x2f422a846902a2 0x14003809d04b2)) (q (w 0x9340ab849105ce 0x122400181170012 0xa7c0064007801e 0x39424481170013) (w 0xedc24981570176 0xc3420082950732 0x1400381290922 0xedc0048492801b))) (q (q (w 0x3941cd80bb0912 0x14094849102ae 0x34003830d022e 0x124a004c017000f) (w 0x4f41c183b709b2 0x1234075800308e6 0x122412380070916 0x12440ba800501ca)) (q (w 0x13ec24940098012 0x10d40da846301b2 0x55c24782d100d6 0x5c234849102de) (w 0x1c002848d0916 0x240018473027a 0x161db800a8007 0x10b4003c0030115)))))))) (q (q (w 0x142484009815e 0x1544001847d002e 0xf22002c42f02da 0x52c1968469048e) (w 0x14941db80cd008a 0x11cc00180010912 0x5c248400b800a 0x2e24582d30016)) (q (w 0x124424683b70085 0x91c0b7843901ae 0x123c292847308d2 0x42448009000a) (w 0x1c005800308fa 0x5e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1821721 : (runProg 5 (evenMask 217) (s1821721,get4 s1821721 0) p1821721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h96 h107 h112 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u26 := (R (R (R Z4050 u32 32) u90 90) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u42 := (R u48 (R u44 (R u43 Z2224 43) 44) 48)
  have u36 := (R u48 (R u44 (R u43 Z2228 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2229 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2230 43) 44) 48)
  have u76 := (R (R (R Z4019 u12 12) u32 32) u96 96)
  have u100 := (R (R (R Z4090 u32 32) u36 36) u96 96)
  have u106 := (R (R (R Z4091 u32 32) u42 42) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821721 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u100 Z1847 100) u108 108),Z3572,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u7 Z697 7),(R Z2328 u125 125),Z4085,(R u7 Z697 7)⟩,⟨(R u6 Z1077 6),Z2745,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1457,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z1457,Z1457⟩⟩,⟨⟨(R u1 Z373 1),(R u70 Z1941 70),Z3762,(R u1 Z373 1)⟩,⟨(R u65 Z828 65),(R u48 (R u43 Z2388 43) 48),Z4158,(R u65 Z828 65)⟩,⟨(R u71 Z1144 71),Z2793,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u26 Z1488 26),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u26 Z1488 26),(R u26 Z1488 26)⟩⟩,⟨⟨(R u76 Z503 76),(R u48 Z2025 48),Z3835,(R u76 Z503 76)⟩,⟨Z907,(R u121 Z2528 121),Z907,Z907⟩,⟨(R u57 Z1229 57),Z2834,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1571,Z3318,Z1571,Z1571⟩⟩,⟨⟨(R Z627 u69 69),(R u44 (R u43 Z2172 43) 44),Z3883,(R Z627 u69 69)⟩,⟨Z998,(R Z2644 u123 123),Z998,Z998⟩,⟨Z1354,Z2855,Z1354,Z1354⟩,⟨(R u65 Z1682 65),Z3415,(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1881,Z3589,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z720 71),(R u48 Z2333 48),(R (R Z4093 u32 32) u96 96),(R u71 Z720 71)⟩,⟨(R u70 Z1093 70),(R Z2751 u125 125),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1465,Z3158,Z1465,Z1465⟩⟩,⟨⟨(R u65 Z405 65),(R u7 Z1976 7),Z3778,(R u65 Z405 65)⟩,⟨(R u65 Z835 65),Z2422,Z4164,(R u65 Z835 65)⟩,⟨(R u71 Z1153 71),(R Z2802 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1516,Z3245,Z1516,Z1516⟩⟩,⟨⟨(R (R u76 Z576 76) u108 108),(R u57 (R u43 Z2078 43) 57),Z3861,(R (R u76 Z576 76) u108 108)⟩,⟨Z929,(R Z2537 u114 114),Z929,Z929⟩,⟨(R u121 Z1260 121),Z2839,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1576,Z3331,Z1576,Z1576⟩⟩,⟨⟨(R u6 Z641 6),(R Z2297 u61 61),(R (R Z4035 u32 32) u96 96),(R u6 Z641 6)⟩,⟨Z1034,(R u124 (R u100 Z2681 100) 124),Z1034,Z1034⟩,⟨(R Z1372 u123 123),(R (R Z2880 u52 52) u64 64),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨(R u106 (R u100 Z1721 100) 106),Z3469,(R u106 (R u100 Z1721 100) 106),(R u106 (R u100 Z1721 100) 106)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1895,Z3610,(R u70 Z279 70)⟩,⟨(R u71 Z729 71),(R u106 Z2361 106),(R (R Z4100 u32 32) u96 96),(R u71 Z729 71)⟩,⟨(R u70 Z1103 70),Z2755,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R Z1476 u125 125),(R (R Z3184 u58 58) u64 64),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z417,(R u71 Z1997 71),Z3786,Z417⟩,⟨(R u26 Z856 26),(R u48 (R u44 Z2436 44) 48),(R u26 Z856 26),(R u26 Z856 26)⟩,⟨Z1170,Z2808,Z1170,Z1170⟩,⟨(R (R Z1530 u90 90) u96 96),(R (R Z3259 u123 123) u125 125),(R (R Z1530 u90 90) u96 96),(R (R Z1530 u90 90) u96 96)⟩⟩,⟨⟨(R Z602 u5 5),(R u121 (R u106 Z2100 106) 121),Z3874,(R Z602 u5 5)⟩,⟨(R Z945 u67 67),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R (R u26 Z1292 26) u58 58),Z2844,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,⟨(R Z1585 u96 96),Z3341,(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩,⟨⟨(R u70 Z667 70),Z2303,Z4063,(R u70 Z667 70)⟩,⟨Z1043,(R u124 (R u100 Z2693 100) 124),Z1043,Z1043⟩,⟨(R u124 Z1410 124),Z2910,(R u124 Z1410 124),(R u124 Z1410 124)⟩,⟨(R u100 Z1775 100),Z3515,(R u100 Z1775 100),(R u100 Z1775 100)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u6 Z1923 6),Z3733,(R u71 Z311 71)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z2379 u112 112),Z4153,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1120 7),Z2782,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R Z1480 u125 125),(R (R Z3205 u122 122) u125 125),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u106 Z454 106),(R u71 Z2003 71),Z3823,(R u106 Z454 106)⟩,⟨Z898,(R u57 (R u50 Z2493 50) 57),Z898,Z898⟩,⟨(R (R Z1214 u72 72) u96 96),Z2814,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,⟨Z1549,(R u124 Z3295 124),Z1549,Z1549⟩⟩,⟨⟨Z618,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3879,Z618⟩,⟨(R Z973 u52 52),(R (R Z2619 u52 52) u59 59),(R Z973 u52 52),(R Z973 u52 52)⟩,⟨(R Z1344 u59 59),Z2849,(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨(R u65 Z1670 65),Z3378,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u70 Z676 70),Z2317,Z4075,(R u70 Z676 70)⟩,⟨(R Z1053 u69 69),Z2733,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1450 u61 61),(R u121 Z2944 121),(R Z1450 u61 61),(R Z1450 u61 61)⟩,⟨(R u100 Z1829 100),Z3564,(R u100 Z1829 100),(R u100 Z1829 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u100 Z1851 100) u108 108),Z3574,(R u65 Z31 65)⟩,⟨(R u7 Z703 7),Z2329,Z4086,(R u7 Z703 7)⟩,⟨(R u70 Z1086 70),(R Z2747 u125 125),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1459,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z1459,Z1459⟩⟩,⟨⟨(R u65 Z396 65),(R u70 Z1949 70),Z3763,(R u65 Z396 65)⟩,⟨(R u65 Z830 65),(R u48 Z2390 48),Z4160,(R u65 Z830 65)⟩,⟨(R u71 Z1148 71),Z2794,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u26 Z1499 26),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u26 Z1499 26),(R u26 Z1499 26)⟩⟩,⟨⟨(R u76 Z556 76),(R (R Z2061 u72 72) u112 112),Z3837,(R u76 Z556 76)⟩,⟨(R Z919 u3 3),(R u121 Z2529 121),(R Z919 u3 3),(R Z919 u3 3)⟩,⟨(R u121 Z1255 121),Z2835,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1572,Z3319,Z1572,Z1572⟩⟩,⟨⟨(R Z628 u69 69),(R u44 (R u43 Z2179 43) 44),Z3884,(R Z628 u69 69)⟩,⟨Z1004,(R Z2645 u123 123),Z1004,Z1004⟩,⟨Z1365,Z2856,Z1365,Z1365⟩,⟨(R u65 Z1685 65),Z3443,(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1884,Z3591,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z723 71),(R u48 Z2343 48),(R (R Z4096 u32 32) u96 96),(R u71 Z723 71)⟩,⟨(R u70 Z1097 70),(R Z2752 u125 125),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1466,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1466,Z1466⟩⟩,⟨⟨(R u65 Z408 65),(R u7 Z1977 7),Z3780,(R u65 Z408 65)⟩,⟨(R u65 Z837 65),Z2424,Z4167,(R u65 Z837 65)⟩,⟨(R u71 Z1155 71),(R Z2805 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1517,Z3247,Z1517,Z1517⟩⟩,⟨⟨(R (R u76 Z579 76) u108 108),(R u57 (R u43 Z2080 43) 57),Z3866,(R (R u76 Z579 76) u108 108)⟩,⟨Z933,(R (R (R u50 Z2562 50) u52 52) u58 58),Z933,Z933⟩,⟨(R u121 Z1261 121),Z2840,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1578,Z3333,Z1578,Z1578⟩⟩,⟨⟨(R u6 Z650 6),(R Z2299 u61 61),Z4043,(R u6 Z650 6)⟩,⟨Z1035,(R u124 Z2682 124),Z1035,Z1035⟩,⟨(R Z1374 u123 123),(R (R Z2881 u52 52) u64 64),(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨(R u106 Z1724 106),Z3500,(R u106 Z1724 106),(R u106 Z1724 106)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1900 u69 69),Z3620,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z730 71),(R u106 Z2362 106),(R (R Z4101 u32 32) u96 96),(R u71 Z730 71)⟩,⟨Z1105,(R u50 Z2758 50),Z1105,Z1105⟩,⟨(R Z1477 u125 125),Z3198,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z421,(R u71 Z1999 71),Z3787,Z421⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R u48 Z2459 48) u64 64),(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2811,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,⟨(R (R Z1533 u90 90) u96 96),(R (R Z3260 u123 123) u125 125),(R (R Z1533 u90 90) u96 96),(R (R Z1533 u90 90) u96 96)⟩⟩,⟨⟨Z610,(R u121 Z2107 121),Z3875,Z610⟩,⟨(R Z947 u67 67),Z2594,(R Z947 u67 67),(R Z947 u67 67)⟩,⟨(R (R u26 Z1293 26) u58 58),Z2845,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,⟨Z1586,Z3372,Z1586,Z1586⟩⟩,⟨⟨(R u70 Z668 70),Z2304,(R (R Z4064 u32 32) u96 96),(R u70 Z668 70)⟩,⟨Z1045,Z2700,Z1045,Z1045⟩,⟨(R u124 (R u76 Z1411 76) 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u124 (R u76 Z1411 76) 124),(R u124 (R u76 Z1411 76) 124)⟩,⟨(R u100 Z1778 100),Z3524,(R u100 Z1778 100),(R u100 Z1778 100)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u70 Z1935 70),Z3735,(R u71 Z312 71)⟩,⟨(R u1 Z795 1),Z2382,Z4154,(R u1 Z795 1)⟩,⟨(R u7 Z1126 7),Z2783,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1481,(R (R Z3206 u122 122) u125 125),Z1481,Z1481⟩⟩,⟨⟨(R u106 (R u76 Z460 76) 106),(R u71 Z2004 71),Z3829,(R u106 (R u76 Z460 76) 106)⟩,⟨Z900,(R u57 (R u50 Z2497 50) 57),Z900,Z900⟩,⟨Z1216,Z2817,Z1216,Z1216⟩,⟨Z1550,(R u124 Z3301 124),Z1550,Z1550⟩⟩,⟨⟨Z619,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3880,Z619⟩,⟨Z982,Z2639,Z982,Z982⟩,⟨(R Z1345 u59 59),Z2850,(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨(R u65 Z1673 65),Z3382,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u70 Z677 70),(R Z2323 u125 125),Z4076,(R u70 Z677 70)⟩,⟨(R u6 Z1063 6),Z2736,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1451 u61 61),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z1451 u61 61),(R Z1451 u61 61)⟩,⟨(R u100 Z1837 100),Z3566,(R u100 Z1837 100),(R u100 Z1837 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1852,Z3575,(R u65 Z32 65)⟩,⟨(R u7 Z704 7),(R u48 Z2331 48),Z4088,(R u7 Z704 7)⟩,⟨(R u70 Z1089 70),(R Z2748 u125 125),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1460,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z1460,Z1460⟩⟩,⟨⟨(R u65 Z399 65),(R u70 Z1950 70),Z3775,(R u65 Z399 65)⟩,⟨(R u65 Z832 65),(R u48 Z2392 48),Z4161,(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),(R Z2800 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u26 Z1500 26),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u26 Z1500 26),(R u26 Z1500 26)⟩⟩,⟨⟨(R u76 Z567 76),Z2064,Z3839,(R u76 Z567 76)⟩,⟨Z926,(R u121 Z2531 121),Z926,Z926⟩,⟨(R u121 Z1257 121),Z2836,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1573,Z3320,Z1573,Z1573⟩⟩,⟨⟨(R Z631 u69 69),(R (R u43 Z2196 43) u59 59),Z3885,(R Z631 u69 69)⟩,⟨(R Z1027 u5 5),(R Z2646 u123 123),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1370 u123 123),Z2857,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨Z1687,Z3445,Z1687,Z1687⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1886,Z3596,(R u70 Z277 70)⟩,⟨(R u71 Z726 71),(R u48 Z2345 48),(R (R Z4097 u32 32) u96 96),(R u71 Z726 71)⟩,⟨(R u70 Z1099 70),Z2753,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1468,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1468,Z1468⟩⟩,⟨⟨(R u65 Z411 65),Z1979,Z3783,(R u65 Z411 65)⟩,⟨Z840,(R (R Z2430 u107 107) u112 112),Z840,Z840⟩,⟨(R u71 Z1156 71),Z2806,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R Z1528 u90 90) u96 96),Z3257,(R (R Z1528 u90 90) u96 96),(R (R Z1528 u90 90) u96 96)⟩⟩,⟨⟨Z580,(R u121 (R u106 Z2096 106) 121),Z3868,Z580⟩,⟨Z935,(R (R (R u50 Z2563 50) u52 52) u58 58),Z935,Z935⟩,⟨(R Z1263 u90 90),Z2841,(R Z1263 u90 90),(R Z1263 u90 90)⟩,⟨Z1579,Z3335,Z1579,Z1579⟩⟩,⟨⟨(R u6 Z653 6),(R Z2300 u61 61),Z4046,(R u6 Z653 6)⟩,⟨Z1037,(R u124 (R u100 Z2690 100) 124),Z1037,Z1037⟩,⟨Z1375,Z2906,Z1375,Z1375⟩,⟨(R u106 (R u100 Z1730 100) 106),Z3505,(R u106 (R u100 Z1730 100) 106),(R u106 (R u100 Z1730 100) 106)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z1901 u69 69),Z3684,(R u7 Z295 7)⟩,⟨(R u71 Z732 71),(R u106 Z2372 106),Z4138,(R u71 Z732 71)⟩,⟨Z1110,(R u50 Z2764 50),Z1110,Z1110⟩,⟨(R Z1478 u125 125),Z3199,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R (R (R Z443 u2 2) u12 12) u42 42),(R u71 Z2000 71),Z3789,(R (R (R Z443 u2 2) u12 12) u42 42)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z2488,(R (R (R Z895 u66 66) u90 90) u114 114),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2812,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,⟨Z1534,(R (R Z3263 u123 123) u125 125),Z1534,Z1534⟩⟩,⟨⟨Z612,(R u121 Z2109 121),Z3876,Z612⟩,⟨(R Z949 u67 67),(R (R Z2616 u52 52) u59 59),(R Z949 u67 67),(R Z949 u67 67)⟩,⟨(R (R u26 Z1294 26) u58 58),Z2846,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,⟨Z1640,Z3373,Z1640,Z1640⟩⟩,⟨⟨(R u70 Z670 70),Z2306,Z4071,(R u70 Z670 70)⟩,⟨Z1048,(R Z2722 u61 61),Z1048,Z1048⟩,⟨(R u124 (R u76 Z1421 76) 124),(R u121 Z2942 121),(R u124 (R u76 Z1421 76) 124),(R u124 (R u76 Z1421 76) 124)⟩,⟨(R (R Z1798 u67 67) u107 107),Z3545,(R (R Z1798 u67 67) u107 107),(R (R Z1798 u67 67) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u70 Z1938 70),Z3739,(R u71 Z313 71)⟩,⟨(R u1 Z798 1),(R u48 (R u43 Z2383 43) 48),Z4156,(R u1 Z798 1)⟩,⟨(R u7 Z1129 7),Z2787,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u26 Z1486 26),(R (R Z3207 u122 122) u125 125),(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩,⟨⟨(R u43 Z490 43),Z2005,Z3830,(R u43 Z490 43)⟩,⟨Z903,(R u57 Z2499 57),Z903,Z903⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2823,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,⟨Z1553,(R (R Z3314 u96 96) u112 112),Z1553,Z1553⟩⟩,⟨⟨Z622,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3881,Z622⟩,⟨Z991,(R Z2641 u123 123),Z991,Z991⟩,⟨(R Z1346 u59 59),Z2853,(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨(R u65 Z1676 65),Z3384,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R u70 Z679 70),(R Z2325 u125 125),(R (R Z4077 u32 32) u96 96),(R u70 Z679 70)⟩,⟨(R u6 Z1071 6),Z2739,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1455,(R u124 Z3096 124),Z1455,Z1455⟩,⟨(R u100 Z1841 100),Z3568,(R u100 Z1841 100),(R u100 Z1841 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1863,Z3577,(R u65 Z33 65)⟩,⟨(R u71 Z714 71),(R u48 Z2332 48),Z4089,(R u71 Z714 71)⟩,⟨(R u70 Z1091 70),(R Z2750 u125 125),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1462,(R u124 (R (R Z3103 u108 108) u123 123) 124),Z1462,Z1462⟩⟩,⟨⟨(R u65 Z402 65),(R u70 Z1951 70),Z3776,(R u65 Z402 65)⟩,⟨(R u65 Z834 65),(R u43 Z2394 43),Z4163,(R u65 Z834 65)⟩,⟨(R u71 Z1152 71),(R Z2801 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1505 u32 32),(R (R Z3236 u59 59) u64 64),(R Z1505 u32 32),(R Z1505 u32 32)⟩⟩,⟨⟨(R (R u76 Z575 76) u108 108),(R u57 (R u43 Z2076 43) 57),Z3854,(R (R u76 Z575 76) u108 108)⟩,⟨Z928,(R u121 Z2532 121),Z928,Z928⟩,⟨(R u121 Z1258 121),Z2837,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1575,Z3325,Z1575,Z1575⟩⟩,⟨⟨(R u6 Z638 6),Z2276,Z4034,(R u6 Z638 6)⟩,⟨Z1032,(R u124 Z2678 124),Z1032,Z1032⟩,⟨(R Z1371 u123 123),Z2859,(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨Z1693,Z3446,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1892,Z3598,(R u70 Z278 70)⟩,⟨(R u71 Z727 71),(R u106 Z2360 106),(R (R Z4098 u32 32) u96 96),(R u71 Z727 71)⟩,⟨(R u70 Z1100 70),(R u50 Z2754 50),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1471,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1471,Z1471⟩⟩,⟨⟨(R u65 Z412 65),(R u71 Z1993 71),Z3784,(R u65 Z412 65)⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R Z2433 u107 107) u112 112),(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,⟨Z1158,Z2807,Z1158,Z1158⟩,⟨(R (R Z1529 u90 90) u96 96),(R (R Z3258 u123 123) u125 125),(R (R Z1529 u90 90) u96 96),(R (R Z1529 u90 90) u96 96)⟩⟩,⟨⟨Z590,(R u121 (R u106 Z2098 106) 121),Z3873,Z590⟩,⟨Z939,(R (R (R u50 Z2565 50) u52 52) u58 58),Z939,Z939⟩,⟨(R (R u26 Z1291 26) u58 58),Z2843,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,⟨(R Z1581 u96 96),Z3339,(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩,⟨⟨(R u70 Z664 70),(R Z2302 u61 61),Z4047,(R u70 Z664 70)⟩,⟨Z1039,(R u124 Z2691 124),Z1039,Z1039⟩,⟨(R u26 Z1377 26),Z2909,(R u26 Z1377 26),(R u26 Z1377 26)⟩,⟨Z1746,Z3509,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1905,Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R (R Z760 u8 8) u12 12) u32 32),(R u106 Z2374 106),Z4139,(R (R (R Z760 u8 8) u12 12) u32 32)⟩,⟨(R u7 Z1116 7),(R u50 Z2771 50),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R Z1479 u125 125),Z3200,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u106 (R u76 Z451 76) 106),(R u71 Z2002 71),Z3803,(R u106 (R u76 Z451 76) 106)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u57 (R u50 Z2490 50) 57),(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2813,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨Z1547,(R u124 Z3291 124),Z1547,Z1547⟩⟩,⟨⟨Z616,(R u106 Z2161 106),Z3877,Z616⟩,⟨Z952,(R (R Z2618 u52 52) u59 59),Z952,Z952⟩,⟨Z1322,Z2847,Z1322,Z1322⟩,⟨(R u1 Z1659 1),Z3376,(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨(R u70 Z674 70),Z2311,Z4073,(R u70 Z674 70)⟩,⟨(R Z1051 u69 69),Z2730,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1428,(R u121 Z2943 121),Z1428,Z1428⟩,⟨(R u100 Z1828 100),Z3546,(R u100 Z1828 100),(R u100 Z1828 100)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u70 Z1940 70),Z3756,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z824 65),(R u48 Z2385 48),Z4157,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2788,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u26 Z1487 26),(R (R Z3209 u122 122) u125 125),(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩,⟨⟨(R u43 Z493 43),(R u48 Z2019 48),Z3833,(R u43 Z493 43)⟩,⟨Z905,(R u121 Z2525 121),Z905,Z905⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2824,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,⟨(R Z1558 u32 32),Z3317,(R Z1558 u32 32),(R Z1558 u32 32)⟩⟩,⟨⟨Z625,(R (R u106 Z2168 106) u122 122),Z3882,Z625⟩,⟨Z992,(R Z2642 u123 123),Z992,Z992⟩,⟨Z1353,Z2854,Z1353,Z1353⟩,⟨(R u65 Z1679 65),Z3386,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨Z682,(R Z2327 u125 125),Z4084,Z682⟩,⟨(R u6 Z1074 6),Z2742,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1456,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z1456,Z1456⟩,⟨(R (R u100 Z1846 100) u108 108),Z3570,(R (R u100 Z1846 100) u108 108),(R (R u100 Z1846 100) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1821721 ok1821721)
