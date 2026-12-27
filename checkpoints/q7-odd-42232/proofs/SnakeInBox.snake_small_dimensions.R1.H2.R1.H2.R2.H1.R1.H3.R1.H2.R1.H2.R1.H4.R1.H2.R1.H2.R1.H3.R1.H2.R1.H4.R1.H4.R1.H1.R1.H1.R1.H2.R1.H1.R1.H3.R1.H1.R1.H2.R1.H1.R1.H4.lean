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
private def s2300147 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 16712016103)) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 7315628109) (lf 69826438324327)) (node (node (lf 2214797333) (lf 704519) (lf 2214797333) (lf 2214797333)) (lf 11437233557518980268054) (lf 6241820741) (lf 140754200363192)) (node (node (lf 12819095703) (lf 128654135607336) (lf 12819095703) (lf 12819095703)) (lf 16980091067) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 1630279) (lf 131407546245323)) (node (node (lf 1712273) (lf 3473791) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 7449747535) (lf 140203773485287)) (node (node (lf 10404224882845128286226) (lf 10200743953) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 5839167513) (lf 2089087)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 12819325111) (lf 140202699612367) (lf 3277083))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 1044949476048404616) (lf 7315742797)) (node (node (lf 14161240211) (lf 14227767301) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 16040714439) (lf 13577312605488510795824)) (node (node (lf 6241361947) (lf 15435874321) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 12765561280206010400794) (lf 141304359002353)) (node (node (lf 3557138469) (lf 136351925076026) (lf 3557138469) (lf 3557138469)) (lf 9371806279240076607646) (lf 6913024067) (lf 3260715))) (node (node (node (lf 1286289) (lf 3375473) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 17046683653) (lf 30238650343447) (lf 30238650343447)) (lf 837769598262853778) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 8389369947) (lf 3326211)) (node (node (lf 88859811120685952352403462) (lf 16912449622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17248428193) (lf 1892455) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 138555109113976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14161633475) (lf 136905372803241)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 15906480331) (lf 69826438291535)) (node (node (lf 101715094462613) (lf 15435874311) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552530086) (lf 121510330671253) (lf 208915598770236)) (node (node (lf 1318945) (lf 139649252048936) (lf 1318945) (lf 1318945)) (lf 16980091037) (lf 1826911) (lf 3293455))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (lf 58827831877675) (lf 12027736546106338197510) (lf 131407411962027)) (node (node (lf 5570207763) (lf 1106053) (lf 5570207763) (lf 5570207763)) (lf 62125695672361) (lf 6375989319) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 426001) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 991317) (lf 210015244501054)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (lf 12819292335) (lf 139652943790238) (lf 3391779))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 1663051) (lf 8389533805)) (node (node (lf 46732801122323) (lf 14630469637) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 7583965263) (lf 141303419363565)) (node (node (lf 6241624093) (lf 16107044881) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 122610379350171) (lf 17249067249)) (node (node (lf 94569074278532) (lf 119860995244116) (lf 94569074278532) (lf 94569074278532)) (lf 17248542909) (lf 15504007363) (lf 3244337))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 129207314800843) (lf 1080994218401956012)) (node (node (lf 84022336846697872777953286) (lf 1187975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 6107586579) (lf 203416228479026)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 68725718605853) (lf 3482023)) (node (node (lf 100617059377319) (lf 131956025983066) (lf 100617059377319) (lf 100617059377319)) (lf 1153025970829394080) (lf 1612345298024710182) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 5704818755) (lf 1925227)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14832738501) (lf 140203907735787)) (node (node (lf 828750302635278484) (lf 16107044871) (lf 828750302635278484) (lf 828750302635278484)) (lf 855784546461073558) (lf 117112082825364) (lf 141304224653533)) (node (node (lf 10805813401) (lf 704564) (lf 10805813401) (lf 10805813401)) (lf 34638576148511) (lf 8523604055) (lf 3195157))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 1035941177349128326) (lf 1071986469458493610)) (node (node (lf 82814444134824463330082835) (lf 10200743941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524526761) (lf 14027448523) (lf 9372026984762366017710)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 1794139) (lf 141304358756543)) (node (node (lf 15235113123) (lf 138550679928886) (lf 15235113123) (lf 15235113123)) (lf 17114325151) (lf 778321) (lf 3227943))) (node (node (node (lf 237585) (lf 3457383) (lf 237585) (lf 237585)) (lf 3288703019) (lf 58829174300739) (lf 68727060930605)) (node (node (lf 83418980732527781374738436) (lf 15704342533) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405347) (lf 16174948559) (lf 132507192074417)) (node (node (lf 14832345243) (lf 16912449553) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 999920078253867210) (lf 17249018097)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 17248542897) (lf 1053968771877191842) (lf 3424565))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1679437) (lf 62129856929895)) (node (node (lf 100615985504407) (lf 11275395112) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608782356) (lf 14295916691) (lf 15168323762)) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 68725718556701) (lf 3211529)) (node (node (lf 127005338427555) (lf 128658296356966) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 1071984270166999238) (lf 3309887)))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 14295802051) (lf 61030076801067)) (node (node (lf 663569) (lf 3359103) (lf 663569) (lf 663569)) (lf 12819226795) (lf 1695823) (lf 132507192058063)) (node (node (lf 1269787) (lf 16912449543) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 5839052823) (lf 140754468831420)) (node (node (lf 2885984291) (lf 16107044916) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 69825364451407) (lf 3277079))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 15638077637) (lf 7584194667)) (node (node (lf 10403111059) (lf 425989) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 13893198023) (lf 1974385)) (node (node (lf 981886983952621714) (lf 704529) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622809) (lf 52232909905995) (lf 140754602934462)) (node (node (lf 3557072931) (lf 119859250413626) (lf 3557072931) (lf 3557072931)) (lf 140200551866543) (lf 876643) (lf 3522857))) (node (node (node (lf 368669) (lf 3441003) (lf 368669) (lf 368669)) (lf 4094042157) (lf 12175328513094859710530) (lf 132507057873101)) (node (node (lf 702645114753925252) (lf 16643981317) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388643) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 92369177608216) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 999919527894007962) (lf 3195139)) (node (node (lf 56628540137507) (lf 15435874390) (lf 56628540137507) (lf 56628540137507)) (lf 12685025441) (lf 195720318304292) (lf 3408183))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 1433647) (lf 7315497035) (lf 62129856897103)) (node (node (lf 819742003734659206) (lf 12482723847) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499191) (lf 1744981) (lf 17181909224)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 121510733455517) (lf 3244301)) (node (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644359235) (lf 1071983720075411622) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 136355548954736) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 136904835915945)) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 14027432139) (lf 61030076833871)) (node (node (lf 3825410069) (lf 1106006) (lf 3825410069) (lf 3825410069)) (lf 105015777091751) (lf 6241820693) (lf 2072701)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 995415378645057692) (lf 3211535))) (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 56630687883331) (lf 131407546245291)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 5302214727) (lf 131407411994831)) (node (node (lf 10404368998033204142098) (lf 10201735192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 991319) (lf 69826438225983)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (lf 12819325103) (lf 140202699612319) (lf 3178785))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 127556637982856) (lf 7315742765)) (node (node (lf 7748434236364146507923) (lf 14228168788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 12765570287405265141786) (lf 17249067261)) (node (node (lf 88253503491431971867082756) (lf 138550948364346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819341497) (lf 6913024035) (lf 3309867))) (node (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 47832447000599) (lf 17046741118) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286643) (lf 5839151171) (lf 811091)) (node (node (lf 4228128799) (lf 10201251864) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 6241869853) (lf 3350935)) (node (node (lf 96218610196643) (lf 17046683734) (lf 96218610196643) (lf 96218610196643)) (lf 855787295642878112) (lf 61029808365607) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 10920724719606218145800) (lf 139654620758136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8338874188302428700867) (lf 16175145129)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14027432133) (lf 69826438291503)) (node (node (lf 101715094446217) (lf 15436144742) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530070) (lf 120960574963908) (lf 208915598639164)) (node (node (lf 10625473221738958618640) (lf 12214255668) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135011022429847708) (lf 6376087639) (lf 3326223))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (lf 58827831894059) (lf 13893165251) (lf 129207851638955)) (node (node (lf 1812127763) (lf 139269) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 7449731143) (lf 140203773452495)) (node (node (lf 120409073885339) (lf 1187892) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 696345) (lf 1720444884026638398)) (node (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (lf 12819292319) (lf 139652943691934) (lf 3227941))) (node (node (node (lf 9739988966106397196292) (lf 3359079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064430763) (lf 58829040083011) (lf 7584194637)) (node (node (lf 29139004497941) (lf 14630821978) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 7583965261) (lf 132507192107217)) (node (node (lf 10805813403) (lf 16107315312) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 121510733373595) (lf 141304224751857)) (node (node (lf 94569275629700) (lf 126458065109076) (lf 94569275629700) (lf 94569275629700)) (lf 12819308721) (lf 15504007331) (lf 3309873))) (node (node (node (lf 1679493) (lf 3359091) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 129207314768067) (lf 1135037413930401964)) (node (node (lf 84023517438318590189256710) (lf 10200743943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538930286629) (lf 102157552558725185994768402) (lf 1859795)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 8389369941) (lf 3547567)) (node (node (lf 127005338443943) (lf 136354072559706) (lf 127005338443943) (lf 127005338443943)) (lf 1153025970560958624) (lf 1612349146650951718) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 5704884293) (lf 61030211084363)) (node (node (lf 139273) (lf 3473789) (lf 139273) (lf 139273)) (lf 12819243183) (lf 15906480325) (lf 132507192090831)) (node (node (lf 828746454143238280) (lf 16107233392) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 725166411895472272) (lf 14630469684) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705591) (lf 8523604047) (lf 3227925))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (lf 10994736881380318609451) (lf 15637995717) (lf 1062978719843958954)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 52233044189259) (lf 140203773386943)) (node (node (lf 8338730055520019054755) (lf 139650191573046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911309487) (lf 1585318752055590944) (lf 3408169))) (node (node (node (lf 368657) (lf 3539303) (lf 368657) (lf 368657)) (lf 3020251173) (lf 58829979639883) (lf 8389501005)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 16174948557) (lf 141303419347177)) (node (node (lf 10805813397) (lf 16912621692) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 999920078253867162) (lf 1157564759124410608)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 17248542881) (lf 7315677221) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3506547) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 5436448843) (lf 69826572574827)) (node (node (lf 100615985488019) (lf 425991) (lf 100615985488019) (lf 100615985488019)) (lf 11363446580124630417428) (lf 14698569923) (lf 2039929)) (node (node (lf 10805829787) (lf 11274715176) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 105181121517887267174711324) (lf 3227913)) (node (node (lf 127005875298467) (lf 131956831289446) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 1071984270166999206) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 117111747289283) (lf 13355938164705535475786)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 5436465227) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 16912539772) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 12617996332616565440534) (lf 140754468700348)) (node (node (lf 2886000675) (lf 16643981364) (lf 2886000675) (lf 2886000675)) (lf 69823216672799) (lf 69825364451359) (lf 3162395))) (node (node (node (lf 188423) (lf 3473761) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 15637979273) (lf 68727060930667)) (node (node (lf 12013723795) (lf 1089588) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 14966972619) (lf 62129856946257)) (node (node (lf 1286173) (lf 1187926) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 12765570287955625001034) (lf 1153061708313116862)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 811075) (lf 3162411))) (node (node (node (lf 630813) (lf 3457387) (lf 630813) (lf 630813)) (lf 7315267629) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 954848892909928580) (lf 16644087928) (lf 954848892909928580) (lf 954848892909928580)) (lf 12282388627) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 10200973336) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 1810525) (lf 3219847)) (node (node (lf 56628540203047) (lf 15704342614) (lf 56628540203047) (lf 56628540203047)) (lf 17248526513) (lf 195719646969892) (lf 3424567))) (node (node (node (lf 253959) (lf 3408249) (lf 253959) (lf 253959)) (lf 3288719403) (lf 5436448837) (lf 62129856897071)) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 5704933397) (lf 140754200363192)) (node (node (lf 10671579287) (lf 11274993704) (lf 10671579287) (lf 10671579287)) (lf 11658900734477227884572) (lf 139103053766861) (lf 3260685)) (node (node (lf 8486322024707362447494) (lf 131957099724906) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644392003) (lf 136905372803303) (lf 3227973))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 10920724719606218145828) (lf 138554572243056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14161600707) (lf 15638257833)) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 13758980293) (lf 69826438324303)) (node (node (lf 88520954929301) (lf 14630469639) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091735) (lf 5704818709) (lf 68726792364093)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 1135028616763637916) (lf 3244303))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 6375989323) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 11274616849) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 712729) (lf 210015244632158)) (node (node (lf 12013838499) (lf 12214517814) (lf 12013838499) (lf 12013838499)) (lf 12819325087) (lf 139652943790286) (lf 3211553))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 127557309087880) (lf 68726792478797)) (node (node (lf 1220629) (lf 704517) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 4093878293) (lf 15704342545) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 122610379350227) (lf 141304358969585)) (node (node (lf 95119098552483) (lf 139650460008506) (lf 95119098552483) (lf 95119098552483)) (lf 12819341489) (lf 7181459523) (lf 3178801))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 120410416439491) (lf 1135039063399416012)) (node (node (lf 47832446984211) (lf 139271) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579237) (lf 5839151123) (lf 811059)) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 68725718605909) (lf 3416479)) (node (node (lf 100616656707747) (lf 126458467762266) (lf 100616656707747) (lf 100616656707747)) (lf 1153025970829459632) (lf 1612349146651181126) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 10920724719606218129416) (lf 139654889193596) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1613893) (lf 16712016041)) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 6789122479188201341064) (lf 15704342535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828762948696850582) (lf 990909030104334484) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 12482723892) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 8523604059) (lf 3522835))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (lf 58827831861283) (lf 15503777987) (lf 1071986469458690250)) (node (node (lf 3422773267) (lf 1089553) (lf 3422773267) (lf 3422773267)) (lf 11216124826914795126800) (lf 7449862223) (lf 140203773452463)) (node (node (lf 102815008776339) (lf 12214255633) (lf 102815008776339) (lf 102815008776339)) (lf 16711622839) (lf 991257) (lf 1720444884026638398)) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (lf 17114325175) (lf 778333) (lf 3162407))) (node (node (node (lf 11342651529) (lf 3408231) (lf 11342651529) (lf 11342651529)) (lf 1053944579064422562) (lf 58829979623499) (lf 7584194605)) (node (node (lf 46732801155093) (lf 15435874309) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 12396716465226540220432) (lf 132507192107185)) (node (node (lf 10537361557) (lf 16643981329) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 122610245066907) (lf 17249050873)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 17248542905) (lf 15772442819) (lf 3375413))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 981897982156300482) (lf 1135039063399170220)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 14698586323) (lf 1859763)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 8389369933) (lf 3383707)) (node (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 1153024871049330848) (lf 128108608643239) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 11953868503918561476612) (lf 59930565173323)) (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (lf 16040468655) (lf 15906611405) (lf 132507192090799)) (node (node (lf 828750302635278472) (lf 16643981319) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813353) (lf 120960574849172) (lf 139104127525053)) (node (node (lf 1335331) (lf 15435874356) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 8523603999) (lf 3277077))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 13356277897) (lf 1071985919098699946)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 837756402579759250) (lf 14227767313) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416524441) (lf 52233044189211) (lf 140754603065566)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 1859683) (lf 3424553))) (node (node (node (lf 630801) (lf 3359083) (lf 630801) (lf 630801)) (lf 7315234859) (lf 58829979607107) (lf 8389500973)) (node (node (lf 117108525670547) (lf 16107044869) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 1080978823360118928) (lf 132507057856689)) (node (node (lf 12684894365) (lf 17046683665) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 999920078253801626) (lf 3162371)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 12685090977) (lf 6644342821) (lf 3522869))) (node (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (lf 15906349229) (lf 5167996997) (lf 62129856929839)) (node (node (lf 711652314142883974) (lf 1105972) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464594523139899412) (lf 14698569875) (lf 25233924152)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 121510733455565) (lf 3178765)) (node (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 5570601027) (lf 1044962122311188646) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 14295867589) (lf 13355938164705535475754)) (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 5436465223) (lf 140203907735759)) (node (node (lf 50031738740763) (lf 17046683655) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 712789) (lf 1153060608667254972)) (node (node (lf 6644129827) (lf 16912449588) (lf 6644129827) (lf 6644129827)) (lf 11732412989545260630046) (lf 69825364418639) (lf 3195163))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 127557309087940) (lf 62129722712141)) (node (node (lf 14161207443) (lf 12214902838) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 16040714443) (lf 1657386792662171728)) (node (node (lf 2214830107) (lf 14630469649) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 12765570287955625000986) (lf 140203706269886)) (node (node (lf 3020234789) (lf 128655343566906) (lf 3020234789) (lf 3020234789)) (lf 140200551833775) (lf 811043) (lf 3195179))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (lf 4094009381) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 14832607389) (lf 100065759117336) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 6241869909) (lf 3227907)) (node (node (lf 88858040197222780681601030) (lf 16107044950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17248526497) (lf 1603340847549022244) (lf 3473719))) (node (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (lf 3288719399) (lf 6241755205) (lf 69826572574799)) (node (node (lf 13745439023113) (lf 14227767303) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579666835947558) (lf 51132995624981) (lf 17181909176)) (node (node (lf 12819095707) (lf 119858042454056) (lf 12819095707) (lf 12819095707)) (lf 12685107373) (lf 139103053766813) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 136355146301546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 16175145191) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 10920688686960707141640) (lf 139654083887216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235342531) (lf 16712081641)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 14832738507) (lf 69826438324271)) (node (node (lf 84122774184073) (lf 14630838362) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 12544200348022960848916) (lf 208915598770268)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091053) (lf 1135028616360984732) (lf 3260687))) (node (node (node (lf 73733) (lf 3359067) (lf 73733) (lf 73733)) (lf 32438613270563) (lf 12027664488512300269574) (lf 131407411962059)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 7449731147) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 11275477032) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 8120885273) (lf 210015244632126)) (node (node (lf 15235063971) (lf 119858981978166) (lf 15235063971) (lf 15235063971)) (lf 17114325179) (lf 122610177917086) (lf 3277089))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 127557309071496) (lf 68726792478765)) (node (node (lf 29138736029715) (lf 1089622) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 1712209) (lf 132507192107241)) (node (node (lf 6241361941) (lf 15704662122) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 122610379350219) (lf 17249067257)) (node (node (lf 92370051022980) (lf 14227783764) (lf 92370051022980) (lf 92370051022980)) (lf 12819341473) (lf 15772475619) (lf 3211569))) (node (node (node (lf 1286277) (lf 3457393) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 129206509461699) (lf 1135039063399415980)) (node (node (lf 47832447049751) (lf 1105937) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 6107586627) (lf 679987)) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 68725718605901) (lf 3449251)) (node (node (lf 127004935774371) (lf 128657491050586) (lf 127004935774371) (lf 127004935774371)) (lf 1153025970829459616) (lf 1612349146651181094) (lf 3522875)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 5167947843) (lf 1117024664621465768)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 15906513101) (lf 132507192090855)) (node (node (lf 720660063086346376) (lf 15704580202) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552431766) (lf 120960574963860) (lf 1711436585126035516)) (node (node (lf 10805829785) (lf 14227767348) (lf 10805829785) (lf 10805829785)) (lf 34638576148527) (lf 6376087583) (lf 3178773))) (node (node (node (lf 1122437) (lf 3539291) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 15503843527) (lf 1071986469458690218)) (node (node (lf 5570256915) (lf 1187973) (lf 5570256915) (lf 5570256915)) (lf 11216124826914660876304) (lf 100949364644900102929465414) (lf 9372026984762366017742)) (node (node (lf 120407194820755) (lf 12215001142) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 1549304248285167640) (lf 141304358887647)) (node (node (lf 12013887651) (lf 136351656640566) (lf 12013887651) (lf 12013887651)) (lf 17114325167) (lf 6376104017) (lf 3211559))) (node (node (node (lf 6198790635083801870468) (lf 3424615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 50033081278531) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 14027448525) (lf 141303419363561)) (node (node (lf 12684861595) (lf 16644186232) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 122610245001371) (lf 17249050865)) (node (node (lf 30239321546787) (lf 131955623329876) (lf 30239321546787) (lf 30239321546787)) (lf 12819243169) (lf 15772442787) (lf 3391797))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 100615582834835) (lf 11274616839) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 14295916739) (lf 1728691)) (node (node (lf 6375596055) (lf 138548666662936) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 8389369885) (lf 3178761)) (node (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 131407277777063) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 128105521225897) (lf 13758931139) (lf 59930565173291)) (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (lf 11745452199) (lf 8707854109071898132676) (lf 140203907735783)) (node (node (lf 828750302635262088) (lf 16644104312) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 6376054855) (lf 140754468831452)) (node (node (lf 2617548835) (lf 15704342580) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 69825364451415) (lf 3227927))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 14027382921) (lf 1941613)) (node (node (lf 12013707411) (lf 11275378728) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 16040730831) (lf 9372026984762097385646)) (node (node (lf 981871590655615122) (lf 14228267092) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 51133398278171) (lf 140754603065534)) (node (node (lf 29139809902627) (lf 12482953274) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866551) (lf 843875) (lf 3457321))) (node (node (node (lf 368645) (lf 3391851) (lf 368645) (lf 368645)) (lf 3288703013) (lf 12175256455500821782594) (lf 139104396091627)) (node (node (lf 117108525703317) (lf 16107217008) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 14832378013) (lf 17046839422) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 990912328639266970) (lf 3187075)) (node (node (lf 56628540153895) (lf 14630469718) (lf 56628540153895) (lf 56628540153895)) (lf 17248526521) (lf 195720318304324) (lf 3359031))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 6241755211) (lf 69826572574823)) (node (node (lf 819742003801809030) (lf 12214919222) (lf 819742003801809030) (lf 819742003801809030)) (lf 11363464596172608667668) (lf 981901281160872082) (lf 141303956185273)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 139103053766869) (lf 3195149)) (node (node (lf 6715398561535624495238) (lf 138553901154406) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644342851) (lf 1071984270166769830) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 954875284410613892) (lf 13355929156955920744490)) (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 6376005711) (lf 140203907735727)) (node (node (lf 50031738707987) (lf 17046757502) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136281) (lf 8120885333) (lf 139104060407996)) (node (node (lf 87650737709102135901454371) (lf 17046683700) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070832476190) (lf 69825364418591) (lf 3244315))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 114362498449544) (lf 8389501035)) (node (node (lf 12013756563) (lf 12483338298) (lf 12013756563) (lf 12013756563)) (lf 16174686381) (lf 14966972615) (lf 1657386792662171696)) (node (node (lf 1946378261) (lf 14630920282) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 12765570287955624935450) (lf 141304359002361)) (node (node (lf 3557105701) (lf 131953878499386) (lf 3557105701) (lf 3557105701)) (lf 140200551833759) (lf 7181492323) (lf 3244331))) (node (node (node (lf 9887797121271134814212) (lf 3309935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 16912523388) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 102264782405656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 6241869901) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 16643981398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248493729) (lf 195720318058532) (lf 3522871))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 7315497029) (lf 69826572574767)) (node (node (lf 1677910037) (lf 14228185172) (lf 1677910037) (lf 1677910037)) (lf 11437260579666835947542) (lf 46734814781461) (lf 16712007864)) (node (node (lf 14966579355) (lf 126455112319016) (lf 14966579355) (lf 14966579355)) (lf 12685107357) (lf 139103053717709) (lf 3326221)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 132506789404841) (lf 3162439))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283e09a801100e5 0x28464e8851d13bd 0x28442948523138d 0x28560f685f49427) (w 0x18b250bc32f0229 0x21e250cc40107fe 0x1ba437a886b1136 0x28763b388909437)) (q (w 0x1e0c03f4a1f8e0e 0x1d6444487829443 0x76c511c00f00fe 0xe4c3934a2583b2) (w 0x28563768a14944f 0x28a623485a10aa1 0x197632f865d00e5 0x21e4515c89b0fad))) (q (q (w 0x221c3aa4a2d85fa 0x1d544438774945f 0x28ce0078a3180be 0x28d62e6846b0c65) (w 0x179a3aac755001d 0x1d6c3bb4a378ce2 0x1e0c51dc05f1473 0x9d42448072947b)) (q (w 0x8a51fc62f0c6a 0x1972520c2dd05be 0x15ec0394a43870a 0x3c0e08a30948b) (w 0x291e3ac800e9463 0xbf2524c5c70de1 0x38c17f4a4b83ae 0x211e3b48846949b)))) (q (q (q (w 0x154a527c8810bae 0x21a44284a518266 0x21ea52ac7dd14a7 0x29664218a57911e) (w 0x296e34e87410e69 0x297637783550aa5 0x1cd252fc4890e2d 0xa840484a618e8a)) (q (w 0x299644d885494c7 0x18fc30d4a679116 0x1a3c31a4a698b72 0x16e431c861c94d7) (w 0x29be122863494db 0x29c635684c10121 0x1fda531c4c114c5 0x8ba539c807110e))) (q (q (w 0x16ec0074a7584f6 0x297a53bc75b0eb2 0x16dc2ec4a5f890e 0x29ee44d884a94f3) (w 0x75c17985e90f9a 0xbba53ec2c7062a 0x1f0253fc2c906e2 0x295c3e747c190ba)) (q (w 0x200e43b880294af 0x1bf2540c87f113d 0xa41794a83865a 0x2a1e1648a858056) (w 0x1f82544c7430e2d 0x2a2e1a287e18eda 0x1d34546c32d0df5 0x1ec643b87b0951f))))) (q (q (q (q (w 0x2a4616d82d90045 0x210c549c5b70bb5 0x1c2a54ac87b0eca 0x21fc4324a978ac2) (w 0x29ec43c4a9990fa 0x2a7644d88989537 0x1bf254fc8470fa5 0x1f3c1794aa18e9a)) (q (w 0x1ca551c87b111e 0x1dac3ea4aa5870e 0x1db444c87268fab 0x2aa633785f2954f) (w 0x2132555c58d0e51 0x210c2f38aad8eca 0x2ac6447888c955f 0x1562559c57f0e2d))) (q (q (w 0x226c4354ab588d2 0x1eda55bc6e90f9a 0x218435f4ab98ed2 0xc2a55dc8990eda) (w 0x19f43924abd85ae 0x2b063248a78957f 0x2b0e16b838106c5 0x1e0c3cec8890f39)) (q (w 0x1c9a562c07f0246 0x1bd2563c729095a 0x1bd2564c76710fa 0x2b2e44c876d10f2) (w 0x221c3cd4acd8e4e 0x2b3e3b3887c8f37 0x1be2568c41d0a15 0x2a043934ad38c0e)))) (q (q (q (w 0x2b5e19b86fe95ab 0x210a56cc66300e5 0x2b2c3924adb911e 0x2b7644787ce9597) (w 0xdea551caa30de9 0x12843924adf8fd2 0x2b8e21085e495c3 0x242572c5fb0df1)) (q (w 0x1aac39a4ae7853a 0x2bae2c8872895d3 0x2bb616b83b706c5 0x179a55ec3a11579) (w 0x177a577c5b70cee 0x16dc2f44af18c92 0x2bd62db85e495e7 0x28743e84af78cee))) (q (q (w 0x2b663308ad895f3 0x2bee016802b1525 0x1c2a57ec8410bb5 0x2a744204aff95f2) (w 0x1ed643f87b49603 0x1ee2581c6890e49 0x1494462476b8ed6 0x2c1632487068f73)) (q (w 0x18ba583c1330ab1 0x162c29e4b098dda 0x2c043924b0b89c2 0xd1a586c67715f6) (w 0xe345754b0f86e2 0x1fc3b1878a9623 0x1e2e24f8ae08ec7 0x1fba570c6490e11)))))) (q (q (q (q (q (w 0xe743f7c78710ba 0x29ec4204b1380fe 0x208643f8820962b 0x22c258bc89b1081) (w 0x233258cc7b90672 0x164437f8601161a 0x2c6e4488706961b 0x1d444708b0d11a9)) (q (w 0x23644628b190e8e 0x2c663488a60961b 0x22c458ec3390df9 0x236458687b9163f) (w 0x2c8654e888a961b 0xc4c37e4b238e0e 0x1d9443d86f4964b 0x2ca61c98aea964f))) (q (q (w 0x2b2a3e7cb270f9d 0x220437a4b278cde 0x1da63db87691657 0x1ce23dbc42f0be1) (w 0x134436f4b2d875a 0x14e437446df8d3a 0x1db442a886b0c36 0x291229cc70d1116)) (q (w 0x1c641c388558afa 0xe2438d4a458e2e 0x198442a8073165f 0x107a598ca450cc6) (w 0xec45314b338922 0xc2259ac7350e72 0x7c42f94b378652 0x2a961c48aa49673)))) (q (q (q (w 0x1c6c38c858115b1 0x2a943308ab29677 0x154a330c74f1676 0x121420f4ab389da) (w 0x221c4034b3d87fe 0x2cfe54f85d8900f 0x47c22a844d1465 0x8b429e853b0236)) (q (w 0x20cc42f42298452 0x1a3603f868d0f12 0x175c42fca1f1089 0x2d0606682f09467) (w 0x1d525a1c63f0e0d 0x287c43e47558eae 0x1dd63ba805e8eaf 0xbc250fc6050be1))) (q (q (w 0x28f403f4b458196 0x1d6c2088a46947b 0x1d6644487588eb7 0x16e4523c6390bad) (w 0xbf456a87da968f 0x2d2631f870895ab 0x1d525a5c56b0e0d 0x1a042f34b4d89c6)) (q (w 0xfa41c08932969f 0x21125a8c38d0726 0x80435f4a1d943a 0x2d56071892296a7) (w 0x1c925abca1d1691 0x2d6e3398b598b22 0x17625aec6810bc9 0x22643b68b5f9082))))) (q (q (q (q (w 0x2d862e886f09133 0x15625b1c7410e31 0x16e42ec4b6588de 0x1d9442185d896cf) (w 0x2264392484390f6 0x7cc2fc4b698ce6 0x2db6196892e96d7 0x2da25b7c66f0e69)) (q (w 0x4d25b4c5b90c72 0x19cc3924b7189ea 0x69e0d386f096e7 0x24ec5bac51d126d) (w 0x2de60df82f296ef 0x2a4a5bdc421087d 0x2dfe2068b7d837e 0x17425c0c36b0e15))) (q (q (w 0x1ba25c1c01d003e 0xb1c435c76d10d6 0x16dc0ec85e6970b 0x1940308586970f) (w 0x2e2e2e3862c9713 0x227c5c6c87f109d 0x2e4643f87da971f 0x2ab44364b93913e)) (q (w 0x2ab60eb86e90bce 0x16dc5cac1d70bcd 0x175a5cbc60d124e 0x227c3924b998c6e) (w 0xda2427c84f0ece 0x2c5c3eb4b9b8c52 0x2e7e0df8a78973b 0x14425d0cb830de1)))) (q (q (q (w 0x19bc39b4ba3881a 0x212c17e85e7071a 0x3145d14ba58fae 0x2ea608c853c974f) (w 0x18dc5d28b17173d 0x24bc38c81d7058e 0xc4c39f832d0786 0x173c5374b178b6e)) (q (w 0x19c42df85e494df 0x2eae19686fe974b 0x1b744a18637173d 0x28404f86f90bf6) (w 0x1c2c5648890975b 0x2ebe3ab86f49593 0x1c1c5d8cb210e49 0x2ed6590870a9767))) (q (q (w 0xbba5dbc89b10c1 0x2ee60df88970faa 0x1d5e37a86490ead 0x2eee04180810b55) (w 0x1e8e0078a2f0f45 0x20c04085770b4d 0x22343834a2f96ee 0x149c49147658eca)) (q (w 0xfac196832b129e 0x2ef604f809d075a 0x38c4a181d70601 0x1cdc49389230d2e) (w 0x253c3eb83370672 0x1c2c44585230eda 0xfac1f4831306d6 0xb1c4a9809f013a))))))) (q (q (q (q (q (q (w 0x2ef65de892f1256 0x211419b8bad124d 0x22442918767129e 0x18dc1b883ed0e1a) (w 0xe9c36e89330716 0x1844958bbd0e66 0x28404f809d00c6 0x222c383476792a6)) (q (w 0x1d9a5d6c84b0eda 0x28bc5dd893b0ab6 0x1d14291894e8ecf 0x1d9e5dd893b0ece) (w 0x24ea5dec4ed0de1 0xdc43854bbf8a46 0xeb419683ea9783 0x2f0e3a3809f013a))) (q (q (w 0x254c2ad86490e1d 0xdac3b3894b145e 0x24ac49382c71772 0xfa4189833706d6) (w 0x1d1c04f809d07d6 0x2efc4a78bc3125e 0x2d5417f47679776 0x1bf45aac3130672)) (q (w 0x1db6445876d0fae 0xb3c3b68bc11255 0x1d9c1c683a71266 0x28bc4a9893b0ab6) (w 0x253c5e1892f0e8e 0x24ea3b3cbbb177e 0x2bfc177476d8a4a 0x28be29289228faf)))) (q (q (q (w 0x156257fc6490bad 0x1bbc2358a3506be 0x2f0e2bb8a129773 0x2d925e2c40d0bad) (w 0x1c1a5e3c01f0266 0x20fc41e4bc98c76 0x2f2e3a18b2c907b 0x2146434885115e9)) (q (w 0x13da3c2c78500fd 0x2d9a27bc01d0042 0x21a44334bcd8c72 0x2f460f385f2979f) (w 0x2f4e03080650b09 0x2e3c3944bd58e9a 0x2a044374bd795ee 0x19dc540c6e90e4a))) (q (q (w 0x2d425ecc4e10b6e 0x24ea5a8c09f013a 0x227c43f87db16aa 0x24bc1638b510e52) (w 0x163449586fd065a 0x2db41f547db927e 0x27c04e838d16a2 0x2f4c5ea87da96a3)) (q (w 0x2db61e187188fb7 0x18c03286a10cd2 0x249c58b892a97b7 0x250c37c86fd0c1a) (w 0x1cd439c86fd17b6 0x2c5c3638b6c962f 0x1ce437e86f90e6a 0x1d9c5ea87db12ae))))) (q (q (q (q (w 0xb8437847db97a6 0x111c20c8430962f 0x26c4748083088a 0x2efc4a740838142) (w 0xf8a3edc7db16db 0x23a45484bbf866a 0x2fc09a4a91915e 0x2f56040806117a7)) (q (w 0x1f7a315c62b06d1 0x2eb457b47df8fea 0x1d445724bad8c92 0x2f763a386fc97b7) (w 0x2dd2422c87f1089 0x2dd649d87db0aee 0x255c2c88b2316e5 0x1d1c4a9894b0c76))) (q (q (w 0x251c5ba893b0ab6 0x2c8e16b86f0928f 0x180437c8751128d 0x1af43b28862928f) (w 0x2f7e350873496eb 0x1cd240ec87f1039 0x251c3b386a10e8e 0x2ee4535866c97c3)) (q (w 0x11ac2ac8bd506be 0x2f562e3806300ca 0xe4c44f8b9116a9 0x1bfc5f089571652) (w 0x29045488933125e 0x13b437882c517aa 0x22bc47480650b0e 0x1f6c49d876700c2)))) (q (q (q (w 0x19630089470b8e 0x194499c57716ed 0x1cd44ab40658fb6 0x254a4a3c66f0cee) (w 0x2bfa520c55b160a 0x26c5bd4a918b6e 0x22345204aff8142 0x16dc2f2884d111e)) (q (w 0x28ca520c0651286 0x19245208aff081a 0x1944a189530b6e 0x1d1c4ab4a418ab6) (w 0x1d9c5208677128e 0x20a4a3c0651286 0x252c5c480650c0e 0x22443864065928e))) (q (q (w 0x1f6c4998064928f 0x1f6e39f873480cb 0x1e62499c2c905dd 0x1fc074878710ba) (w 0x2bfe1d3873c9483 0x144a5aac1590a1d 0x2b625bbc031006a 0x175a5c4c03102b2)) (q (w 0x11ba58ac5e5162a 0x2a7c1774bd587fe 0x1e06443878097c3 0x2f8e2db85b913e1) (w 0x2e7a5f2c9170121 0x26825f0c1bf17c2 0x1bf25f3c2c9058e 0xd428843c38786)))))) (q (q (q (q (q (w 0xee439b4be98062 0x1145734beb8d3e 0x21b643686e895cf 0xc2a5f6c7450df1) (w 0xc225f7c3ab01e2 0x1ca5f8c3d70792 0xbba5f9c5810afe 0x167c3944bf594ae)) (q (w 0x297c039459f8736 0x2fde2a88275029e 0x13b42bb871b1566 0x1bc036866897f3) (w 0x2ff60f9831097f7 0x10525ffc1ed0611 0x30062ec85df0b76 0x2e823ffc8870ffd))) (q (q (w 0x1c43334ba18182 0x53c51f46658cca 0x218a333c36906c2 0x30163848c039562) (w 0x2722603c5b70bcd 0x19244e74c0989c2 0x303629689609817 0x212a607c60d0e01)) (q (w 0x52c0c9484b976e 0x183437f4bb782e6 0x304e12283609823 0x1c9260ac23d06c9) (w 0x30662c68c178d02 0xe7a60dc1b50445 0x19e433d807f0fde 0x1fbe3068a12873f)))) (q (q (q (w 0x30763f786ff1425 0x1c1a60fcb210e11 0x13408a4c218ac2 0x6ac0d483609847) (w 0x309e0d181c8984b 0x1fe2614c3810e31 0xdac1b047f99112 0x274419a8c0c9857)) (q (w 0xbf2606cc1d066e 0x1fea60ec27f04fa 0x10543bc87fb90ee 0x2c241b04c2d80be) (w 0x17c51c87c69613 0x15845e44a398556 0x1d663ac800e985f 0x1c02602cc050d79))) (q (q (w 0x21a441d46098c12 0x15844e4483b90ce 0x30c631d870890cf 0x2236447888d15c1) (w 0x1df602f88330ef9 0xbc2619c14705e1 0x1ca261ac0cb06f2 0x30e61cd8c378b2a)) (q (w 0x30ee146828b05f9 0xde41bb856d00bd 0x1c2a61ec7090e0e 0x17a61fc56f06f2) (w 0x22243bb86530caa 0x1e063c0807e9883 0x1ca621c23d06c1 0xd8a622c6590cb6))))) (q (q (q (q (w 0x191402f4c4782fe 0x22243bb8c3d0c8e 0x30fc342807f0f06 0x1dde0a583e68c8f) (w 0x1f423c1c88f10ad 0x13408b47d190fe 0x846108844090af 0x2932220c86910b5)) (q (w 0x11a4262485b862e 0x312630186fe987b 0x11a42e386a30c59 0x313615286be9897) (w 0x313e36c84b70dc1 0x1c62628caeb138d 0x11a43194c538cae 0x21fc44f8aea98ab))) (q (q (w 0xb5c5ff487d90fa 0x2cf601a8b3c98af 0x2eda5eac48517a9 0xcc0e34bb7813a) (w 0x72601981c8838f 0x7e220fc035083d 0x1140fe41f9808a 0x72e01981ca83fb)) (q (w 0x7da07cc04301f1 0x1140fd41f7808a 0x3de02180f683f7 0x298a07ac04301e9) (w 0x2740c94a63808e 0x29d61288a748327 0xb0a027c041009d 0xc406d42c3813e)))) (q (q (q (w 0x36601880d881b7 0x10c2050c0a109a9 0xd45994431808e 0x2cce3a68c2889ab) (w 0x1332613c265184d 0x9c02544cd8132 0x12e0168414804f 0x109a20ac03f0851)) (q (w 0xf40f04427807e 0x77601e81dc83c3 0x3a20efc03d03bd 0xac0e140e98076) (w 0xaae04b82aa8387 0x62a068c02901a1 0x25c157418b812a 0x10a62e38a6a855f))) (q (q (w 0x3aa156c0970559 0x11c53840eb8076 0x29c61958bee94d7 0x303a5f7c2d917f9) (w 0x1d3c5984bfd8676 0x2cd60238b349663 0x2e825e3c4f5178d 0xf45124ba1817e)) (q (w 0x2c562db8b14944b 0x3a1cfc677073d 0x1d7c007475d8eba 0x3e3b0800e8ebf) (w 0x17a3b0c77b00bd 0x1dfc02f47798ef2 0x1dee3c3807e80bf 0x2c203fc78900fd)))))))) (q (q (q (q (q (q (q (w 0x1ea40cf40b18f1a 0x12be40884ae833f 0x13aa3bfc81909d5 0x21c437444eb9036) (w 0x1e2643786e88f0f 0x1ba23c6c8730dd1 0x21a425746e990ea 0x1ea641f882c895f)) (q (w 0x2c23f3c7f50fcd 0x226c41340b18fea 0x1f8e44787e28feb 0x67a408c88f1051) (w 0x223c436419f911e 0x1e2643f87889033 0x1eea3d6c8870f59 0x22243c847bb910e))) (q (q (w 0x1ef644487bc8f23 0x1dca404c8891011 0x21dc3c9477390ee 0x1e5e43b87968f27) (w 0x1d723d5c8770f55 0x21dc3bf475d90ee 0x1d7e42e875e8eff 0x1dea3b0c85d0ec1)) (q (w 0x20cc406477b90ba 0x1fe419807e901b 0x17a007c7f3001d 0x10c011405f8fe6) (w 0x22604480228087 0x8a01bc0370045 0x11401140418082 0x11e0238022808b)))) (q (q (q (w 0x8a042c0850045 0x239c0114087810e 0x206e47480228fe7 0x8a413c9070045) (w 0x23c4011482991f6 0x20ce4858022905b 0x8a41fc8ed0045 0x243c011485d91ea)) (q (w 0x21b648f802290d3 0x8a437c9170045 0x23dc01148719236 0x21d647f802290e7) (w 0x8a43bc9030045 0x5c04840239226 0x6600c8090802f 0x24200dc01b0121))) (q (q (w 0xe401340919152 0xbc02740278126 0x13e0198c268073 0x10201bc8a7006d) (w 0x22b43f94041805e 0x206e457881a8fe7 0x2b0a048c8af0121 0x232c413487f8742)) (q (w 0x20a645f8828904f 0x20ca416c8b71059 0x22cc41f4833919e 0x217645d885c907f) (w 0x21b2434c8d310d1 0x236c437486d91c6 0x21c646f887090df 0x21d2439c8bd10e5))))) (q (q (q (q (w 0x231c43b48759186 0x8e46b802290ef 0x20ee2d9883b0d89 0x26e20dec1bd14f1) (w 0x9a431a48878ac2 0x180437f48898c5a 0x221e4438706911f 0x151c2bc888900e5)) (q (w 0x22a60df8a7e9137 0x239e31688890cd9 0x23a602380450bf1 0x239c476c06f0269) (w 0x11418748f18aae 0x1c2247ac2e10086 0x192445488f795f2 0x148c4cd48fb86e2))) (q (q (w 0x14944b648ff9322 0x106c473490393be 0x1584413490787fe 0x243e29188769217) (w 0x244e291852d12c5 0x264a48bc2630c5d 0x246e38483710ac2 0x15d444d491f960a)) (q (w 0x56c28547678ece 0x1614285489b8a22 0x246c3834ac39136 0x173c0114887910e) (w 0x15844eb491b8b9a 0x3166454898a984f 0x266a48fc649123d 0x316e4c289c111f6)))) (q (q (q (w 0x143c0af84f10271 0x253c039413981ae 0x17242f8415f91b6 0x317e0c180f898bb) (w 0x10fa481c9131205 0x107421f4c618832 0x31960c180f498c7 0x319e27785cd0de1)) (q (w 0x31a604480850b55 0x16962d4808d0b49 0x130c35b808b0b55 0x31ae1c987288b53) (w 0x31b6324863f13f5 0x21a4637c5b90bad 0x31ce31f85d698e3 0x17246344c7597c6))) (q (q (w 0x31bc5004c778b96 0x31ee0bf813498f3 0x26aa63ec6710c35 0x31fe63589ad16e6) (w 0x31e663c863f1401 0x10c25a7c5bf169d 0x31ac4ae4c81897e 0x12ec2054c8392be)) (q (w 0x22241234c85897e 0x321e04784bb0c6a 0x18ba644cc450c59 0x27f2645c245188a) (w 0x31ac5054c8d9692 0x17e2647c9af1382 0xa7c0d94c9183e2 0x5e40c94c938536)))))) (q (q (q (q (q (w 0x325e2b089ee992b 0x26aa64cc17f026d 0x320c4b84c9b8c7e 0x132c2648a3c9907) (w 0x327e291897a993b 0x1112650c2450ccd 0x27aa651c4b5097e 0x8dc3184ca58ac2)) (q (w 0x32a616782fc994f 0x32ae4f1858b13dd 0x32ac2c6859113ad 0x25cc18c89749957) (w 0xc74191898a995b 0x32be37a8cad995a 0x2882658c5bd1445 0x16ec6584cb38f3a))) (q (q (w 0x264c2c589909963 0x32de2db89d8996b 0x202a65cc5b71031 0x16dc4e5480b8eba) (w 0x32f628e89d69977 0x105465fc00f1009 0x2272660c03f0946 0x33166358cc39032)) (q (w 0x2c744b14cc78b6e 0x7e2664c51d0a56 0x14744bd4ccb85b2 0x29061ca8a40999b) (w 0x1972667c5c30829 0x334638b871b0712 0x1494669cb1d12c1 0x2642664ccc9138e)))) (q (q (q (w 0x32cc0904cd58a3a 0x335e28e89b69967 0x8a430e4cd9936a 0x278266dc7f514ca) (w 0x337e4e98cdd8a3a 0x284a670c2c91031 0x1f7c17e4ce39992 0x339e552871899cb)) (q (w 0x16042bf8ce98cba 0x180437c4ceb99a2 0x33be3c9877899db 0x25a449188b319d5) (w 0x1bf2678c5b9163a 0x2c746414cf38666 0x33c43c44c83867a 0xb245418c83113e))) (q (q (w 0x33d658e897099e3 0x33c6270852519e1 0x262c64182cf1985 0x33b44ca85b719e6) (w 0x1384678852512b6 0x26c466389f69907 0x28341648a8319da 0x320e2708c83133a)) (q (w 0x2794663c5fb0df5 0x269c34089e9065a 0x33c6635872516e6 0xdbc068875f0f29) (w 0x24cc17981cf01c6 0xe4c18a82fd05fe 0x138c2728a83134e 0x227c3e88b910f12))))) (q (q (q (q (w 0x33ac4f385b919e2 0x264c4f681bf0592 0x2414465897d127e 0x13e464189ef1192) (w 0xcb466389d88ebf 0x2dcc4d2868113ba 0x342641cc6b0e4a 0xdbc3aa878f01fe)) (q (w 0xbfc49982f3039e 0x26941c9831505fa 0x1e2427484e71506 0x320c44f87d11722) (w 0xb2467589db0b72 0x24044eb8991037e 0x27844bd88c51276 0x32ac3af88c713c6))) (q (q (w 0x33ac4fe40ff89f2 0x148c3afc8db129e 0xc8c37a478f8b72 0x2dcc3308a029907) (w 0x320c4a788db0ebe 0x206444e886b10f2 0x2612678c2c909c2 0x2622678ccf10a46)) (q (w 0x21e46788a0b1906 0x33c616484e110d6 0x33de1cb83951479 0x1a14320864306de) (w 0xbbc67cc7290e4a 0x2b7454e89e70bb2 0x21ec43c8ceb15b6 0x27ac0df83231906)))) (q (q (q (w 0x24f4465897d127e 0x33c44f788c9120a 0x23fc65582c90f1e 0x28843208a3a8f1f) (w 0xe542dc86850bb2 0x276c1b7836d072e 0x33ac17787290e4a 0x21e456d8add153a)) (q (w 0x320c0df82c910f6 0x24e448089910646 0x278c4bd88c51276 0x32ac3c789df118e) (w 0x1e3e29189e08c83 0x338c07f86411412 0x190644e872481ff 0x232e2df86811501))) (q (q (w 0x32a249fc39305fd 0xe4c18a81d71726 0x5742c14a8198d6 0x20ac114834499c7) (w 0x201c3ba4cf18fca 0x2d3a67ec45919f7 0x6ec1774cff83ae 0x1a045654d0186da)) (q (w 0x341627388189a07 0x2e9c1794d078b8a 0x2e9e56d8add0bb6 0x2e9a684c6f510f6) (w 0xab41064d0b837e 0x25044848a3c9a1b 0x176467c89329a1f 0x21e456d8add153a))))))) (q (q (q (q (q (q (w 0x16e419186f510f6 0x16dc5d34cf9837e 0x11fc51d4d11837e 0x1d72689c5db1442) (w 0x137c3aa4d1589d2 0x126c22c4d1789ba 0x203c0c585b308e6 0x16f43ac800f0f4a)) (q (w 0x47c08e83fb0b72 0x14f429d811b08e7 0x1b8c27f85da9a33 0x340268dc2f309ff) (w 0x34761918d018592 0x229268fc5291415 0x1a3c2f848a58fce 0x1bf419c895a9a43))) (q (q (w 0x1162692c52b1a47 0x15dc2874d278b76 0x2d463d4d2989da 0x1cc52f85571a57) (w 0x2ddc5fc8d2902b2 0x1c6c38b827509da 0x22941a34d2d8aee 0x2acc5a8811915d6)) (q (w 0x1c6c1b5893b1776 0x12ec5ea48a58aee 0xcf44528d2c9777 0x197438c48a58592) (w 0x15ec2be8ce89a5f 0x2da44e68ce999a2 0x24dc0df8b31139e 0x2fdc2a94d319186)))) (q (q (q (w 0xf925fbc71b0e2e 0x16444e34d33865a 0x2b12698cd311a6b 0x34c44bc4ac5850e) (w 0x2752452c8a51a63 0xcf445289571a5a 0x17c4188572914b 0x33b454089f68ae7)) (q (w 0x20c64c38a831362 0x20c4540c59113c1 0x20c607f88a5141a 0xbc4452c0c50a1d) (w 0x144a69cc7d11a6f 0x297c24985571a56 0x249c5fb8389154a 0x1c5c2768b77067a))) (q (q (w 0x24ca695c5770e36 0x227c3e88d3b837e 0x34f62bb871b06d6 0x2b6c69fc1bf0bbd) (w 0x2dcc5014d4190f6 0x2ddc4a7875f1662 0x24ca6a1c4ed0aee 0x351e0df8d458f9e)) (q (w 0x15dc38d836b1a86 0x351c4a74d439a56 0x34f46a1858917f2 0x1c5c1b584ed16ee) (w 0x2fe669585770e36 0x162450181bf16d1 0x253c3af8bf71662 0x2ddc6958bf90646))))) (q (q (q (q (w 0x16ca5fcc4ed0aee 0x1a2c6894d2b8316 0x344e0df85b7173e 0x34f632584cb0d79) (w 0x351a5fccbf91a61 0x15dc191871b06d6 0x2fe44c489d51416 0x18dc5d185de97f3)) (q (w 0xb6c438846b0c5a 0x27dc2e386f105b2 0x33e406289ff1a22 0x246416481bf05e6) (w 0x2b7456d88dd12a2 0x26c4392866f10f6 0x1bd443c8a9d18d6 0x2e8e50484ed0646))) (q (q (w 0x8c41a480a70245 0x261a67cc79d0f7a 0xd1a5d1c9d31746 0x2e8a698c2f1027e) (w 0x5c0224ba39502 0x5e41f44d438036 0x2fe45d18a0c9a93 0x141a418c0ff1062)) (q (w 0x26040648cd10ab6 0x16ec2dc85d50eba 0x1dd43bc8d170f12 0x2cc44c181b91a7a) (w 0x22dc45a8927124a 0x227c164881d11de 0xbc22eac8a1179e 0x2e8e164836f019e)))) (q (q (q (w 0x2b644c08b691305 0x1c6c38c857d0cba 0x2e8c2ea893306d6 0x227c3e888b7124e) (w 0x33a44c045d58e4a 0x175659285d496d3 0xdb40e08b251265 0x1c9444f87d10baa)) (q (w 0x260c3398b688bab 0x175445b89271662 0x173c11d862e8bab 0x2c962c8897a924f) (w 0xa9c64e45d58baa 0x177a153c6bf0d7a 0x227c4228b698a0a 0x1c640df82f30c6e))) (q (q (w 0x1c9444f87d10592 0xdac69d4ba38baa 0x1c9444f87d11746 0x2c744594ba38baa) (w 0xbc442a80cd17f3 0x1c5c1b5838700ca 0x15f45974d178e32 0x35360df85d49a97)) (q (w 0xb245b4cb6905e5 0xdac38c8637108a 0x353e44f87d11266 0x21546a8ca831179) (w 0x1c6438b83871aa7 0xce4196895c9aab 0xf941378d529aaf 0xdac066871b1aae)))))) (q (q (q (q (q (w 0x3566164893305e6 0x9bc1f2852b1aad 0x276a6adc71510aa 0x135c4358d5d8b72) (w 0x352c32e8d5b17ee 0x18045464d5b9aaa 0x358645e88cf1abf 0x1f344238b9f1ab6)) (q (w 0x355431b8d590fa6 0x289c1c68b510592 0x16446a68d4f0e4e 0x2e8e2ea8ba30b12) (w 0x1f3454e8c6b1aa1 0xe1c032893310aa 0x353638c871706d6 0x227c42287d116d1))) (q (q (w 0x2a325b4c6370592 0x2cc446788bd0bf6 0x9bc6998c7e9a9f 0xe346a588550cba) (w 0x353c6a887150e52 0x35643e98847173e 0x1ca41c68c6b0c6e 0x34ce2ea8d4d16d2)) (q (w 0x2a342ec860117c5 0x35846684a8d98fe 0x1f4c6a78847151a 0x1c6c1b5893317c2) (w 0xb245b48c6b1a66 0x2a362ea8d4d0c6e 0xdac44f87d11265 0x1945a8871b0e52)))) (q (q (q (w 0x14ac0754a8d951a 0x1e646aa82ff0156 0xd1c1a282870ef6 0x28ac3f088a7115a) (w 0xe1c03287cd10aa 0x1c6438b8d1706d6 0x19cc4ed47998592 0x352c598865d13ba)) (q (w 0x2c7429588b296d3 0x1c8c3cc893b16d2 0x2a342ca85930b22 0x1e662ea8ba3037e) (w 0x1c5c1c380651aa5 0x2c744b44a8d8e32 0x26ac6af8be296d3 0x17642dc8d510cba))) (q (q (w 0x6fc5d1c6371a96 0x211418a8a8d00ca 0x248a63fc725113e 0x2e8c04d809d022e) (w 0xdac0df82f5018a 0x21143e88c7f0e36 0x2a341898725113e 0xf9204dc3150642)) (q (w 0x2fdc38a885504de 0x2da42dc886b09ae 0x1c9c1c68bf90cba 0x6fc5d18841153a) (w 0x26c2c485911276 0xc8418a8313151a 0x2c744b5409b9a96 0x2cc432e8b690ce6))))) (q (q (q (q (w 0xc546aa8d4b17f2 0xb242ea809b0642 0x26c541892e8137 0x26e3cc85d5062a) (w 0xa06140828b0409 0x812145c4f91425 0x16e44fe45d583c2 0x24c04b820c8f33)) (q (w 0x26e04d828a951b 0x280417985b9167d 0x18dc32e81bf019a 0x352c58e8a4512e2) (w 0x2d7a59fc95711c6 0x2e8e2dc8b6990d6 0x14a450582c9167d 0x13644f14b3f9312))) (q (q (w 0x2cfc1908cf498ff 0x26c4c485291416 0x81204dc83101fe 0x2c745044b3f8f66) (w 0x2bac4f04d178a52 0x29061cb8a409a67 0x1d626a6c1a9048d 0x25ba6a7c4dd09be)) (q (w 0x20c404d8d170a56 0x20c669c889e8137 0x1d6a53bc5bd14ed 0x29dc43585db05aa) (w 0x2a0c4c542d589fe 0x1d6e2c8899089ff 0x345e2948d251335 0x267468b8d2d131d)))) (q (q (q (w 0xcf407f809b1256 0x3fe11883488137 0x224468bc7d11151 0x15ac69ccbc11a4b) (w 0x1414578896a9aa3 0x6fc38082f50c0e 0x21141648371163a 0x15ac5e088910fa2)) (q (w 0x2bc66a883210626 0xe4c5788a8312e9 0x354e529878695e3 0x2bc604d8af10515) (w 0x6fc6aac0cf05e9 0xbd406482d49ab3 0x23ac4588a21037e 0xb241b88b1d1242))) (q (q (w 0x22443e888451116 0xa2c295897b050e 0x1ca457585950b26 0x1f8454e83450e4e) (w 0xdc42b58bc11116 0xc8c6a3428b8592 0x95454587cc85ab 0x32417a4a8b9a02)) (q (w 0x8c402c81bb0246 0xd1c1a2819d0c32 0x222c3e887890fc2 0x1dd26adc2c91122) (w 0x345c3f24d5f8caa 0xb241b88287068a 0x358e68b889e9ac3 0x2bc41454d658e52))))))))) (q (q (q (q (q (q (q (q (w 0x33d4505428b8136 0x3544578c3230642 0xa2e04d828b1312 0x7843e98ab90409) (w 0x2c0c0dd8d0104b6 0x1dfc3bd8761001a 0x48c3cf87a10f62 0xe541c98397015e)) (q (w 0x2400684ea84b7 0x1df43b087c30462 0x191c12d834904aa 0xe5c16485ad0e4a) (w 0xdc43848c3f072a 0x227c3f28bc10ada 0x13ae32a8a3a84b7 0x1d8405387a10245))) (q (q (w 0x33d61648d0105e2 0xab400481bf0ba9 0x1e84581867d0246 0x1d843d787c71442) (w 0x1f4c55c86551476 0xe4c1cb837119ea 0x22a22eac725072a 0x1f0c118819d156e)) (q (w 0x17541a482550efa 0x96c2d687250c8e 0xe541cb85310592 0x15b41b88709187e) (w 0x96e44f87e51782 0x24522eacd4711b1 0xdc42ea825b1a8e 0x17560138d0c84b7)))) (q (q (q (w 0x28ec55c87710f8e 0x6fc45486550fa6 0xe5419e852318b6 0x15b41b88709187e) (w 0x148c48a47af9782 0x1ebc29188d88fcb 0x3ec481425b84b6 0x253212dc25b0f5f)) (q (w 0x96a55bc3711a8e 0xd2212dcab71a2e 0x2a405387890c32 0x28843ca8cf901a2) (w 0x349412d4ab78ef6 0x1c2461f84ea84b7 0x13ae5e0856d06e2 0x288262dcb1d11d5))) (q (q (w 0x13ae1ca839709d6 0x186a30bc6170461 0x33e422586450b8a 0x1e14510875d1476) (w 0xb241b885930e46 0x26a2225c395072e 0x19f454189ad15ca 0x1c94275c4eb1606)) (q (w 0x191658f839318b6 0x2404392839309d5 0x16b432285250f72 0x345c448889f1782) (w 0x2a0c49644eb84b6 0x13ae1c9825b09d6 0xbd2322c59113bd 0x7cc12347b98376))))) (q (q (q (q (w 0x17cc3178291057e 0x27d42fe85c70db2 0x2c7e3928b030cde 0x34400480a701fd) (w 0x22743e887e305ea 0x1e543dd8b1f113e 0x1d843ba8a031442 0x2d2432a86491476)) (q (w 0x15b431b8c8d037e 0xcf45e08c3f0e12 0xe541cb82c906e2 0x19144a6891511b2) (w 0x27d207fc393135e 0x240684c5b8d02 0x2ade3bd8ab70f2a 0x27f4501865b163d))) (q (q (w 0x2c7e39286850cfa 0x2adc686c1bf05e9 0xcf42bc8073163e 0xe541cb85310592) (w 0x253448a894f11b6 0xc8432287250fa2 0xc8c4e88393135e 0x288268bc47100ba)) (q (w 0x1cc1278a3b163e 0x236c46c85750af2 0x19144a68915129e 0x229645282f49aa3) (w 0x35a62768d67837e 0xe5c19e8d171aa1 0xe4c4d789d1072a 0x19246004d178646)))) (q (q (q (w 0xbd40a185b3099a 0x1d8c3fe8817037e 0x345c039805b163e 0x35a42ad85750af2) (w 0x1f443f08a9d107a 0x22444458895108a 0x25344d7864501fe 0x236446d894f122a)) (q (w 0xe5c164837113a2 0xc8419183950726 0x26c19e828b09d6 0x2c7e50e870881ff) (w 0x13ac18986fd01fd 0x261207fc28b0136 0x13ae4ba8c9f1506 0x274207fc39301fe))) (q (q (w 0x34268bc37105aa 0xb245454cef99de 0x1f8c67a83469517 0x1c9c44f889d0fa2) (w 0x2a2c51d8a211ac2 0xdc45e087090ada 0x2a2e2c985950592 0xd1439380c71589)) (q (w 0x1f8454e82f1068e 0x2a2c448888b0fa2 0x164c2ca82c906e2 0x30fc57c8c349aa3) (w 0x31466b18c50986b 0x222c3e887e11a61 0x334a698cc3f1122 0x314668b8c510642)))))) (q (q (q (q (q (w 0x3594669c5ad1781 0x3544296894c9a2f 0x18643c4877f000e 0x1e4c3e080d10462) (w 0x1654091879f0f42 0x1ca40db80a7050e 0xd1c1a28aeb0e4e 0x2a144998d0105e2)) (q (w 0x222c3e887e1153a 0xb241b88d171122 0xdc469840078a62 0x20c439446198592) (w 0xdc45e0855b19a6 0x31442768d250592 0x1e7e37e86448eff 0x3423e0c01910dd))) (q (q (w 0x1e4c0df82f5014e 0x1bf446c894d0ef2 0x30fc384856d04aa 0x2ac416483711782) (w 0x1f443f18347068a 0x1e7c394889f113a 0x1dfc18983230642 0x2b123bfc2c906e2)) (q (w 0xd1c1a28727014e 0x1f443f08a9d05e2 0x164c66988911116 0x249416483710b2a) (w 0x8c2418c61911de 0x1e840918b4900fa 0x15b43be87610f86 0xd141298199014e)))) (q (q (q (w 0x24cc1788bc1068e 0x22743e88ab10fc6 0x18644188729113e 0x22d449282c906e2) (w 0x22d637e89849063 0x22d2477c0191059 0x20c418988b5993e 0x14c404d80ff0efe)) (q (w 0xdc46a340ff8516 0x20c60b48cf48eff 0x2b162ad82c91a6d 0x10346768b7d13f1) (w 0x211c4ea855b0a16 0xdc45e08ac50fa6 0x2624276877f1416 0x262404d8d2513aa))) (q (q (w 0x48a145c28b01fe 0xa2a055c1670156 0x3fe07f898915e2 0x1ca20b3c5611a71) (w 0x15842c68bc11642 0x59c3bf89ea8517 0x2b1654189a682cf 0x1f5444b8bc10ac2)) (q (w 0x59e1c981671152 0x2a7444b8a8b0e51 0x24f445487cd0faa 0x186414588c9120a) (w 0x59e07f809b02ce 0x2a741a385350e51 0x14d643d88790fc6 0x25f4145839309d5))))) (q (q (q (q (w 0x59e07f809b02ce 0x146a275c56b10cd 0x29043ac8803199e 0xfec08f8a210f0a) (w 0x1e2429d853d094e 0x2a7439289df09c2 0x224444588210fea 0x236448a894d1782)) (q (w 0xe5c16489eb194a 0x26c07f879f072a 0xc4c18a83230642 0x33cc4b2479f82ce) (w 0xc4c37e879e90cf 0x2c845e0479f82ce 0x269c43389ea9483 0xc8c190879f0516))) (q (q (w 0x59c07f809b062a 0x59e0b38313116a 0x34e23cfc52313c5 0x26245788989192e) (w 0x3fe04d80ff02ce 0x21720b3cca91315 0x24ac00b801b0032 0x129c658878890cf)) (q (w 0x14f429d811f0686 0xd0e448888b0fea 0x22d60eb8a2d0de9 0x23fa516c6550e11) (w 0xb3c49f4a8b81fe 0x6f632a81bc927f 0x1d6c27fcc6b09fd 0x2bc607f899f1516)))) (q (q (q (w 0x26545728b051331 0x262c1c98ca903ae 0x2ac437e8313065a 0xe5c1ca8a209643) (w 0x1c2412a834498a3 0x114430d4cb186e6 0x1c1411885c50d0a 0xd1c1a587551442)) (q (w 0x37c05581cf03a6 0xc6c17f8ca901c2 0x1dd43cd87bb1a46 0xb3c1c98cb11476) (w 0x15b42b78a831316 0x2ac43f187831642 0x2bc444f889d1722 0x22e44b985311516))) (q (q (w 0x26c4cf892911e6 0x163427f40ab81fe 0x2e4459040e19326 0x23fc070889f113a) (w 0x25cc05589930ac2 0x26e04d80ff133e 0x28ea055c0c516f1 0xdbc5a240e19a7a)) (q (w 0x14a44ef40ff8592 0xb241b78c328697 0x13fe3a789dc88a3 0x1c7a055c0ab0a1d) (w 0x2041b5846f0cba 0xffc24282f1011a 0x3140a680b5026a 0x142c2878ab30aa2))))))) (q (q (q (q (q (q (w 0x206276857716ee 0xcf443d8add1956 0xc8c37a85890592 0x2063e780808b8b) (w 0x284c4f085c51649 0x165468945c58b22 0x2a9438f47058b26 0x2a2e0a685128f9f)) (q (w 0x2bc62c885c513bd 0xc8c164833d0101 0x13fe29184fe8103 0x24e2590c7e51201) (w 0x2d406c4b458a46 0x7bc1844c33829a 0x62c2af85b29963 0x18b2667cc9d1476))) (q (q (w 0x46c32e853f0892 0x171c667813b0ac6 0x276c4ec89d7118e 0x1dec3d385231276) (w 0x1ca41ca839718a2 0x19dc33e8b730cde 0x34745a28a870e4a 0x220c56e8811107a)) (q (w 0xc8c59086f510f6 0x26c040852d09fe 0x822040caf11426 0x1dec3d344ff837e) (w 0x15dc05548838316 0x2b74543c2c909da 0x334e19186f510f6 0x169267acc9d1a55)))) (q (q (q (w 0x206509808119a6 0x16ac669c17f0aad 0x327a689cc8708d6 0x23a2040c78f0102) (w 0x154416d82d908d6 0x171c27685770de2 0xb6468988e89a2f 0x15dc68b86f105b6)) (q (w 0xd22689c5c709da 0x18bc41782250fce 0xdbc08d865d0a7a 0x20be164813b0ac6) (w 0x47c20a80e90a35 0x204429d853d07f6 0x20dc2af88210f12 0x1e5c6678a3b1072))) (q (q (w 0x1dec3d387851006 0x105428d40e989c2 0x2e068800b014a 0xb6c16c841910dd) (w 0x21ba667c6f10a16 0x13bc1848d1d83e6 0x2fcc66786ef09e2 0x138441780e9049e)) (q (w 0xcac68989eb13be 0x27d42e387af12da 0x19f433b89fd18a2 0x323c3a78a0316e6) (w 0x236c4a78915129a 0x19bc0408a0911b2 0x1c941c68397072a 0xcf45788c6b0e52))))) (q (q (q (q (w 0x20650982c90136 0x3a629e84770a85 0x143a08dc11b0a79 0x173c37844779866) (w 0x1f3a578c2d9105f 0x154468b84630c42 0x320a3e7c57709da 0x327c647c89f159e)) (q (w 0x15ce24085729a27 0x143c66780d318ed 0x2245ea4c7796ee 0x1f3c06984190b96) (w 0x143c2858ccf0aa2 0x13b42bb8b7718ee 0x2dfc28547cf929e 0x227c42287cf13ea))) (q (q (w 0x1ebc4b6857709da 0x1f3e0408d13130a 0x1f3c4d783150155 0xb242bb8d13130a) (w 0x13b4040889f0fa2 0x261c6418a088f9f 0x20444f8acf0f9e 0x327c64780808f9f)) (q (w 0x13bc68e830c96ff 0x346263bc6ef09e2 0x227c3e880ab0ab6 0x2364451883d1022) (w 0x22741648819122a 0x4e432e87988157 0x2fc4184871f07a6 0x236c1958a7103e6)))) (q (q (q (w 0x13bc43786ef129e 0x113c2574c8f89e2 0x1dd451087550cfa 0xfec3d1444f9476) (w 0x113c2af853b19ea 0x146407280e7193a 0xe4c17e82ff03a6 0x204444f8b911142)) (q (w 0x1384451883d113a 0x47c1fd8cc083a7 0x37429e853b0a36 0xcac6478c770ab6) (w 0x204444f8821067a 0x13842f088d9113a 0x13bc437819513d6 0x158c08d411f89e2))) (q (q (w 0x26bc0ca81d28237 0x13c4277811f10de 0x227c3e88d010156 0x20644a6891511b2) (w 0x138408d896d0592 0x2ae44e881113d6 0x156c29e84730a75 0xc544d7811f199e)) (q (w 0x20642da811b0156 0x227440882c909c2 0x245446c88a3107a 0x280c4ef896d13d6) (w 0x1d3c3d789850136 0x13844ef40ab8136 0x27d4164889d1972 0x2dfc50489eb0156)))))) (q (q (q (q (q (w 0x1714040c0810f9e 0x1bc2040c0810c8a 0x284a055c4f505b6 0x96c00340818102) (w 0x13e412d861909f2 0x327c3bf8080800f 0x74e1918c9e823f 0x329469c411f823e)) (q (w 0x1e5088985000e 0x2c0c4fa85c7199d 0x323432a8a3b18a2 0x253448a88d90e12) (w 0x1f446b4425b89da 0x15b42b7825b1122 0x26bc1b882c90ab6 0x1c18a86450e52))) (q (q (w 0x96e08f89850102 0x31141f182670c5d 0x27d44fe81890b8e 0x1e2c58186850b66) (w 0x1ca41c6894f11b6 0x113e15f87250cde 0x16c0a184cd0b65 0x113c3c08ab71026)) (q (w 0x57c12781bf05ea 0x20f46b485750af2 0x222c44a87d10fc2 0xe5412d8bc11122) (w 0xb243948725072e 0x24543a986b906e2 0x191427c8313129a 0x26c38180070642)))) (q (q (q (w 0x14c408f89850102 0x1f441648d68800f 0x2f042ad8371113e 0x2614003889d1562) (w 0xd0a003c11f0102 0x277c392815f89c2 0xe5c1ca888b153a 0x27ac652828b1782)) (q (w 0x245446c8645000e 0x284408f8081129a 0x1d344d84007823e 0x334c2a84081865a) (w 0x96e23588f1023f 0x1bc416d82d910e2 0x19dc4ff89f70b8e 0x1d3450289b116e6))) (q (q (w 0x1c9433784ed0ea2 0xb642358870889f 0x171c378888905b6 0x2dcc33b89ff13ee) (w 0x26c40398751140a 0x1942bc857711be 0x1c94337844f0aea 0x1d344f0406589da)) (q (w 0xe4c19e80650b22 0x19dc44789f680cb 0xf8c1b582f0889f 0x15cc2d981890202) (w 0x113c36182a7054a 0xe3427c80ff193a 0xb245428395072e 0x3fe4a889191a02))))) (q (q (q (q (w 0x1144080c573054d 0x114668082c9150a 0xbc449981b719f1 0x28ec1f1863d06d6) (w 0x16cc3d282a50312 0x327467a82a70d86 0x62668082c9150a 0x11440c4836f1a75)) (q (w 0x14c427c80ff089e 0x24641ca8397071a 0x2045028a8112a2 0x1f441c98a870ea2) (w 0x2f3c44e87e3113e 0x194451883d1142 0x1ee207fc09b000e 0x3140c4c2c906da))) (q (q (w 0x13e42ad81010a1e 0x1e92080c4ed0a62 0x254448c8cf501c2 0x1afa070c32111ba) (w 0x382228c2a90c9a 0x23744a889190202 0x2a4c4fb40e188a2 0x314288840d111e)) (q (w 0xb24070836f05ea 0x2a040df831309da 0x1d343a88a05089e 0x2f3c41e80ff0626) (w 0x228445188450fa2 0xe5c1ca8065113e 0x155a032c0070136 0x1d3400340e198f6)))) (q (q (q (w 0x34444fb40ff8136 0x11461908101911e 0x38c4f04473865a 0x11cc4d884af85fe) (w 0x11ce27682c90642 0x40627682c90201 0x109a28cc44f1409 0x13243ff875509ca)) (q (w 0x74402586c30fee 0x20642ed83f10406 0x16dc5eb8d3d15de 0x246427c888f13ee) (w 0x40428c81bf11ba 0xce450282c91502 0x2f3c3a8847312de 0x22844228b91171a))) (q (q (w 0x3fc699889f113a 0x196003809b00ca 0x1e22080c4b30141 0x11ce27082038b6e) (w 0x31ac3928081089d 0x1d44502858d0a33 0x27dc26b82028abf 0x206040888f08a2)) (q (w 0xb240408393095d 0x227c44e8b910642 0x113c39240818abe 0xce43a88a050b1a) (w 0x26c4f6808112de 0x80e003806501fe 0x223c4f0847313ed 0x25bc19c82c913da)))))))) (q (q (q (q (q (q (q (w 0x3fc04d89ed0102 0x80c44f800700ca 0xc841648b7880cb 0xfe420a4081819a) (w 0x80e400842681ff 0x350c16d80f30615 0x1d4428c8a0481e7 0x1f4404043f99502)) (q (w 0x7345774081913e 0x113e19c888e882b 0x16dc40c84d913c1 0x25bc164844f13ee) (w 0x274c1fc889d0102 0x1c04d80650e9a 0x1c3a6898680cb 0x25e2032c0650136))) (q (q (w 0x31046284081999a 0x25244f98b0317c2 0x24441b882c911aa 0xfe6196888f11f6) (w 0xb241908c35135a 0xc8447d8c6b0e52 0x1c032809b0ea2 0x11ce2ad850e88a3)) (q (w 0x2ac41788bc1018a 0x114444f889d0fa2 0x1941b882c90642 0x15b46af445189da) (w 0xdc45e08c3f0e12 0x138c329804a895f 0x21143c48b9f0bb6 0x1e043fc84af1122)))) (q (q (q (w 0x2c0c0df85b718a2 0x13e4164888f13e6 0x23543948395072e 0x33e228cc9dd1292) (w 0xbd402e805b0b7a 0x1f443f08c010bb2 0x12bc448888b108a 0x1e043fc81bf0c92)) (q (w 0x223c466894118a2 0xe5c27c83710592 0x19dc29884af872a 0x1ca45b987250cfa) (w 0x31ac6ab87510a32 0x157e1b88ae08a33 0x231406281891475 0x158e2ad856d0a1e))) (q (q (w 0x15ce1a481b70461 0xb240a1813d05ea 0x223c484413d80b2 0x355c28c89110cee) (w 0x50e3a88c6b0e4a 0x327228cc2c91acd 0x156c28c45c58132 0x22743e88ab11782)) (q (w 0x13b42288143113e 0x1c04d806506e2 0x26b454e83f88287 0xa2c5e083931116) (w 0xc8461a89e90ac2 0x2ac448f43f98592 0x15845e04451913a 0xc8447d83f88a33))))) (q (q (q (q (w 0x57c4ee43f98ea2 0xe544458a9d0e4a 0x15841458bc1072e 0x244446a894913d2) (w 0x1c03281430ea2 0xa2c4b2415f8136 0x18666ab83390726 0x1944464893d19ed)) (q (w 0x30fc443856d0ac2 0x12ba31ec33d1782 0x2542d9477f8ac2 0x349c29d478b8132) (w 0x132c29784e10f12 0x4f4441452f8b66 0x20943de88090a5e 0x1e2c297c77b18a2))) (q (q (w 0x1fd441e877f095e 0x222c44a87d10fc2 0x1bcc164863d1122 0xfe430c84f906e2) (w 0x1c03281430136 0x1ca41ca839716e6 0x57c39286770cfa 0x2244410851a87f3)) (q (w 0x15844808bc109c2 0xfe401f803b120a 0x57c22880650286 0x27720a1c0650286) (w 0x2f3c360415f8b22 0xfe615486510fa6 0x1d440af832111f5 0x33dc1fc856288a3)))) (q (q (q (w 0x24e4391859318a2 0x23142d7856f0ada 0xac17a43f98b22 0x194435f44af8052) (w 0x2e7c4ec45638552 0x21143248591111e 0x24041fc8bc11122 0x13b41c98d5713ba)) (q (w 0x62411843f98b22 0xbd230cc009014e 0x16409f8231036e 0x1f0c3d086190246) (w 0x19fc339807f0ef6 0x2a741a383450e4e 0x224444587d10fc2 0x24e448085ad1782))) (q (q (w 0x16542c683710592 0xfe40af85910b26 0x50c655875108a2 0x50e00380650136) (w 0x15ca1fcc4ed1955 0x1f443f18a7f1062 0x1f0c392889f113a 0x194467b877d0cfa)) (q (w 0x24d447e89cf0c76 0x15b42b585611182 0xe541b88bc10e12 0x34941648321186a) (w 0x15ac60544518642 0xdc42b9cbc10e12 0x33dc33e89ce8b5b 0x1e2a30cc56d0ad6)))))) (q (q (q (q (q (w 0x186231ec9350ad6 0x6fc60046198ade 0x16c09e85b30d76 0x1ef43fc87a719ea) (w 0x2dcc33e8c510ef6 0x12bc1ca8397139e 0x16ca02dc7250592 0x1e94628818b0942)) (q (w 0x32427d878914ee 0x12bc1cb81bf05ea 0x1c9416483710fa2 0x211430c805b1ab2) (w 0x22443e884af0fc2 0x2a7439282c906e2 0x225441e863d1116 0x1394005405b8b5a))) (q (q (w 0x1e4440280d1138e 0x19f433b8c510ec6 0xe5c2b5800b939e 0xe5c005413d872a) (w 0x19f44ee400b872a 0x89c0f082068317 0x13341a486770552 0x1ec42d98123004e)) (q (w 0x220c3ce88170ee6 0x62c62887630f0a 0x4f400580c90a3a 0x16402e81bb0312) (w 0xe5c1b882c900b6 0x1f443da83950726 0x1c943f088911042 0x20f431e888b153a)))) (q (q (q (w 0x34fa005c5ad112a 0x19240df82f50a0a 0x211400588fd1222 0xb241b888910fa2) (w 0x19f4297400b8b5a 0xe5c16489cf16e6 0x16e39287d1072a 0x1bcc02d84db0685)) (q (w 0x1fd43f08395072e 0x1f442578895107a 0x2a7439282c91122 0x146c480405b9116) (w 0xfc01d88fd09b6 0x18f4005856100b6 0x224444a8821107a 0x2e1b884510b5a))) (q (q (w 0x271a02dcaf905e1 0x13ec3c4413d8ad6 0x224c220844b033a 0xd2444887d1095e) (w 0x1e742c680c90246 0xe5c067859318a2 0x2f0444587e106e2 0x16c436041898592)) (q (w 0x34340c486510552 0x1f444498bcf0e46 0xb241b88bc11122 0x24e4480859113ba) (w 0x2c2c8813d138e 0xc845a0400b8ea2 0x227455885728313 0x34d40c5c3710e52))))) (q (q (q (q (w 0x48c0db8d548377 0x1e846ad84df1a9e 0x1fc3bd8a210f86 0xd1c44887d1095e) (w 0x222c3f08345050e 0x1c9c48089390592 0x15ac5e0888b153a 0x16542c985910376)) (q (w 0x1d4414583710316 0x1c04d81430016 0x96c47a400b80ca 0x171c37882db05b2) (w 0x19bc33b898112fe 0x260c45b872516e6 0x223444e414389da 0x15844be81430317))) (q (q (w 0xe34381833d0ab6 0x50e4c1839312ea 0x1c9433b888f12fd 0x50c5e0888b153a) (w 0xe4c4ba832d06e2 0x1d440328b251306 0x50e00580070136 0x25ea0c5c3710315)) (q (w 0x260a0c5c18b15d6 0x26c0a1818b0ea2 0x2040058065000e 0x67430b40078016) (w 0x19605280ea8017 0x1c040c79f1415 0x132c23f86bc81d7 0x28343a680ea8287)))) (q (q (q (w 0xb52075c0070136 0x13b4287418b86e2 0x23ec3a88a06833b 0x6de4c4818b1416) (w 0x21145cf888f13f1 0x281c32487091122 0x282c0db83130ea2 0x262407583710316)) (q (w 0x23fc075c09b000e 0x170c0e885e6836f 0x7460eb8ca88377 0x26c4ce874d036d) (w 0x3cc02241e181d6 0x7cc0fa842d085e 0x171c30085f30be2 0x19cc33b8997132a))) (q (q (w 0x3ce49588bb0cde 0x2c142b78649054d 0x22845588bcf0ac6 0xcb40798725113a) (w 0xe341cb83931316 0x3ce49488f31172 0x223c189832d02cd 0x171c30085f3039a)) (q (w 0x19cc33b8997132a 0x2d4c53c41678cde 0x2654113caef0c92 0x2114196888f04b7) (w 0x59c4508bcf171a 0x3cc394889f1722 0x256c0718990850f 0x223c189833905fe))))))) (q (q (q (q (q (q (w 0xa1c4c5825b059e 0x2e445c68bcf02ce 0x1ca444f88a1108a 0x194438440f381e6) (w 0x266212dc37302cf 0x25cc0f081b701e6 0x32c2079c0eb133e 0xdd438541e185b2)) (q (w 0x1d6c07942878ade 0x6dc3a880eb133e 0x147c4e7409b8136 0x3ce2df881881d7) (w 0x834104827d0559 0x6de3b887c7004e 0xa9e3c0876f004d 0x1c9a154c1bf1519))) (q (q (w 0xd0e1ca82d58cfe 0xdce04c80970d85 0x2dca1cac8470f0d 0x11465a3844b9602) (w 0x1c945b9867713e1 0x12860df8bcc88ff 0x1f9c44b44af908a 0x222c3fa853a89f7)) (q (w 0x159c2b48cf68a5f 0x141628282f48ae7 0x8c22d6caa71115 0xbc2129c19904a6) (w 0xafc36e45b194ae 0x3a60748cf68b87 0x145230bc5990e49 0x17ca30cc031006a)))) (q (q (q (w 0x6c021463d8d1e 0x16fc51b46518032 0x1b0e02684428d77 0x1d6e17f82890601) (w 0x1dc625481711441 0x1dee2e485cb10d1 0x1afa3bfc7471639 0xa2413f8aef1096)) (q (w 0x1dc23c5c6770c92 0x52451c47719476 0x1afc12e847d04fa 0x89c383870906e6) (w 0x29e42eb8afb15de 0x21145c68ab1179e 0x192444f889d1142 0x109a113c6770b6e))) (q (q (w 0x1e4625483f10b22 0x211c44985af0e0d 0x1d8c40287910bae 0x16dc32483730d7a) (w 0xfc393878b02e2 0x19dc11387250952 0x1dc601f87708ec7 0x11f43fc85010095)) (q (w 0x200428b84268a03 0x175c38383f10a02 0x219443188451562 0x16dc32484a90ec6) (w 0xfc633b82270e4a 0x2e3443285af0d79 0x1c941f885e5175a 0x19242db8677044e))))) (q (q (q (q (w 0x16f41658818844f 0x14061bb8a2c87e3 0x28c22d7c5c71a41 0x11e467e47638372) (w 0x15041fd86150b32 0xfee40888190a7a 0x12a23cc3950bad 0xedc1b0461588ea)) (q (w 0x176437282ee8f17 0x12823c8c8450fa2 0x8ba1cac5b9072a 0x2aba3cec2830336) (w 0x2a6437a479f83ae 0x5b41cf47a38d7a 0x28ac2f3830105fa 0x2e7c0eb884114f6))) (q (q (w 0xda21cfc2c70b6e 0x27523d2c36304ce 0x21342f347a78a3a 0x224442285d68f5f) (w 0x1ef61fe84308f73 0xe0c1c2849300e5 0x34b42bb871b0e2e 0x108c2128a228f9f)) (q (w 0x1f9e0e08b668fa7 0x222a3ffc4bb0aad 0x1924011480190d6 0x204e28e88c2900b) (w 0xe9c40bc7470e71 0x110c08084469043 0xd4017806b0203 0x1bbc5f48812904b)))) (q (q (q (w 0x89c4194813918e 0x212e30088ce9063 0xbc2441c8910e11 0x15ac5e0488791ee) (w 0x20c64188022911b 0x225e2dd85bd0ea9 0x1bd245cc2c10445 0x22e2421c1bf1086)) (q (w 0x44a45cc02f0066 0x21ba461c2ff01ba 0x2ddc43a48dd921e 0x4c008855b0ad6) (w 0x90c31748df802a 0xe643b88af491e3 0x1a3c39387251066 0x4c01280110cde))) (q (q (w 0xa8a3b8c8ad002a 0x22ca479c1eb056a 0xd4c12348f7821a 0x24ae1cb8c36923f) (w 0x2ab24a0c2950585 0x8624a7c6710b7e 0x1afc37a82a50626 0x253c4328879116e)) (q (w 0xbc019878910d6 0x21da508c6390b7e 0x442ac882709c2 0x288e26b80150026) (w 0x22fc50782cf1422 0x22f44578067074e 0x8c25e84c30cde 0x234c0fe80111066)))))) (q (q (w 0x1a435580150026 0x244353869d00d6 0x156c2a8890a945b 0x28c600a80130022) (w 0x22dc5e78c4d0431 0x1c1c189831d1126 0x1d0c4388a310eae 0x4401984d70e72)) (w 0x28c601780150026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1144006672852148277),(5,10994750414719189090347),(7,15089733908562725355524),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,1080970574069645424),(19,17716936713),(27,106663500726279),(28,92369178460297),(32,106663500726409),(33,873787398286360708),(34,873790147803627652),(35,896322989347455108),(37,1459212463857246274),(39,1400997),(45,14056689230934203318292),(47,15089778950057228369924),(50,10256777031044749778965),(63,14942214005766452543494),(64,17047683198),(65,127558785605777),(66,873787398823231620),(67,873794545850138756),(68,932351786366419076),(72,113261375897733),(77,17047027771),(80,131955422773452),(85,124259512279187),(88,130869245464505973024653331),(104,10182981046451145187346),(108,85772108734610),(109,116558702747794),(112,552187756521978178479307587730),(116,258919539773949328546200067229344838960048677050171396),(117,1080980466922553431),(121,1878059875398467634),(122,86871620378770),(123,100066162573463),(124,100066162565266),(127,1468229560260214855),(128,1080991467609555080),(141,12765570287405265018909),(143,990912328639266975),(156,4462669919042732627076471871217817),(158,116556621914198),(161,1657386792661917765),(175,131949919076447),(179,1711436585461317677),(196,93090424327064095132295193),(197,563016477834649641),(201,88521290514584),(206,120960977641620),(207,126034132481866612198375459),(211,115460667646115),(219,970634455442712516361921527832),(221,1612349146650714147),(222,1603350193733214249),(225,10773132750418941878306),(227,11275640994),(228,11544076450),(229,11544101029),(232,93695551328668561455898665),(233,92367097372725),(238,10846928735012546469922),(239,10847144907794660253730),(240,855785096552505507),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531660455),(254,1035927981531652258),(257,1765458338164301890),(264,70125372275003645008076965),(275,69827377897575),(276,470968576149796767899684002923542193684484),(297,1342130966160039973),(301,1711436585461309485),(320,10920972421984172711972),(323,208915598368797),(325,4686035994707587719221),(339,23575750718061234219982854),(340,1333096279584350225),(341,1369121227842879528),(342,1369155862660497452),(343,1369155862660481064),(353,1080961229026328744),(362,1720444884227702831),(417,1720444884227678255),(421,16643702869),(441,202317723713553),(458,4169446090902021226537),(463,18777536195732310668627873156636475398),(481,140754200027325),(504,229253677752355),(508,139652272644191),(509,4649878255448628411332523350255024134875643908),(522,1612380484343308391),(527,116561924366530),(531,1468220762757849154),(532,1085496718316355754),(536,126457663250626),(544,3481963),(549,1607854893543809118),(551,16711999641),(552,572019282264440900),(569,117112082432093),(571,990909030103998616),(572,486442641329258546),(575,14094366441079263076446),(592,1603343596931948585),(599,1896077572711030825),(614,1513271052884099148),(618,121510263562434),(629,119860995530845),(635,119860996235427),(637,3121467),(639,10920724722354997215240),(640,208915598319661),(642,93090424367600340270727204),(652,1711436583984914485),(663,14056842373115293614154),(666,933445176447453751115191377970),(668,20771418766623103065175181218470658098),(687,1711436585461309493),(689,13577366650333440614441),(697,172884213469760300553041749172905796747268),(719,1720444882482815007),(722,17047478490),(724,1144046262788341983),(726,209465488818238),(727,1085496718383702214),(728,13909115278344526905364),(737,9445818464107209818285),(738,279798931323641768027426439172),(746,50516668086735676796662677470999511064),(772,1153058409979248809),(778,1459212463790137410),(779,1720444884026613839),(780,14765695109),(789,71032767638504118662086810),(798,8892389116999288766630),(800,228706942304350),(802,136347965653087),(803,517250301749835605489713145393023891324932),(808,62266099888742817472839812),(814,9335119983611806351492),(816,1139543211171250308),(818,138554573168874),(819,4827795385798881102874204657811588),(838,2271904730338006148787891343589382),(861,1612350796187099174),(865,1044943978355826841),(879,9445881516150992003248),(884,237501088940082),(898,3969705527225974520862308460256260747385946116),(938,14351864145614343290884),(939,563016481458847800),(940,14499438098204019703812),(941,11437233557518980341782),(942,14647012050793696116740),(943,9445872512798752178282),(944,14794631044877875544068),(945,1541626553982344917482255098626052),(946,229256563884124),(947,589330491430676115860351524996),(948,19932323896),(949,3547433),(950,1187865),(952,520010944496657868005479137746387277807644),(953,3252489),(954,14315015698961427202052),(955,9445588753034933149851),(956,14610163604140780027908),(957,1053969321632612458),(958,14942204997467551956996),(959,17114800281),(960,14351918195407746891782),(961,3416427),(962,14610172612439680614406),(963,233103042428978),(964,231453774987314),(965,9408686257138436554922),(966,235302065684530),(967,16912449657),(968,15532644931812305838116),(969,3252501),(971,3252503),(972,136355146301539),(973,3186971),(974,1342104577746755623),(975,13171470721219056558121),(977,4464621033075992297528),(978,855786745484386458),(979,139652204838999),(980,3514715),(981,3252517),(982,3186983),(983,1873557925038669862),(984,3252519),(986,3449129),(987,1071984270166999247),(988,209464213651524),(989,3186987),(990,126457663250629),(992,614080526323379183558149144696),(999,77380587494242993818435716),(1000,3449141),(1001,17115575191167699038926681480905146372),(1002,3547445),(1003,37782326334113491792052260),(1005,1148557009912447198),(1007,3547447),(1008,3383611),(1009,3416379),(1010,16643710983),(1011,1603340848152879149),(1015,15638102185),(1017,106663500726289),(1018,3383643),(1020,3219781),(1021,3252549),(1023,8228238769203099328666),(1024,209463542431794),(1025,3252551),(1026,8855310942778535420013),(1027,3187019),(1028,3219787),(1029,12212041833064035303428),(1030,3318091),(1032,3416411),(1033,1466501),(1035,140204444467390),(1036,229254751731762),(1037,106663500726417),(1038,3449173),(1040,140204444467387),(1042,16108028037),(1043,981891382267494490),(1044,873800593164091450),(1046,873790697559441448),(1047,129206710583459),(1048,72544035552939054826774653),(1049,1035934577795940454),(1053,34156139324222143325405216),(1054,3514721),(1055,873787398353469464),(1057,4464598508477295796265),(1058,3449189),(1059,3481957),(1061,136904835113062),(1063,197370860912734),(1064,233653603721286),(1066,9335047917222749143172),(1067,828755250907390100),(1069,93694961032856003525623833),(1070,106663500726324),(1071,196271215050844),(1075,113261375897652),(1076,1053948976305422442),(1077,227055728476210),(1078,1144020968852832382),(1079,1116999371088609400),(1080,1135013769598091388),(1081,873798394140835894),(1082,954869784503271508),(1083,106663500726358),(1086,207266465374270),(1087,139100771770522),(1089,230905831325756),(1091,37782916629923850497703956),(1092,1071985919098699949),(1094,1711436583582261301),(1095,16711999672),(1099,1751954682080706564),(1100,210563725279268),(1101,117112082825373),(1106,762637562979131818253392166948),(1108,11363757331797856657449),(1114,36573806351875683616440361),(1116,1085495065894527109),(1121,6288002585313348300393832677564466),(1125,4685954936513512489010),(1134,136352462291090),(1135,115457647419485),(1139,76171182144862937689981130),(1140,71939609680752668994322564),(1142,923340188796805266),(1143,510089935508051612032952303656),(1144,8781713157805590405295),(1145,8781690615065019236521),(1146,480378166082176797715211632772),(1147,55616491335997846186926104),(1149,4612194957624632320041),(1151,2031668),(1153,2031768),(1155,623994324130717185556929355971),(1157,8043654203535315148893),(1159,106663500726393),(1161,1245305),(1163,8781713157805590323373),(1165,1080993118420090992),(1167,6973675499864565571746),(1171,1071986469458256035),(1173,210015244214303),(1177,11363464597822077575204),(1183,11437553315291949621270),(1184,1080995314088116392),(1187,1891580570220855356),(1191,34156102471260893316792361),(1287,61662079763847515659788432),(1288,27584178772629935755152159291593908274),(1289,2031828),(1290,8560329690579088072873),(1291,6752269527285920612488),(1292,1071986469458452675),(1293,544989436484976690),(1294,3121509),(1295,1071983720075411625),(1296,14462598659850004201478),(1297,999910178286510163),(1298,2089281327771555914135819929124868),(1299,1720444884026351671),(1300,9408897944465281007823),(1301,3383607),(1302,631421660400741901249088102521),(1303,10201735255),(1304,2843647217121341206331473455485214514567864375),(1305,563009333626634308),(1306,1062978719374139562),(1308,188181697009966716149051817988),(1309,14499483139698522718212),(1310,1582216129875072045039775274549252),(1311,589330491430522965431245996164),(1312,1724947382934134837),(1313,76473302905766062459060356),(1314,9445872506202085261444),(1315,1603343596932317252),(1316,129208120131762),(1317,93695551328666912121307177),(1318,93694961032856553415655449),(1319,207265190395972),(1320,8191345281055680061587),(1321,3481959),(1322,2941239),(1324,3088741),(1325,1148557009375445199),(1326,8191345281054270775475),(1327,140754468577483),(1328,1148554810352320734),(1329,1076469725167599760),(1330,3383659),(1331,3121515),(1332,1630371791967707210),(1333,9408915964909761839248),(1334,1630365194897940522),(1335,1071985917487964323),(1336,100617260621977),(1337,2711877),(1338,1342104578082299938),(1339,1769969080590188548),(1340,195720318345252),(1341,3383655),(1342,255045269358160792482652389396),(1343,11363757331797856657444),(1344,138546988941407),(1345,17181909175),(1346,1387139475112869893),(1348,140204713017564),(1349,8117526774614708166811),(1351,139104932921527),(1352,1603350194404778052),(1353,195719982514212),(1354,207264854605860),(1355,208915598630972),(1357,3088743),(1358,3383679),(1359,2924853),(1360,16980582584),(1361,4464364296557258113044),(1362,1139522868595523716),(1364,1044962122310926447),(1365,210015244476478),(1368,3416445),(1369,999920078253891738),(1370,8670969634171383308442),(1372,3481897),(1373,1724940787072729136),(1374,102816686727318),(1375,1720444884227965007),(1376,1603350194404778020),(1377,9298140914980463673540),(1378,1153058408434974774),(1379,210015244378174),(1380,563016480049299512),(1381,572023680512278584),(1382,572023680512016440),(1383,3449209),(1384,120960574963917),(1385,17181909233),(1386,38387453335714659312222246),(1387,16712007849),(1388,9335137999109827461252),(1389,3416421),(1390,3416373),(1391,14315231881091403317276),(1392,208915598811196),(1393,1612398075388420194),(1394,140754200436967),(1395,927846537807249552),(1396,1153061707843354831),(1397,210015244443710),(1398,1148521271623344282),(1399,1612358493171146790),(1400,129206710624419),(1401,196819494158374),(1402,196819964190790),(1403,1612358493171146822),(1405,23891599365),(1406,226505972547620),(1407,140203706269883),(1408,3137893),(1409,1720444883556876367),(1410,208915598811228),(1411,8191340772507713495187),(1412,71939794188723605458084010),(1413,1558296054712688666),(1414,983045),(1415,94905288805022433649508378),(1416,210019539738711),(1417,193137688850243785514731831302),(1418,495455339551440964),(1419,8338874179505261658258),(1420,1148554810352296158),(1421,230905831325788),(1422,17181909145),(1423,196271215050812),(1424,2031623),(1425,124258908332215),(1426,92367500337192),(1427,1076430138050854968),(1428,1720444882482847799),(1429,28455149624),(1430,140754602934455),(1431,140754468700317),(1432,1139543211573903492),(1433,139104932954299),(1434,1153061707239186576),(1435,855784546461098150),(1436,8781695141208057569443),(1437,77380587593322185016606852),(1438,14228742341),(1439,15347943297296510533668),(1441,208915598762076),(1442,991249),(1443,195720653922372),(1444,208915598762044),(1445,208915598770261),(1446,117571246064808974679588868),(1447,1612358492768493606),(1448,9445872513343944646719),(1450,990909030104277149),(1451,196271215042620),(1452,210015244632151),(1453,1720444884228071511),(1454,13208440772759500111942),(1455,226506643882020),(1456,8634112169872106864802),(1457,1148557009375559868),(1458,579423041849166354041907200154),(1460,486442641329111076),(1461,8781690634857772146851),(1462,2031761),(1463,140754602934383),(1464,8080624266071344644251),(1465,1720444884228071518),(1466,4612194985665668808784),(1467,120960574963845),(1469,114362363740231),(1470,1603338096756564009),(1472,208919893876828),(1473,128658297348243),(1474,1860040527677153333),(1475,1612349146650828835),(1476,9335137999112042094736),(1477,1071986469458731210),(1478,3449191),(1479,3137895),(1480,3449143),(1481,3137847),(1482,13208364209366475661353),(1483,108208048383476453646065719),(1484,195728975347780),(1485,72241988714110318246510746),(1486,2924855),(1487,1603340847884443689),(1488,128658296758419),(1489,486447589131436068),(1490,1612350796187099206),(1491,1032506375811975522780799451172),(1492,12765845008632473411666),(1493,16712007863),(1495,563016481123303480),(1496,209465488818270),(1497,4686036005156035477596),(1498,210564866080828),(1499,10805797016),(1500,71335294326897291684176051),(1501,128657827389637),(1502,124259512524978),(1503,7010609521507941220505),(1504,1711436584052023349),(1505,139104865722587),(1506,195726291075170),(1507,70730351788226115544768659),(1508,1711436585461702748),(1509,140204712902839),(1511,3481969),(1512,8781695141208057520291),(1513,837767947586076827),(1514,128656686538949),(1516,38387564200847579428872242),(1517,16712081639),(1518,17114800312),(1519,1153061708111864030),(1520,32644797429120939409686569),(1521,15705358435),(1522,9150512897751291920504),(1523,102266795630643),(1524,14295908485),(1525,1153061708514156719),(1526,140204444623080),(1527,1040435979809480854),(1528,1157529020365422758),(1529,9335047913924214259844),(1530,13909115278344526905380),(1531,633901772863550607099331477636),(1532,140754199552024),(1533,131957302050973),(1534,140754199847065),(1535,8523251547150365376681),(1536,107606351922296704683245572),(1537,3121521),(1538,4612194985665668710460),(1539,196819964190758),(1540,981901272838471763),(1542,14228463700),(1543,140754199969961),(1544,16711614633),(1545,8670825501939333480611),(1546,8670825501939333439642),(1547,1720444883825385566),(1548,1720444883825385563),(1549,8560118009301033877541),(1550,11437233557518980358191),(1551,210564866211900),(1552,208915598770267),(1553,828755250907390102),(1554,855787295844130979),(1555,119855156797526),(1556,140754468831419),(1557,855786745484361789),(1558,207996898736464508075831853060),(1559,1711436585461702747),(1560,1711436585461702716),(1561,10403119253),(1564,210015244181535),(1565,11437481256048577101871),(1566,71939757236704607144108230),(1567,208915598319645),(1569,8670825501939333480621),(1570,8892398125842777112708),(1571,8228103644170304241823),(1572,136904701313193),(1573,1062978720179642575),(1575,9445818463007429746864),(1577,1153060609002922172),(1578,8707921672962852905130),(1579,8523251548799699968169),(1580,93094003288151669502033961),(1581,9150620958301275152491),(1582,1071984270166769859),(1583,122607761547410),(1584,959381083128357000),(1585,959381083598143624),(1586,122605748281490),(1587,129206912049330),(1588,9371950398824856567940),(1589,1720444882952609847),(1590,131957099831405),(1591,195720318378052),(1592,107603031895715890569510980),(1593,1603350194002083908),(1594,13135135749246232125508),(1596,13135225823437870047300),(1597,1004404981955256466),(1598,109411956125732189210689610),(1599,139646433140819),(1600,126458804101314),(1601,206716306628649),(1602,8338932739496235008195),(1603,71939757254721204609564834),(1604,596759038692808002157692452996),(1605,4888650044971483086125671260487812),(1608,8781690634857772081315),(1609,8818561578617231671459),(1610,122606352302232),(1611,1144034160576274525),(1612,1004422574141300882),(1613,1053942376752324662),(1615,11275280424),(1616,4827795385798881102874204188049540),(1617,127558315794568),(1618,1117012562744901725),(1619,8781713157803979694253),(1620,11437260581316170539046),(1621,17047437407),(1622,100066833408057),(1623,206720401211513),(1625,1582171564033141253508066162376710),(1626,14630510644),(1627,15435849814),(1629,126458065084500),(1630,14630469717),(1631,12064467880474358890500),(1633,210563054059570),(1634,38387010757986372278476850),(1635,1153058409979633848),(1636,17181909204),(1637,8486326531056171548839),(1640,9445872505652396556420),(1642,696372),(1643,12482945082),(1644,14228602938),(1645,37726237701609613682603340368872850858710633857028),(1646,16912449621),(1647,16913170556),(1648,1878054926186668085),(1649,995415378645057725),(1650,15975159621799385645094),(1651,9445872506201078628484),(1652,9445872505652329447556),(1653,9445872505651926794372),(1654,17181909223),(1655,1703910586891928834940339568640004),(1656,38365611197765780921311502653806152128594427559940),(1657,140754199961753),(1659,21103076649220553042591711637287256068),(1661,12212086874558538317828),(1663,13208440772759499759657),(1665,4686017989107923009592),(1666,1878054926790713394),(1667,1878059874593038386),(1668,527425929805655214529775550500),(1669,1032506375811975522780799451177),(1671,4665206772184756009858194104090628),(1674,119989245278008415965200388),(1677,881506398395621404264207106084),(1679,139654620758101),(1684,139102919499924),(1686,9445872496855834116240),(1687,77380587566286841209553028),(1692,4612100382032457539625),(1694,202317723713613),(1695,1603340845535633449),(1696,1697916437710413865),(1697,62266099929281262238433412),(1698,4464382314254705270820),(1700,9445737372922416595103),(1701,140754468692125),(1702,837765199746654375),(1705,197368914526258),(1710,15704285270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2300147,get4 s2300147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2300147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284451bc2c71175 0x19bc5168a31117a 0x22f40fe84bd0986 0x8c31c86ab1066) (w 0x5400980110d3a 0x28b604886a711a6 0x22dc19b860d043d 0xce0178033129e)) (q (w 0x1ce41d388bf059e 0xe9c09a48b78e8e 0x1d1c45b87391446 0x22f40338a2d11b6) (w 0x1a7401184bd0986 0x7f400a80111066 0x1a9c46980130d56 0xc6445d48b78122))) (q (q (w 0x28b61c083609447 0x135c3784a31874e 0xcc46d4a579026 0x20cc01188bd1422) (w 0x19bc00a80110026 0x4c2e88a57146e 0xa7c00a86a911a6 0x22f445b869f0d5a)) (q (w 0xbc19c810c8067 0x149441f410d8062 0x60c0bc88c7021a 0x4c00887470e72) (w 0x1542086c3b1002a 0x43446e48b78b46 0xcc00980150022 0x156c559890a8067)))) (q (q (q (w 0xc6429488750eae 0x283c438886f0046 0xec43a187470e92 0x1ac39e8735074e) (w 0x2174457806900ce 0x4360098011002a 0x156c48584ed16ed 0x442948bc110ea)) (q (w 0x236a457c0150026 0x234e18983190dfa 0x436019810d1179 0x4c0088015121d) (w 0x1d0c2928bf8941f 0x283c4374a11918e 0x4400a80131422 0x28463a38736941f))) (q (q (w 0x1d5a51bc0330e6d 0xf5c47b4a5791be 0x317c1b1852707ba 0xc4017854d118e) (w 0x22bc4148a571026 0x217437a887b1562 0x288c51b87490046 0x22f40198a1110de)) (q (w 0x4c00a8a0f10e2 0xd8a47bc10d0022 0x23dc64c890b1702 0x21ec55888af1052) (w 0x21bc511885d0dea 0x22f440980671422 0x283c438810d0066 0x22be0088013002a))))) (q (q (q (q (w 0x233a47bc3f308ad 0x16d42df81cd0bf2 0x33c45c8878905fa 0xb3c45688a7004a) (w 0x18dc3c48946919f 0x21a464386310b6a 0x16244698371119e 0x12ec25f88bf059e)) (q (w 0x209c46384e11216 0x4400a80130b42 0xec412380911176 0xe3439883a7075e) (w 0x4345078871115e 0x5400980110066 0x20fa019c8bd00d2 0x13b443a40698a5a))) (q (q (w 0x4c008856b11be 0x2bac43b4091802a 0x2445e0888b153a 0x4442e828b104e) (w 0x22f41c980150026 0x43601988e3117e 0x156c281861910e9 0x140e00a80130022)) (q (w 0x434438874d17f1 0x4360088013002a 0x54086852510ed 0x21ba086c0110026) (w 0x5400980110a5a 0x31ac1fc8be8915f 0x230c4718b91113e 0xbc43a8007066a)))) (q (q (q (w 0x238c1c982cf0062 0x4400a885d0632 0xcd445c48c38026 0x22cc29488c29173) (w 0x22fc086886f115e 0xcc00a80130022 0x5ec07c410d917a 0x37417f838d06c6)) (q (w 0xc6416388130022 0x28ac0868381117a 0xc4017811310f2 0x22f418c86f5066a) (w 0xe3408c8362805f 0x22be2c687290a7a 0x15dc45fc4ed0a25 0x1a2461c0350062))) (q (q (w 0x4c0088871005e 0x1d5c011402f802a 0xc6400a80130022 0x22cc30588b880d3) (w 0xbc45e80690a5a 0x44048890a80d3 0x59a048c0150026 0x31c058416786ee)) (q (w 0xfc42dd875501be 0xb1c45380251032 0xbc04880688163 0x2b7428182f2805f) (w 0x6fc16386f510f6 0x152c28640698632 0xe3431684ed06c6 0xfec17f85b5104e)))))) (q (q (q (q (q (w 0x34405480a51032 0xd4018852910ea 0xdac1798a2b1026 0x18fc43487710c6e) (w 0x235c00a80130022 0x2a744408a530eae 0x194c3bc879310f2 0xbbc1bc88ad0e0e)) (q (w 0x140401282c715ba 0xc6437a887b1562 0x24405381208123 0xbcc19e879b00d2) (w 0x21ec56e82ef06f2 0xc640df82c70dea 0x24623e870680d3 0x1ca206fc6531a7e))) (q (q (w 0x5be1cd82ff02de 0x1b8c2ed83f50095 0x33406381210162 0x1e6c3fd816f00d2) (w 0xde406f87750ef2 0x28ac28082f305de 0x2b6c5588add153a 0x1bd443d8879110a)) (q (w 0xb1c19e88ad004a 0x1c62034c1bf0632 0x1df432588d70e9e 0x18dc130837b0fda) (w 0x5443888ad004a 0x2c60a280110026 0x163439284a70a85 0x1d6c4618781104e)))) (q (q (q (w 0x29c06480a510ea 0x1b8c2de85bb0eaa 0xbbc0b780b11086 0x204454e8a2b05e6) (w 0x1bd443d887915ba 0xb1c45688a7004a 0x5443881bf0632 0x12a012c0110026)) (q (w 0x1fdc3b78027019a 0x8344218d3f0b76 0xdec02e825904c2 0x2ae417982ef028a) (w 0x21ec4408adb15ba 0x6fc18c82c70dea 0x21c41c080250fd2 0x54009801100d2))) (q (q (w 0x44017882d067a 0xcc47180150026 0x17e2012c10d117a 0x19cc536402f83ee) (w 0x9601288ba80d3 0x2963a886070e01 0x8c41282271095 0x540098011014a)) (q (w 0x75c3d740b18672 0x4363008830819b 0x4c058852b107d 0x231a058c0150022) (w 0x2c447143fb8a3a 0xce01288db0066 0x144430c84ed0b09 0x19c01a803100d6))))) (q (q (q (q (w 0x1c0c01988750063 0xce0098011002a 0x2c7441f8525118d 0x21c401288db0e9a) (w 0x4400980150066 0x90c1dc8368804b 0xd63d881de8067 0xda2033c4a90bc9)) (q (w 0xd43c2406b8486 0x2c62b2870a806b 0x140e3a483ad0e6d 0x1ce230cc29d03f1) (w 0x1ca23adc73d0d9e 0x1cf20b2c16302ca 0x18b23b7c6a70b42 0x1bea3b8c5510986))) (q (q (w 0x1d34018479b8e9a 0x1ce2012c0251506 0x165c39440318e82 0x1fb634087268fd3) (w 0x3d2409c2270045 0x1a8439b482582f6 0x171c35288f09063 0x243c01288da9097)) (q (w 0x21d400a80130022 0xfec00a80130022 0x4e19886088023 0xbca00ac329061d) (w 0x315a012c1b90596 0x179a1fdc3290742 0x17e2140c1d50502 0x147443a48858b8e)))) (q (q (q (w 0x14a443a48a790ee 0x19dc4748832915b 0x2fd437a48b38cde 0x64a45cc319058e) (w 0x54c1f448bb82ae 0x22f615d821882a7 0x91a459c0111165 0x53c09a48c384ca)) (q (w 0xf5c1c088f4918f 0x31a2467c0110792 0x99c48f48d38022 0x236e242846c91af) (w 0x233e38b88cf0e3d 0x15fc008874d19cd 0x233e46e88cf1036 0x1834416839510b9))) (q (q (w 0x34bc43482c50df2 0x209c43b84e10b02 0x1c5459d80230aee 0x4446787111036) (w 0x2b44334482791ba 0x1c9246fc2750dde 0x1d3443748e38b2e 0x56441f871b0a4e)) (q (w 0x209c43b850f01ae 0x1d3446e48f18dde 0x2b6432e88df0e36 0x209c467881b11e2) (w 0x15ac616481b8022 0x1c1c61f83f50ada 0xe7a413cab11032 0x5441b2439f862a))))))) (q (q (q (q (q (q (w 0x4452148cf82ba 0x1976008865c91bf 0x1ca478c011147d 0x4442a40738022) (w 0x23d60088b3090ab 0x1982485c0111549 0x4456c46618022 0x251e0088b3a923f)) (q (w 0x199a507c0111889 0x445f946678022 0x23a600888e89447 0x112023c011008d) (w 0x4404440458022 0x10e00880428113 0x1d9a042c0110109 0x4464447678022))) (q (q (w 0x21e0088086946f 0x322a51fc0111941 0x446684a438022 0x2a1e0088d4294af) (w 0x33a2522c0111489 0x445fb4a8d8022 0x2a960088cea9533 0x1942553c0111a5d)) (q (w 0x443e746518022 0x27640e889b68023 0x75c071896683a3 0x7460e882fd05fe) (w 0x3623e7c671132d 0x5c41f4aad82b2 0x2abe49180190036 0x2aca05ec0bd18c9)))) (q (q (q (w 0x2d1a3ffc4ed0ffe 0x177a52cc6f514b2 0x1b82016c02d0056 0x21ca370c74f0582) (w 0x24bc00c80170036 0x2b661d78736956f 0x2cc63a18af98d5a 0x17ca59dc3b10e71)) (q (w 0xe1448f4b4183d6 0x32ca5a9c71b0e2e 0x150c29d81690282 0x2d9e2738d148283) (w 0x2dde24a815d00e5 0x2062451c7a91145 0xdd43ba4b798ba6 0xdd6383870b0c9e))) (q (q (w 0x21ca13fc27f05a9 0x18ca16ac2dd05be 0x1864185464f848a 0x33fc4de4b7f861a) (w 0x186a5c0c9a1138a 0xe2432e4bad8c72 0x2f5e16086d8979b 0x2fa622287bd088d)) (q (w 0x2fce2ed86e505e5 0x45c08a80b301f1 0x2fde19a811497eb 0x2fe61cc867f0e55) (w 0x1fa62708cc30fd1 0x302e1f583a70715 0x30b640c87d91499 0x155a61ac31517c1))))) (q (q (q (q (w 0x100420f4c378266 0x31162b58bc89883 0x217e31f885f18e9 0x1332626c6491465) (w 0xca41854c51902a 0x194c3834c578dda 0x31de31f85d898d3 0xc2a644c13306cd)) (q (w 0x10c2109c3110426 0x11ac2a84c8b880e 0x127c25686bc991b 0x294627a8a50893f) (w 0x1c9a647c32917fd 0x1bc264cc67f0732 0x332c1874c9d89e6 0xccc37f4ca18616))) (q (q (w 0x15c62b8870a9963 0x28ea659c6b70c5d 0x24ea2b3c5690ace 0x195c38b4cb98a3a) (w 0x8840d081c89983 0xd7c3784ccb8446 0x333e0ff809a999b 0x15845a14cd18e42)) (q (w 0x24ec19c8a2e99a7 0x1d445694a2f911e 0x2e5c5c7872a95a7 0x250c49d80830b22) (w 0x1d345a88a83125e 0x252c113867712a6 0x24dc517894315a6 0x7c06c40839972)))) (q (q (q (w 0x24be58e80d88e57 0x2db242dc2c710b5 0x19f43d140838106 0xa2460347a38992) (w 0x1e0449bc68b0e4e 0x16f40cb85d89277 0x16f6408853a832f 0x142a4a1c2c70601)) (q (w 0xe9c39b494b8832 0x1a44517c74912a7 0xe7e324839e96a3 0xfb25cbc1e50611) (w 0x27403180611816 0x211c5954061813e 0x276122862e80c7 0x18204fcae3087d))) (q (q (w 0x248c04189570672 0x255c3a38b6d0eda 0x24ca030cb6d0106 0x1cfc58e4a9f953e) (w 0x2db43b6892300c2 0x1be2030c08312ae 0x73455440838e8e 0x248e0d581f68edb)) (q (w 0x2c0a4abc3710e11 0xdc44434aa98b26 0xb5c1db8308910f 0x2db61c0871a95c7) (w 0x2b9a543c019150d 0x34c0614ae780c2 0x26140f689f49817 0x6c00c88e89973)))))) (q (q (q (q (q (w 0x2092673c061002e 0x1edc67348258172 0x5c00d88328f6f 0x111a674c0610032) (w 0x1dea259c4430966 0x68c461477b8b8e 0x235e0d788d69187 0x2a675c2971a99)) (q (w 0xb5c3c5400b84aa 0x18561f9861484ab 0x193a3c5c6a11109 0x172c648464f8b9e) (w 0x2d762df8b5c910b 0x2eb2643c4c3190d 0x23346874bad8b72 0x241e20089069923))) (q (q (w 0x1a421c3231085 0xfc3e940078e42 0x33d6390809a8fa7 0x1abe357808f0d61) (w 0x1ac6030814d00e5 0x31d2321c6430fcd 0x13ac38347e78c22 0x276c34889dc98eb)) (q (w 0x2a1a67cc63f0c92 0x33f614f8a8780c2 0x88a680c04d0441 0x6045314d0d809a) (w 0x6c00b88709a1f 0x1aca688c0610032 0x1aa439b4d138542 0x345e35387349a2b)))) (q (q (q (w 0x33f268cc3bd1a29 0x354c5d24d1d8306 0x54424885869a43 0x348e59e85590aa2) (w 0x349625884830141 0x86a693c23f06c1 0x34ae0da81cd054a 0x1f3e4cc87cf1329)) (q (w 0x273c697c5b71899 0x16dc2eb4d319396 0x18400b86509a67 0x34d605c81348ca3) (w 0x161a69bc649137d 0x54409a4d3b80da 0x25d26a1c5590aa2 0x6fc4bb4c5998b2))) (q (q (w 0x268447c839e9a8f 0x26fc4bb89bb1262 0x3536400870691f3 0x121c2374d4f89b2) (w 0x2634167898a9aa3 0x31ce2dc8c729aa7 0x14ec14684a70d19 0x2a743fa87290e4a)) (q (w 0x355e2248a689aab 0x1cb26accbb11685 0x4826adc819113a 0x89c4cc4121815a) (w 0x358604d898c9abf 0x289a076c0ed0109 0x1a7439a4d63913a 0x202e116880a9acb))))) (q (q (q (q (w 0x2fd218fc31f1315 0x182c6804d67809a 0x34d60bd8d349a03 0x21726b4c6ad0e79) (w 0x9226b5c2df05ba 0x11b26b6c02108ce 0x18226b7c4b90806 0x2a32304c3370ea2)) (q (w 0x91a6b8c0610e9a 0x1cdc6b9c5cf0532 0x1843488a370c62 0x18b46b98630946f) (w 0x5c00d88289ae7 0x91a414c0610032 0x35d6319862d0536 0x301a6bbc5750aad))) (q (q (w 0xa7c0fb4d79971e 0x5143c08ade9af7 0xbcc255816d04b2 0xc04140820505de) (w 0x1f5460385e905fa 0x212453d8a2b0ed6 0x16dc0df85db1082 0x311a12cc31503ae)) (q (w 0x54469a4adf830a 0x17d468785f2988f 0x23ba687c061061a 0x18ba477c0610036) (w 0xd26bec0610cba 0xe4c1678ca902de 0x19dc1a18c6b095a 0x168c5f24035944e)))) (q (q (q (w 0x1f02256c0610b42 0x7223e0c0610036 0x16e463b4be584e2 0x15e42ba807298ef) (w 0x10bc2fb4ca980c2 0x36062fe86991aff 0x70453c826105dd 0x237e03088de84c3)) (q (w 0x23c232ec0610cb9 0x18403948f180c2 0x298e0308a6280e7 0x29aa01cc0610071) (w 0x18442a4a6b80c2 0x23d603088f490ab 0x2cd2485c0611215 0x1843304b3580c2))) (q (q (w 0x247e030891e8cc3 0x2e224a3c061128d 0x1845074b8980c2 0x199e0308666941f) (w 0x6a511c0611445 0x18400b401b80c2 0x660308018802f 0x290a51fc061147d)) (q (w 0x18452b4a4380c2 0x34b60308d2c94af 0x2a32522c0611489 0x18454c4a8d80c2) (w 0x2a960308aa49533 0x42553c061154d 0x1845a9401180c2 0x2dde0308b7696a7)))))))) (q (q (q (q (q (q (q (w 0x143a030c0611799 0x1a4c4774bcd81a6 0x360e31686330536 0x360c2e685cf1059) (w 0x361611c83609b07 0x1a363938ac70d19 0x7946c3c3a10611 0x1bbc4c8832312f6)) (q (w 0xc4c27884ef10ee 0x362e18c89909b13 0x17e26c4cd89134a 0x1bac355873d097e) (w 0x36266c486f49b1b 0x363e39083f90e49 0x210c16686130281 0x25ec6558aab1322))) (q (q (w 0x27644ee85f30bfe 0x1a1434086870ce6 0x1c844358d8f0cde 0x24e448084d70dd6) (w 0x2a7443d8811067a 0x275c0d48d8910f2 0x9144ed85b909da 0x50627884ef10ee)) (q (w 0x1d044ee84a11321 0x2642309c66f0e6e 0xedc6c7c9a5058e 0x21dc12289db0c26) (w 0x3192309c4f109de 0x2b8c39e8311065e 0x184c4bd8d8f076e 0x21ec56d86ef0cde)))) (q (q (q (w 0x21ac0a089e30352 0x16e46c4887909ae 0x13bc43b824513b6 0x1d045a9461389e2) (w 0x27743098a6c96a7 0x21ec3c18a2316a6 0x276c11c82251b12 0x13c42778877048a)) (q (w 0x27820a0c14113c6 0x9144ed814119a6 0x13bc43b84ed13ae 0x362443d8ab109e2) (w 0x18bc31b8c208283 0x275c3758cd313b6 0x1c241dd8c2a8c27 0x1a7434f8cf90032))) (q (q (w 0xd82309c6ef0c26 0x1924384836b074e 0x13b4377861313ba 0x2ac427884ef10ee) (w 0x184e0a08d8910f6 0x1bbc3098a3113c1 0x166449d46138282 0x1c9c39289d902e2)) (q (w 0x18bc3ba866f0d1e 0x18dc32a86530ad2 0x2d24384870b13b6 0x166649c8901118a) (w 0xd841c683f90e51 0x27842cc836b07f3 0x2ac437786eb0cc2 0x2a744408a5310f6))))) (q (q (q (q (w 0x275c0a08d8910f2 0x166630989e309da 0xfe64f186ef07f1 0xdac1c08ae113c1) (w 0x184c2cc89dd07f2 0x2a7443d8ab10282 0x28f20a0cd8910f2 0xe0c03943f9889a)) (q (w 0x1ca2ccc385089b 0x286a309c37f06fa 0x1814687493b8b7e 0x227c4228a7913b2) (w 0xe3438f86371556 0x276a50dc3ad13c6 0x1c5c55286371746 0x269459b8a1b0792))) (q (q (w 0xc4c191831912f6 0x275c37784d70dd6 0x21dc0d081b509da 0x264416484f109de) (w 0x351250dc141136e 0x28c64c881b506d6 0x2aac1b6834101d1 0x204454e89330236)) (q (w 0x1bd443d887915ba 0x1d0c65589e30f46 0x28c438f871b0c6e 0x240446284d71436) (w 0x275c0a089b71272 0x6d433089dd09da 0x1d0c04d40e99322 0xe1c13981c50e32)))) (q (q (q (w 0x13bc43b80e91446 0x3a60a089b709e2 0x2cdc1a0c38d1555 0xd44ec89a503ce) (w 0x206454e8a2b0b6e 0x3344003887b10f2 0x65449c89010dea 0xd64c882c913ba)) (q (w 0x92c1c382690e31 0x79c1ca897a8497 0x2764598824b0366 0x1d0c55289db1276) (w 0x135c375803513c6 0x13c427788770dde 0x19844ee84ed13ae 0x26dc4c882c901d2))) (q (q (w 0x110453640358282 0x92e2dc86730f0e 0x288c38f81390cb9 0x2a9411d8bf107a6) (w 0x8944f1824b13b6 0x79459b81b3075a 0x258c4bd89a514e2 0xd419283230632)) (q (w 0x135c37589910592 0x13c427788770dde 0x27742768141136e 0x6201ac0e90cc2) (w 0x192461040e98482 0x15845e089908273 0x5044db84ed13ae 0x2642120c03513c2)))))) (q (q (q (q (q (w 0xc240f2897b0646 0x362c4d283ad0497 0x224456786f50626 0x13bc43b86ef0482) (w 0x1c4c8424189e2 0x13c4277887703ca 0x9044f18141136e 0x26421b6cd8b134a)) (q (w 0xc241c6828b8516 0xc4c6c589a506da 0x275c0a089b70dde 0x278c01a89e109da) (w 0x159c1ba436d8482 0x2b1c2cd87811442 0x21ec558825b0e52 0x159e43c8a9d0686))) (q (q (w 0x96c2b9878106e9 0x19f430b425b872e 0x2a741a1856704b6 0x96e43d88791562) (w 0x96c1a1c36d0de9 0x275c49c8901118a 0x27840a089b709da 0x96e12089e3006a)) (q (w 0x13bc43b86ef0495 0x362c4d2831309e2 0x13b414589d68497 0xd44f08141136e) (w 0x25ea145c24113c6 0xdd659b836d999e 0x1c9c513838d134a 0x14d45e0456793c6)))) (q (q (q (w 0x21ec55883710592 0x1bbc1a083748a6b 0x13b44eb8141136e 0x21e454e824113c6) (w 0x16e434643418686 0xbf461d88190bc6 0x2694167839302de 0x1bbc26b85670682)) (q (w 0x5044db89391202 0x21ec12d824113c6 0xd0c43c8a2b153a 0x26940f2836c84b7) (w 0x21dc12d828b0726 0x5044db84f109de 0x264212dc24113c6 0x96c125838d0a6a))) (q (q (w 0x278412089e30686 0x275c0a089b7006a 0x18e44ed403589da 0x9063a68aa48283) (w 0x92e340884f169d 0x35a212dc6010f35 0x181c5f6428b877a 0x183419886fe8683)) (q (w 0xd0e1c18c428663 0xdb627984f51065 0x1ca1bac88919d5 0x14d62a8812b08c6) (w 0x154a2b3c4ed1566 0x7b418645358a6a 0x178e1d887368ae7 0x91a30bc32b1579))))) (q (q (q (q (w 0x1a36318862d0362 0xf9c15d815700e5 0x9223d1c33707ca 0xa3c16e82c30cae) (w 0x1cc0a888cf06c6 0xd92427c49504de 0xce40398269176e 0x213c1f483e502ae)) (q (w 0x872427c4950e9a 0x1cf249dc1ab034a 0x6443b4a1b876e 0x11a518c01b002e) (w 0x1eac3bc4aab802e 0x1a6434d86508f57 0x1a943518650958f 0x5c00d886c95c3))) (q (q (w 0x2d4e6878c8e9663 0xc3a5d1c3a106c5 0x35fa5f6c3bf01e2 0x2852615c6050d56) (w 0xc3a50ac605085a 0x226c06c4c4383d2 0xefc00d4cd38a22 0xdc46184cf9877a)) (q (w 0x35fe16c80849a8b 0xdc44ab84fb068d 0x2b7c133824889f7 0x2b7e0bf82d706d2) (w 0x155a6c4c6a10e79 0x362e27687ff17aa 0xf941f4832b0325 0x15f443f83a10262)))) (q (q (q (w 0x8826c7c855070e 0x34826c8c2c10bfe 0x645984d218b7e 0xe3c1c88a209663) (w 0x32362798c8c9b27 0x301c54dca9b0de9 0x1bc038838a9b2b 0x18e42dc84789b2f)) (q (w 0x5ec05c80f89b33 0x6040bd83689b37 0x367e4098d109b3b 0x2ada512ca2505f9) (w 0x36861898319061a 0x19dc339877b1065 0xb1c45a477b9166 0x15541a8871e9167))) (q (q (w 0x271c29589629b47 0x147429289609b4b 0x2d1c4ed49619b4a 0x11444e74da593ba) (w 0x27fa6d3c9d5139a 0x36a65028a0d08a2 0x1c7a6d5c51d13b9 0x2c042eb4dad8702)) (q (w 0x172c3784daf8e52 0xf3c62f81149b63 0x6cc13b81f30796 0x177a6d9c5cb003a) (w 0x204394889f108a 0xe344818db3036a 0x9da6d9cc6d0b12 0x183c0e28db58576))))))) (q (q (q (q (q (q (w 0x36a416e8db31b6f 0x162421d841d00e6 0xe9c206864f0aa2 0x1c7c095835d09da) (w 0x36ce50987ff06a2 0x26646dcc5b91085 0x36ee4fd89831406 0xf2c1e781f317e9)) (q (w 0x172c04682770366 0x36f40d085f89b7b 0xb746db85cb1206 0x4ac039843b097a) (w 0xd446d984b908b6 0x116e50987ff06ba 0x36ce32786af0989 0x273a6dbc2dd0de1))) (q (q (w 0x1e9c4f14dab9b56 0x27da23fc47f0f4f 0x36f650689ff0496 0x44a6d7cdaf0f4d) (w 0xe8462f833901b6 0x2d6a62fc01d12c2 0x18e42eb8dbf9602 0x281450689e113fe)) (q (w 0x180462f8db29b83 0x1bc245843b0866 0xe9c010841f167a 0x7ec0d9445b88b6) (w 0x27cc12589fa83f7 0x2fd406c4c5f940e 0x9dc1e583cf0742 0x57c50343cb811a)))) (q (q (q (w 0x267c1cf89b282bf 0x255448e898913f2 0x370e2c889d8879f 0x28326e2c3cf044e) (w 0x57c6e28a819502 0x96616382589b8b 0x27dc4c389b1133a 0xf2a6e3c91912a2)) (q (w 0x10742878073034e 0x4ac1ae801d0876 0x116c27687ff06a2 0x181c50943cb85ba) (w 0x240a6e4c3cb08b7 0x316c4fe4dcb821e 0x1fb458087e698b7 0x37364fe89f51412))) (q (q (w 0xb7415f81a704ed 0x18fc42141a780e6 0x36de2e58db69b9f 0x69e276841d034d) (w 0x37464fe8c731411 0x69a6e9c1131205 0xd441e5812b06ba 0x26020d3cdc90ffe)) (q (w 0x176c3f38997037e 0x15526e4cbe30797 0x31b46d74dd58b42 0x2a0c5f1874d1b82) (w 0x15542c484c31ae6 0xf0450986070c02 0x1bc03881351baa 0xe34206841f167a))))) (q (q (q (q (w 0x23c0468021003a 0x242c38f4daf834e 0x273c26c89dc9baf 0xd2e26c834a9bb3) (w 0x1bc22f3c5bf0bcd 0x27fa6edc5f90356 0xb245874b47968e 0x377656d8dc8961f)) (q (w 0x28126efcc6d0bad 0x143a5a3cddf168e 0x1ffc6efc135029a 0x13b40d3808d003a) (w 0x26c4e041a79b5e 0x378604d89c29b5f 0x26fa6f1c14d0269 0x27144dd8de5844e))) (q (q (w 0x37a66f08de78136 0x270c4bb8dcf1379 0x1bbc0d94deb800e 0x2b9c09a82990aae) (w 0x15526f6c01d0032 0x37b46f7c18502fa 0x1fbe3f781ca9bdb 0x220439486f51415)) (q (w 0x37c64208847153a 0x1fba6e6cdcd1415 0x2cf40378ded00e2 0x1fbe0d38021083e) (w 0x27e450588b51365 0x282c4cf83231312 0xa6431748b59312 0x19dc6e14ded8542)))) (q (q (q (w 0x37ce394872702be 0x37d604d8caf1381 0x2cf403780e10aa1 0x743f786eb083e) (w 0x29ec35d40e18042 0x26cc63c81d71082 0x28344fc8a01140e 0xe8c00c47ef9312)) (q (w 0x37e62aa81311bef 0x14864ef852112d9 0x28126fdc1851bed 0x37f663689ff0c72) (w 0x2d1e44f8845168d 0x37fe5f187ef0e52 0x69c59e8dfb1bf1 0xeec00c40e181c2))) (q (q (w 0x8fc0d94df98772 0x746ef8d8a9bf7 0x377e04580e109da 0x377e6ef85cf1bd9) (w 0x2962700c52d12e1 0x281c4d98e038632 0x5f45594e059402 0x377c00c4e07830a)) (q (w 0x377e0d380e11c0e 0x69c0708e071bed 0x31e450640e19bbe 0x377e1138a02834f) (w 0x26c4da852b12bd 0x382663687089bef 0x382e4ff8a471409 0x383627984f5010d)))))) (q (q (q (q (q (w 0x1542707c4010de1 0x22c0478b3d0b56 0x378a708ce0d075e 0x23c2d54de3816a) (w 0x37fa70ac08b1c27 0x38426ffc6010c1a 0x1cc438b4e1181c2 0x27f45238a029c2f)) (q (w 0x227c4228da50a3e 0x2f8c523cd1f0e52 0x386e3a786dc9c33 0x38764ff85b91b81) (w 0x107a70fc09b1369 0x23b600d801711da 0x375400d8017114d 0x13cc27a80889bab))) (q (q (w 0x388e2d085511c43 0x2cf471188ed1ba9 0x389627a88d29bab 0x2cf42ab855509e6) (w 0x18346f38e1c9c4f 0x375450986070c02 0x375659e8def081a 0x388c4768e170aa9)) (q (w 0x1c7270bcb3d1bde 0xf163a78e1b078a 0x1b944de8d99137d 0xe34523809b0dc6) (w 0x1b943028e188dcb 0x1c5a372c38d1b4e 0xf14372871d8e9a 0x38842a885890986)))) (q (q (q (w 0x375470b8e2711da 0x10e4070840d1c22 0x37421e2cb3d1bde 0x1ca444f8acf0dea) (w 0x2752523cdf1034e 0x383c0434d999a3e 0x38342ab813306b6 0x369e1e28b3d01c2)) (q (w 0x33a435dc1d70d75 0x1804306802311de 0x29ec28f87c10c0e 0x18fc5188c711082) (w 0x5c688887510d2 0xedc7118ab70036 0x147e59e8def081a 0x21b26e8c35b0de1))) (q (q (w 0x13cc086c871021a 0x375659e8a510aa2 0xdb4438881310d9 0x18042e88b2309ea) (w 0x37c42798e0e9be3 0x37c628f8a1305ae 0x37fa706c0170045 0xba6ffc589081a)) (q (w 0x37c46ff4e0f8c06 0x147c509845b1baa 0x369c1e280e1071a 0x155c09988d288b7) (w 0x369e59e8e250a3f 0x155a6eac1c704ed 0x1c7c1a88da709e6 0x116c6d187170e62))))) (q (q (q (q (w 0xf160708b3d078a 0x362c0be8de30339 0x378c287445b878a 0x27fc34089f69b47) (w 0x37c63a88a829b4f 0x37fe4d98319133d 0x28245018d451335 0x1142708c9c113fa)) (q (w 0x26f44db89bf0b22 0x2045a38df29c2f 0x351c4c64b4797c6 0x2f541ff80889c33) (w 0x1bc420088d29c4b 0xd6c7128551074e 0x13b422d8d8b0266 0x257a1e2c0e1078a))) (q (q (w 0x26fa22dc9b70a4e 0x267a293c9bd0c76 0x35165008a071a8a 0x266c164863b09f5) (w 0x389e4e089fd1406 0x27144d982cf1169 0x26ec5c08976916b 0x35166a28a0c9703)) (q (w 0x26c44fb8cff130d 0x37fc37a4e2993fe 0x13d461b4e2b9416 0x38b600b84bb186f) (w 0x38be5288e250aa1 0x35ca456c8ad10dd 0x35d2718c2a1194e 0x155c20f86eb00e2)))) (q (q (q (w 0x23b659e88ed0036 0x130c62080711ae5 0x23b47108551190e 0x23b659e8def1c62) (w 0x282c5048ddf13e9 0x2acc1d785aa9bbf 0x13b4047850f1bc6 0x3841e288ed1c0e)) (q (w 0x13b46d185529c67 0x38de00b890e9c6b 0x23ec4334e398036 0x1bf4011882d0626) (w 0x38e443786070c1a 0x5c4148e350e62 0x38cc2768a290036 0x3841e288ed1c0e))) (q (q (w 0x38f648787c09c77 0x13b45148e3b1a21 0x3841e288ed1c0e 0x10644694e3b9c66) (w 0x3841e288ed1c76 0x5c6d187fe9c77 0x381c2768e351c76 0x38cc07083c511da)) (q (w 0x1c7c1e4871691db 0x13d42a948ed91da 0x18ca6d1c17d010a 0x15442aa86eb06ba) (w 0xa8450c80869c67 0x1bac1ae85569c77 0x1ada71fc62d0c62 0x1f02720c6070c02))))))))) (q (q (q (q (q (q (q (q (w 0x21d40448e410a52 0x38fc39984c30036 0x37bc61b8e331c76 0x23b41e280e1167a) (w 0x38ee1d388ec9c67 0x21c0448e411c79 0x181c71c87c09c7f 0x171c67482270046)) (q (w 0x38ec4368e3f0c5e 0x8f41a8871f1a22 0x159c55980870112 0xf140708c8d14a2) (w 0xd467198e0711da 0x16aa1e2c3cf140d 0x381c476808f0772 0x16aa71cc3511c66))) (q (q (w 0x38b407084190112 0x381c47683511c72 0x4d2070ce3b1c66 0x382a0a8c15102fa) (w 0xd4656d8ab10e0e 0x56c0ab810f12c1 0x168467c858701f2 0x5442798559030a)) (q (w 0x5442ac410f803e 0x1354279801f11db 0x28ce5f18a329c67 0x181c3008e1d1bfa) (w 0x156c206810f1426 0x124421d84d5167a 0x33e458b410f81c2 0x13cc010801f0b42)))) (q (q (q (w 0x384e0c28e1299f3 0x130c37282bf1c35 0x162442a8e130036 0x2c72372ccf9030a) (w 0x1d345414e138e9a 0x16ac04783c11c37 0x15640c28cf90dca 0x7c2798151021e)) (q (w 0x2cf421c84d51882 0x43e0708491081a 0x5465048c4d1405 0x2340be8bd50ab1) (w 0x2f5400b88ec8dcb 0x1a742e14cf98dca 0x376c0174e398e92 0xd466fe8350805f))) (q (q (w 0x211c44987070f1d 0x38ee6fe81510bae 0x2f8c3558605005d 0xeb471c8e3b0b6a) (w 0xb6c0444e398ab6 0x2e8409a4e3f85b2 0x1d1c39a84bd0ab2 0xebc67c8e390c02)) (q (w 0x15e420684330872 0x1b940708ca90aee 0x2f8a67cc10f09da 0x38ea71cc5b50bf2) (w 0x38da721c2930dba 0x391e00d8e458032 0x6147218e49895a 0x390e2d087330e62))))) (q (q (q (q (w 0x181c725cc4d0045 0x6c00b8d110032 0x10e471c8e43075e 0x1ccc2d0843315ce) (w 0x156c2068cf9030a 0x33e6070810f0aee 0x390e0c081771b95 0x2f8c6e68deb11fd)) (q (w 0x2041c685fd0c16 0x33e4070840d0aee 0x181404d4e4d821e 0x2047268b471c2e) (w 0x33e42bb838d081a 0x270a70bc0e1021e 0x180404d89bd10be 0x156c2068e170c1a))) (q (q (w 0x33e4070810f0aee 0x2a7439481a6821f 0x1c1c448888b108a 0x170a42fcdfd1b52) (w 0x286420f8ca90e92 0x43c21c84910d22 0x2cf47194cf981c2 0x33a469780229c2f)) (q (w 0x249c719cd11002e 0x5c46e4e4d987a 0x394661e89271c9f 0x394435380191c9d) (w 0x1a9c00c8e329ca7 0xebc72986011c9a 0x156c2068cf90762 0x32a42bb84390866)))) (q (q (q (w 0x3840878e170832 0x38ce16d80c299f3 0x39360c0817d010a 0xea4729c09b1051) (w 0x395661e89271c9a 0x394a726caf11c99 0x395434a86930756 0x37d443e89b69ca7)) (q (w 0x182c729809b116a 0x13b41c686070bfa 0xea4728487d9952 0x642e78c54916b) (w 0x34d46e94c558476 0x11a430785590652 0x315446e80171896 0x344245ac8b50542))) (q (q (w 0x374e61e83a91bce 0x18642ac8d350619 0x31542348e3f065a 0x18046e982a11c82) (w 0x186672688b50c1a 0x20447f8a411be5 0x22d462689be916b 0x16d42e381510f1e)) (q (w 0x156c1c683c11bda 0x16445d948b58aee 0x27d42db81509483 0x22d672188b49ba7) (w 0x37d630686011bd1 0x33e443e8619116a 0x14242bb8ca90832 0x10e470b84ed0af2)))))) (q (q (q (q (q (w 0x384219840d0876 0x321c00d4619821e 0x124426a8c410042 0x1cc439985c290fb) (w 0x30c07789028e63 0x16ac1e088d31c7e 0x61462a86070e62 0x34442da8e4a8e63)) (q (w 0x1ccc2d08767002e 0x22d62bb81850ab6 0xc1418382191bd1 0x18c406188c304c6) (w 0x234c62584c31c7e 0x1cc445a85ab0782 0x1514206843b0872 0x31542bb85090a92))) (q (q (w 0x38c40c2887d1952 0x43c07086190a8e 0xc1e261801a860b 0x151c71883051432) (w 0x3840878619030a 0xc1629089d0821f 0x265a1e0c1b3010d 0x14865e089991792)) (q (w 0x148629085270e0d 0x23b2293c52b12e1 0x1866279801f08d6 0xb845e98ab5002d) (w 0x18b426186b68e63 0xd3413b487d8a8e 0x11a435b434d86b2 0x37b411e862f0c66)))) (q (q (q (w 0x230e26a80e0916b 0x1bd2476cddd10f5 0x2f8c71d4c87949e 0x16843538c3c99f3) (w 0x37761d3810e987b 0x26744d8885b12dd 0xb740e34e1793c2 0x37344768cae9c63)) (q (w 0x8f462a8dd491db 0xafc19e8dc711da 0xe8c1d283a106fa 0x43c1c6840d0bfa) (w 0x230c2bb8ddd1952 0x61437248ed81c2 0x164456d8da48dcb 0x1e646e6ccaf10f6))) (q (q (w 0x217e42f80811c76 0x217c6258c551c9d 0x156c1c6840d0c1e 0xe941d188ed0aee) (w 0xe8407088c31952 0x22ea42fcddd021e 0xd9c1f68d9b0226 0x22d413b86ed042a)) (q (w 0xdf415d8b47047a 0x10ec30283a50742 0x1424087838d081a 0x217c30587531952) (w 0x3844618ddd0aee 0x217e11e8632842b 0x85650984190429 0x6a461cdd10ab1))))) (q (q (q (q (w 0x542476c3b90b42 0xc1a0a8c9fd0b72 0x28641ae8559030a 0xffc27986331bda) (w 0x106450943078802 0x31565198dc6968f 0x22746f98a331419 0x2f8c6fe838d06a2)) (q (w 0x37765f187b89ba3 0x37f46e883b718a9 0x107c2bb860d0c02 0x43c19e855b081a) (w 0x38424882150c0e 0x130c583808898ab 0x2c1e31882a11c82 0x371c1e28bb51be5))) (q (q (w 0x33a400b8d9e878b 0xf141da83b31662 0x11a42a5836706d6 0x22d437685cf160e) (w 0x1834300823d074e 0x107c27685771952 0xcf42ad838d081a 0x124410a8607021e)) (q (w 0x230a1e2cc5501c2 0x38a245ac4f311da 0x2f8c5198351109a 0x2c8c59987ef1bfa) (w 0x180427988b50ab6 0x38420686070c1a 0x1b9420083ff042a 0x43c1e2830709e6)))) (q (q (q (w 0x43e718834c81c3 0x8564f9868113f5 0x85433b867313e1 0x21c0428e46842b) (w 0x38fc16c82db10de 0x38d40468bd4860f 0x5c09a434d8aa2 0x16842d18e48878b)) (q (w 0x1a7c15c86dc916b 0x3843a4875b116a 0x15dc26a42b98872 0x23b60df899c9187) (w 0x2702519c4ed1425 0x2c1e47f809b1bd6 0x31564d58c9b18dd 0x202639cc731379))) (q (q (w 0x28745a14b07960e 0x69e5008a0d034e 0x315662a839318e5 0x31ce4e183931361) (w 0x2c1a6cfc52b13a1 0xae42fe860b17c6 0x21ec56d8c548573 0x291e52386f518e6)) (q (w 0x18fc6358b0118dd 0x27044fe8a09135e 0x15441a68b3c9603 0x1bc42f68310960f) (w 0x31560bf8de28bdb 0x284c639cd8b1a52 0xae615c88c3160e 0xae2583c5910495))))))) (q (q (q (q (q (q (w 0x2f9c6a942b99466 0x354e493808497cf 0x154c71a86b1016a 0x37ae3a487369ba3) (w 0xae615c869101c2 0x37b62a88c550aad 0x1ca54aca950de9 0x354e093812f1aa6)) (q (w 0x18ca6f9cded0a1d 0x18ba714c5cf0476 0xd2271fc5cf01d2 0xc8c54a4e4386e2) (w 0x25dc70c898d1376 0xae4206809b1382 0x240a15cc5fd0c16 0x168c6f14a9581a6))) (q (q (w 0x39261a68d8b0a1e 0x71c13b83dd1b95 0x23a414b82910176 0x376c39b8e39005e) (w 0x38ec2da86f1060e 0x2f4c0b98dca805f 0x22d45ea85591a6a 0x1bc401786ad0d56)) (q (w 0x14246548e3b0b6a 0x284c724855b0af2 0x10ec30780e1081a 0x291a017c2b90866) (w 0x17b46cc8b01195a 0x47c2c48d3517a6 0x2cf403785510aae 0x183c20684d5083e)))) (q (q (q (w 0xc1e25e8bd48523 0xd346c58c550a1d 0x26fc2dc8c4c869b 0x156c04d8de1137a) (w 0x10340178291069a 0x33e2017c2b901c2 0x31ea148c55b0c0a 0x18142a885571742)) (q (w 0x17b620f8b3d00de 0x26b2523c2b507c9 0xd342f64b01844e 0xae4206802f0522) (w 0x1cf41838550805f 0x17b650e89568523 0x18a017ca33005d 0x263469b85df0646))) (q (q (w 0x26c6d789771c32 0xa5c67345df9bc2 0x168c397878b0c5e 0x36242e38c4b1062) (w 0x183c21985df17a7 0xbc15c80e1081a 0x5cc5fb8c328bbf 0x10ec2878e3502f6)) (q (w 0x2fde2a985df1a46 0x26ec4f9855f1329 0x6400a87309a6f 0x35fa398c65119fa) (w 0xf5c10c4d7f85b6 0x6bc0e281ab04ee 0x63c48141ab8576 0x2ec05f8187035f))))) (q (q (q (q (w 0x1bc40d58731010a 0x1ce439e86a9187a 0xf1409780848177 0x2ec2e786270ab2) (w 0x2ee61e873d0d52 0x8de35482370c5d 0x1cc64df8bc11331 0x2f043248d331375)) (q (w 0x372e56d8ab10e62 0x2fdc2bc80bb1951 0x10e4219843b01c2 0x2ee01785df1a46) (w 0x38d46e8808b0d6d 0x2fde2a884690a1e 0x6ca6e8c3350225 0x148c4d24e39838a))) (q (q (w 0x194410c81e91c77 0x15641f2846904e2 0x215c69a81750576 0x1bd418983190226) (w 0x240c47f8dcb10f6 0x32a46ef878f0ea6 0x2fdc2ad85790a12 0x107421d80e1081a)) (q (w 0x177c30280bb1a46 0x8a05dc2b9005e 0x344467480191522 0x2a4606b890282eb) (w 0x6ca0bac01702e9 0x3a40e2801903c6 0x240c5e6890f0b9e 0x10742878a9100e6)))) (q (q (q (w 0x30f405d85a31426 0xbc2ef84330872 0x39263548ca697ef 0x2ef42a385cf1c6e) (w 0x284c2d18bf71952 0x2ec2198439187a 0x255c4cd4bf7805e 0x175c42388931c97)) (q (w 0x27d450185b70c92 0x243a726c9c11412 0x1cc11b8e4f8032 0x168c2878a91016e) (w 0x39345fb86ed083a 0x10cc21c8c3d1426 0xbc2ef86050176 0x38da728c40d0572))) (q (q (w 0x32a42a382371c52 0x39345fb86ed1ca2 0x10e461e840d1426 0xae421980bb0b46) (w 0x2fde01785df0c0a 0x30f6318808f048d 0x31ec00e85a90b56 0x1bc0388557023e)) (q (w 0x394626a841f167a 0x33a400c88131661 0x862409c0171a22 0x22746354b31838a) (w 0x31346e589bf135a 0x20448188ff01de 0x143c2ad85490186 0x372e6ef878f0b12)))))) (q (q (q (q (q (w 0x234c6e585091bd9 0x18b42da86ed0b9e 0x10342d485ab08d2 0x181405d8bf71ca2) (w 0x372e15c802f0bbe 0x21f40398a910a1d 0x2a4620e85cf124e 0x2a5643e8a950a1d)) (q (w 0x2a543768c0b1205 0x5fc35b8a9111a6 0x372c046808b0306 0x181405d8bf71ca2) (w 0xbe01782b90bbe 0x2ee18c832512b9 0xae6316829b0c65 0x10a017ca33005d))) (q (q (w 0x10746eb40b38166 0xbe01788c31426 0x23a22d8c5b10de9 0x20622efcce7110a) (w 0xb3c4d74885859e 0x70e3d581c29523 0x2f5418385a10e75 0x54e0ac81528f57)) (q (w 0x2f023bbc14f0eed 0x8c254ac9b7027a 0xa161a48347050a 0x2f521a3c1690245) (w 0x2fde2a985570b42 0x1ada6e5ccfd061d 0x3a43178cfd0782 0xf06159827681d3)))) (q (q (q (w 0x27523b8c4690ee1 0x5ec2aa4c7f98fe 0x394e3228a0a9ca3 0x10a728c1831ca1) (w 0x18ec35f40b98172 0x395e4ab89949cab 0x396618481090621 0x2cb2328c0f10ca1)) (q (w 0x39761958e5b992a 0x278272fc56b1409 0x34bc4ee413d827a 0x337666e851d13b2) (w 0x337666e8d3113a5 0xf941f483390325 0x1cdc6cb85a31282 0x181c30687470e72))) (q (q (w 0xbc20f806f00e2 0x1aa400c4d2f81c2 0x37b405b87ab05c2 0x1bc23d5c4ed0a1e) (w 0x1eac6f68d318c4e 0x1cdc276834d0a1e 0x1eae39c85a10b46 0x5c43388a91059)) (q (w 0x1f446e486a91c52 0x37265828891108a 0x37244c18d391331 0x23e647c898c9a73) (w 0x14944b74d399a72 0x34e4714c9e11b93 0x1eac2ad8ca90a8e 0x1ce439b85a30b42))))) (q (q (q (q (w 0x1d1c3bf8313065a 0x34bc303860d17ba 0x1eae070802f081a 0x1cfc69684d50e2d) (w 0x13b46f94d2f805e 0x34bc30087aa9a73 0x2346f147ab805e 0x37b46c58bd51a5f)) (q (w 0x2e544c54df389da 0x181c6fa4e6192e6 0x1f626fac7ab005e 0xc22526ca4d174e) (w 0x2144094e6383ea 0x2e82732c0870112 0x31ec2d5801d187a 0x15442ab811f0b52))) (q (q (w 0x2e8628e89d88b53 0xbc6fa88c30e39 0x18b415c86b6805f 0x230e6fd80188e3b) (w 0x27325abcb570fcd 0x9141b44c3d8ad6 0x37ee3c1861c9beb 0x27fa72fce5f139d)) (q (w 0x36e64c3899d1b72 0x3502733c2c70729 0x23b44c34d418c92 0x21a46d08a5891db) (w 0x21c04480850046 0x21bc42e80450086 0x168464986b29b43 0x230a649c7390e6e)))) (q (q (q (w 0xd8c612854d1b66 0x253a2a6c6ef0dd6 0x281c4c489b3058e 0x36ce08b8960929f) (w 0x1bac45387471925 0x72c27684f50dde 0x107c038860101c2 0x28cc276860d0c0e)) (q (w 0x15341ee8db2914f 0x8545d8454d89da 0xdac2c487ef0e12 0x39441b185550616) (w 0x38437b854d0262 0x2cf421c86ef005e 0x1bc06d843b0866 0x107c038860d0396))) (q (q (w 0x13d43008e651bfa 0x28cc30388a71c3a 0x25820e5c40d09da 0x72c664454d8672) (w 0xbc59984ed1466 0xe7c12c41cb9466 0x8c4168311156e 0x1fcc044808506da)) (q (w 0x21740228043006e 0x18340e5864f0572 0x28cc3008b3d0c0e 0x1bac37784ed09ea) (w 0xbc19e80e1081a 0x6ce11c81b28397 0x8c434845110d9 0x230c0f8801884b3)))))))) (q (q (q (q (q (q (q (w 0xdb616e81f18b96 0x177a453c0871169 0x229c2e580190d5a 0xa4614885a10866) (w 0x1034717858904b1 0x12fc26185f884b3 0x2dcc3398aba9467 0xa446db82589577)) (q (w 0x284c6c581310266 0x17f40e5802f01c2 0x3842198bd28523 0xc8c6a086f497a7) (w 0x2174011882d10e2 0x2b2a649ca5110de 0x20b43bd8cc98646 0x21bc42e802310da))) (q (q (w 0x350616f86f08ef7 0x324c2c4877b8ef6 0xbc2e381cb081a 0x324e302829117a6) (w 0xbc29a83830e3d 0x18143bd4db38396 0xbc6498db30b12 0xa445e985c70396)) (q (w 0x6409883688ef7 0x17f43bd82dd048a 0x3841488c4b1096 0xc3c4394291805e) (w 0x10c02283130632 0x121409580728ef7 0x229a625c5510aa6 0x72c7178bbb186e)))) (q (q (q (w 0x340c43648a7805e 0x20cc434877b114e 0x2eec61b886f10ba 0xbc0708e2f0b12) (w 0x284a453c2910396 0x1c92649c073083a 0x2a7463c8d03842a 0x31e6448888b108a)) (q (w 0x39461b082391925 0x312c11c837d06c1 0x229c16e81cb01c2 0xdf46494e69805e) (w 0x39445dd85570256 0x4ac45382dd01c2 0x72c7348bbb0aae 0x2d5c50648a7805e))) (q (q (w 0x1b4413b4e519402 0xdf41b08b091c62 0x8f414880e10c1e 0x229c01781cb0a6a) (w 0x1dec03181749cd3 0xb746b5886f010e 0x39a4305837d06c2 0x36cc2348131047a)) (q (w 0x29442a885530a6a 0x72c01780e1081a 0x38b2031c8a70522 0x168c16f81330066) (w 0x39ae0c180c29cd3 0x18ca6fac2dd1be9 0x18ba736c55706ae 0x21bc4368cad164e))))) (q (q (q (q (w 0x2c9e16f82d706a6 0x2174436866f1991 0x47c3168d8310de 0x21c6594cc9986e) (w 0x2b2a659c2df06a6 0x8c436877b0cee 0x360e437885d1066 0x5646c18e6b1c59)) (q (w 0xda411e824300e6 0x37d43b885891966 0x234a6c1ce6d0a9e 0x153c1b18e6b85be) (w 0x37aa664c5891992 0xbc0708cc90d22 0x332603188a70396 0xd8c11e812b1925))) (q (q (w 0x38466486ed06c2 0x304a649c8a7005e 0x182c6494c1385ba 0x229c01780e11826) (w 0x8f41bf80729927 0x162459383691993 0x18ba6f5ce6d0a9e 0x12146f586911992)) (q (w 0x153c3154cc99cda 0x22e4439462b8dda 0x10c4168311037e 0x30dc437885d008a) (w 0xdac66486ed0c56 0x193c2a78df4808b 0x33240e580449993 0x38401788a700c6)))) (q (q (q (w 0x2372022c60b1926 0x33242a7836305be 0x229c070802f00c6 0x324c61b88dc9927) (w 0xbc45380631992 0x39a446e4c9381c2 0x39b42428cc91b06 0x1cbc38b81749b07)) (q (w 0x18c443d86b715b6 0x2241ab877b0dea 0x47c437885d010e 0x360c3158c370aae) (w 0x18c66480451926 0x72c01780e1081a 0x181c022c8a70522 0x180416f8e6480c7))) (q (q (w 0x18ca0bac54f06c6 0x39942e38291999a 0x72c0ba8c370aae 0x3840178c13008a) (w 0xe7c416417580c6 0xd8c576860d05aa 0x1fcc01b833d0a9e 0xd843148a108d6f)) (q (w 0x1adc2ab82910dda 0x20cc011885d10e2 0x72c0ba8bd31cd2 0x3840178c13008a) (w 0x2084720417580c6 0x21c044823d1612 0x1c7c0ba8a510a6a 0x72c01780e11826)))))) (q (q (q (q (q (w 0x32cc3784175808a 0x72c25d862b0c02 0x3840178cc9008a 0x1ade2e38e648523) (w 0x72c1488c371cda 0xa46070802f1992 0x16dc3248b1f0bad 0x39a4419802310e2)) (q (w 0xdac206829117a6 0xbc664806302ea 0x121428f429181c2 0xe0c38b80730e7e) (w 0x3846648291070a 0x5d402281cb005e 0x390435b862e8523 0xe163038469010e))) (q (q (w 0xe142e781f101d1 0x3a63038469005e 0x9c40748d310e79 0x36cc52e813106ae) (w 0x29442a885530a6a 0xbc07081750522 0x432074c0450396 0x11fa086cbbb186e)) (q (w 0x397c1e58841153a 0x10746e08c790e0e 0x17e46fe8be30c1a 0x1cc00c84bf0986) (w 0xd8411c823f0362 0x181c08682dd184a 0x4ac08f8589081a 0x143a086cbbb0aae)))) (q (q (q (w 0x15ac43a877f01b2 0x181c01185b9189a 0x620bac86910e2 0x16840ba82dd1a4e) (w 0x155c08f812b021a 0x4362068bbb186e 0x38bc62582dd1b09 0xbc070871f021a)) (q (w 0x43607480450396 0x382431d8a1d18e1 0x21a443886070046 0x5d65dd8c37081a) (w 0x382a0f8cb2303f5 0x22744228ab11c12 0x394410a8725113e 0x1624206806317c6))) (q (q (w 0xd541b581751b62 0x4340748bbb0aae 0x18e01781cb008a 0x38220fdc74517d5) (w 0x1d1c5418dc70f72 0xdac19e840d0c1a 0x645f181fb1bfa 0x5d46d880630b42)) (q (w 0xd5408f836b008a 0x72c0748bbb0aae 0x2582031c02f021a 0x107406d843b0226) (w 0xc241c1807301f2 0x1bdc37888d3035a 0xd5403187170e7e 0x30dc2ab811f0256))))) (q (q (q (q (w 0x72c01780e11776 0x18e08680e9008a 0x39646e38ddd1c11 0x143c0f88aad035a) (w 0x23c59e8dfd0c1a 0x36c41c182710c0e 0x312c52e8bd506ae 0x29442a885531c5e)) (q (w 0x3a4086836b00c6 0xbc19e80e1081a 0x6a022c0450396 0x13cc08f87710572) (w 0x12d426186dc80c7 0x3a611a83c081b7 0x27f4501844b18dd 0x4365a3804481f3))) (q (q (w 0x5d638f841b0899 0x27f4501863901f1 0x263c0df897881f3 0x7c60a9892e8397) (w 0x1ca148c6070219 0xf92074c61301d2 0x175a1abc361051e 0x227c4228dfd17c6)) (q (w 0x383c3f7840d1a06 0x10041fe8021081a 0x130c30684011646 0xe162c484f30036) (w 0x38c41e0c41701d1 0xe1430684010de2 0xa442008063021a 0x13cc2ab812b023e)))) (q (q (q (w 0xf021c2c04507fe 0x6c3068021038e 0x47c08683850b42 0xffc27985570256) (w 0x18046f34385808a 0x18341e0c40d1c3a 0xffc2008063021a 0xff61c28291008a)) (q (w 0x1d1c1f489410e6d 0x231c036814b0c1a 0xff45fb85a318f6 0x13cc00f80e1070a) (w 0xffc2008063021a 0x231a086c291008a 0x155c08f86f106aa 0x4342a842918e3e))) (q (q (w 0x13cc1ff84010522 0x234a022c045003e 0xda2086c087116a 0x432148c2dd0472) (w 0x32a414887a505be 0xbc248841f0a92 0x284c20c804501c2 0x1e921c2c607021b)) (q (w 0x38401782911cd6 0xf8a1fec0450a92 0xff220bc3e90dee 0xff60228ca90832) (w 0x21f412488cf0781 0x84306860100da 0xff420f8c410b0e 0x11424880e11c2a))))))) (q (q (q (q (w 0x29121e0c385021a 0x4341e083fd8e9a 0x113630983648783 0xe7c4194235846a) (w 0x1fcc416802310e2 0x18346b58873006e 0xb5c14882df0832 0x1eaa01bc33d0f4a)) (q (w 0x3842a480370832 0xf040228ca9021a 0xde0868601070a 0x103401b860119b9) (w 0x4341c280450ab6 0x2c5c6798960806f 0x1eac00f80210802 0x15dc39f87190706))) (q (q (w 0x15141e0803710aa 0x9da01bc10d008a 0x21b2086c2bf0c26 0xb7c59388770b22) (w 0x152c14887a506ca 0x4321c2cca90c66 0x184c11e8c13038e 0x2240428e3c821b)) (q (w 0x38c416e82df01d2 0x4cc11c88dc838f 0x184c0e3836306c2 0x1244070802f0c16) (w 0x10640228ca90af2 0x1e9416f8e24838f 0xd921e0c5590522 0x11a414887a51966)))) (q (q (w 0xa4642f823d0a96 0x173c3d281331cc9 0x15dc65482910dda 0x10640178cf90523) (w 0x156c070840d038e 0x11320e3c0450aee 0x32a411e885f0a96 0x121672387c088ff)) (q (w 0x71c07080370eb5 0x1e9409988dc838f 0x32a423f86ed0b9e 0x71c20c802f19f2) (w 0x12442ad80e1081a 0x181c0e3c0450aee 0x8ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,92367500042293),(5,1342132618984276011),(7,15089733908562725355524),(8,1153060607526346949),(9,1153058409979240617),(10,855784545857093782),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,1080970574069645424),(18,1387139475112747028),(19,17716936713),(22,23891640325),(23,8707912661913830965434),(24,1148557009375445182),(25,9408897926320587399322),(26,117112149319766),(27,1062977620131143877),(28,11275534473),(32,106663500726409),(33,106663500767378),(34,1062977619929817285),(35,109414427410578),(37,1459212463857246274),(39,1400997),(45,14056689230934203318292),(47,15089778950057228369924),(48,139104127639741),(49,71335294344912241560207555),(50,10256777031044749778965),(51,13208364209366475989071),(52,1630372891680661546),(53,8670825501388973662362),(57,13691617436),(63,14942214005766452543494),(64,17047683198),(65,17114800360),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,1711436585125912645),(77,17047027771),(78,8781713157805590405283),(79,108206535583824275447799906),(80,131955422773452),(82,16712081592),(85,124259512279187),(88,1711436583985127484),(89,106663500767381),(92,106663500800151),(93,819738703185780789),(94,122609707712663),(102,15348186521916783648809),(104,10182981046451145187346),(108,85772108734610),(109,9445818463006825767088),(111,14021128846211247677481),(112,1062977619862528191),(116,8707782039930974535836),(117,1080980466922553431),(118,873787398823288983),(121,1878059875398467634),(122,86871620378770),(123,100066162573463),(124,74962256307174529263452228),(127,1468229560260214855),(128,1080991467609555080),(134,596758434229799109056313794728),(135,71333670855770826777927848),(141,12765570287405265018909),(143,990912328639266975),(144,10404224894390134603803),(156,208915598811227),(158,138552692940886),(160,128650444644438),(161,1657386792661917765),(168,76171477301774759427276868),(169,1153025970023932053),(175,139654083772511),(178,210015244001311),(179,1711436585461260333),(183,115463853326510728799469599),(186,626468994619286449688080244892),(196,93090424327064095132295193),(197,563016477834649641),(201,88521290514584),(203,195720317820963),(206,120960977641620),(207,126034132481866612198375459),(211,9372081025201866506308),(213,77682191579682167781089416),(215,16644317343),(217,68311208692245968312369315),(219,970634455442712516361921527832),(221,1612349146650714147),(222,1603350193733214249),(225,1541591888941272553707278082113540),(227,74962108728774971453251781),(228,11544076450),(229,116559507521573),(232,6288116485770747807882732737282089),(233,92367097372725),(238,10846928735012546469922),(239,10847144907794660253730),(240,855785096552505507),(248,9445854466511922700434),(251,819750800968704162),(252,1035923583082487970),(253,1148554810351902895),(254,1035927981531652258),(257,1765458338164301890),(264,70125372275003645008076965),(265,8597038522895112151190),(266,1080992568865448047),(275,69827377897575),(276,470968576149796767899684002923542193684484),(282,7527127368818780119194),(283,9408902456311715061933),(288,139104932946133),(293,572015983461122086),(297,1342130966160039973),(298,1148521271623344298),(300,345766766378175633423189305614794426171538),(301,139104932913336),(304,107605761603952953134563373),(319,1720444884227596335),(320,886454532439454422123831173156),(322,6369414459848786694579663816376346),(323,208915598368797),(325,1148544913472151727),(328,345766766418777594156623139270425375654075),(339,23575750718061234219982854),(340,1333096279584350225),(341,1369121227842879528),(342,1369155862660497452),(343,1369155862660481064),(348,1062978719843958959),(353,1080961229026328744),(362,873801144262352950),(386,136353670168696),(387,131407344656581),(399,819721656460541977),(408,16711606441),(416,17114800369),(417,9335110951675620638893),(419,10404369016175146000402),(421,16643694675),(422,70730278001253669399994554),(424,126039814934830801083924548),(427,77378263064863823443148975),(438,8523323606392395554974),(441,202317723713553),(442,71939757254709658328064167),(450,23204104106298306653866944680818444654575250391208),(458,4169446090902021226537),(463,2535581006037317224051904484605958),(480,4746633558828370731771210086326426),(481,140754200027325),(482,7600896323567142273179),(485,107603032057848774280364100),(487,628943059906972537671597826106),(504,229253677752355),(508,145655974592827369775372087065332959723524),(509,127006143865001),(510,139104932954331),(522,1612380484343308391),(523,9187527991886756577440),(527,116561924366530),(531,1468220762757849154),(532,1085496718316355754),(536,126457663250626),(544,3481963),(549,1607854893543809118),(550,918838790138970266),(551,16711999641),(552,572019282264440900),(557,102264782921786),(569,117112082432093),(571,990909030103998616),(572,486442641329258546),(575,72846488544449370397515973),(578,1117005968963780754),(591,1657386792527847503),(592,1603343596931948585),(598,9408956492909703970936),(599,1896077572711030825),(601,127557241962632),(614,1513271052884099148),(618,121510263562434),(629,119860995530845),(635,119860996235427),(637,37782916638932699019886618),(639,10920724722354997215240),(640,208915598319661),(641,140203907727543),(642,93090424367600340270727204),(652,1711436583984914485),(656,14020606488585171869788),(659,139648178307157),(663,14056842373115293614154),(668,20771418766623103065175181218470658098),(678,16711844025),(687,1711436585461309493),(689,13577366650333440614441),(691,71032583247640519895376044),(696,1711436583582269469),(697,8523224525002509721750),(716,139101912670395),(719,1720444882482815007),(722,17047478490),(724,345766766418765211733841908916364112134300),(726,209465488818238),(727,1085496718383702214),(728,4464382312605236477972),(734,15385007946422381330506),(737,9445818464107209818285),(738,279798931323641768027426439172),(746,50516668086735676796662677470999511064),(751,589329282504779927391449628818),(753,140754603065503),(755,1612349146919657510),(758,1607853793696243765),(772,16712081577),(777,13691756731),(778,178126521458757),(779,102816619372694),(780,71032583252144118314819770),(789,71032767728592055201939643),(798,8892389116999288766630),(800,228706942304350),(801,195720250826797),(802,136347965653087),(803,517250301749835605489713145393023891324932),(807,1062978718233223331),(808,927842140230459543),(814,139104127639708),(816,16980517077),(818,138554573168874),(819,71939757254703061325463722),(838,71939794188730202393526444),(855,1144046262788374758),(856,112161730027669),(861,13208377722364716572713),(865,1044943978355826841),(879,9445881516150992003248),(880,9335137998565172445353),(882,8634062630276407222431),(884,237501088940082),(898,3969705527225974520862308460256260747385946116),(910,628946084214071732561583390922),(917,107212853936277),(920,14020606462192799055964),(938,14351864145614343290884),(939,563016481458847800),(940,14499438098204019703812),(941,1148550411768807614),(942,14647012050793696116740),(943,9445872512798752178282),(944,14794631044877875544068),(945,1541626553982344917482255098626052),(946,229256563884124),(947,71939757254721205549359317),(948,19932323896),(949,3547433),(950,1044962122310475815),(951,1148547112294277310),(953,3252489),(954,14315015698961427202052),(955,1153025970560802971),(956,14610163604140780027908),(958,14942204997467551956996),(959,17114800281),(960,14351918195407746891782),(961,3416427),(962,14610172612439680614406),(963,233103042428978),(964,231453774987314),(965,1148547113099509926),(966,235302065684530),(967,16912449657),(968,15532644931812305838116),(969,3252501),(971,3252503),(972,136355146301539),(973,139104932921528),(974,1342104577746755623),(975,13171470721219056558121),(977,77380439929292655125037225),(978,855786745484386458),(979,17047388286),(980,3514715),(982,3186983),(983,1873557925038669862),(984,3252519),(986,3449129),(987,8781695141208057561246),(988,209464213651524),(989,3186987),(990,126457663250629),(992,9150512897751291936888),(999,1080992568865316916),(1000,3449141),(1001,2089303612203088261587729672962052),(1002,3547445),(1003,37782326334113491792052260),(1005,1148557009912447198),(1007,3547447),(1008,3383611),(1009,3416379),(1010,16643710983),(1011,1603407919570575428),(1012,4685914397519326462002),(1014,1720444883825385534),(1018,3383643),(1020,3219781),(1021,3252549),(1023,990912328840634522),(1024,209463542431794),(1025,3252551),(1026,8855310942778535420013),(1027,3187019),(1028,3219787),(1029,819548647207832387062027304964),(1030,3318091),(1032,3416411),(1033,628949711139081997844359790750),(1035,140204444467390),(1036,229254751731762),(1037,9335011874682304741522),(1038,3449173),(1040,140204444467387),(1042,10403119255),(1043,69288544848913866048026034659427221508),(1044,927843789497942074),(1046,873790697559441448),(1047,129206710583459),(1048,1153061708111863998),(1049,1035934577795940454),(1053,34156139324222143325405216),(1054,3514721),(1055,873787398353469464),(1057,544994935116832809),(1058,3449189),(1059,3481957),(1061,1062978720179380399),(1063,626472924255425520687281299624),(1064,233653603721286),(1066,139103053766828),(1067,828755250907390100),(1069,11437373172956055117849),(1070,106663500726324),(1071,8707921672961711890605),(1075,113261375897652),(1076,1053948976305422442),(1077,227055728476210),(1079,1116999371088609400),(1081,873798394140835894),(1082,954869784503271508),(1083,106663500726358),(1087,139100771770522),(1089,230905831325756),(1090,1878054926186668087),(1091,37782916625420250870333460),(1092,1071985919098699949),(1094,1711436583582261301),(1095,16711999672),(1099,1751954682080706564),(1100,210563725279268),(1101,117112082825373),(1105,3137883),(1106,762637562979131818253392166948),(1108,11363757331797856657449),(1110,1117009268840874130),(1111,7748737179928536990979777603788882),(1113,36573806351875683616464937),(1115,9408830389920510591135),(1116,544968543952085028),(1117,121506840690840),(1118,6789181034780524052616),(1119,990912328840544404),(1121,559611164336586053228418064542),(1125,4685954936513512489010),(1127,995399983804268701),(1129,1144036913919049874),(1131,103915862737067),(1133,981897982089142466),(1135,1139541013624758459),(1137,1720444884026613847),(1139,76171182144862937689981130),(1140,8781690634857503539346),(1142,138549740404773),(1143,7600842277073078861864),(1144,8781708649255677542556),(1145,8781690615065019236521),(1146,16980517083),(1147,12175256455500821782597),(1148,72544035516921254400467002),(1149,4612194957624632320041),(1151,2031668),(1153,2031768),(1155,76171182144862936817508547),(1157,16980213949),(1159,106663500726393),(1161,1245305),(1163,8781713157805590323373),(1165,1080993118420090992),(1167,139104396091548),(1169,819753550150434983),(1171,1071986469458256035),(1173,210015244214303),(1177,11363464597822077575204),(1179,1720571878760570927),(1181,8560095491302897246344),(1183,11437553315291949621270),(1185,11437233557519181594646),(1187,1153060609002741948),(1189,120960574963907),(1191,5152326305558704736201331098402869),(1193,140754603065531),(1195,1711436585125765173),(1200,1736856),(1287,132507057873052),(1289,2031828),(1290,1040438728588681385),(1291,6752269527285920612488),(1292,1071986469458452675),(1293,1148548761762881719),(1294,3121509),(1295,1071983720075411625),(1296,14462598659850004201478),(1297,139103053717676),(1298,3456755715068729765043245875887660757487321092),(1299,1720444884026351671),(1300,9408897944465281007823),(1301,3383607),(1302,1139515171880190122),(1303,140203907727547),(1304,113261375897686),(1305,1040455773703495846),(1306,1062978719374139562),(1307,5192928280801351725911869157114012),(1308,188181697009966716149051817988),(1309,14499483139698522718212),(1310,1582216129875072045039775274549252),(1311,71939757254703061325463715),(1312,4686036005156035461207),(1313,72846562340430663319314588),(1315,9445588753034933297321),(1316,129208120131762),(1317,93695551328666912121307177),(1318,289955470839420486377574735271989545828377),(1319,207265190395972),(1320,999920078253678739),(1321,3481959),(1322,2941239),(1323,140754468823260),(1324,544997684500004920),(1325,1148557009375445199),(1327,140754468577483),(1328,1148554810352320734),(1329,131404995747998),(1330,3383659),(1331,3121515),(1332,1630371791967707210),(1333,1148549312122773662),(1334,1630365194897940522),(1335,1071985917487964323),(1336,100617260621977),(1337,2711877),(1338,1342104578082299938),(1339,1769969080590188548),(1340,195720318345252),(1341,3383655),(1342,255045269358160792482652389396),(1343,11363757331797856657444),(1344,139654889177183),(1345,17181909175),(1346,1387139475112869893),(1347,113261375971486),(1348,140204713017564),(1349,8117526774614708166811),(1350,140754468823259),(1351,139104932921527),(1352,1116992771199557683),(1353,195719982514212),(1354,14020480361403232469045),(1355,208915598630972),(1356,9445872498505571590354),(1357,24093073464),(1358,3383679),(1359,13171245517045613633572),(1360,16980582584),(1361,4464364296557258113044),(1362,140754468823253),(1363,1153060608599883932),(1364,210015244574799),(1365,7600954881358488158366),(1367,927837191354384408),(1368,3416445),(1369,999920078253891738),(1370,8670969634171383308442),(1371,927841590474686518),(1372,3481897),(1373,4685981960860928294960),(1374,102816686727318),(1375,1720444884227965007),(1376,1603350194404778020),(1377,9298140914980463673540),(1378,1153058408434974774),(1379,1085498917339250839),(1380,563016480049299512),(1381,572023680512278584),(1382,572023680512016440),(1383,3449209),(1384,120960574963917),(1385,2040049),(1386,38387453335714659312222246),(1387,16712007849),(1388,140754603065519),(1389,3416421),(1390,3416373),(1391,579423343010606505986220114079),(1392,1076489519061254295),(1393,1148520721666203814),(1394,140754200436967),(1395,113262516822174),(1396,1153061707843354831),(1397,210015244443710),(1399,1612358493171146790),(1400,129206710624419),(1401,196819494158374),(1402,196819964190790),(1403,1612358493171146822),(1404,140754603008175),(1405,23891599365),(1406,226505972547620),(1407,140203706269883),(1408,8855256880340144021558),(1409,1720444883556876367),(1410,208915598811228),(1411,572015983461064742),(1412,71939794188723605458084010),(1413,1558296054712688666),(1414,983045),(1415,11585118262331840045082),(1416,210019539738711),(1417,193137688850243785514731831302),(1418,495455339551440964),(1420,1148554810352296158),(1421,230905831325788),(1422,17181909145),(1424,2031623),(1425,124258908332215),(1426,92367500337192),(1428,1720444882482847799),(1429,28455149624),(1430,140754602934455),(1431,140754468700317),(1432,55617081735402543207702664),(1433,139104932954299),(1434,140754602934471),(1435,855784546461098150),(1436,8781695141208057569443),(1437,140754602934431),(1439,15347943297296510533668),(1440,8781695141208057569449),(1441,208915598762076),(1442,991249),(1443,16644612291),(1444,208915598762044),(1445,208915598770261),(1446,117571246064808974679588868),(1447,1612358492768493606),(1448,140203907702971),(1449,574474002033256276653447127206),(1450,990909030104277149),(1451,1035896640953155644),(1452,210015244632151),(1453,1720444884228071511),(1454,1612358492768493638),(1455,226506643882020),(1456,8634112169872106864802),(1457,1148557009375559868),(1458,579423041849166354041907200154),(1459,14647124667723489001476),(1460,486442641329111076),(1461,8781690634857772146851),(1462,140754468700347),(1463,140754602934383),(1464,8080624266071344644251),(1465,1720444884228071518),(1466,4612194985665668808784),(1467,130306960498860),(1468,1878060973500547109),(1469,114362363740231),(1470,1603338096756564009),(1471,69520023853916902279889046),(1472,886441843551989962457528729658),(1473,128658297348243),(1474,1860040527677153333),(1475,1612349146650828835),(1476,1139543212782231701),(1477,1071986469458731210),(1478,3449191),(1479,3137895),(1480,3449143),(1481,3137847),(1482,13208364209366475661353),(1483,7010591510958326489251),(1484,195728975347780),(1485,72241988714110318246510746),(1486,2924855),(1487,1603340847884443689),(1488,15435874389),(1489,846779546565230746),(1490,1612350796187099206),(1491,1032506375811975522780799451172),(1492,12765845008632473411666),(1493,16712007863),(1494,1630365194897940554),(1495,563016481123303480),(1496,209465488818270),(1497,4686036005156035477596),(1498,210564866080828),(1499,10805797016),(1500,71335294326897291684176051),(1501,128657827389637),(1502,124259512524978),(1503,7010609521507941220505),(1504,1711436584052023349),(1505,139104865722587),(1506,195726291075170),(1507,70730351788226115544768659),(1508,1711436585461702748),(1509,140204712902839),(1510,990909030103982227),(1511,3481969),(1512,8781695141208057520291),(1514,128656686538949),(1515,9445818464107210014889),(1516,38387564200847579428872242),(1517,16712081639),(1518,17114800312),(1519,1153061708111864030),(1520,32644797429120939409686569),(1521,15705358435),(1522,12684927138),(1523,12483739699),(1524,1044961571347480712),(1526,9408668240539762811033),(1527,1040435979809480854),(1528,1157529020365422758),(1529,107605761446326966176481300),(1530,6789221562228831101064),(1532,14093884491595489140783),(1533,131957302050973),(1534,140754199847065),(1535,8523251547150365376681),(1536,107606351922296704683245572),(1537,3121521),(1538,4612194985665668710460),(1539,196819964190758),(1540,981901272838471763),(1541,64383048328715367900954771),(1542,14228463700),(1543,140754199969961),(1544,16711614633),(1545,1058450378654703779),(1546,8670825501939333439642),(1547,1720444883825385566),(1548,1720444883825385563),(1549,8560118009301033877541),(1550,11437233557518980358191),(1551,210564866211900),(1552,208915598770267),(1553,828755250907390102),(1554,855787295844130979),(1555,119855156797526),(1556,140754468831419),(1557,1148544912465404070),(1558,242662544862056434120058617881),(1559,1711436585461702747),(1560,1711436585461702716),(1561,10403119253),(1562,32644797429120389653872681),(1563,990912328102273171),(1564,210015244181535),(1565,11437481256048577101871),(1566,1053958869426716765),(1567,208915598319645),(1569,7010591510958125162646),(1570,1711436585461702741),(1571,121508518387863),(1572,136904701313193),(1574,563012082405703748),(1575,9445818463007429746864),(1576,1765472632016846924),(1577,1153060609002922172),(1578,122608030015637),(1579,1022421581300048022),(1580,93094003481842737564024886),(1581,9150639029325103300719),(1582,1071984270166769859),(1583,76775645036653097337471014),(1584,959381083128357000),(1585,959381083598143624),(1586,122605748281490),(1587,129206912049330),(1588,208915598639181),(1589,1720444882952609847),(1590,131957099831405),(1591,195720318378052),(1593,626468390267088644108977742010),(1594,1711487719396319340),(1595,195721459228708),(1598,109411956125732189210689610),(1599,139652204838995),(1600,126458804101314),(1601,206716306628649),(1602,8338932739496235008195),(1603,544994935116955704),(1604,8080520683831013228691),(1605,126459072594119),(1606,1058467972988494019),(1607,1040435979809603753),(1608,569483248557709473859642834972),(1610,122606352302232),(1611,1144034160576274525),(1612,1720444884227645487),(1613,1053942376752324662),(1614,124259512377522),(1615,11275280424),(1616,69520245219352135603650710),(1617,127558315794568),(1618,1117012562744901725),(1619,8781713157803979694253),(1620,121510733455532),(1621,17047437407),(1622,100066833408057),(1623,206720401211513),(1624,136904768413849),(1626,14630510644),(1627,15435849814),(1628,9150409311109021220904),(1629,126458065084500),(1630,14630469717),(1631,12064467880474358890500),(1632,1153060609002922204),(1633,210563054059570),(1634,38387010757986372278476850),(1635,1153058409979633848),(1637,8560118009301235474568),(1639,17046134825),(1640,8523309097),(1641,959382182505414802),(1642,696372),(1643,12482945082),(1644,14228602938),(1645,37726237701609613682603340368872850858710633857028),(1647,16913170556),(1648,1878054926186668085),(1649,995415378645057725),(1650,15975159621799385645094),(1651,8781690634858308944030),(1652,1035941175671111782),(1653,102266125508775),(1654,17181909223),(1655,1703910586891928834940339568640004),(1656,38365611197765780921311502653806152128594427559940),(1658,11275329595),(1659,21103076649220553042591711637287256068),(1661,12212086874558538317828),(1662,131405465313438),(1663,13208440772759499759657),(1664,8892159402627806052505),(1665,14094393464882962882654),(1666,1878054926790713394),(1667,1878059874593038386),(1668,527425929805655214529775550500),(1669,1032506375811975522780799451177),(1670,8560118009301034107033),(1671,574474002033287802400930152614),(1672,1135020367473262716),(1673,8855513644349823500479),(1674,1153061708111528111),(1675,1153061708111790287),(1676,1153061708111470767),(1677,881506398395621404264207106084),(1678,1076482920313839767),(1679,139654620758101),(1680,4169446102448839639090),(1681,9298158932677642305733),(1682,16107839691),(1684,139102919499924),(1685,8560118005444689322021),(1686,1153060607526346938),(1687,113811936993429),(1689,195720318345284),(1690,102265051635863),(1691,14020606486386148614246),(1692,990912328840593594),(1693,1135028616360984749),(1694,202317723713613),(1695,1603340845535633449),(1696,124258908332179),(1697,67103463608383188885553298),(1698,114857324944418279246512187),(1699,837761893560393765),(1700,9445737372922416595103),(1701,140754468692125),(1702,4612172461069388365874),(1703,37782916801080429829070898),(1704,1053963822665654466),(1705,589330793994154389098380648603),(1706,4605276765550311644441555680910001317462802438),(1707,1630414673927848043),(1708,4686036005155968368732),(1709,38387453497865138430525490),(1710,15704285270),(1711,1080933737946734644),(1712,139650460352564),(1713,1873567271356948535),(1714,1153061708514443471),(1715,6789221567176767684761),(1716,1148544913472209071),(1718,7637866384454172639403),(1719,119860459299015),(1720,139104932946139),(1721,71939794188730202729169068),(1722,71335294344902343740719266),(1723,8080633286467893411994),(1724,210563859537958),(1725,1076460377775333538),(1726,9335124487216131555484),(1727,106664910282911),(1728,132506654990502),(1731,842274297670418598),(1732,1148547113099706558),(1733,8634067138824910708890),(1734,9408879925118163730598),(1735,77380587503253490937290928),(1736,8892371076208338976904),(1737,118477608298068373619736582),(1738,544996034964029478),(1739,138552223965370),(1740,139654621462654),(1741,12215083159),(1742,842270998262964375),(1743,136353669906457),(1744,614090803668675516791635722308),(1745,67103500542399335240056991),(1746,1603413424443408452),(1747,9298212981914779746415),(1748,76776087785534663959494724),(1749,16107864176),(1750,139104060407995),(1751,1144050657277575288),(1754,8707709974640019710116),(1755,127007687401635),(1756,9298212947829717934188),(1757,9150666053124642177132),(1758,76776087758510867172016166),(1759,1607854893543809111),(1761,126452360855647),(1762,628949711139081984648474779706),(1764,138548666662999),(1765,72240918636317558076326038),(1766,594281947732801505153084284996),(1767,4612231012812748922921),(1768,761192459732680840),(1769,76171477301772560404021316),(1770,71333560125763489681965218),(1771,139104060408012),(1772,131955623329875),(1773,8781690634858577576099),(1774,1716000116324532292),(1775,9372081032906099441784),(1776,1144052856300830844),(1777,102265185853589),(1778,8855274894738653503546),(1779,9372026979811341959293),(1780,9372081028507381481640),(1782,8117553796212875280533),(1783,990912328102305951),(1784,16712081591),(1785,70730278001253668527489173),(1786,1058450378587398298),(1787,1144030866068275352),(1788,1148531167496462499),(1789,15385080012813586153514),(1790,138554573144173),(1791,1144014369366941753),(1792,139648178307193),(1793,4464621031424040296501),(1794,628946084140046008304842342453),(1795,990912328840503455),(1796,1711499815500619836),(1798,72543150109230114912059504),(1800,114857251139427585899315320),(1801,16980582553),(1803,11438116332871779057726),(1804,102265856147493),(1805,16980582583),(1807,1144030866068275284),(1808,120410684907682),(1809,9408830389920309264546),(1810,1053953926456688786),(1811,614090803668639458854739361818),(1812,16912679036),(1813,1693493114512523390),(1814,67405731997299143102152851),(1815,579423041886100376784526074018),(1817,7748456754362283360403),(1818,8191345281055881379998),(1819,7600932352364429688953),(1820,68310876628332994337489059),(1821,12214804534),(1822,74961001748459373261471890),(1823,8781713157804248031390),(1825,94905288791508336031121434),(1826,927848187544453241),(1827,113261375897721),(1828,9408902456310104449197),(1829,14020642457454377795643),(1830,76171477301772564833435716),(1831,7600932352364161155193),(1833,139654620708959),(1834,13577366650333441122352),(1835,14020561392660279771195),(1836,7010587004609114611861),(1837,9445881484260389650584),(1838,9445881485361377714332),(1839,1135039061720694877),(1840,108205576227017358863777844),(1841,8523251547150365376687),(1842,76776087785532469634416786),(1843,4169446090902155468841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2300147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a4148823d1469 0x7bc13682a28523 0x8e44098dc506c2 0x39942628d0305ba) (w 0x4cc2a58131113a 0xd4421c84190c1a 0x1abc5f183c1034e 0x384206833d0522)) (q (w 0x15dc65484ed0ab6 0xdc022843308fe 0x10640174291838e 0x3840e388170522) (w 0x75c4d141c7806e 0x75c2f3429192f2 0x25ec4ec89db134a 0x13cc01b8d2286a3))) (q (q (w 0x107e0228491083e 0x2df44cd4439838e 0x284a23fc9f5130a 0x71e21c83fd038e) (w 0x71a1c2c23d0709 0x1d946d444398bfa 0x18146578dcd10f6 0x217c0d38dfd02a2)) (q (w 0x172c6d041a79646 0x69c37684010b8e 0x10342ac81330872 0xdc0228ca90ab6) (w 0x69e20f84ed038e 0xf0430286ed0709 0x69c1ff854b0f4a 0x38420f84ed1952)))) (q (q (q (w 0x69e02281c7006e 0xbc27984191a45 0x1145e18037034e 0x6c0988558834f) (w 0x4c4242438589e6 0xe1426a84ed0ab2 0xba1e0c491178e 0x35a402283c1168e)) (q (w 0x362439e83070d56 0x3840e38037034e 0x27f2017c1c70c02 0x22ca01bc9f516ba) (w 0x20cc437882d063a 0x1ca022c85d10e6 0x1c469d40e18b86 0xc76232801a834f))) (q (q (w 0xab21e0c4650111 0x32a2200c7810f8a 0x1a4c316441f8f4a 0x5c3e0443988d2) (w 0x13b4654850a890b 0x5742438586896b 0x1e941b185591952 0x154228fc13314a2)) (q (w 0x281229ac55b0892 0x1ca2a2c9ff174a 0x154c2a8812b08be 0xb7c644458789e6) (w 0x1abe09880188bcf 0x1ade1da83b30031 0x388a36ec5a11ac9 0x38b452843c18782))))) (q (q (q (q (w 0x1dc66548ab28ecb 0xd823bdc2d71745 0x26c23d5c37d04d2 0x91445647c18632) (w 0x1bbc27984ed06ce 0x1123f7cc370aae 0xd9c2f3838d05ba 0x1fbc312846b089a)) (q (w 0x184c3bd47ef8c26 0xc8c193895a8fe7 0xdc41648344902f 0x263c18c89a29067) (w 0x21945c68b5c90bb 0x179224fc49f0952 0x3ac4ee486d8b82 0x10e077804281d7))) (q (q (w 0x1542438c4411141 0x2ac45a1855b1aae 0x6fc63b48738f06 0x25fc6e7899490fb) (w 0x5c46678b12914f 0x209a456c7ed0952 0x1e447b482785ce 0x1fdc3fe880700be)) (q (w 0x11f412e81490c2a 0x2bec5a18b4914d2 0x2ac43c183cb18ee 0x210c4c843cb95b6) (w 0x2d74392851712f6 0x18fc1e5884d113a 0x13e45f185310d02 0x9a1e5cbe3114e)))) (q (q (q (w 0x1dcc156820d0a5a 0x30fc3be87790f96 0x195446889450d72 0x21ec55888430ca6) (w 0x22045298ab90502 0x8360df83230dea 0x2602140c52313b5 0xf2c4f88997041a)) (q (w 0x2d72106cbe31426 0x75c5298a9d115a 0x3654440887903aa 0x267419186f51596) (w 0x27dc4ff89871b4e 0x836106891912a2 0x832156c02f0a15 0x33ec47b420d91ea))) (q (q (w 0x11f412e81490946 0x31dc3f38b4914d2 0x2ac444f88451ab2 0x526392889d0f06) (w 0x175a12ec4a511ed 0x71a1e5c4130ca6 0x31a223ec40d1732 0xde42b845178ada)) (q (w 0x24a419182a88a5b 0xfc01e85e88ae3 0x194c0488d328fcf 0x1ca048cab115b6) (w 0x1a2c60348a7847a 0x4ac45341d583aa 0x382453c36306c2 0xa1c67b40e1941e)))))) (q (q (q (q (q (w 0x2c0c67b8728915b 0x24454e81bd050e 0x21ec43c8adb1562 0x22d62a583669167) (w 0x23ba463c49d0bc9 0x22d431848dd802e 0x43a45acca9047a 0x32a445a810d057e)) (q (w 0x249c6ea410f8c26 0x43c2b382bf047a 0xb5245ac6130b12 0xe3445382d71772) (w 0x22d43378727172a 0x1c1216ac5890c26 0x15c44c681bd187e 0x2ac4393809b1bc2))) (q (q (w 0x21ec56d8afb1572 0x16dc4408a530fce 0x1fc4456839c8e0b 0x5c6254817100fe) (w 0x2440b885911271 0x17945ca8a81037a 0x75416a87050e46 0x2ac45298afb0fce)) (q (w 0x284c43d888115b6 0xf920b8c5b7041a 0x1b3c3688727071a 0x358430988b50cde) (w 0x5c437a83130646 0x23fa0b8c20d1426 0x2b3c16ac6f50646 0x5c65928171113e)))) (q (q (q (w 0x32a43b886b10a1d 0x162427681710cb6 0x125a0b8c20d1426 0x118c269841d0aea) (w 0x5c46e1439d8cb2 0x5c61068a13073a 0x17563e587730ba9 0x234a22dc8b308b5)) (q (w 0xb7c2b3862d08d6 0x43c0868c130dda 0x4361ce8613114e 0x3ec3be85d50ef1) (w 0x2440de845b187e 0x2b6c57d8ab91562 0x7542db87e710f6 0x3784191888114a6))) (q (q (w 0xe340868e19131a 0x15c439287290cde 0x220443c8ab9153a 0x5c416a809b0d72) (w 0x432048c20d1426 0x1c94394866f071a 0xe8416b88a6821b 0x43444f8acf195e)) (q (w 0x24404d89770c26 0x834509839d02e2 0x21e454e810c8123 0x26544dd83230dea) (w 0x284c048897f0136 0x1fba048c171041a 0x43e095837f0ef6 0x43c4c6884312ed))))) (q (q (q (q (w 0x26c65486370b6e 0x5c408789ba82e3 0x196c5078ca90136 0x834509839d0122) (w 0x15dc32b82ac8123 0x83450984ed0122 0x5c665485668123 0xf2c106ca1d1695)) (q (w 0xe9424242d58ca6 0x195410643cb8746 0x244729420d837a 0x147e16f851e88b7) (w 0x13340b2c1650b65 0xb7451f44cd9442 0xe844d745718b9e 0x1e2416282c7114e))) (q (q (w 0x17c3fe804b07ea 0x11fc0de8c3f01be 0x227c44e88451562 0x253446c8613021a) (w 0x13e450489f50b6e 0x266c5098e53073a 0x2446d78091130a 0x1c945c78036821b)) (q (w 0x1a044a688d90292 0x14c432289f513fa 0x244504810d006f 0x13b42bb850a821b) (w 0xbc0868a130293 0x2e340ea8a20821b 0xb5410688911476 0x27442c985951696)))) (q (q (q (w 0x245446c85890ee2 0x4ec31b85b7129a 0x58c2d9439d8256 0x75458184cc82c7) (w 0x2e3454e883d102a 0x224444588951476 0x2d2c2b582d5041a 0x253448a88d913a2)) (q (w 0xe7409d86370b6e 0xb564fa89851412 0x196416a8ca9021d 0x43435c865b141e) (w 0x24450480370122 0x266a01bc0911b5e 0x1c9444f8845173e 0x195c4fe868108b6))) (q (q (w 0x26140868637006e 0x9da01bc09113ea 0xda048c1c50476 0x13b428540378c16) (w 0x6434a8e3e821b 0x1dd2087c5cf0872 0x224237423b8a02 0x190c50e850085ab)) (q (w 0x10e60dc8284873b 0xb5c1d08613114d 0x11fe16c8b9688b7 0x13364db82c91321) (w 0x4322d9cb831a81 0x346c40c45d598e6 0x329a368cadb15ba 0x22fa382ca0f0d2a))))))) (q (q (q (q (q (q (w 0x247c5c4814f1b16 0x15dc4a38cc10e2e 0x15445b885548e47 0x1f9e164886a8aab) (w 0xc5467f86d11099 0x1fbe16385b7037e 0x35221e5c3cb06c5 0x12ec1e547f1830a)) (q (w 0xd9a1e5c12b0aae 0xb740d9481585ba 0xde01b80808367 0x278241ec0a901a1) (w 0x274a453c9dd044e 0x862456c9cf044e 0x148c4ec48b3809e 0x22d429188a6916b))) (q (q (w 0x20604080371bbe 0x209e55888270e11 0x1d92469c88902e1 0xa6411e83a51952) (w 0xb7c09985e706c6 0x179e050843e8533 0x2023b2c5771b3d 0x11f404f492f9786)) (q (w 0x1af426385b70cee 0x9c41368218813f 0x2e345e7809e84db 0x27e44f88a1108a) (w 0x3aa4a0cb8d169d 0x35c07549478aee 0x1c7c32e8191022e 0x3ae19a804d128e)))) (q (q (q (w 0x1c5c6f683dd10ad 0x125c267871d0dd6 0x1842bd8463005e 0xcd407583811216) (w 0x1cc1c687aa81d7 0xb7454e87ed038e 0x37cc23e82591082 0x142c06b841d0832)) (q (w 0x13b42bb8bcd0a1e 0x27ec2db8529139e 0xdc307808101d6 0x71e099808881d7) (w 0x966497871f0101 0x64408b80d71425 0xcd402682590cba 0x96601b860f0102))) (q (q (w 0x133c38e86eb0b51 0x15ec231802f092e 0x242c1c3838900c2 0xdc04082590702) (w 0x24bc0868a1284b3 0x105410c4389805e 0x210415d827314f6 0x43420e847d0cd2)) (q (w 0xcd4026892f1426 0x3ac12c83890b6e 0x3ae45a80370c1e 0x1c9212ccce10c81) (w 0x280c33b804d013e 0x18dc01b860f0c8a 0x27e07589f50712 0x3ae14b81a903f9))))) (q (q (q (q (w 0x349405084b70c59 0x11f604f8912882b 0x37b2182c09f060a 0x22fc6d68dd708c6) (w 0xc1424bc4ed0aee 0x1c6a182c081005e 0x11ac40d45a991be 0xa641e5855705ba)) (q (w 0x13b42be85670256 0x29e469e87628533 0x227c4508845179e 0x96439284e509c6) (w 0xa644e0864513be 0x4ec030852b13a2 0xc1431b865d0cbe 0x253448a88d90102))) (q (q (w 0x16dc04f896d1336 0x27d401b8a030cee 0x20343e5406188fa 0x32fc213429991ee) (w 0x2eb42248556860b 0x227445f87831866 0x191407c8c17081a 0x1d9429589d109da)) (q (w 0x25b433b806113fa 0x27c23e89f51406 0x3664030c081006e 0x27e040802f092e) (w 0x19ec603827d0d7d 0x67207cca53179e 0x2754700827d81ae 0x27c32e857d0a52)))) (q (q (q (w 0x27e0308a0b0102 0x19a416b83a10f55 0x10342498df31c0a 0xe24276819d0a16) (w 0x347c4ea8577133e 0x1845058081013e 0x118c51b4037806e 0xec42d1873a80c3)) (q (w 0x18603080728103 0xda022c0170089 0x11ac031409f96a2 0x1a4439a40638b9a) (w 0x1bc03880608713 0xf2e05a851080c3 0x112213cde3117d 0x1cec1c683af0c32))) (q (q (w 0x38da022c081165a 0x151c3b38e490b9a 0x38430584d1008a 0x20408785791952) (w 0xdc3a480610d22 0x219c0c588ee808b 0x2b62030c0171052 0x18468840e18e92)) (q (w 0x114514860b01c2 0x204509866109da 0x27c01b86910e92 0xee42b88086808b) (w 0x27e19a83ea80c3 0x391c1d78737006d 0xdc04087350b42 0xdc34880450da6)))))) (q (q (q (q (q (w 0xf1400d8b64808b 0x43e61e89fe81c3 0x107a23ec1bf1249 0xc8c454441f8a92) (w 0x1160228280892f 0xa062768b6f10e5 0x159e3a4869f15b1 0x16842d18e47006e)) (q (w 0xdc3a480450502 0xdc3a487230f1e 0x168c34f8e46808b 0x32bc59685030dba) (w 0xdc022887b0e92 0x1212022ca130c16 0x1a7c39b42818dba 0x30d2320c75b095a))) (q (q (w 0xa02369c2cf06e2 0x1d2402283b1075e 0xdc3a48641006e 0x11a44694045808a) (w 0x190616f841e8503 0x1562213c4271565 0x13d428f471d890e 0x1cea28fc3bb010a)) (q (w 0x14423adc69f075e 0x14423b1c4ed005e 0x1d8c13982190876 0x1cf41d683cd03fa) (w 0x378c09a801d0576 0x28a42ac85791952 0x23c046860f09da 0x1d8e23480370d4e)))) (q (q (q (w 0x28a2398cb050e61 0x173c1238765834e 0x23c31686310dd6 0x1d8c23480370d4e) (w 0x12542aa47ab808a 0x1bac3b247cb80de 0x1eac3e588e70cda 0xdc35384690ec6)) (q (w 0x14323b1c08d008a 0x359c489450d9bc6 0xeb43b2c3cd07a6 0x244a3e5c08d0f57) (w 0x13043f6c43f009a 0xdc3e5873d096e 0x1d8c332802f0c1e 0x1345bd4763808a))) (q (q (w 0x1eae1d887aa8f97 0x99c21f8a350861 0x45c1f1850904ea 0x244c19a804d031e) (w 0x32a42ba82bb0142 0x206e39e86a91c8e 0x206c45b86210559 0x13b439e86a91c8e)) (q (w 0x20a615d83e29037 0x183c3b187ab1035 0x34423d5c037008a 0x1cf240dc3af0762) (w 0xc6471d48a982fa 0x234e1d7873c916f 0x13b42bc857501c2 0x14362868ab291df))))) (q (q (q (q (w 0x13b43b1803711de 0x1143d58665005e 0x23bc1d8873c91df 0x1f2c2f248ef806e) (w 0x22445c688b51226 0x156c2ba87070142 0x19940178dfd17c6 0x19bc359808b0a1a)) (q (w 0x13b43b1860f11de 0x1143d58665005e 0x22144d6450d8f1e 0x6440247639bb2) (w 0x1434509478f802e 0x5dc0c081148a1b 0x199401787ec8f57 0x1fb635384b70982))) (q (q (w 0x183c3f683b11c8d 0x143439c87350542 0x1cf2286c037008a 0x11a444447ed875a) (w 0x22162df8c7c900b 0xf8a477ca951321 0x22c359426d84da 0x19746a9492f811a)) (q (w 0x32342a8812708c6 0x13b42bb85531c6a 0x34b450949479426 0x143401b89fb8e86) (w 0x119409a85588a1b 0xaaa09ac08d003e 0x126c11582998532 0x284625e846e8457)))) (q (q (q (w 0x28de02584cb0d89 0x3c3e487fd0556 0x277c1a584e50eba 0x236407c878907ea) (w 0x16dc30781ff122a 0x7041648893179e 0x2114560899b0372 0x19242ad87071122)) (q (w 0x28244fa80451406 0x1144e0855b1ba6 0xe3439e434b8a1a 0x19244e0803709f6) (w 0x14340228a031412 0x13ee2b58d4e87eb 0x26bc16783f51335 0xd2c2a981190fda))) (q (q (w 0xd2e28689c1006e 0xfd61d783b10909 0xeb44d782cf09f5 0x13b439e89d113be) (w 0x2824324834b147f 0x1144e08a03006e 0x251c28689f50b6e 0x29b412b822a8697)) (q (w 0x21142208ac1110a 0x2f2423d88911126 0x1afc35e8a0902a2 0x280c4fe86710c72) (w 0x11044498e1082a3 0x156c2a8844914d2 0x14c4439886302a2 0x27f433889c103fe)))))))) (q (q (q (q (q (q (q (w 0x28fc115ca091406 0x27044fa85b71412 0x27ec50189fd0c72 0x11430780370696) (w 0x35fc109434b8a1a 0x179427287d28427 0x277c6a6847b81f2 0x27d42db894d11b2)) (q (w 0x1c1c4488b8d1126 0x58416481b90c92 0x27d444888451582 0x11450186490e0e) (w 0x1214337855b1336 0xd2c01b86a70d52 0x1f4e2868a091382 0x224c5c6847b0f11))) (q (q (w 0x2441b587091122 0x277c4d782bb059e 0x21bc1098073032a 0x49c0bd84630c42) (w 0x32342a98551025e 0x236450486490fa6 0x183c4e08a03129a 0x19bc4fa85b7008a)) (q (w 0x1aa424283b102c2 0xdc286834b0d4e 0x84e3a18738832b 0x277c27d82c91335) (w 0x65432484ed13a2 0x12141d882131412 0x280c01b86a70d52 0x27d42db80451382)))) (q (q (q (w 0xa620cac34b0a1a 0x29e435f888504ae 0x216421280f90826 0x1e1c23c884110c2) (w 0x136443587891a42 0x26bc4e889df059e 0x14c43a18bcb1a5a 0x16dc30781ff006e)) (q (w 0x27041a5866f13ea 0x280c0ca89fd0c72 0x542109c50d008a 0x27f45018bc91806) (w 0x13b44e8856b1412 0x6541098a090456 0x114298860f03fe 0x54628689c113ea))) (q (q (w 0x6562a88c470ab1 0x202109c3151335 0x15dc54c4081925e 0x181c0a8422b89da) (w 0xd2e3a38b2c8533 0x260c4d687630199 0x1cd4353881a819b 0x271223dc7470e72)) (q (w 0x64706450d9bca 0x8543388a008ec7 0x11c04485e68fa7 0x22404380e08bcf) (w 0xa646f4481b810a 0x251e24a866c90c3 0x27ee50286771419 0x23ea14ec29d03f9))))) (q (q (q (q (w 0x18344304a3f862a 0xd2c0a8486182a2 0x1d1c5b74a4590c2 0x3362db89bf019a) (w 0x263c4bc86d31345 0x1b4c4d249b5936a 0x13ec52ec99112f6 0x26d432485b70c1a)) (q (w 0x23e45f380cd0c92 0x27fa066c1510c1a 0x267426c847b072a 0x28144e9898713c2) (w 0xa640a8860d019a 0x3365228be710c2 0x29324dace071c69 0x26b44b58313071a))) (q (q (w 0xd2c3bf8bdd0e72 0x26640df82c90e8e 0x13b44df89dd1306 0x29540e84a4d8b6e) (w 0x2f9c4b9898b1cc2 0x22445c8885a83a3 0x2f84386897512b2 0x19bc2ad81d106e2)) (q (w 0x1cd4189838d136a 0x1d1c3bf8bdd0e72 0x29745f385b702a2 0x29343248a4511f2) (w 0x54430680cd1bd2 0x213435d41d18532 0xc5423d8ba713fe 0x16dc164834b1362)))) (q (q (q (w 0x28144c3899d11da 0x18346f481d11386 0x54406684ed0532 0xc54190895c819b) (w 0x11ee5d089ca83a3 0x23ec1a583151351 0x26ec306899512fe 0x3344fb829913e6)) (q (w 0x1552066c86102a2 0x36fc25045559bde 0x387c04d8cd690c3 0x29160a8860d136b) (w 0x1ce438b8bfb0aa9 0x28442ac45558e7e 0x4d2526c01f09ea 0xe421f84d509e6))) (q (q (w 0x12dc2aa86fd0672 0x352c5468d13097a 0x1cfc39c87db166a 0xa6452280cd02a2) (w 0x37ca0a8c1510c1a 0x142c0a6802f0cba 0x13b42bb850f1566 0x1be4066c0cd02a2)) (q (w 0x5460668700829b 0x1bfa14cc0cd0dfd 0x1d440a844d58676 0xcdc19c8df682a3) (w 0xcdc6f4415182a2 0x33404181510532 0xa6645689d482a3 0x1be22aac4e51699)))))) (q (q (q (q (q (w 0x5440668a458e7e 0xbc43f387cc82a3 0x2a36292895a94bb 0x11123a5c74b0df1) (w 0x2f8c40c4a958972 0x258426a89b49533 0xa120a8c151019a 0x164460b49b5814e)) (q (w 0x2b6619a8d0c955b 0x236a576c27516ed 0x11d447b48db87fe 0x2bee0478d6c91ef) (w 0x1d6a12ec47504b9 0x173c521475b8e92 0x2c5e2768d769487 0x2daa58fc4f11815))) (q (q (w 0x13c45e64b258b96 0x186630c8c8c964f 0x1f4a59ac2c91c85 0x1aa403047d38bc2) (w 0x1c16036870480c3 0x221a13ec57904f9 0xb7446148878592 0x2cf60c28da29187)) (q (w 0x1e3a5a3c5091be5 0x1c54427478f8036 0x213e0458ade8e2b 0x204a56fc5cb1bb5) (w 0xf7c72e48138036 0xd5e1d1835687bf 0x179a200c0970801 0xb460045e78082)))) (q (q (q (w 0x2d766368ddc969b 0x28921a6c34d0a15 0x39e17f80e701ca 0x2cca3e9c6b90fa5) (w 0x61442747158e2a 0x17562bb85d4909f 0xd32512c04d1ba1 0x1a1c323434d89da)) (q (w 0x1a1e01588268c8f 0x209e32681c114f1 0xb820a8c1511425 0x21d25b2c01f0042) (w 0x21d600b801b0032 0x2584052c3390149 0x2dc61d78d1496d7 0x34aa5bbc77f12c1))) (q (q (w 0x2bbc55d860d066e 0x273431b8e1f0bb2 0x2e344228d7107fa 0x273c33b8725113e) (w 0x16244ea88ad13aa 0x22b628e8b7716d6 0x1af40cb849d0609 0xff431b8aef15ee)) (q (w 0x2ac45e788ef13c2 0x137c26e8845171a 0x96444f889d1142 0x271c4ee86770e4a) (w 0x26dc4f188c51202 0x16245b58b77115a 0x28c20a8c47b02a2 0x11ea182c9db16e2))))) (q (q (q (q (w 0x303a0a8c1510b6e 0xcbc621447b866e 0x5460a88a12893b 0x5460a88cd5131e) (w 0x331226ecd251529 0x22b62db84df859e 0x3272477cb011361 0x19bc2b84a958b9a)) (q (w 0x2bde3948725071a 0x18c2400c2c71001 0x15640d3894706ba 0x1a9c5378e211c46) (w 0x69e2d0876f08d2 0x17344a3c46b0c69 0x186354824300c2 0x1352580c46b0709))) (q (q (w 0x2c0428f44d58c1a 0x4c46fa808b0b46 0xb7c09980328a3f 0xeec28f403380c2) (w 0x2c065c180aa80c3 0x2dee2d183bb0e71 0xfde21183f70bc9 0xc22436c42310d9)) (q (w 0x1e941244b7d85ae 0x1dbc28f8a309713 0xa644e5476f8066 0x147a5cbc51d0533) (w 0x147e01980191bf2 0x1d7243ac51d10e9 0x2dec51842d385a6 0x7ee0fd87450dba)))) (q (q (q (w 0x155a36ec32d15c5 0x2e5a5ccc4691c42 0x2dec43a4ba19ae2 0x2e843a381a70066) (w 0x2c1a0d3c1511ae2 0x30344e689d50522 0x363c0d3851d1396 0x2db41fe885504de)) (q (w 0xa465cb81510e9a 0x15ec43ac7a30e29 0xe9c3a3838116da 0x25e41cf89a2960f) (w 0x30344c789cf13a6 0xcf44e5893511fa 0x33f436e8b070a3a 0x1ce404087370b42))) (q (q (w 0x69c1488747074e 0x1c2a040cb6b02a2 0xe9445d405b80b6 0xcdc3d18bfd07da) (w 0x363c4d287ef12f6 0x26442bd885504de 0xff41c08b6d13b6 0x544453874d1ae2)) (q (w 0x2044f189d9138e 0x30e43448400834f 0x22741028c0703aa 0x75c36887b3109a) (w 0x25ec0df820d062a 0x37c44d282c70c12 0x27642db89c71202 0x69c47a89e10d72))))))) (q (q (q (q (q (q (w 0x2044c8808113c6 0xf940aa8192834f 0x25ec19b8bfd07d6 0x26944488b8d0d76) (w 0xc1436e82951792 0x27843b78cfd0d66 0x1cdc4ee85a1027a 0x7ec39c8b0716f6)) (q (w 0x27640d38747074e 0x154a040c1510102 0x28209ec5591aa2 0x54622284430916) (w 0x43a0d3c2dd105d 0x7ee38587090c7e 0x882106c63f132d 0xc1615b829183d2))) (q (q (w 0xff63a6871516d9 0x234448689451479 0x26c40eb8dbc8887 0x19b2245c9f7130e) (w 0x267236ec06f00da 0x1c564ca899f1abe 0x26a23b7c3a70e71 0x25aa3d1c9b311de)) (q (w 0x27623f7c967044e 0x253c4cf482f914e 0xcdc52348559402 0x234613981c8914f) (w 0x2b52477cc1f0e51 0x187247ec1d70cee 0x1fbc4b7490d8b7e 0x17cc26085f48fdf)))) (q (q (q (w 0x12f425c85f0928b 0x17d467e85f0929f 0x268e3a68b6c932b 0x290251ec3371891) (w 0x43e4ed89ff021e 0x26c44c38e671339 0x21c43934a41940a 0x298c2f94a478c36)) (q (w 0x2f1a4cac99515ce 0x12e4592471d8e3a 0x113c4b04a63897a 0x2942592c08115ab) (w 0x18ba38ec1330e3a 0x17ca5bdc23d0cb6 0xda25cbc2970536 0x117c2264b899712))) (q (q (w 0x98c124445f8a9e 0x2e865da87248a9f 0x18d25d1c3b91ad1 0x1a945a04bb58d4a) (w 0x1d1c2d18b3a9683 0x6c00c85d09773 0xeb41968ca09787 0x214c1c68ce4978f)) (q (w 0x1aec39b81d70636 0x1acc55b802310d2 0x237400d8aaf19d2 0x1dfc20c8cd28047) (w 0x1dfc3a38023010e 0x1bc416283411772 0x55464a402389da 0x229c15a873907d6))))) (q (q (q (q (w 0x21a619b8747075e 0x8c453c33717b9 0x1cdc6328dca8047 0x1d1c1a583ad065a) (w 0x2e7c433434b9772 0xc043ec8adb0f1e 0x38c162831b03ae 0x1dfc557801b10ee)) (q (w 0x229c41642c5956e 0x6c6748d11058a 0xd2c0118aa516e2 0xd045dc877f0e8e) (w 0x350a011c4ed0de2 0x168404484651042 0x8e5dc84ed0046 0x2dc400b85a11569))) (q (q (w 0x1444332802e858b 0x119637c834b89da 0xb7c69680b70682 0x8c37880bf058a) (w 0x8e27687471772 0x2dc400c85a11a2d 0x11940a980d8817f 0x1dfc1d78737052a)) (q (w 0xb74696801d0682 0x8c05f84ed0de2 0x350a05fc7471772 0x168406cc735097a) (w 0x7416e80bf0032 0x1d1c27686f10046 0x149451840239772 0x2dc4044883f017f)))) (q (q (q (w 0x1dfc3a385cf0b9a 0x34b2162c0231772 0xd2a232c747160e 0xa54645815103e2) (w 0xebc43487370072 0x2ee43bf87471786 0xb1401184650682 0x168441080d883e3)) (q (w 0x2ee43a384ed03e2 0x5c5b88b8281b3 0x3640118bb90e8e 0x1684410814c8047) (w 0x2aba011c7470046 0x2be45dc877f017e 0x2ba206cc7470046 0x1d1c01180d90b42))) (q (q (w 0x4600881488047 0x257a06cca5315e5 0x26920a6c9b70a4a 0x34c28841f18a4a) (w 0xd2e0dc8554858b 0x102232c6711809 0x71a3c7c0170036 0x11a414085590b9a)) (q (w 0x276a0e3c5a10d4e 0x20864b482818a4a 0x2772416c8451581 0x71a41fc96b0a4a) (w 0x168c00d41c789da 0x18dc69948678b42 0x34c2e685e690d3 0x142c28885750ece)))))) (q (q (q (q (q (w 0x1ef40a8487789da 0x17bc5f680e08f7b 0xb522f7c28b0d56 0x350c070831d14c6) (w 0xa2c2f7873d077e 0x15642018c5c8517 0xc7639e817d027a 0x11bc09e806f1a69)) (q (w 0x362c28545ef832a 0x284216843c91bb 0x13b428585750bce 0x1040238150956b) (w 0x1c7455acab50832 0x6fc4cd4ab789da 0x27f431f8a0895e7 0x2c1e0c78bbe95f3))) (q (q (w 0xf064a785cb0781 0x32a42ba85490469 0xee43208086846b 0x16842d18ce68c83) (w 0x2e0e7138a08929f 0x27044d78a3f1335 0x1c8a51fca09130a 0xebc6b447238e82)) (q (w 0x17242e580849773 0xf8c1078276977f 0x23418e420f8576 0x2ee41d88ce6863b) (w 0x36242e38ca9100a 0x4bc09e4bc38d42 0x26744218986979b 0x8fc6fc836097a7)))) (q (q (q (w 0x8aa11fc2dd0032 0x2fc412a422b8e86 0x1d2439c425585ae 0x8fa5f6c3a717d7) (w 0x24bc4544bf786d6 0x109c1d88bea9153 0xd1e1a38348884f 0x22fa5f5c7431549)) (q (w 0x22fe27685531866 0x1a9c2348a6f038d 0x30060978558838f 0x118c0938a0f1aa5) (w 0x300e64685510aa6 0x21a602c41d0291 0x86a605cc37047e 0x107425a4c0f8c0a))) (q (q (w 0x102c14b845e896b 0x106421685c90bf2 0x13b4568445f89da 0x11bc3098c0a9867) (w 0x168c2d0845f1866 0x2f14086445f8772 0x12d603884b4978b 0x8fc04384190219)) (q (w 0x16cc2d085a30c26 0x117e22f84ed096a 0x12d62e485cb010d 0x117c2d9c8671c89) (w 0xd361a685a30b42 0x183a22fcb271205 0x302e21e843f009a 0x27da205c42d0815))))) (q (q (q (q (w 0x210c64f4c339a6e 0x16e41a587e6986b 0x8d61dc82348697 0x32b46dd87571b71) (w 0x1c1c2a24c3d9bfa 0x21ec4408ab114a6 0x310445b86f49883 0x111c2108605116a)) (q (w 0x23fc61e804d087e 0x12d420548b79bfa 0x7a4082826c9887 0xacc195804d093a) (w 0x2f8c47f8843193e 0xcac0f080871886 0x37f428888b7077a 0x2ce20f0c55b1206))) (q (q (w 0x31345e9426d896a 0xace481804d1b76 0x9b424ecbe317d2 0x103420c802f010e) (w 0x156c01184ed03c2 0x15d405085471952 0x15dc6fe86650b42 0x219c72741e1869a)) (q (w 0x168c2d081e1096b 0x2ce60778e3283c3 0x310e48180d3116e 0x7ac02683350441) (w 0x2ce461e4c478562 0xbc24e8903188e 0x1904621840d168e 0x78400e801f002e)))) (q (q (q (w 0x156c2d1802309da 0x15d405085491952 0x15dc6fe86650b42 0x9d433441e1869a) (w 0x15dc38b871b180a 0x34e4309823e869b 0x106420e8bbb010e 0x117c2d185a1021a)) (q (w 0x15d4226449d8046 0x13447646418a92 0x10842ec8521087e 0x21ec6208adb1562) (w 0x144408283ea9673 0x2ce437a8313061e 0x190448188b5116e 0x2f8c1a68dfd09da))) (q (q (w 0xacc3de41058ab6 0x284082840d005e 0x1ccc24e855b0aea 0x19942d185a119fa) (w 0xa6c397834d1bfa 0x7843568be3052a 0x29cc47b41058046 0x4142d941e18c2a)) (q (w 0x1fda082c5a30b42 0x50c1fb804b0696 0x27d45ab85d90ce2 0x16e44ef891511b2) (w 0xa561b88a030c72 0x8d601182350959 0xa8c1328ad91205 0x1ab430281eb0562))))))))) (q (q (q (q (q (q (q (q (w 0x8d44e0829507ea 0x2e345e784a1130a 0x2244449888b108a 0x32a42bb8a091686) (w 0x168427c810d0ab6 0x266c4fe8a03095a 0x2d5a11ac023020a 0x16641388a0906da)) (q (w 0x21bc039823f06d6 0x168c2d08c370256 0x261411288f2847f 0x21143f084a1166a) (w 0x2e0c448888b071a 0x1ab42ea8a091c22 0x4644cd8a03095a 0x2eec6c5823f1382))) (q (q (w 0x8d42068419083a 0xa56011810513fa 0x243469e880b08ad 0x10945328863110a) (w 0x210456d84e509c6 0x175c23c8671162a 0x2704164829513ea 0x23642988d8b047e)) (q (w 0x18e42dc89df122a 0x4144cd89fd1406 0x107420c840d0046 0x282211fc2351776) (w 0x8fc2ad8577189a 0x280c2dc8235081a 0x416011810513fa 0x168443380190bcd)))) (q (q (q (w 0xc1c57f42358b46 0x13b40828551021a 0x643c7843e847f 0x382214acba314d6) (w 0xf8a151c61b14ce 0x184c0c7810b04c6 0x4f42018c61089a 0xa541dd81310ab2)) (q (w 0x13b457f86ab0142 0x151214ac5751952 0x37f45e989f70f96 0x6d407442b397c6) (w 0xacc18c8a9a81d3 0x1762159c99d1362 0x2c6c074c84501d2 0x2f8c6fe86650566))) (q (q (w 0x15d42bb808f0142 0xace11f855b0af2 0x1fb416b829f1cb1 0x8fc14a83b90566) (w 0x1acc57f42b3820a 0x12dc605434b820a 0x4141a58aff0982 0x144414a82b30046)) (q (w 0xa5611f810509da 0xa54159c0231205 0x15643578ab6852b 0x2e8c57f83070d56) (w 0x380c4d8434d89da 0xdb64ff8a05133a 0x22440438bf70e1d 0x23c04580e90e3a))))) (q (q (q (q (w 0xfde5278cae81d3 0x28946cd84dd0ab1 0x3a41a583f7009a 0x15e42ad84ed06da) (w 0x10642068dfd0aea 0xbc1a68be30a12 0x8fc2bb82950cca 0x8e412a40e9820a)) (q (w 0x1bc439c85d1035a 0x240a11cc2d7076e 0xbc1a6823901d2 0x8c27682950832) (w 0x15dc3328ca9020a 0x299c53440e9847e 0x15642ad84491792 0x1aac24281310aa6))) (q (q (w 0x13b45d18aff0cde 0x8e60118a091406 0x224c22081e114d1 0x8fe2dc8bc9189a) (w 0x29a442c88451789 0x8fc2ad85510892 0x21cc43186bd0992 0x282411c89f50ce2)) (q (w 0x280c2dc86390456 0x13e429880e913fa 0x3a6082802309da 0x308a11cc01b0bcd) (w 0x2b646694255866a 0x69461e86050576 0x1bc42058d7f05c2 0x8c2768d43177e)))) (q (q (q (w 0x3a42bb8ca90ab6 0xf2c086854b020a 0x42c14541a589da 0x14446308cd3156a) (w 0x172421686f105c2 0x15d42bc82d5026a 0x156469280e9021a 0x4d608284ed034a)) (q (w 0x11bc50884b915bd 0x84413b428b8042 0xf441e48c2b0c0a 0x1fb439e84b9187a) (w 0x7c526846f0e6a 0x156c145824d026a 0x3a433285751952 0x8c08685771772))) (q (q (w 0x13b40d285591a4a 0x22a46a14135820a 0x3a40828559026a 0x289461a41a589da) (w 0x69405a890311fe 0x8c2768559032a 0x15dc6fe80e9020a 0x69609a8be3021a)) (q (w 0x84625c84030279 0x694692854b087a 0x4142768135019a 0x1b0209ac10d01d2) (w 0x1f243c282ab0992 0x8b439e875d0cde 0x2cd41c6838f0722 0x253448a88d91c4e)))))) (q (q (q (q (q (w 0x27044cd8a0313fa 0x844692843c834b 0x138c0d281190ab2 0x13b44d787e709ca) (w 0x28246fe8ca9049e 0x224c5e785b91382 0x2614302888b0fc2 0x384444888450942)) (q (w 0x280c086857701d2 0x4144ef899b13fa 0x520d2c023026a 0x121422483bf032a) (w 0x32e433786ab0c36 0x17845dc81a50fda 0x16e46fe810509da 0x12844c288930882))) (q (q (w 0x3a47088891108a 0x27f4501810d0aee 0x5601181351336 0x2214232849b047d) (w 0x110400a89f50ce2 0x270470883711126 0x27f4501899b1412 0x156c2bb8dfd026a)) (q (w 0x8c27c8531021a 0x2d1c694401581d2 0x69600a80e9026b 0x1994017845f0781) (w 0x545ea8023034a 0x84627681050aa2 0x23fc2918371136d 0xdb41088b5d1c12)))) (q (q (q (w 0x13b42a883070fda 0x5420681050046 0x1cd2108c0e9034a 0x13b418e873d0eca) (w 0x41461e8665005e 0x54108855b034a 0x10d42fa422d8046 0x206c37881e70356)) (q (w 0x1b940978739177e 0x8b435580e1027a 0x107420c84ed187a 0x156c332802f01d2) (w 0x541088ca90af2 0x41401181a51772 0x4bc5f7881a845b 0x38409e85ef0dca))) (q (q (w 0x2ee411687ed0d56 0x1064074810509da 0x8442bc8015083a 0xdb43dc8520845b) (w 0xc1c6a1423f9bfa 0x8fc3f68b01125e 0x8442ad822d17c6 0x3a408284ed034a)) (q (w 0x3842082c015081a 0x16e431c81a50f72 0x103408289fd1406 0x560748023002a) (w 0x2ee05d831f12b5 0x1aa43b385cf10ed 0x13b428880d3046a 0x4341598575002a))))) (q (q (q (q (w 0x5435488d281d3 0x147c0308238820b 0x280a0d2c015038e 0x214445a4211947e) (w 0x19bc1088caf1102 0x18640fc8889061e 0x10c4645802108d6 0x41c026810b0842)) (q (w 0x3340508be9087a 0x2342348d42820f 0x14440d281070217 0x15d4654802309da) (w 0x41400a8bc30aee 0x13b466980e9021a 0x71c030801681d3 0x3a41628902820b))) (q (q (w 0x27da074c02309da 0x10cc136410795ea 0x1a842ef894f11d2 0x4362d185a10b8e) (w 0x1cbc3de8e3f0081 0x9f432e8717005e 0x106408685a30b42 0x3a44818577002a)) (q (w 0x243c25641a58046 0x8b62d080330a3e 0x86442383131655 0x22d400c81e31a66) (w 0x17b46994235921e 0x266c4e08a0913ea 0x18dc139826f046a 0x1684017843b0c1e)))) (q (q (q (w 0x4340d2822d0b46 0x8c00a840d0832 0x3a420e827d00e6 0x2ac46998c32805f) (w 0x32bc31b887b15b6 0x645788211046e 0x1ef4020804d0b9e 0x9f4039802f046b)) (q (w 0x168c2d0841d09da 0x106408681a5045a 0x8c00a80e9081a 0x10cc2ef402f8566) (w 0x1a845148e07132a 0x13b45e18d890b8e 0x8aa086c419002a 0x147c71e41a5805e))) (q (q (w 0x33411a422b8066 0x103400a84ed0456 0x694017810d0832 0x107413e80730046) (w 0x249a115c2b301d2 0xdc4476422d90d2 0x39842ed85b11c32 0x2b6c6568be70b6e)) (q (w 0x32bc4408a5310f6 0x23b45828982846b 0x16dc73085db037e 0x3140ce855b046f) (w 0x30cc116866f046a 0x220456d8ab114a6 0x1341088caf10f6 0x103413e87bd00e6))))))) (q (q (q (q (q (q (w 0x43401180cd083a 0x2bc40d28061005e 0x3a420c822b010a 0x8c48184ed002a) (w 0x13b40e3810a80c3 0xbe00a802f00c2 0x8c017857708bd 0x26fc62689c280c3)) (q (w 0x23fc4ab87c08217 0x321c2eb88471126 0x2c7c72680ef0216 0x16d437685c70c6e) (w 0x15242a387671c92 0x9f459380730ab6 0x1aa4019841d081a 0x168401785a3002e))) (q (q (w 0x8c0748061002a 0x17e2085c0231206 0x381c57389950866 0x36242e386a11452) (w 0x43600a84ed1786 0x234a019c0330209 0x41600a86a90216 0x5c08884690329)) (q (w 0x1cd41d883cd07a6 0xcc27680d30e7a 0x42c0178903002a 0x65608280610046) (w 0x2ac452982371865 0x32bc43d888115b6 0x6740268902833b 0x4bc2a9855b0f7a)))) (q (q (q (w 0x65433786a7002e 0xcc72680cd09da 0x10340308015005e 0x8c074810b021a) (w 0x300400b4033820a 0x1fb405586a70c4e 0x5427681050066 0x159c00ac10b005e)) (q (w 0xbc25a84ac805f 0xce2d185a10046 0xef40f782d90621 0x2ae14b836080c3) (w 0x872022c5fd0089 0x159c00b40cd809a 0x542d085a30066 0x3a65f680148067))) (q (q (w 0x1d2439a41058066 0x52086c0150217 0x2cec070412f884e 0x1a7409785790aea) (w 0xbc0828749021a 0x386019801509da 0x1b7c36b82bf0cd5 0x1d241838bd509a2)) (q (w 0xf143728738820b 0x15e465482bf0dbe 0x3a408285510ab2 0x38420e875b0e92) (w 0x54022872309da 0x1b62070c0330046 0x391c24240e9857e 0x543488c03020b))))) (q (q (q (q (w 0x28a4011802f0066 0x3a2017c4ed01c2 0x15e46548a0f0e92 0x1a440118045005e) (w 0x284c00ac01501c2 0x9d40aa838a8047 0xbe1f283eb0c26 0x42a019c1db180d)) (q (w 0x6840fe40458d2e 0x19ec01940e195b2 0x3a6098813c8067 0x8a085c31700b5) (w 0x27a00ac015164a 0xedc39c4023831e 0x4360918284813f 0xfa2097c01b0ec5))) (q (q (w 0x1b6209ec26f04ea 0x2b2a0cac65b122e 0x19cc5d6419d8632 0x2704443899a8343) (w 0x26e44ab8992834b 0x7be2928970838f 0x882108c82f13c5 0xa420f5c1eb056a)) (q (w 0x1474108422b856a 0x136c26c89d6845b 0xde00a8036846b 0x160a11bc19110ad) (w 0x16aa11cc719092a 0x88211fc5a7002a 0x38619a804d01c2 0x364456c81e70391)))) (q (q (q (w 0x72602682c1066a 0x99413887ab041d 0x2a1c0c781c904e6 0x7ac1608d9115b2) (w 0x2aaa0e4c04d066a 0x7ac22287ab085a 0x8fa107c04d066a 0x15744e9424d8306)) (q (w 0x70a136c4eb13da 0x1afc0cb82570402 0x3f417941c394f2 0x1dac3ea89430412) (w 0xb1c42088491456 0x6fc324879081fb 0x28344fd87248403 0x9f611a8c0884af))) (q (q (w 0x271a145cc9b1361 0x5411ac27d046a 0x309c4f0427d98fe 0xa5664b8a0c8523) (w 0xace506858d13d9 0x161215ac36b1741 0x7c44ae42c580da 0xb563c8888283e3)) (q (w 0x162c4d98015134d 0x544aa42e18b22 0x1a0c30d4307927a 0xd4287431d88a6) (w 0xd2e6bd85f4863f 0x35f21a6c74f18a5 0x204a1b6c06d047a 0x4144478bdd1542)))))) (q (q (q (q (q (w 0x2c74557438b8d72 0xe3e0828a310a4a 0xe2c1c786f702a1 0x6c00b80470082) (w 0x5e35c81050032 0x5c09780a50209 0xc3a00bc0bf155e 0x197438f4019875a)) (q (w 0x106131821c8037 0x2c0c34484a90bd5 0x21c0428016808f 0x124c35840858112) (w 0x1ca2043c50b0a1e 0x18d2044c725051a 0x51467740bf99d6 0x6e4004802505de))) (q (q (w 0x4be13182c2820b 0x18f20a2c01513ad 0xdd421441518b8e 0x2f7c5a884bb1466) (w 0x8762e386990e92 0x37f42908561038d 0x1a6c34c8016838f 0x184c1d283e8851b)) (q (w 0x49e093855686eb 0x142a1c5c6210be1 0x19cc501438f8dde 0x13d427980848723) (w 0x17cc4a286b4877f 0xf160c08bf48783 0x5a1e5c3a5002d 0xd821e8c6a30d4a)))) (q (q (q (w 0x35bc1c543d3874a 0x1e2a1c5c5c70912 0x2fe2e386a1017e 0xfde4b8867312d1) (w 0x1060e280411c71 0x7161d883af002d 0x30821d7c5c11a09 0x10c62b084278a5e)) (q (w 0x27da219c2451029 0x2944042425784ae 0x3540424435991a 0x11162c68bb281ab) (w 0x117e309874d10e9 0x2582232c67711c5 0x19340e1446f89aa 0x14944f141c3904e))) (q (q (w 0x1bfc19d848592e2 0xecc035433b8c1a 0x1276248851080d7 0x11b2254c3291579) (w 0x122631786350912 0x12b631784bd0c65 0x1c9c71544b58dd6 0x22444458acf153a)) (q (w 0x26742c6819c8973 0x28344f68a091362 0xdac1c684b90e12 0x2bb46f783ab0df2) (w 0x1b24363866f0c6e 0x26ec31b8e56833b 0x19bc1c683a50b5a 0x2e7c0eb80fc8983))))) (q (q (q (q (w 0xce46a3897712be 0x263456689c1066e 0x316226ec3131342 0x214c56e87df1496) (w 0xdc45f044f3909a 0x13ce2db84f31cc2 0x13cc31b895712e5 0x392a279c66f0c6e)) (q (w 0x18dc56684f3066e 0x13742d683130cde 0xe341d283ed17ce 0x1b34364866f0c6e) (w 0x6741d584c102ee 0x188434a8693002e 0x1306348868f0cae 0x137634a86930795))) (q (q (w 0x262419b84b912ad 0x27e41c6899f0da6 0xfb426e89c51366 0x1b2433786370982) (w 0x6741d581770d9a 0x188434a8693002e 0x12e6348868f0cae 0xb1c5cf8b9d1495)) (q (w 0x1034210843c8983 0x2b6c5298d33020e 0x385c4fb87d90fba 0xc4c2608987066a) (w 0xe344fb89b1133a 0xeac25c817707da 0x18843488017033a 0x1b1c36486cd0d96)))) (q (q (q (w 0x19bc34a86930d1e 0x28ea083c6570c6e 0x1af20cec759081e 0x5a207c679118e) (w 0x1b6a21ec6930d2a 0xc14607843711a2 0x17dc6c08017056e 0x2b1c2e581ed0bfe)) (q (w 0x2ffc2b981811a1e 0x2120c0c1ed0bfe 0xa4c16142b785be 0x8fa161c3e707da) (w 0xc1649782df8986 0x1c6221bc7390e6e 0x267a25cc71719c6 0x264465a8591002a))) (q (q (w 0x8e611c871a8983 0x217c1b684bd11b5 0xd2e1a585f086db 0x1cda26ec22712fd) (w 0x2f2c53884f385be 0x18fc4c0451f8e86 0xdac08c83648a43 0x2ac4408870b0a7a)) (q (w 0x15161d880168a5f 0x203403f859b04b9 0x8be252822f0f86 0x298212ec74712a5) (w 0x129600b823f0d3e 0x1de2061c0c30109 0x181c3a5454796ce 0x36606c88228a93)))))))) (q (q (q (q (q (q (q (w 0x159e4f184e113dd 0x32822b9c58d1391 0x166e00b80f10756 0xfe22d0c2c90f19) (w 0x1aa400b43f988a6 0x1fbc4b844538d4e 0xafc13387f08b47 0xe9c24a845e857f)) (q (w 0x169e39f8b6d1666 0x268a008c0111649 0x4d60a481350aee 0x2022d5c74d0df1) (w 0x22ea2d6c135089e 0x5de1f683e502ee 0x4d609a85ad12c1 0x13d400f808d1799))) (q (q (w 0x15647128cd287db 0x26921f6c4ed07da 0x183456b42e185c2 0x362c20e86b089eb) (w 0x13b4654850b0a1e 0x163c274811a8b5b 0x1e043aa805f14ea 0x163e3fb87fd0f76)) (q (w 0x2da22d9c6010e01 0x2a9a2e0c2c7037e 0x1c5a2e8c71b0b02 0x17441c188df1446) (w 0x740778b7e8707 0x2bdc297889c81df 0x36ac63380850352 0xc2407781cd18be)))) (q (q (q (w 0x379c2b083a105ae 0x281c4ee84e10b2e 0xcc419c8aa1140a 0x13fa297c77f089e) (w 0x10022e8c1d7062a 0x8140b781d5008e 0x1ecc3ec884d113a 0x4142a3420583ae)) (q (w 0x2b7440c86d101be 0xde41028adb1562 0xc540df87d706ee 0x23542db84d51306) (w 0x281c16389491222 0x27cc29789ad17ba 0x266419c80fb089e 0x2c743a68a050ac2))) (q (q (w 0x11c0b782a681bf 0x75c18a85d103aa 0x227442687d90f66 0x5be26a8982808f) (w 0x3ec4a48911008e 0x27a400a8a0713e6 0x2664163844f01be 0x16dc18a8d0a808f)) (q (w 0x11c0b781d5858e 0x2044cc89f309da 0x11e06f89e9089e 0x3bc0e6891b18bd) (w 0xb5c0af83091646 0xcc45508de90742 0x2042768047135a 0xce406f89e9002a))))) (q (q (q (q (w 0x15842224047889e 0x3be19c86fe81bf 0x2fa0b7c01513d1 0x57a05fc5c71112) (w 0x1ca0b7c58b02de 0xf9c1f2815704de 0x1a8c3db42a7892a 0xb7415b4401802e)) (q (w 0x111606e8254856f 0x2a0a200cb410801 0x1a9c2a2452f8e8e 0x1d1c5b887350e72) (w 0x25f447e89e48a8b 0x1746023896a8a8f 0x20fa12bc2b304ad 0x13450b45d5808e))) (q (q (w 0x3d600e80f48bbf 0x4da00ec01d026d 0x28c042401f803e 0x4de16d80848147) (w 0x21205ac0b50109 0x30404242db89e2 0x2de05b80848183 0x212099c1330109)) (q (w 0x4b404240d381a6 0x2160948084825b 0xb6a094c2d9026d 0x35c409a413789de) (w 0xb6e50a812885b3 0x1aa278c6a11715 0x117c4d1406b85ae 0x179e1df8e2e88bf)))) (q (q (q (w 0x2fa18ec5bf0639 0x5fc45440bf8d42 0x103e2db840e8bd7 0xa8a07ec31b01f9) (w 0x1740e142a38c22 0x70e09b86f080bb 0x24322f6c73f0e6d 0x6e40ce45ef8ce2)) (q (w 0x17e653b85d90bae 0xf92303c55b0a29 0x35d2307c3ad0652 0x2b4c47c461988c2) (w 0x18863a3852f08f6 0x227c5c6847b1701 0x1c943a68a83154a 0x26fc33b8cd90b1a))) (q (q (w 0x26ec28689c3138a 0x189c16c89b88c4f 0x2b4c4dd850d1386 0x26840eb80fc8a1b) (w 0x2fac4de852f0942 0x18844e1898d1c32 0x1dfc4af8341137e 0x26ec4bb850d19b2)) (q (w 0x1884453850c8c43 0x16762ce8abe8a1b 0x1432310c3ff0a15 0xccc447450d889e) (w 0x536286814c8c4f 0x33aa286c6011755 0x176a0cac151032a 0x181401b463d8372)))))) (q (q (q (q (q (w 0x2c0c34480668c83 0x2e40bd801e80cf 0x19340bd801c8c9b 0x1d2434b89528c9b) (w 0x19ae31f89688cb7 0x25ba33cc5210636 0x19e633c89870636 0x261c4b783211339)) (q (w 0x2be46f88dfc8cf7 0x19ec3358521064e 0x5a145c6790516 0x2be2193c3a90756) (w 0x26741d4c323014a 0x19ae1458dfd130e 0x37f429083a90419 0x276a106c66b0516))) (q (q (w 0xa3436d428b8c7e 0xea604d814c851b 0x31b2290cb931651 0x148c145466b95a6) (w 0x19e606981128517 0x81440c84d703a9 0x2be233dc2c7037e 0x19ae381828b0cd6)) (q (w 0x2692341c89d1559 0x21f2344c89d155a 0x26cc4c5868915b6 0x25d21a0c9a90682) (w 0x2b941a086898c12 0xd066f889ab0ea2 0x224444f8c390c8d 0x5c6ce8bee8d27)))) (q (q (q (w 0x193c1228a630d6e 0xb5c591884b026e 0x33d40a646978b8e 0x256c18d898a8d37) (w 0x3045b041d183a2 0xdc41b0814c8183 0x7c15b46a586d6 0x1aae52a8a4a8d53)) (q (w 0x2bba356cbbd1649 0x26d2357c465171e 0x1162358c0d10012 0x2ac409c46b394e6) (w 0x5c59e862a8d6b 0x4cc03585570ffe 0x13b45918af1086a 0x27e2315c2d7152a))) (q (q (w 0x1b1e50387d30c02 0x27dc502867113fd 0x211443e87ce8d93 0x544f281391122) (w 0x183433889f912fe 0x1b2e30086c9042a 0x22444228b9f132d 0x260400a89e70272)) (q (w 0x18343658a0113e2 0x37f430086c9042a 0x8542978a068d97 0x2662368c6cb0c02) (w 0x26b412e814d0da6 0x281c4c189f30da2 0x8543648dfd0d96 0x1b2633786010c1a))))) (q (q (q (q (w 0x17b2365c7d313f1 0x1b1c364866f075a 0x2bb413781768da3 0xb1c61641779446) (w 0x25a2369c4e1062e 0x19c44ed85251c26 0x2a6236cc6c90baa 0x276409a89e509c2)) (q (w 0x26a436487cf058e 0x1b7e30086d10db2 0x27cc5fe839512fd 0x216c4b387cf13e2) (w 0x1f3c16386df0fb2 0x27944ec89a909c2 0xe3436886010db2 0x19bc363873f0bda))) (q (q (w 0x852363c6c9026a 0xa02363c6c70c02 0x3bc39083f70ce6 0x20a140c5d50d8e) (w 0x175436580838d8e 0x12fc2fb43f78502 0x61437d80170606 0x1f6c2f6873f077a)) (q (w 0x25bc26a8a408607 0x267a1dec9ff0a4a 0x26242dc86390b82 0xa0450089b30676) (w 0x1b1c1de8a450baa 0x138452289ec877b 0xa0436383bd0ace 0x5409a8a0c877b)))) (q (q (q (w 0x28343638a8e8bef 0x19ce14085f7077a 0x19cc18186271b91 0x1b1c33785f7077a) (w 0x146a181c3f70502 0x113c0f743bd8842 0xfdc1408ced0e8e 0xa0404189e283df)) (q (w 0x3114506408383de 0x384c29341ef940e 0x16aa0f7ca0103de 0x386c42a43f78c02) (w 0x27e409a856703fe 0xcee19d89888a4f 0x29d2293c3f70a4e 0x203c22b800d1a8a))) (q (q (w 0x1df402f84c90f86 0x29b42b18e550d7a 0x2b6c532886314d2 0x142c2068c6f1082) (w 0x15b427684f51312 0x2d0c4f7855b0ade 0x255447080830272 0x149c506863b13aa)) (q (w 0x365008a0703de 0x281c00684af1121 0x3619d899f1402 0xd841da83b3002d) (w 0x18cc25e846c83df 0x5f400e433b8c5e 0xece069850e82fb 0xc540df81d5167d))))))) (q (q (w 0x19740ba43b583ae 0x13bc287850b01ae 0x11b6416889082eb 0x121630080ef0909) (w 0x4e225ec2b70de1 0x15d4315446d88da 0x5341e7845b88b6 0x211c4f7889312ae)) (w 0x6fc3248ac108da 0x281c24289f91312 0x267c3d38ad3001a 0x79f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,92367500042293),(5,1342132618984276011),(6,1144051210657808510),(7,15089733908562725355524),(8,140754468937947),(9,1153058409979240617),(10,2089179),(11,13825851550),(12,1148519072331514006),(13,1139539913106489500),(14,981874339568910491),(15,981891931754954907),(17,9445588746436856766617),(18,1387139475112747028),(19,17716936713),(22,23891640325),(23,77380550681814691420242096),(24,1148557009375445182),(25,1612350795918270511),(26,117112149319766),(27,136355080093915),(28,11275534473),(32,574472489105044779997573963912),(33,873798943896707223),(34,140203907670238),(35,136905305038960),(37,1459212463857246274),(39,1400997),(45,37782326334113491792052244),(46,61151708623732728287013357033615392772),(47,15089778950057228369924),(48,1148518522038804630),(49,1062978719441445059),(50,10256777031044749778965),(51,14094924830806597451855),(52,1630372891680661546),(53,1058448729051619482),(57,13691617436),(63,14942214005766452543494),(64,136904634491092),(65,136905305702511),(66,873801142919995547),(67,8744747599968431603867),(68,210015244501039),(72,71335294173751263377039523),(77,17047027771),(78,8781713157805590405283),(79,1153061707239088311),(80,131955422773452),(81,13020446739),(82,16712081561),(85,7010609527555859275943),(88,1711436583985127484),(89,106663500767381),(90,106663500800149),(91,106664641708181),(92,106663500800151),(93,100065759666233),(94,122609707712663),(95,9408897950511454011578),(96,8634112161074939969691),(97,63475763668198435427893396),(102,8560081976655523119257),(104,10182981046451145187346),(105,959373384130699413),(106,959373384130732181),(108,188573156950054),(109,9445818463006825767088),(111,572025879535648859),(112,70126183859674299409703065),(115,421967250557172199599835668075929242042372),(116,579423041849166354041236054175),(117,126456052408487),(118,873787398823288983),(119,16712007833),(121,1878059875398467634),(122,89620802109591),(123,100066162573463),(124,1914091971288031279),(126,107898658781167084682641433),(127,1468229560260214855),(128,1080991467609555080),(130,419241834482153723785581903619685368332292),(131,1085498917742534847),(133,309512817329053221160864653332),(134,28685292827509674815923575552947507181664432521234),(135,76170960666781081450414186),(141,12765570287405265018909),(143,990912328639266975),(144,10404224894390134603803),(147,8117553796212875059357),(148,13020618931),(150,873801142920011931),(151,1080961229026320552),(153,986394983572717723),(154,139104932937947),(155,14295916706),(156,208915598811227),(158,1153051809486839968),(160,128650444644438),(161,1657386792661917765),(162,17113497686),(164,139102919499972),(166,16711630906),(168,1085496718383702182),(169,1153025970023932053),(175,139654083772511),(177,12986931216839401267231),(178,115465402853033813606006815),(179,1711436585461260333),(183,131948912304215),(184,8670969634171584471212),(186,76473229051248967887052953),(187,77380587575312186231685272),(190,981889733067243675),(192,8892371076209278599337),(196,93090424327064095132295193),(197,563016477834649641),(201,88521290514584),(202,5192893617573520463570199402463403),(203,195720317820963),(206,7971157823259966379557825250639876),(207,126034132481866612198375459),(208,1630372891680661578),(210,74960263567918360152178708),(211,129206710657187),(213,77682191579682167781089416),(215,16644317343),(217,8338770589565932830883),(219,970634455442712516361921527832),(221,1612349146650714147),(222,1603350193733214249),(225,124259109585058),(226,17114448063),(227,114857251103395489271726205),(228,8892375605648972652697),(229,116559507521573),(232,100065759141929),(233,92367097372725),(234,126038375953613042020163625),(238,10846928735012546469922),(239,10847144907794660253730),(240,405370151186817093),(245,8560329682881969725576),(247,7600905337914900496554),(248,12215058486),(251,819750800968704162),(252,1035923583082487970),(253,14020660531782445146172),(254,1035927981531652258),(256,127244054709397895025958953),(257,1765458338164301890),(258,566250962322759596926608412179355490615302),(262,1135035760232996921),(263,574474001369272573589147893913),(264,1144052859925217366),(265,1116958682111205417),(266,1080992568865448047),(270,1148550411903099087),(275,69827377897575),(276,470968576149796767899684002923542193684484),(277,8560118013149727498376),(278,1144052859925217365),(279,172879228499638258845803380607088704225286),(282,14631469139),(283,828755250706063508),(284,9445872496306011209884),(285,960756323050346804231322861572),(287,14966964382),(288,139104932946133),(293,572015983461122086),(294,14966964375),(297,1342130966160039973),(298,92919471218838),(299,115461787854225593566183548),(300,38387453497865138430500917),(301,139104932913336),(302,140204444598459),(304,107605761603952953134563373),(310,138553096568925),(318,14228111443),(319,1720444884227596335),(320,1121528264315101295),(322,6369414459848786694579663816376346),(323,208915598368797),(325,128651250049133),(326,72846488539946319787458718),(328,138553095594070),(330,1144052858447970397),(332,9372081028507381694548),(334,1035932929870848162),(337,594249001847615632919595925564),(339,9445800440359764328632),(340,1333096279584350225),(341,1369121227842879528),(342,8707912662465063330002),(343,1369155862660481064),(345,1144052858447954015),(346,6973441285741746045020),(347,13020651699),(348,1062978719843958959),(351,9445818455856644448415),(353,77380107739269544325480608),(354,1135028616763637933),(361,119988322814695694584037380),(362,4612172440176251281444),(364,16980582619),(365,127005875396777),(367,16040845470),(368,12214591542),(385,9187559541269108482135),(386,1080995317913796831),(387,8456454161),(398,13355929156956256428111),(399,990909025942970454),(403,13825990839),(408,16711606441),(413,71335294344911141041881258),(416,1121528814070898742),(417,9335110951675620638893),(419,52177918696914427649436388845980712978),(421,70126220951332925597876386),(422,139104396075196),(424,108207494967663788334891094),(427,9445579745285922767023),(438,626468995172747330239528919213),(441,202317723713553),(442,9445651802879423676575),(449,1153060608600088763),(450,67103463590368790980288686),(452,1153061708514549982),(453,8744815164409612288203),(455,120960574849203),(456,9150665994297548857451),(458,4169446090902021226537),(462,68726657818669),(463,2535581006037317224051904484605958),(468,139654688358568),(471,1878057675569782834),(473,8117526774614573990041),(474,64383047990890963310870569),(478,12618469214426065682454),(479,14698569890),(480,628946084140271246017618624678),(481,140754200027325),(482,57732997108160771587760264),(485,113262516986030),(487,1144051205825085565),(488,131407411994782),(489,846779546229620895),(495,1148519622087286940),(502,579423041849179840648513274008),(504,229253677752355),(506,1148554258247311480),(507,16980582631),(508,17780270328602092265278209970992627716),(509,127006143865001),(510,1139547607674609832),(512,8671014676765800210590),(517,8523413691031877091523),(519,13578415989046484197455),(522,8855500134100428792012),(523,9187527991886756577440),(527,67405768890801585246396594),(531,37782916783066031587999818),(532,1085496718316355754),(536,4612172458870298001482),(537,1058449279075770522),(538,8670969634721742938274),(539,9445881515601370595518),(540,52178243255081260602010120081843200026),(542,132507192090782),(544,3481963),(545,579387977797812130688010534940),(546,92919471218711),(549,1607854893543809118),(550,918838790138970266),(551,16711999641),(552,572019282264440900),(553,140203773485214),(557,1058466323251028151),(559,1139547608614158523),(562,14093884491596093415511),(566,563012082741239844),(567,16711844009),(569,117112082432093),(571,990909030103998616),(572,486442641329258546),(573,17181909161),(574,92362533806097),(575,855785096552456355),(580,71939757254718455763452074),(581,628949710917721055763960397918),(587,11363757365882918445097),(590,995412629731778708),(591,38387564223372725196677199),(592,1603343596931948585),(594,1148554810352058526),(596,102816619503766),(598,1062978719843999914),(599,1896077572711030825),(601,127557241962632),(602,1062978718837366954),(604,9445872506202018709708),(606,124258908389563),(608,778292),(614,12482953267),(618,16711491737),(622,8486258948471169884200),(623,4685914399168258334775),(629,119860995530845),(632,1148547663124029642),(633,1153061707306221726),(634,2039977),(635,119860996235427),(637,4612172461069052846130),(639,10920724722354997215240),(640,208915598319661),(641,140203907727543),(642,93090424367600340270727204),(646,16711999671),(651,25502392397),(652,1711436583984914485),(655,9408978992763483078809),(656,1400689308939542583),(662,1711436583582212125),(663,17114800311),(666,999919527893114955),(668,20771418766623103065175181218470658098),(674,140204444573918),(675,38219726860096168174166929039683936306),(676,16980582641),(678,16711844025),(679,1053939631262097570),(682,14351958748145626693636),(687,1711436585461309493),(696,1071985916682657955),(697,981901275522916436),(707,8191345281054673428652),(711,258937625823242484991772593896565196514078413247528964),(716,139101912670395),(717,69520835515162494309302425),(718,1720444884227907663),(719,1720444882482815007),(720,1927594522087743541),(721,9372081028507381202968),(722,17047478490),(723,140204713124027),(724,9445872506752915439803),(726,128657559036076),(727,1085496718383702214),(728,4464382312605236477972),(729,140754200355000),(734,15385007946422381330506),(736,3984938117768413618217),(737,9445818464107209818285),(738,279798931323641768027426439172),(744,136905304703000),(746,16712073328),(751,824251651280019606),(753,140754603065503),(755,70730351792736861527957666),(757,9408920470160737034395),(758,1148557009912447166),(759,13355951675504417628202),(764,65305546098163960627262069445190795268),(771,117111142907997),(772,16712081577),(775,9445881487010645278889),(777,13691756731),(778,178126521458757),(779,102816619372694),(780,584378731273453515671596269730),(784,990909030104391875),(798,1603335347977494563),(800,136355080003753),(801,195720250826797),(802,136347965653087),(803,63140905975321729185755990396451733508),(806,119857237680279),(807,1062978718233223331),(808,927842140230459543),(813,140203907670203),(814,139104127639708),(816,16980517077),(818,138554573168874),(819,71939757254703061325463722),(821,15704498285),(828,64382458059931005006037128),(829,289941680382957577288106252909459596976134),(833,1873567271155982423),(835,8458074322377180914065677656301584),(836,1121528810580656168),(838,71939794188730202393526444),(841,69787045954246308550284045541491916804),(843,8707921675711229157559),(845,136901681283199),(850,75262642835492876304490549),(852,8043622687684577951899),(853,108504892618946119511457833),(854,136904366055602),(855,4685981958111075426342),(856,3501622658611193589859203467763243903359320085),(857,11990861072357764194370),(858,229256563925083),(859,927846539149631651),(861,13208377722364716572713),(865,1044943978355826841),(873,29622040279827086051811353),(878,138554573168797),(880,9335137998565172445353),(884,237501088940082),(898,1085496716369977517),(906,1144052859925217332),(917,107212853936277),(920,1711499812279394396),(938,14351864145614343290884),(939,563016481458847800),(940,14499438098204019703812),(942,14647012050793696116740),(943,9445872512798752178282),(944,14794631044877875544068),(948,19932323896),(950,1044962122310475815),(951,140754602934459),(952,999919528095088794),(953,3252489),(954,14315015698961427202052),(955,1153025970560802971),(956,14610163604140780027908),(957,103366643867802),(958,14942204997467551956996),(959,17114800281),(960,14351918195407746891782),(961,3416427),(962,14610172612439680614406),(963,233103042428978),(964,231453774987314),(966,235302065684530),(968,15532644931812305838116),(969,3252501),(971,3252503),(972,136355146301539),(973,139104932921528),(974,1342104577746755623),(975,13171470721219056558121),(977,9372081028507381448758),(978,855786745484386458),(979,17047388286),(980,3514715),(981,860288694569083016),(982,3186983),(983,1873557925038669862),(984,3252519),(986,3449129),(989,3186987),(990,8855482116951797964936),(1000,3449141),(1002,3547445),(1003,37782326334113491792052260),(1005,1148557009912447198),(1008,3383611),(1009,3416379),(1010,16643710983),(1011,1860040527677186101),(1012,4685914397519326462002),(1016,1153044112771252383),(1017,112162736890010),(1018,3383643),(1020,3219781),(1021,3252549),(1023,990912328840634522),(1024,1715925339601297461),(1025,3252551),(1026,8781708649257691111597),(1027,3187019),(1028,3219787),(1032,3416411),(1035,83571004350505),(1036,229254751731762),(1038,3449173),(1040,15704719466),(1042,10403119255),(1044,7010609525906256240800),(1047,1135039062928777302),(1048,1153061708111863998),(1049,11585118262331840045098),(1053,34156139324222143325405216),(1054,10182981076687983411221),(1057,544994935116832809),(1058,3449189),(1059,3481957),(1061,1062978720179380399),(1063,8634080632029593223327),(1067,828755250907390100),(1069,11437373172956055117849),(1070,954863184681533497),(1071,8707921672961711890605),(1072,4685981960309829967913),(1077,227055728476210),(1078,1612349146651091011),(1080,3137899),(1081,126038708035597594008600683),(1086,1603350194001715241),(1087,139100771770522),(1090,13355951675504417628234),(1092,1071985919098699949),(1094,1711436583582261301),(1095,16711999672),(1099,1751954682080706564),(1100,210563725279268),(1101,117112082825373),(1105,3137883),(1106,762637562979131818253392166948),(1110,4685936917166395187255),(1111,7748737179928536990979777603788882),(1113,6789194546679119134856),(1116,544968543952085028),(1118,6789181034780524052616),(1119,8191345281055881461912),(1121,68311909709049317496742046),(1125,4685954936513512489010),(1127,995399983804268701),(1128,15906152610),(1131,103915862737067),(1134,8634067138824910815386),(1135,1139541013624758459),(1139,76171182144862937689981130),(1143,4686036004055584063548),(1144,8781708649255677542556),(1146,16980517083),(1149,4612194957624632320041),(1151,2031668),(1153,2031768),(1155,76171182144862936817508547),(1157,16980213949),(1158,13355938164705535516714),(1161,1245305),(1167,139104396091548),(1169,819753550150434983),(1173,210015244214303),(1175,1080995317913796767),(1177,11363464597822077575204),(1179,1720571878760570927),(1181,8560095491302897246344),(1183,11437553315291949621270),(1184,1896085269292834854),(1185,11437233557519181594646),(1186,1044962122311262374),(1187,8781708649257691013290),(1189,120960574963907),(1195,1711436585125765173),(1200,1736856),(1233,139104932823227),(1287,132507057873052),(1289,2031828),(1292,1071986469458452675),(1293,1148548761762881719),(1294,3121509),(1295,1071983720075411625),(1296,14462598659850004201478),(1297,139103053717676),(1298,92919001432212),(1299,1720444884026351671),(1301,3383607),(1302,1139515171880190122),(1303,140203907727547),(1306,1062978719374139562),(1307,911221796074879262891140726832),(1308,188181697009966716149051817988),(1309,14499483139698522718212),(1310,16711999657),(1313,8892402629444485013660),(1315,38387453542908282603651134),(1316,129208120131762),(1317,93695551328666912121307177),(1321,3481959),(1323,140754468823260),(1324,544997684500004920),(1325,1148557009375445199),(1326,242661032893111665791353634836),(1327,140754468577483),(1329,1040445327000658083),(1330,3383659),(1332,1630371791967707210),(1334,1630365194897940522),(1335,1071985917487964323),(1336,100617260621977),(1339,1769969080590188548),(1340,195720318345252),(1341,3383655),(1342,255045269358160792482652389396),(1343,11363757331797856657444),(1344,139654889177183),(1346,1387139475112869893),(1348,140204713017564),(1349,8117526774614708166811),(1350,10201260084),(1351,139104932921527),(1352,1116992771199557683),(1353,195719982514212),(1354,129207314702514),(1355,208915598630972),(1358,3383679),(1359,13171245517045613633572),(1360,16980582584),(1361,4464364296557258113044),(1362,140754468823253),(1364,210015244574799),(1366,1720444883825385559),(1368,3416445),(1369,999920078253891738),(1372,3481897),(1373,4685981960860928294960),(1374,102816686727318),(1376,1603350194404778020),(1377,9298140914980463673540),(1378,1153058408434974774),(1380,563016480049299512),(1384,120960574963917),(1385,2040049),(1386,16711999700),(1388,1044931881915941017),(1389,3416421),(1390,3416373),(1392,1076489519061254295),(1393,1148520721666203814),(1396,1153061707843354831),(1397,210015244443710),(1398,15906611389),(1399,1612358493171146790),(1400,129206710624419),(1401,136347495243813),(1402,196819964190790),(1403,14094370921041806483550),(1404,1135043461243666541),(1405,932356736383549611),(1406,226505972547620),(1411,7010609521507941212313),(1412,71939794188723605458084010),(1413,1558296054712688666),(1414,983045),(1415,11585118262331840045082),(1416,210019539738711),(1417,193137688850243785514731831302),(1418,495455339551440964),(1419,986405430141468826),(1420,1148554810352296158),(1422,17181909145),(1424,2031623),(1425,124258908332215),(1426,16711901396),(1428,1720444882482847799),(1430,140754602934455),(1431,140754468700317),(1432,55617081735402543207702664),(1433,139104932954299),(1434,11585118260682169860122),(1435,855784546461098150),(1441,208915598762076),(1442,991249),(1444,208915598762044),(1445,208915598770261),(1446,13135541006139734458404),(1447,1612358492768493606),(1448,140203907702971),(1449,574474002033256276653447127206),(1450,990909030104277149),(1452,210015244632151),(1453,1720444884228071511),(1455,226506643882020),(1457,1148557009375559868),(1458,107214867447987),(1459,14647124667723489001476),(1461,16712081620),(1462,140754468700347),(1463,140754602934383),(1464,140754603040943),(1465,1720444884228071518),(1466,4612194985665668808784),(1467,17114800340),(1468,1878060973500547109),(1469,8892402629447102455981),(1470,855786745887121574),(1474,1860040527677153333),(1475,1612349146650828835),(1476,70729171052474814881349786),(1478,3449191),(1480,3449143),(1482,13208364209366475661353),(1483,1044962122311000235),(1484,8670960626971926872218),(1485,72241988714110318246510746),(1487,1603340847884443689),(1488,4686036005155095937084),(1490,1612350796187099206),(1491,1032506375811975522780799451172),(1492,12765845008632473411666),(1493,16712007863),(1494,1630365194897940554),(1495,563016481123303480),(1496,209465488818270),(1497,4686036005156035477596),(1498,8671010170415783207082),(1499,10805797016),(1501,128657827389637),(1504,1711436584052023349),(1507,77078208514909848531697814),(1508,1711436585461702748),(1509,140204712902839),(1511,3481969),(1512,8781695141208057520291),(1514,128656686538949),(1515,9445818464107210014889),(1516,38387564200847579428872242),(1517,16712081639),(1518,17114800312),(1519,1153061708111864030),(1520,32644797429120939409686569),(1521,15705358435),(1522,12684927138),(1525,140204713009365),(1528,1157529020365422758),(1529,107605761446326966176481300),(1530,6789221562228831101064),(1532,14093884491595489140783),(1533,131957302050973),(1539,196819964190758),(1542,14228463700),(1544,16711614633),(1545,1058450378654703779),(1546,8670825501939333439642),(1547,1720444883825385566),(1548,1720444883825385563),(1549,8560118009301033877541),(1550,11437233557518980358191),(1551,210564866211900),(1552,208915598770267),(1554,855787295844130979),(1556,140754468831419),(1559,1711436585461702747),(1560,1711436585461702716),(1564,210015244181535),(1565,11437481256048577101871),(1567,208915598319645),(1574,563012082405703748),(1575,9445818463007429746864),(1576,1765472632016846924),(1578,122608030015637),(1579,1022421581300048022),(1581,9150639029325103300719),(1584,959381083128357000),(1585,959381083598143624),(1587,129206912049330),(1589,1720444882952609847),(1591,195720318378052),(1594,1711487719396319340),(1595,195721459228708),(1600,126458804101314),(1601,206716306628649),(1602,8338932739496235008195),(1605,126459072594119),(1607,1040435979809603753),(1608,569483248557709473859642834972),(1612,1720444884227645487),(1615,11275280424),(1617,127558315794568),(1618,1117012562744901725),(1620,121510733455532),(1621,17047437407),(1622,100066833408057),(1624,136904768413849),(1627,15435849814),(1628,9150409311109021220904),(1629,126458065084500),(1630,14630469717),(1632,1153060609002922204),(1633,210563054059570),(1635,1153058409979633848),(1637,8560118009301235474568),(1640,8523309097),(1645,37726237701609613682603340368872850858710633857028),(1647,16913170556),(1653,102266125508775),(1654,17181909223),(1656,38365611197765780921311502653806152128594427559940),(1662,131405465313438),(1664,8892159402627806052505),(1665,14094393464882962882654),(1667,1878059874593038386),(1668,527425929805655214529775550500),(1676,1153061708111470767),(1678,1076482920313839767),(1680,4169446102448839639090),(1684,139102919499924),(1687,113811936993429),(1689,195720318345284),(1694,202317723713613),(1695,1603340845535633449),(1702,4612172461069388365874),(1706,4605276765550311644441555680910001317462802438),(1708,4686036005155968368732),(1709,38387453497865138430525490),(1710,15704285270),(1713,1873567271356948535),(1719,119860459299015),(1721,71939794188730202729169068),(1724,210563859537958),(1726,9335124487216131555484),(1731,842274297670418598),(1732,1148547113099706558),(1734,9408879925118163730598),(1737,118477608298068373619736582),(1738,544996034964029478),(1739,138552223965370),(1741,12215083159),(1742,842270998262964375),(1746,1603413424443408452),(1750,139104060407995),(1751,1144050657277575288),(1754,8707709974640019710116),(1755,127007687401635),(1757,9150666053124642177132),(1758,76776087758510867172016166),(1759,1607854893543809111),(1761,126452360855647),(1764,138548666662999),(1775,9372081032906099441784),(1779,9372026979811341959293),(1780,9372081028507381481640),(1784,16712081591),(1786,1058450378587398298),(1789,15385080012813586153514),(1790,138554573144173),(1791,1144014369366941753),(1801,16980582553),(1805,16980582583),(1812,16912679036),(1833,139654620708959),(1837,9445881484260389650584),(1839,1135039061720694877),(1841,8523251547150365376687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2300147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x341e782411419 0x27a2006c7a715a6 0x89c4f243cf8b1a 0xace1e7858d0566) (w 0x313428380a714ed 0x11d42088458814f 0x5a45108809014e 0x1c9439480890cfa)) (q (w 0x222c54e8891103a 0x29e29e86490e0e 0xa046fe8d59021d 0xa0629585a2821f) (w 0x26e21e7c0d30a21 0xc2a208c97d19a2 0x30a242ce630ca2 0x5740ac812708d6))) (q (q (w 0x1c2c5064127877e 0x16a438b4159852a 0x13262918034852b 0x155a01bc5ff006d) (w 0x141e1df85e71776 0x32293c13306cd 0x158e00a800d89ea 0x159e20c872b0a21)) (q (w 0x1c2a2d4cab11119 0x2ac41b884ed08e6 0x24f2239c5a9126a 0x2ac41b88473152e) (w 0x34c0f2821a88e7 0xa1201bc063006e 0x24f429b8b670f7e 0x252440c82c1006e)))) (q (q (q (w 0xa2c32485d30ab6 0x255c3858b490c6e 0x239445587e31562 0x249437985a9126a) (w 0x6e40da8313092e 0xc64496805305ea 0x31417883251242 0x2b741b882c908e6)) (q (w 0x24841908924806f 0x1a10dc77f0c12 0x86e10d89550c12 0x157a145c22712a9) (w 0x11f2239c9491562 0x11cc10d8a7f0c12 0xde01b894d15ba 0x2ac4381826d1781))) (q (q (w 0x17440c489828437 0x18ba0c4c5fb0c06 0x1d442fd8195832a 0x7ec4e785c70d1e) (w 0xcf44ab86370abe 0x20455883710e06 0x1a3c0ca44738436 0xcf44ab81fb0c6e)) (q (w 0x157c0c483710e06 0x86c04084731562 0x626164837115ba 0x6563818e5f1781) (w 0x1c0c0c485c703f5 0x65410d808106e2 0x6543a88ab10abe 0x48a0c4cab10abe))))) (q (q (q (q (w 0x7ee129819580fa 0x86e558855f0ba9 0x137c41980af03f5 0x8c441941fb8726) (w 0x28c091807d072e 0x16240fd868915e2 0x1e8414281190aa6 0x174c3be87610f86)) (q (w 0xb2401581bf0372 0x30fc54b80370fc6 0x13b428086110902 0x1c2c2ad80630312) (w 0x2ac44ab863706e2 0x2b7416484ed114a 0x1c2c2ad821b0312 0x2ac44ab866b06e2))) (q (q (w 0x269c009897c80c7 0xbd435883170642 0x2b741b882c91266 0x25f2009c4f90fc6) (w 0x1e5400981bf0c12 0x1df43b087510f86 0xdc28080631192 0x30fc54b821b0312)) (q (w 0x18441b8870b0902 0x4e55889570cd6 0x7444ba831712b1 0x62628c89e880c7) (w 0x1cdc5e386a70499 0x7ee009856283a3 0x2ac41b8870302b1 0x1292009c1fb0026)))) (q (q (q (w 0x20cc11286310976 0x1a4439b838d030a 0x6220acc7451632 0x1f8c31b81590c92) (w 0x2ac44ab866b03f6 0x66459a40138026 0x20ca0acc53716ce 0x5645bc418984a6)) (q (w 0x1c2c4ab87e30592 0x2a0accab106e2 0x5a44198b0f032a 0x13f406488190246) (w 0x1c2c4ab87e30592 0x1594558852d06e2 0x1e543e186b1050a 0xfc43b0877d0f42))) (q (q (w 0xdc3f182c90a02 0x51c4ab84810052 0xbd455883710e16 0x19ac3088add06e2) (w 0x2e1648ab112ae 0x31c48a88970475 0xdc40c800b064a 0x120401489330026)) (q (w 0x2ac4385814712ae 0x2b74164837105ea 0x1e5428087608017 0x1c2c4ab8481006e) (w 0x342009cab106e2 0x13f405480130206 0x51c01489330016 0xdc417a8ab10e16)))))) (q (q (q (q (q (w 0x1de2005cadd0592 0xac01b856902b2 0x97c1b8870b0902 0x4e0058ab112ae) (w 0x1454b8b490219 0x622001c00300f6 0x2bc091807d02d2 0x1f8c1648b49050a)) (q (w 0x1df43e187610f42 0x1c2c24080370056 0x2ac44ab825f06e2 0xe5c09140058016) (w 0x240cc83450692 0x20640018013000a 0x1df43d087c30ba6 0xdc3f182c90ec2))) (q (q (w 0x1204005825f0056 0x2ac44ab83710e16 0x2ac41b8870b0ade 0x66429b80048007) (w 0x2c3f18833161e 0x4e55883710e16 0xd1a03dcab1050d 0x4c00280090332)) (q (w 0x1d842e987a11032 0x255c385825f0902 0x2ac41b882c9152e 0x2c01580370fc6) (w 0x9fc155400580f6 0x2d14300894c8013 0xc8c3b482a88017 0x242c1a64013929a)))) (q (q (q (w 0x195c31686d70906 0x542015c5c70d1e 0x1d3c015407b839a 0x1db4105407d8016) (w 0x22045e78ab906e6 0x171c04b80930dea 0x1f603e89490016 0x1f603e83231251)) (q (w 0xce449a852b1241 0x1f44a6879b0482 0x2c0a8407d8016 0x25c04982068153) (w 0x4ac1c540af837e 0xd9c214862f141e 0x2bc3d980371262 0x25442e380a9039a))) (q (q (w 0x2c347892900fa 0x24c400287b28153 0x100c0e682b7015e 0x25442d781510852) (w 0x23c2068c00b00fa 0x1ecc01b893106fe 0x40c03d80ae8207 0x2c2e380d10152)) (q (w 0x1a3c494807d12a2 0x18dc34b893480f7 0x1ab449e87090162 0x2ac42e38c83129a) (w 0x2bc55c88810f66 0x25441b58151039a 0x6a40fb800b00fa 0x7fc0a88b9719d6))))) (q (q (q (q (w 0x2a6133800b0b8e 0x171c0548b9711ad 0x2a603d89290016 0x2af4058c7770c99) (w 0x2534356832d0ea2 0x171c1d0877b1906 0x24c416b8ab91102 0x73405787b3006e)) (q (w 0x1f44a8800b02a2 0x5445cb81a903ee 0x24a400585c703fe 0x2df203dc0a900f6) (w 0x7344968945064e 0x81c4988313062a 0x218c3da80370552 0x171c04b809310ca))) (q (q (w 0x254449481bf0016 0x252432486c500fa 0x254404b809900f6 0x2d144a6400b80fa) (w 0x26431c86c0806f 0x110c35c8083012e 0x15403b805100ea 0x219203dc05300f2)) (q (w 0x20c360807d895e 0x110c04b80991292 0x15403b805100ea 0x2f6c005805300f2) (w 0x14403a84430c7e 0x14c03c805500ee 0x1ea049c00b1252 0x14403a844300fa)))) (q (q (q (w 0x14c03c805500ee 0x15244a4800b1252 0x24a4009809312a2 0x4e3a88cc68017) (w 0x192436286b510c5 0x1c8418380970132 0x32441458ad31292 0x1e402880550016)) (q (w 0x252403a807700a6 0x18dc599407b95a6 0x1c5cf893100fb 0x219442281ff1252) (w 0x15244a4867706e6 0x2c648807b12a2 0x14c03c805100aa 0x24b2003c07500ee))) (q (q (w 0x2e342db8b950a5e 0x15244a4837310ca 0x14402a800b1922 0x1d403b805300f2) (w 0x1ec4a8800712aa 0x15245f580828017 0x254400389550016 0xd3c6b9405180f6)) (q (w 0x12e40388a5f0c62 0x157441d86370e32 0x1f6c2c48051126a 0x2c33780830bda) (w 0x252404b80950132 0x1cfc00a83070a92 0x1ec4a8800712aa 0xb5c6c34007806e))))))) (q (q (q (q (q (q (w 0x4a420c838e8017 0xaec0f28b30806f 0x14e042807280a3 0x15616083351a01) (w 0x2a8203ac5cb079d 0x149449c4077866e 0x1c26a892480f3 0x1e44908b45129a)) (q (w 0x1e629289d6800f 0x13e02788d10c5d 0x88411181e717c9 0x3b412a407b87b6) (w 0x15244f54093831e 0x17f4015409593d2 0x16dc2dc89f513fa 0x2f5a015c74f0a92))) (q (q (w 0x1f3428240978c16 0xb244e884d910d6 0x277c2a489c1037e 0x1d3c552838106d6) (w 0x2bf204cc02b0a92 0xac0df809910d6 0x2a944e884db0592 0x1ae447a80950e9e)) (q (w 0xae2a483811382 0xac4c2860b0dc1 0x242c32b854909a6 0x15243a7899b0e32) (w 0x1184039402b8cae 0x91411e812d024a 0x2a616882d28133 0xb6448882271231)))) (q (q (q (w 0x247429288eb014a 0x149447540af802a 0x2be05787e481a3 0xfc2c580d90a35) (w 0x2414270803d0076 0x34201dc901015e 0xec484860101de 0xce42d9403b9202)) (q (w 0xee01d8b20807b 0x2a743fa8b73014d 0x192421387071116 0x1c01d856509b6) (w 0x29e147812e807f 0x2be30285c70801 0x27044fa88ad135d 0x2a444e040d19416))) (q (q (w 0x3b663b89fc81b3 0xc6c4bf82271305 0xec00382288207 0x1c01d8646821b) (w 0x49600387748247 0x1de2097c0071475 0x1c02f4147800e 0x546003877c80bf)) (q (w 0x1fa0acc0070ec1 0x1e0203fc03b000e 0x1e120c4c0070076 0x28820cac03b000e) (w 0x1d520fdc03b000e 0xec3ae42078076 0x1c01d8cf08417 0x8a601d87588437))))) (q (q (q (q (w 0x1712007c03b001d 0xec53b42318076 0xec003839e8477 0x99e01d8b6684bf) (w 0xa1601d800719b5 0xa1e01d80071aa9 0xa2e003803b1b25 0x28e2147c0070d0d)) (q (w 0xec2aa42a9800e 0x39e00380e685a3 0x672082c0070209 0x1720cec0070076) (w 0x1c117405d800e 0x1c589422f8076 0xec10242d38076 0x1c01d85f8840b))) (q (q (w 0x1c01d83f885eb 0xec003858e860f 0xec00386928637 0xc9601d867a800f) (w 0x49201dc03b0151 0x84c4d740a9840e 0x27aa109ccad130a 0x277c729858b002a)) (q (w 0xefc0998556868b 0x37d40938072868f 0x4c41b187a508c6 0xd265a48a08824f) (w 0x23721a6c39113f9 0x3a40c2841f0262 0x3a627682b7011a 0x60c20f8127023d)))) (q (q (q (w 0x3a415b84ed030a 0x1dc41d287a481d3 0x3a609880e9056e 0x1132093c66b0e0d) (w 0x47c58b8ca9047a 0x3a409884ed08d6 0xc944c2411f874a 0x282c4d789f51336)) (q (w 0x954245866b175e 0x13b43a986b90ace 0x159a192cbe3002a 0xc4c27683250672) (w 0x105c3a883c0864b 0x17f421685f486e7 0x22c19283730ea6 0xf8c00a81830b12))) (q (q (w 0x2c1c481432582f2 0xf8c1928923066e 0xdf4226826306ea 0x32a42bc8575049e) (w 0x2e24376855b0aee 0x5e41d281310116 0x3a4010811f109e 0xc94283850a864b)) (q (w 0x3a4010813109da 0x4242884325823e 0x840c383e307da 0x15645ea837d01d2) (w 0x98c08f808d09da 0x2acc2ba844d0ee2 0x4261d28131064a 0x27f44cb83191355)))))) (q (q (q (q (q (w 0x4240c783ec84c7 0x84098811f064a 0x20c1a640e981d2 0x47e09985068213) (w 0x1e0c2f284a31109 0x1c9444f889d171a 0xc962df8677093e 0x2a2438c857f1215)) (q (w 0xd3640481fa866f 0x27721b9c5c90815 0x1a8c31a416f82de 0xb121c5c5c706eb) (w 0x1aac35d42c580e2 0xd361a68458871f 0xe3a1c8c05f0ff9 0x242c6da438f8726))) (q (q (w 0x6543d881dc8727 0x12ec25f80be83bb 0x2f7c41883a707ea 0x1d0c5528a12817f) (w 0xd842f586a8872f 0x1cea1cfc015089a 0x2e7a1e0c92f0fe2 0x64c19a89850f3e)) (q (w 0x4f41ef89af0782 0x18dc5fd866904de 0x280c4fa86710b7e 0x1d0c153849513fa) (w 0xbac073413d9336 0x29e421187d90436 0x266c69080f30f12 0xeb406c89af071a)))) (q (q (q (w 0xa1442081c50932 0x544f589df09c2 0xe9c4e08a030ce2 0x27f44fa85bf0ab6) (w 0x18dc1cb813d068a 0x23643a1871b0e32 0x2ba41fa8738827b 0x47433a83068327)) (q (w 0x46c086853d0c3a 0x1e1c3d484410a76 0x18dc46c899b0b42 0x277c27083450ab6) (w 0x270406c801513d6 0xb7c39b83ad074e 0x19a4127826f0fe2 0x1c6424a8a030f32))) (q (q (w 0x64c1cb89fd0e36 0x8fa086c743027a 0x151a08dc08f0116 0x259418b847b19da) (w 0xb1c4f580951c26 0x117c1c683a1134e 0x268c4c9800d092a 0x2564f585a71666)) (q (w 0x4765b883ad03a1 0x65209ecd790e4d 0x13544b241938ee6 0x1d3404a407980f2) (w 0x1e404d40958de6 0x7ea0e2c095029a 0x10b425e41d18cfa 0x171c609834b026e))))) (q (q (q (q (w 0x279c6df887c8437 0xf341eb89d70436 0x33b444786010a1a 0x1e465e89c912fa) (w 0x7144f6822713ca 0x1e42088993001a 0x2b4c4f441c5801a 0x2c43bd41c5838a)) (q (w 0x2c61968abd0742 0x2f8456e86550409 0x6fc163831505de 0xd9437784768437) (w 0xdac3528b1d0ab6 0x31d40938225074e 0x224c53681c71862 0x2104423874714ca))) (q (q (w 0x1c0c03c897d0942 0x279c4f48649038a 0x71e4c98ad30106 0x279408e825f134d) (w 0x23ec0a6825d0d42 0x2c744b289930642 0x2b4c4f4807912fa 0x71c0e285450e8e)) (q (w 0xbbc18a8ac4823b 0x53416481bf0e7e 0x128442487d5012a 0x27b44c9897d13ce) (w 0x27a403c81c5023a 0x2fec11c41c795a6 0x71c1b582398e32 0x4744f6873f15a6)))) (q (q (q (w 0x216c4eb41c7838a 0x1c6c0bb832d134e 0x24cc1b5833f0e32 0x71c70989650642) (w 0x299451587d514da 0x20c25088411092 0x53439f89e913ce 0x27b44c981bf012a)) (q (w 0x25f40e28ad3023a 0x14744e4407980f2 0x275c08e89ed17d6 0x215a03cc1c500f2) (w 0x1ffc11f4095865e 0x2540a5818d0aa6 0x45208ec57901ae 0x328c126823f02f2))) (q (q (w 0x5de37981ae8297 0x5dc0c6c22b002d 0x1904481804d065e 0xdc18441778de6) (w 0x88415882931952 0x133c223403783d2 0x9ac11041af883a 0x10c33c41c5843e)) (q (w 0x12cc20c81c503ca 0x13419781af00e6 0x5c07885de835f 0x190401b81af02ee) (w 0xcbc5098035023a 0xde3798903009a 0x476078818f0229 0x240c0bbc04d065e)))))))) (q (q (q (q (q (q (q (w 0x6bc0c641c78de6 0xc7a0c6c04d065e 0x284c06b809502ae 0x63204ac6f31206) (w 0x1bcc5098903038e 0x14402141af812a 0x34a089c32f0226 0x1064039811300a2)) (q (w 0x1341978a13083a 0x44e04a86f31206 0x12dc36286310281 0x10ac63084c70962) (w 0xa94158826f002e 0x35bc15c80168283 0x173420a843f0856 0x18dc31c89db038f))) (q (q (w 0xc6c30a41e593ba 0x22144868d3d0d7e 0x197c0e341e98ce2 0x10842638c60838f) (w 0x21344318ba50d7a 0x3c3fe42218ce2 0x13a40dc8615001f 0x3cc6998a79110a)) (q (w 0x276c1108adb0f06 0x79443f84cd038e 0x275c46283ef003e 0x1441e741c793ba) (w 0x142c2bf8a23038e 0x28da028c04d065e 0x1f2410382ab0fee 0x3e413384e709d2)))) (q (q (q (w 0x6e41728789179e 0x313444888930382 0x192409c846d0eae 0x23fc02889e10522) (w 0xd446289030a52 0x275c0ff86f31426 0x32dc4ec8095006e 0x6bc30589dd0c0a)) (q (w 0xcbc026811d0226 0x13fa01bc6f31206 0xc8c37a88811572 0xc3c02488ff039a) (w 0xcac0c783ab022a 0x25ec379890301e2 0x7c05a4049806e 0x1dec60989e10292))) (q (q (w 0x13341b587570742 0x226c06282f305ee 0x2762028c0350a22 0x106454981291492) (w 0x6fc01a8051081a 0x2b6c25089db15ba 0x25ec19186f510f6 0x3142068bf280a3)) (q (w 0x1442ad850f0a16 0x1bd443d8adb15ba 0x284c01a8323037e 0x1244ee803712f6) (w 0x12637988ff0de6 0xb3461f819d036d 0x6f45498ba70596 0x276c52489d9196e))))) (q (q (q (q (w 0x2b6c5588ab910fa 0x26dc43d888105ae 0x23144f0818b0dea 0x1460df8323006a) (w 0x14204ac8af13ad 0x12435c897b0cc2 0x240c07d803711fe 0x17ba01bc6f31426)) (q (w 0x89411e89db0c72 0x5cc0bd81148093 0x1443d5836480a3 0x12413b82170282) (w 0x18144ec804d16ca 0x3c40d580b681e3 0xdac4ee86f10e32 0x341c0f440b7809a))) (q (q (w 0x197c699840f13b6 0x278451180b70c6e 0x27644eb80330272 0x6fc4bd86050c82) (w 0x9417981b50382 0x20443c18bcf14a6 0x220456d8ab115ba 0x277437a85b110f6)) (q (w 0xb1c18c88c50de6 0x1444062850b134a 0x12ac0c940b7806a 0x250c5ca802702da) (w 0x213460e82091496 0xed453e87b30fb2 0x32dc0eb81bf03aa 0x182c2fe897b13b2)))) (q (q (q (w 0xb1c18c80fb016e 0xd428880c5134a 0x25ec0df8aa2804f 0xbcc0da8ad8816f) (w 0xb1c37a887b15ba 0x284078c2bd0632 0x111c259848d00e6 0x134285889b004e)) (q (w 0xd428880c5016e 0x9e4d282c70632 0x12cc20380751915 0x7a203ac04d0d86) (w 0x369431c8d07081e 0x2b6c4ee88c513b6 0xf3a050c7831022 0xcc0508c670b9e))) (q (q (w 0x2f3c5298261004a 0x21ec4408adb15ba 0x27744ec89d70dea 0x1d430586050c82) (w 0x31405b80270dda 0xc6401a86f30a22 0xe4a013c9a5058e 0xce1b789b70092)) (q (w 0xcc0a382671031 0x192c4f0871f1446 0x4e401281b50c6e 0x1e0c5d382611a66) (w 0xdac56d8ab115ba 0x275c37a85b110f6 0x19044ee89d9196e 0x2314379860b0c0a)))))) (q (q (q (q (q (w 0x103418c82c7006a 0xa2c1bd4025883a 0x4bc0ac82ff0fd6 0x288c512803301ba) (w 0x19244f0871f0a12 0x34cc0da86370c96 0x1e0c5d38a2b04c2 0x21e41b58adb15ba)) (q (w 0x126437a85b110f6 0xd446289dd0f7a 0x94026841d081a 0xb1c18c85b70bc2) (w 0x55c19a88568067 0x1d606b831f0093 0x107401980f100e6 0xadc2934033804a))) (q (q (w 0x2b644db81e704ca 0x16c1b5837100aa 0xaf416389e1058a 0x134437040a18ab6) (w 0x106405086630392 0x1cc01989d9004a 0x10744d2831900ea 0x79c2e580408143)) (q (w 0x28428780d31276 0xd403a8073057a 0x940268419083a 0x1064d2803313b2) (w 0x79c1b881b3136d 0x143c00d80d313c2 0x87a050c5c706d6 0x2892078c04d066a)))) (q (q (q (w 0x734089c94301ba 0x6d4050850901e2 0x2b6c56e8a2b17e6 0x276c43d887900e6) (w 0x296437a80750b62 0xcc4ec804113ba 0xb1c18c8035004a 0x106420e840d134a)) (q (w 0x21e45158112804b 0xce18c81cd0dea 0x269401983350389 0x1ca019c605009a) (w 0xce20e80330092 0x652020c0350a1e 0x12ac0b680650f2e 0x365417e89431876))) (q (q (w 0x220452982c70bd2 0xc6437a88791456 0x288c56489e08093 0x1240e680cd057a) (w 0x9418f82ed0ab6 0x21ec56d85db036a 0x1044ec8cb70dea 0x10344d2831901f6)) (q (w 0x31401240418c16 0x288c19a88bc80cb 0x19240da81cd13c2 0x32dc69985db0092) (w 0x9418f803313b2 0x2b6c206804d01f6 0x1044ee86f510f6 0x964d2831900ca))))) (q (q (q (q (w 0x277410881390289 0x94013403393c2 0x10343038756804b 0x122020c6491a7e) (w 0x1264ec8cb703ae 0x32a437182b70129 0x2dec4f184190ab6 0x196c013831f1a12)) (q (w 0x276c4ee85c70d1e 0x62c43e8041136e 0x22e41b580c5006a 0x21ec4088adb037e) (w 0x12437a8879153a 0xc64012897b016e 0x10607d89a5058e 0xdb44db8beb0135))) (q (q (w 0x16042da8d5d0cba 0x9c18f8d091446 0x31402089e11a52 0x944bd80b7037e) (w 0x269401a82c70632 0x14a4509803711fe 0x9629186f31206 0x7f407586950c5d)) (q (w 0xd609b850e804f 0xde19780430619 0x143a020c335046d 0x7b45a940498dd6) (w 0x1d6194806585b6 0x442020c0d70081 0xec40114095879a 0x3400a80788047)))) (q (q (q (w 0x276c050c5910b16 0x286050897a816f 0x2a606480cf0151 0x1c1a064c14f0c99) (w 0x299444981a10a6a 0x13042508841108e 0x28f40508b2509da 0x1c846558589016e)) (q (w 0x5bc1138dc30c92 0xdd45da8384819b 0x33e2e384bd08d6 0x370c1138ad302bd) (w 0x5c4276823d019e 0x1c846558589164a 0x57c304809a819f 0x5343908dc3044e))) (q (q (w 0x3ee51e869a81e3 0x32aa067c0cf01e2 0x33c00640f1964a 0x332067c5890a8a) (w 0x161a088c0cf0026 0xd84099837d1952 0x4440fc829706d2 0x2c8c16b800b035a)) (q (w 0x13b42c4832d0742 0x1eba088c015001a 0x1a040eb85bf10e6 0x3405b85891b86) (w 0x44417080cf09da 0x28400a809b029a 0x156c2f388be8223 0x21f44238893024e))))))) (q (q (q (q (q (q (w 0x36dc0668751163a 0x28404d814d0222 0x130406780b70b12 0x13d400a800d09da) (w 0xa8c29985388223 0x19ac2dc8ad316de 0xdc403c80cf016e 0x1d1c3b7814d0592)) (q (w 0x13042c481111956 0x33606780cc8223 0x2244422887d0981 0x182405084eb024e) (w 0x3400a80cf016e 0x1c8407840a18222 0x1302050c1110142 0x2f24445827d0fce))) (q (q (w 0x542dc811109d6 0x53406780b702de 0x33400687470ede 0x3722050c5890142) (w 0x2de4f08bdd0672 0x2672066c2290405 0x228412b84ed03aa 0x2814577884d14a6)) (q (w 0x27dc0eb8b1d0ea2 0x2dc50689b1089e 0x116c4f640f1930e 0x278454086af1b7a) (w 0x2dc506800b039a 0x27dc6f88a050666 0x3c46f880b71bd2 0x13540788cb10c02)))) (q (q (q (w 0x6b405581f8816f 0x2de05b8e288157 0xd8a078c521127d 0x2dc66f4111825a) (w 0x6ec18e80cc816f 0x13a453d8a6515ea 0xe5442084e109ce 0xe3a066c6390942)) (q (w 0x26944bd89d900c6 0x18e4c889db13ba 0x4600883810161 0x2c55e84c31a39) (w 0x9743a3832d013e 0x44e27c8960813f 0x15ac27c8703021d 0x45627c8b6a821f))) (q (q (w 0x1a8c67e82b507a5 0x17d416e81a90cde 0x4762e3834b0be2 0x5065588139008d) (w 0x2c9403c889d0226 0x7da0a2c4f9022a 0x19bc2f984890486 0x10b40a2872515ee)) (q (w 0x1a6c592811d085e 0x28408a810f0b8e 0x13d400684f90ad6 0x1c0c140410f8c02) (w 0x89c466803e822b 0x1e42c68115008e 0x2dac00684f90102 0x49a01fc4f9021e))))) (q (q (q (q (w 0x8b2087c0831762 0x2eac01f41158e06 0xb4a08ac1150c02 0x14ec29e8169094e) (w 0x5a4169411d8112 0x1ca40448aa90a7a 0x5162c68a9d0fea 0x1fd4394811d0e49)) (q (w 0x37c401f411d953a 0x456297803f822a 0x258401f87470079 0x294023403d89f2) (w 0x32dc40040478226 0x14744d289910066 0x136c38180470d72 0x45401f801500f2))) (q (q (w 0x129c5ba4033807a 0x1ac0fc403d8936 0xc241bf864d1bea 0xcb41d080b10616) (w 0x274426d80f2807f 0x18c41a78718808f 0x1a7432b8a5b0976 0x1ae1dd83b9002e)) (q (w 0x1e8a052c4f31659 0x1dfc07786f71542 0x7c42278b1d0ea2 0x107406a80728163) (w 0x35609b850b0a1e 0x3ce03c802513d5 0xaa2089c0c906c1 0x77a08ac6bf0286)))) (q (q (q (w 0xbac3844143832e 0x5dc0c641498bb2 0x194c097415f8082 0x5be1d183ca82db) (w 0x5c22e8afb00a5 0x14e121823d0132 0xa840c284c3002d 0xcac16b84848133)) (q (w 0x326064836882ef 0x3520c2c2d703de 0x29206ac1371296 0xeb43a180190306) (w 0x760a7801c8033 0x62e6098df502fe 0x1e603c84c913d5 0x15fc2c08269073d))) (q (q (w 0xe9c5b687191446 0x19841c08beb0e86 0x1fc43668c28831b 0xe9c018873705be) (w 0x1cda018c74f0702 0x1ae348874100d6 0x1c7c584823d1445 0x2762e7809c8327)) (q (w 0xd820cbc12f18a1 0x9e013829d0dda 0x282a0ceca2301a9 0x5344e041ab801a) (w 0x6be16387e8835b 0x2bc2008c74d0021 0x222c09341b389ee 0x3cc13682f9023a)))))) (q (q (q (q (q (w 0xcc0068573046a 0xcf45928011016e 0x222c3854127813e 0x1dec1b5826d023a) (w 0x3cc17c833d104a 0x27c0068573046a 0xcc1968abd164a 0x13120dbc011016e)) (q (w 0x18b4473848f0b4a 0x27c009817715c2 0x10142048a710742 0x10c16b85cd0de2) (w 0x441968abd036e 0x6ce59281270366 0x6cc01f87510531 0x2dc019833105ae))) (q (q (w 0x2c94093809f0022 0x2dc0198298824f 0x6de225887c8367 0x43a0ddc2d71491) (w 0x6ec00685610b1a 0x2c00981f3026e 0x4e0798127065a 0xdac60980b90ef5)) (q (w 0x319c08e888b0e16 0xcf4417810f09c2 0x3409382d705f2 0xcb455e83a10e06) (w 0x3cc00682b30ac2 0xfa05cc0130e06 0x2e430483410ea2 0x4e00982d705f2)))) (q (q (q (w 0x460098011016d 0x3092009c1370765 0x4201fc1a90192 0x184c0554011813e) (w 0x16b403883a10016 0x49c27686f1111e 0xcb4198801105ae 0x46093801108b6)) (q (w 0x2641b386ed1009 0x32a42ac8613047a 0x5bc5cc84690aea 0x26627681a709da) (w 0x1c542d186d30421 0x3cc1c680d315a6 0x3dc24e8012813f 0x10ec08b4013826e))) (q (q (w 0xce437f81911586 0x30c009807301ee 0x16d42e3823d013e 0x4dc15b84bd06ce) (w 0xe9c04c8241074a 0x37a04fc0110162 0x18d4319866f0c6e 0x319c2e6846706b2)) (q (w 0x2dc0b7809901e6 0x2ae1d3800d0482 0x2ac04f83c90785 0x2ae39f8382813f) (w 0x37a05cc1070db9 0xdfc00688f10cde 0x18dc46f80b7074e 0x10cc12285cf01e6))))) (q (q (q (q (w 0x5ba04cc099013e 0x69c1228099096a 0x227457b4099813e 0x112465585431022) (w 0x1e426b811914de 0xe9c276800d0132 0xcec12080b9034e 0x173c276817d00de)) (q (w 0xd6c633835d034e 0x6bc108409f8132 0xe9c569800d0e2a 0xe3400880b10482) (w 0x16d4633813301e6 0xd6c04f81c30b8e 0x161402440998132 0x26403986ed0686))) (q (q (w 0x2dec4838510813f 0x1cc04f84bd1afa 0x27e04c8571026e 0xd604c85710069) (w 0x26401a88cf013d 0x12542438630813f 0xd601a809f0173 0x161204fc6131611)) (q (w 0x233c05c809f0cba 0x188431a409f8132 0x15c409b86ed056e 0xda204fc09f0132) (w 0xd404f8c67016a 0xda201ac0990ae2 0xada04fcc670266 0xd404f86ed128e)))) (q (q (q (w 0x2a5201ac0990ae2 0x12ec3ff834706be 0x3a40b88ca9002e 0x12204fc243047a) (w 0x70c6338049816a 0x1cc24e80990ae2 0x319c11e8085016a 0xd404c8571026e)) (q (w 0x4dc00980c2816b 0x168c163810a8027 0x34c12e8ad30e2a 0x2c40468013018a) (w 0x70c2e38c670022 0x574039855b06d6 0x288c05b80b506c6 0x2642b88035047a))) (q (q (w 0xf541ee86fc8027 0x2e42d281868173 0xd8c63380b304ba 0x2642b8809f016a) (w 0xd41218013002e 0x57403984910a22 0x15c409b8035047a 0x35404c80b506c6)) (q (w 0x2642b88035047a 0x54c36a86f88027 0x241c50c80730ea2 0x18b2059c2410836) (w 0x142c5618495090e 0x1be436a8416816b 0x1cc3a8850f02ae 0x106c4838a190166))))))))) (q (q (q (q (q (q (q (q (w 0x8f409b8241016a 0x1bb404c8571013e 0xd40098353056e 0x118444d80728027) (w 0x21a01ac62d1432 0x217a043c06d119e 0x2ce37682b707fe 0x2d615b8b9b0979)) (q (w 0x4c05a84191135 0x1b3c0a040b98132 0x1c940778b1d113a 0x32ac009866f016e) (w 0x288a061c0f3001a 0x5d4064c713182a 0x1dfc06140d38706 0x28d2061c09901a6))) (q (q (w 0x30c395409f813e 0x4c05a809f0172 0x1ca061c1a70132 0xe0a059c41b0166) (w 0x2cc28840c98192 0x2d463380b90186 0x1ca059c0990026 0x2bb4285841b16aa)) (q (w 0x2cc311836504ea 0x2ce0098099016a 0x2cc1af8099010d 0x7c16f8434810f) (w 0x1cac077841702e6 0x21c039826f0a1e 0x69c00980990836 0x142c0598c6706aa)))) (q (q (q (w 0x16145d98562810f 0x19bc05b855b019e 0x197424a86370026 0x319c1af8087119e) (w 0x1c92043c0990166 0x32ac29f80b59146 0x156c2c280ab001a 0x142c07980130cde)) (q (w 0x11240d3809f0232 0x21c31983ff08c2 0x2cc633835f0b9a 0x27c4678a8a813f) (w 0xd7c043863307fe 0x2cc04c8c670b9a 0x21c02484bc810f 0x1612024c1a70166))) (q (q (w 0x2e8405b409f8b32 0x34655809f0afe 0xd84024855b06d6 0x4cc096862908a6) (w 0x21c15b84bd010a 0x19bc04c81a70166 0x2d42a140498026 0x34067866f0892)) (q (w 0x18dc60f8af6810b 0x21c042864e810f 0x2dc0678545001a 0x62c03c84d70026) (w 0x13b4609811906d6 0x26402481371bea 0x153416140138482 0x55c237865f0a92))))) (q (q (q (q (w 0x19743a6829511be 0x272a024cb330026 0x12405b803315aa 0x1ff402540798026) (w 0xebc549851700be 0xddc1028adb1562 0x2d44006821b06f2 0xb1c18a825f139e)) (q (w 0x25e403c898f0396 0x2dc01988c1181a 0x44058833d0092 0x4e0098b2501e6) (w 0x273c3358549016d 0xb1c2dc83950b82 0x25e400989cd131e 0x2c45928235181a))) (q (q (w 0xe0411c40498022 0x152459280130e9a 0x1260248033016e 0x1e627682ad01dd) (w 0x3cc3a380df0019 0x33b405b80130106 0x159c2ad811e810b 0x1b408780390202)) (q (w 0x342278db700e2 0x21400a84ed0b5a 0x4c05b80a10c02 0x2f6c1fb8a3d0092) (w 0x19ac03e80b68073 0x273a01cc0130072 0xe9c21b4049985e 0x1f601c80130e8e)))) (q (q (q (w 0x2722042c0390e29 0x4c59289cd0092 0x1f404240498066 0x26447098a8c810b) (w 0x356a042cad3010a 0x2e341a884e117c6 0x32ac1c6872d113e 0xff404180f3001a)) (q (w 0x4c2a481350b4e 0x2c404282c70072 0x43a043c4f50022 0x4c03e800d0142) (w 0x82a04cc087016e 0x38c0a38301039e 0x139427185a3150a 0x13743c48079062a))) (q (q (w 0x2c41638be30cca 0x2e443e884f50022 0x2140b38049113e 0x284681889d1562) (w 0x4c01c807d001a 0x15840798087016e 0x30fc04c855b0ada 0x340c44e8ab1010a)) (q (w 0x4c01c800d0142 0xd4404380b700fa 0x340c44f8b8d0baa 0x4c041807d001a) (w 0x28427a80390022 0x465698087016e 0x1e44f800716b1 0x3ca009c0110751)))))) (q (q (q (q (q (w 0x1d1c04d4039802a 0x126008814d19da 0x168c071810301e1 0x2dc008814d001a) (w 0x14942db896680f3 0x158439888910f12 0x1e400a80f309c2 0x53416780b70092)) (q (w 0x12656980b10022 0x256445880cd12cd 0x175454688210a4a 0x2c4008814d059e) (w 0x1d341818ced01e6 0x12438182d90482 0x379a024c4f515a6 0x1dfc008844f0c1a))) (q (q (w 0x1d440778e13016e 0x26a024c049163a 0x440a68c110a5e 0x276a024c049065a) (w 0x3f405b84a10482 0x27640eb81bf11f6 0x26444ee896312f6 0x2c423d8ced0626)) (q (w 0x14bc3a3877f17ba 0x1e65698011029a 0x384c70d807700c5 0x44266814d0482) (w 0x1e40068ad30422 0x1e4006801101f6 0x32ec26f40498092 0x152405b8cab0066)))) (q (q (q (w 0x8d40068011029a 0x384c4b040638102 0x18e05880630366 0x124031804915a9) (w 0x22745888b3680c7 0x26c00281ed05b6 0x34008814d131e 0x96c05b8033138e)) (q (w 0x2a3c0d9400d865a 0x4c006860d0c12 0x1245bb804900c6 0x4634f8016801b) (w 0x4e31780530c59 0xda2019c2b70221 0x766ce8361003a 0x2e24124806d0c99))) (q (q (w 0x18e0068a128093 0x30bc03bca1d10f9 0x28244fe89851336 0x185c4814079801a) (w 0x124089407d801a 0xfc59b40499712 0x2061db82d7002a 0x18744c08843132d)) (q (w 0x2f8c37a887b0f06 0x1a746fe8dbb00f2 0x3400a80f30cde 0x286c19580bc80f3) (w 0x5ec4618d8d00f2 0x1bc404082250346 0x2b8c189801d0362 0xedc03e8049007e))))) (q (q (q (q (w 0x3b200ec2d7002a 0x1c24448884515e6 0x945048af9130a 0x1f400a80490102) (w 0xedc00e836306d6 0x286a00ec00d05ae 0xedc0c2829b0236 0xfe00e8015011e)) (q (w 0xda4060814f003d 0x18414b81f506c2 0x74045803f0622 0x761db82d7002a) (w 0x14ea00fc605172d 0x13841a28a09194a 0x3400a80f313be 0x8742f1823e807f))) (q (q (w 0x1163a48691008a 0x242c39b84871ae5 0x195c6608b63070e 0x126348806b0e82) (w 0x11241c4811b0d19 0x3643c687a9007e 0x138434885030e92 0x16dc00a80f313be)) (q (w 0x124012804513ea 0xafc00b4061801a 0x134438283890c62 0x170c3d4803f0892) (w 0x2d4406c80610f1a 0x138434885030e92 0x16dc00a80f313be 0x124012804513ea)))) (q (q (q (w 0x3646a64061801a 0x18dc517800d194a 0x27d427085b700c2 0x2824281804513be) (w 0x1a4400a80f3004a 0x48200ac00d0092 0x11629d854102d6 0x25b2024c00d13e9)) (q (w 0x344cd4061801a 0x1e600689d080d7 0x282203ec00d13bd 0x343a94081801a) (w 0x2160068a028107 0x27f2043c00d135d 0x344c2408b801a 0x27e006875e8133))) (q (q (w 0x23fa050c00d1205 0x3432240ab801a 0x2ce0068cb88163 0x377a05ac00d1b5d) (w 0x3457c40b7801a 0x2f600681a48173 0x342060c00d0f31 0x3405f40c3801a)) (q (w 0x3360068348817f 0xd12067c00d0219 0x3410940d1801a 0x356006826281a7) (w 0x316a023c00d008d 0xc44e400d801a 0x21c4536400398d6 0x214024808b182e))))))) (q (q (q (q (q (q (w 0x327c04c40d9842a 0x3b66ff81aa81d3 0x14a077c85d00f1 0x2bb41534053848a) (w 0x3ee3a48b2c81ef 0x5da03ac60500e9 0x18140e440fd864e 0xde09480368207)) (q (w 0x602014c0290151 0xeb428f40a98252 0x42e195859a820f 0x83a052c3ad0149) (w 0xb417a410d8c0a 0x1ee1eb807a805b 0xd2000c0010209 0x15c02e403589de))) (q (q (w 0x176128831a80af 0x7e443f88310039 0xc441b481a9052e 0xf5c1d384a905ae) (w 0x3ca082cabd0ef6 0xefc079410f89da 0x44e23180f28223 0x3ca08bc46b01e5)) (q (w 0x15ec079411988d2 0x4762bb80f28237 0x3ca08fc13101e5 0x152c07941218256) (w 0x4ae2be80f2824f 0x3ca096c57901e5 0x4cc07941318aea 0x4d62a980f28267)))) (q (q (q (w 0x3ca0a0c55101e5 0x14c42c140f38aae 0x53e3a18336829b 0x112009c09d0025) (w 0xb2c00040458dce 0xd62e680348003 0xaba02bc05900ad 0x9ec02e40098012)) (q (w 0x1761648a5c80b3 0x115430a819900b1 0x29b418e8d3d0d7e 0x1e0c43285d90c36) (w 0x21345c68adb1022 0x21202ccba5162a 0x18a0a9c08b0c72 0x138403e415789f2))) (q (q (w 0x474087850e82bb 0x2f54697813482cf 0x3154079416b9776 0x5ac28541718282) (w 0x59e087816702e2 0x54c05c866100f1 0x54e29580608173 0x2e20b5c32100c1)) (q (w 0x136403e40b982ae 0x1c5c08d890a82af 0x46c03941738e32 0xf94612854e8237) (w 0xe841b0800b06ae 0x5de195815282eb 0xb1c0d6801d010d 0x46e095811a82f7))))) (q (q (q (q (w 0x6220bec31700c1 0x48407941818732 0x61e0128086830b 0x23c268828d01c1) (w 0x40a047c60b0582 0xb0414f80e10d32 0x18b20c5c0550c16 0x313c00841998232)) (q (w 0x463a482c117ae 0x52656d8ab10291 0x19b42638493088d 0x88c15282bb0d8a) (w 0x6b41c68571009e 0x1c945948aeb0cde 0xc4c0a48863113a 0x13403580850c6e))) (q (q (w 0x146a027c6650102 0x65417d880301fe 0x167461c8aeb17f2 0x3fe371881f113a) (w 0x17c17587fd1699 0x1c245a58517187e 0x3fc56d8ab10a02 0x1ac5868637009e)) (q (w 0x13e0428081044e 0xbac3fe804b0bb9 0x145c61f84e300be 0x2ac440c85010e12) (w 0x13a07fc4fb15b6 0x18142e3807d01a2 0x18a027c665016e 0x3b4027865d0082)))) (q (q (q (w 0x68e0698187004a 0x68413f81b9045d 0x289c2ec86430c3a 0x210422086bf16e6) (w 0x1e1c23c8863113a 0x696163881910d6 0x73453d8aef0091 0x88c10c88410c0a)) (q (w 0x103415d827318de 0x474568850b00e6 0x13431b815700f2 0x3040d2815d09ae) (w 0x68c06a810917f6 0x61c0698313009e 0x94042806b0c6e 0x5746a6404f81da))) (q (q (w 0x2fc02485b702af 0x16dc02441a38072 0xec40c1886b1b12 0x95403e8bf509c2) (w 0x332a0c1c039009a 0x16dc44480490c0a 0x1384224886b0b6a 0x1fd401c807d007e)) (q (w 0x1341f0818f08a6 0x15840d181391116 0x1ac16380810072 0x20409c888b0306) (w 0x1ac16380850c6e 0x34c0278039030e 0x18a0c1c0250626 0x13c0c181a397d6)))))) (q (q (q (q (q (w 0x123c1de8c628307 0x33c12a890b01ba 0x1384026851d00f2 0x320439c40dd8072) (w 0x2b4466584050c0a 0xf1c1ec848f18c6 0x33c485838715da 0x3740318743009a)) (q (w 0x3442708819103e 0x61c03582c700fa 0x304332831301a6 0x13c01c8183004a) (w 0x167c238834c809f 0x16ec2248a9d11ce 0x222c337867f0cfa 0x1c1c5d98d4d084e))) (q (q (w 0x13843088081010a 0x5f403540dd8b2e 0x88a05dc1870176 0x1343058ccb04e6) (w 0x13c18980d30582 0x62c04b404f8176 0x40c046808e812f 0x171c3518198811b)) (q (w 0x30e40e88724811f 0x19fc0e841039932 0x5c309803282fb 0x46408b811302de) (w 0x212c2e3809d0c5a 0x60e08c816e813b 0x217c0b781270899 0x13c38b4127847a)))) (q (q (q (w 0x6962bf80628333 0x3ac45941998332 0x13645688078834f 0x36b406141a989ae) (w 0x13c3a1807d0352 0x34401281a50332 0x330c5b941af804a 0x1ac16380d50182)) (q (w 0x6c0d8c187004a 0x1bc026808500f6 0x18140cc874301da 0x6bc03e81a901a2) (w 0x2ec01281a501a6 0x6440ad88568333 0x434583414d829a 0x171c0478415002e))) (q (q (w 0x436026860503d6 0x1bb42e6813306cd 0x56c256812682b7 0x24408680c3034e) (w 0x1f406884d90362 0x13401280850626 0x1c8448580bb009e 0x66409580730576)) (q (w 0x2ec189814d01a6 0x30e077819901a6 0x3b2077c14d0071 0x2ec18980ef0186) (w 0x952061c19901a6 0x242c0268829078a 0x2ea406440ef9446 0x137c1c6882b035a))))) (q (q (q (q (w 0x13843f487890362 0x61c03582c700fa 0x4742c6855b010a 0x13c061814f01da) (w 0xf4402440c9804a 0x16d42db80c11afa 0xc4c077818f0192 0x30c0208199004a)) (q (w 0x2b62064c0d30176 0x32413281a70c0a 0xc4c0618a230576 0x1c7c05d80d3009a) (w 0x30e02781991216 0x23c09a8051002d 0x1462ad8561021e 0x2a7404e8c6b0359))) (q (q (w 0x3745d9888b0cde 0x171c0a580510e0e 0x2dc324860503d6 0xb1c027831300c6) (w 0x34c026818700d6 0x20404287210176 0x146012807d0186 0x146028802501a1)) (q (w 0x2d64047c0ff1139 0x2e408480c100fa 0x1ac1638b0d00a2 0x940618081030e) (w 0x1124278804880a3 0x55c01f80c10b6e 0x1fd401c80810ac2 0x13c32481391116)))) (q (q (q (w 0x2140c3806b058e 0x6ac01c80c30102 0x358a028c02500a2 0x172c5e840c9800a) (w 0x3be0ec819e81bb 0x227c44e878904ce 0x1f0c0fd82331872 0x3fe0a88147025e)) (q (w 0xe6434581db0279 0x45c2e6862c821b 0x8c3058010824f 0xa008c2c10e92) (w 0x14400880ed0b2e 0x2ec027818700d6 0x4ae012807d01a6 0x30fc28b8aa901fd))) (q (q (w 0x9e40da824f000e 0x182c07082231996 0xb045868313009a 0x13c028801101da) (w 0x224409580d30176 0x1f42708789113e 0x940358187058e 0x23402440078bc2)) (q (w 0x2ec0278051000e 0x9a003c02501a6 0x16fc269808b0c26 0x12436d80eb03c6) (w 0x182c0c5805501c2 0x4ac0d68007011a 0xb04012804f0176 0x25a003c0d300a2)))))))) (q (q (q (q (q (w 0x2ec00380810e9e 0x34c0288025009e 0x232c317808a800f 0x62c02a804901d6) (w 0x34c37185b5011a 0x1ac163804f0176 0xe40768051030e 0x4601280d1000e)) (q (w 0x35405c808f1559 0x20400181ad004e 0x1240f1874f04e2 0x2b6404b8ccb034e) (w 0x234305805501c2 0x3b40688011009a 0xb0403e80070072 0x2c3403582c700a2))) (q (q (w 0x61c05d804f004a 0x4ca003c31301a6 0x4609081271486 0x187c30e868508ad) (w 0xc4419580f4804f 0xadc1d081f30612 0x10641b940218042 0x1463f38b5e809f)) (q (w 0xb1c04c83fb010d 0x6b442287890942 0x4245ad8259113e 0x15630880850356) (w 0xe04061805d0359 0x154067810706d6 0x34428a80c1018a 0x107426b86ef00fa)))) (q (q (q (w 0x19842bf806b15a2 0x186401b40558c22 0x178403880b308fe 0x3c201bc1ff0b8e) (w 0xdc0618087088a 0x6ac03e80b5035a 0xf241eb83dd0702 0x27c00d865d17d6)) (q (w 0x15fc03780550116 0x30640d540378cc2 0x176089817080ab 0x143a037ca630715) (w 0x15fc087816700ba 0x10cc036819c80bb 0x47c21e406d8036 0x44c07980118022))) (q (q (w 0xb5c1a1819c80e3 0xe343378192811b 0x13a047c7290e4a 0x119c0274097822e) (w 0x2ce0908432809f 0x1962e3860500c9 0x16f205dcb5b00f9 0xb1c02340c38892)) (q (w 0x8a2023c049010e 0x43c04b40c589ca 0xadc0b78a2c812f 0x61408b81190c4a) (w 0x34e1c0871f0036 0x34c00d80b30221 0x144a059c11d0702 0x47420c811702e2))))) (q (q (q (q (w 0x18140af40d3821e 0x6e485801a81ab 0xca45e581ed0031 0x18cc243890a8033) (w 0xc2c62b83e711ae 0x295c126817901ee 0x1cdc2618d1908a6 0x1d0c19483ad1796)) (q (w 0xeb439b8019060a 0x68200ccbcb0e86 0x46c59740e18f06 0x3ae0b98663123e) (w 0x5d2076c15300f1 0x24c05740f18702 0x1cc20c82bb0122 0x10403d81010cba))) (q (q (w 0x2a94050804d006e 0x246302802500c6 0x103415d8c1b0bb9 0xdc020810100e6) (w 0x21140508335009a 0x1f40428b5b113e 0x22c06080630c0a 0x24601280910172)) (q (w 0x33c48580370141 0x9403180910356 0x2cc02e801a806f 0x1ac1638bd9023a) (w 0x18c06880a10082 0x21c024807d010a 0x6aa00dc025006e 0x6e012801b0346)))) (q (q (q (w 0x1f24168803b1195 0x2e34155886d0f8a 0x36444f81d904a2 0x2d6c125810d1576) (w 0x1f458681ff01a2 0x22c33880b9010e 0x21401b80490036 0xdac067403b804a)) (q (w 0x2e1c321802905e2 0x108c42387d50826 0x1e1c3748479109a 0x16dc03c80471a42) (w 0x138404280490ce2 0x1ac16380070072 0x1852014c025010e 0x39c5d6828b0ff2))) (q (w 0x108c3ec8441035a 0x11e427c818d084a 0xa469088190f0e 0x13840358007058e) (w 0x19c401d81ab0072 0x21c00d80b90116 0x16dc03e8b0d010a 0x6e01280370092)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,4686035996356653801525),(2,229256563482677),(3,1491001),(4,14094681636423095124008),(5,102816686727334),(6,1053968765165699183),(7,1463706165060976644),(8,8892393622245230207066),(9,8781713157805590405275),(10,17114734827),(11,13825851550),(12,1148557009308016809),(13,139104328532137),(14,1148556459149582519),(15,1040455770481975465),(16,1040434330542039198),(17,9445881480412635848857),(18,121),(19,60154260318906063223797990903155015722),(21,139104396075128),(22,118790096345335697382801426),(23,77380550681814691420242096),(24,140204713058491),(25,7158192487895150117023),(26,8781713157804718055596),(27,139104328933545),(28,2089050),(30,4612194984565083332683),(31,1558385675715149898),(33,873798943896707223),(34,856739739850376759401481920540),(36,15436021862),(37,1459212463857246274),(39,8671010163269494759619),(40,3984938117768682053668),(41,1058457525413044379),(42,14094456452597328699483),(43,111234309995293603218694183),(44,18777576772945729440300421613802274820),(45,37782326334113491792052244),(47,1842014031989407748),(48,10201530392),(49,212),(50,1058472918374604969),(51,14094924830806597451855),(52,1630372891680661546),(53,983092),(54,76473229051248967417290906),(55,8671010159969147633827),(56,596758434229871177646676074586),(57,13691617436),(58,127008761110697),(59,1715940184685977641),(60,14228062292),(61,9482671416006537453704),(62,983126),(63,222656339492894),(64,16912449656),(65,141304291885296),(66,16107110512),(67,12214796342),(68,210015244501039),(69,15704457322),(70,76473229019711125574836386),(71,7748506937590110790714801018363998),(74,9482486729386736402580),(75,1058472920320860250),(76,11275272232),(77,17047027771),(78,8781713157805925949530),(79,1153060607122931818),(80,152),(81,13020446739),(82,140754602614942),(83,131953275003048),(84,8892371081706903888041),(85,52),(87,129208119795870),(88,8523808863),(89,1139539912636719194),(90,139650460352632),(91,1144052859925217400),(92,15704457325),(93,1720444884697882731),(94,6862751811351320395796),(95,1153061708111863928),(96,15704457315),(97,15385498839881343524946),(98,14499532700737450819588),(100,4686036005152746823733),(102,1711506404919828540),(103,1148557009308057720),(104,983135),(105,9335110964320541294682),(106,1040448624193249433),(108,72544183289001987889938474),(109,9445818463006825767088),(110,1071984270166532259),(111,572025879535648859),(112,1878070871186038858),(116,1376296),(117,140754468872282),(118,14228324472),(119,1032473126219671789884305342499),(120,77380587561782693705736370),(121,990907380299677786),(124,1914091971288031279),(125,140203907596471),(126,1040444776171102361),(129,14463967798672516431927),(130,1148520721598857366),(133,8486430116046624325785),(134,69825901027375),(135,14295916634),(136,14161297498),(138,61146779990770794978104158224533127172),(139,129206240960602),(142,139103053717594),(143,102815008776282),(144,102814874558554),(145,940872817863847750213086461956),(146,1747438439814627332),(148,13020618931),(150,121510330343514),(151,1769956437951479812),(152,121510330736730),(153,873801142919979098),(155,14295916706),(156,208915598811227),(160,999920077649821786),(161,107605245117662175701565479),(162,1022576859644940531926141714486),(163,1783467236833591300),(164,15385147566807392395317),(168,1823999633479925764),(171,37783359567977494002491442),(172,1805985234970443780),(174,8053809235),(175,1044952223820619929),(177,12986931216839401267231),(178,115465402853033813606006815),(181,684613117883621417),(182,14499703851815465615364),(187,101717107474517),(189,77078319213354046896644147),(190,1765480880501809182),(192,14352138889383889002526),(193,1058457525681610842),(196,213860246470686),(202,217708537167902),(203,33852911673072113168908292),(206,139102516510882),(213,17046683768),(214,12483231802),(219,38388006967748491758444585),(221,1058472920119468215),(233,92367097372725),(238,23576045938032805247467550),(240,405370151186817093),(244,18482006821439823091943128905249836893707718684069031437418500),(253,215509513912350),(256,127244054709397895025958953),(261,1787965338231652356),(262,1135035760232996921),(275,69827377897575),(280,34155142983842989261160452),(285,216060678782980),(287,14966964382),(293,572015983461122086),(294,14966964375),(297,1342130966160039973),(307,1787979085415464964),(323,68623971425746554798507030023783464990),(327,1032479775680808217049032917029),(341,1369121227842879528),(347,13020651699),(360,1751948089373245444),(362,4612172440176251281444),(365,127005875396777),(402,4685981960860928368719),(456,1463711663290286084),(462,68726657818669),(471,1878057675569782834),(488,131407411994782),(509,127006143865001),(536,4612172458870298001482),(540,52178243255081260602010120081843200026),(550,918838790138970266),(552,572019282264440900),(562,14093884491596093415511),(566,563012082741239844),(592,1603343596931948585),(640,208915598319661),(651,25502392397),(687,1711436585461309493),(718,1720444884227907663),(719,1720444882482815007),(775,9445881487010645278889),(777,13691756731),(778,178126521458757),(798,1603335347977494563),(814,139104127639708),(816,16980517077),(819,71939757254703061325463722),(821,15704498285),(833,1873567271155982423),(855,4685981958111075426342),(857,11990861072357764194370),(859,927846539149631651),(957,103366643867802),(961,3416427),(964,231453774987314),(968,15532644931812305838116),(969,3252501),(974,1342104577746755623),(980,3514715),(982,3186983),(984,3252519),(989,3186987),(1000,3449141),(1003,37782326334113491792052260),(1008,3383611),(1011,1860040527677186101),(1017,112162736890010),(1018,3383643),(1020,3219781),(1021,3252549),(1027,3187019),(1032,3416411),(1035,83571004350505),(1036,229254751731762),(1048,1153061708111863998),(1054,10182981076687983411221),(1058,3449189),(1071,8707921672961711890605),(1072,4685981960309829967913),(1077,227055728476210),(1086,1603350194001715241),(1092,1071985919098699949),(1100,210563725279268),(1139,76171182144862937689981130),(1143,4686036004055584063548),(1155,76171182144862936817508547),(1161,1245305),(1173,210015244214303),(1179,1720571878760570927),(1184,1896085269292834854),(1287,132507057873052),(1294,3121509),(1295,1071983720075411625),(1297,139103053717676),(1315,38387453542908282603651134),(1330,3383659),(1332,1630371791967707210),(1358,3383679),(1359,13171245517045613633572),(1362,140754468823253),(1364,210015244574799),(1366,1720444883825385559),(1368,3416445),(1373,4685981960860928294960),(1374,102816686727318),(1376,1603350194404778020),(1389,3416421),(1390,3416373),(1403,14094370921041806483550),(1413,1558296054712688666),(1414,983045),(1434,11585118260682169860122),(1441,208915598762076),(1446,13135541006139734458404),(1447,1612358492768493606),(1453,1720444884228071511),(1465,1720444884228071518),(1469,8892402629447102455981),(1474,1860040527677153333),(1478,3449191),(1480,3449143),(1487,1603340847884443689),(1499,10805797016),(1509,140204712902839),(1511,3481969),(1516,38387564200847579428872242),(1520,32644797429120939409686569),(1525,140204713009365),(1528,1157529020365422758),(1529,107605761446326966176481300),(1539,196819964190758),(1545,1058450378654703779),(1547,1720444883825385566),(1550,11437233557518980358191),(1552,208915598770267),(1564,210015244181535),(1567,208915598319645),(1591,195720318378052),(1595,195721459228708),(1602,8338932739496235008195),(1607,1040435979809603753),(1676,1153061708111470767),(1689,195720318345284),(1695,1603340845535633449),(1702,4612172461069388365874),(1739,138552223965370),(1741,12215083159),(1789,15385080012813586153514),(1837,9445881484260389650584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2300147 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ac164800b0359 0x22740e688190652 0x1f427084650d5e 0x214024801b0b6e) (w 0x1c7a014c025006e 0x4a408e8aa517e2 0x175a01dc0b301a6 0x4ec2db8057022a)) (q (w 0xec31b865d01f2 0x2e345e78c07039a 0x1c9444f88a1108a 0x2c340ff80d10052) (w 0xdc02486770036 0xa60318025010a 0xc9444e81e101c1 0x2140688b5b08a2))) (q (q (w 0xee27c802500fa 0x20443c18bcf03d1 0x66c14182510846 0xc9455d889d1142) (w 0x92c06c805908a2 0x1c842db8b0d00aa 0x2e404280490cee 0x1f401d85970116)) (q (w 0x18c27c80370092 0x94014808b0172 0xa400c81aa8053 0x3aa00cc0250036) (w 0x1984031401b8e9e 0x304c04640198032 0x2d403183810742 0x22a014c0250032)))) (q (q (q (w 0x264042802910c2 0x9403581ab0032 0x2ea014c02500fa 0x42c07640379132) (w 0x6468c8beb1062 0x1d0c1d687370986 0x4140d6403b9796 0x29412687e702fe)) (q (w 0x1cdc261803909c2 0x1764420807d075a 0x6fc01d80b90182 0xa43a18bcb00d6) (w 0xa601280190132 0x6fc01580b900a1 0xa201dc0190132 0xec014401b8036))) (q (q (w 0x6e00d807d09c2 0x198403c817701e1 0x1d3c00d81ad05ae 0x1ac06080290056) (w 0x6e01280290056 0xa61c08031019d 0x30433080370109 0x6ac03180b90116)) (q (w 0x1ac00c8099037e 0x30c42f4031804a 0x23c2ad8a23113a 0xde05983810e3e) (w 0x6446098d9b0129 0x2840ce806d01ae 0xdc32e865f0e22 0x2f6427080490b8e))))) (q (q (q (q (w 0x1f406883810166 0xac5528085016a 0x21c16380190062 0x6ac031806b0036) (w 0xdac54f402b804a 0x33c0d681bf0942 0x1984014809f010a 0x1ac031802b0e86)) (q (w 0x6400380250132 0x283c00840198036 0xb240bd40118242 0x1a3c04e401b8032) (w 0x1d42e480a88053 0x1bc35b402b8652 0x6ec0888c13048a 0x26443e808a8063))) (q (q (w 0x6404083fb0062 0x8945328068806f 0xc41b088410116 0xdac1d082d7006e) (w 0x19242af8709035a 0x1e42018c0190102 0x21aa01bc3770382 0x206201dc0c10036)) (q (w 0x19aa020c2e705a2 0x512014c6370052 0x196403840478ac2 0x116429f40518262) (w 0x10202ac4e70ac2 0x443f940418372 0x4b4079405780a2 0x8f415b8073022e)))) (q (q (q (w 0x44309844d06c6 0x60c079405180a2 0x46087801100a2 0xb242b780cb00b5) (w 0x19540b6405986e2 0x704422802c80bb 0x2f416a8891018e 0x2c3402c805d0e12)) (q (w 0x20403581ad06e2 0x4fc21c402d8032 0x222c02d87d70fc2 0x195402e8c3f0ade) (w 0x20f202cc3710592 0x1e243f08b35027e 0xb54448888b04a6 0xb402c8709017a))) (q (q (w 0x1fc0fd87930f86 0x19c49b892b032a 0x141b8884d113a 0x20458681ad0592) (w 0xb600c85b700d6 0xba4173861517e5 0x204456e8adb008a 0x12c31e8266808b)) (q (w 0x2b6c02283af1032 0x7ea022c7fb0b6e 0x12e394819702c6 0x213444e8067126e) (w 0x16342db8045106e 0x1160ac87a1028e 0x30e40b480550289 0x17c02e880f03f6)))))) (q (q (q (q (q (w 0x1fd432986550ac2 0x1562c68a9d0e52 0x24dc49581b903b9 0x227416a8067169e) (w 0xdc40648be1109a 0x1662db82c9000a 0x92c44e879d1bf5 0x250442c405b982e)) (q (w 0x11245238a690512 0x164c2ca814103f6 0x4bc3e1805b0b12 0x2d0c61f855b02a2) (w 0x37c1ce85b70a2e 0x19e00c808080b7 0x239a034c0190105 0x64483406d8032))) (q (q (w 0x1c600c8d9680df 0xba039c019016d 0x64106402f8032 0x1e600c80cc80eb) (w 0xfa00ec0190039 0x5a429e40198032 0x12a01fc7f5050e 0x20e444f8aa90112)) (q (w 0x7ec41a81648097 0x2aa4044819700aa 0x16342b086530caa 0x164c0c0405580ba) (w 0x30e409187250e4e 0x21141478c6e80ff 0x192444f889d1132 0x1a0402c4081873a)))) (q (q (q (w 0x19c0d6802d0c7e 0x154028402d80d6 0xcf435c8af7026e 0x43c02b40558c7e) (w 0x1584022870a80af 0xcf435c84f900ae 0x30fc02e86530caa 0x2aa42cf8188808b)) (q (w 0xb440dc80ee80b3 0x16444f889d0f12 0x21c163810d0466 0x30fc09287bb008a) (w 0x2e419e85b7161a 0x19c32986550c7e 0x13845c28144808b 0x4dc02a80510ade))) (q (q (w 0x2a743948af7071a 0x2c3405c80451116 0x11619e85b700ce 0x1c1c610855b0021) (w 0x353416381448023 0x4dc028856109c2 0x2a743948af7071a 0x15619e80111116)) (q (w 0x22740878ab100b5 0x22c0068aad01be 0xb419e804500aa 0x2c3427c80490b6e) (w 0x21a006c06b00ce 0x19c001809b0056 0xada016c1ab00d6 0xe341b58363006a))))) (q (q (q (q (w 0x227444a87290e16 0x112429d88110f52 0x13845bd80130c5a 0xa42e3868f0ac2) (w 0x4e03386370172 0x1442b084e1007d 0x1ca457b838d026e 0x1844008888b153a)) (q (w 0x299401340118d72 0x21f411283ef1082 0x8404c83610266 0x58401582d70ef6) (w 0x1fc1c68123010e 0xdac06087290e4a 0x4944038c2100f2 0x22c1ce8b0d187e))) (q (q (w 0x1f42f080130022 0x19c28b806b00c6 0x21140208c768043 0x494010889f113a) (w 0x2c3403c8517187e 0x44045839d0182 0x18c03e85e10026 0x312010c06b00ce)) (q (w 0x167c43581fb09c6 0x1a140158087058e 0x22439281b90132 0x211454e8c7710fa) (w 0x30401088911116 0x6b400980110116 0x18c00685e1005a 0x6ac0358067161a)))) (q (q (q (w 0x36012807d01a2 0x2dcc19480650115 0x14001889d010e 0x1ac03381ad016a) (w 0x1604280d10356 0x5e00b806f1909 0x4bc0818031010d 0x14045868517187e)) (q (w 0x19c04286491842 0xf4400b8140804f 0x47c02981330486 0xb5c3bd8c1306c2) (w 0x5e08785c70742 0x5f40a1839b05f9 0x307415540298cfe 0xa63e380290d7e))) (q (q (w 0xb1c01481bf1699 0x2e445e78017010e 0x9c44f88a1108a 0xdac2ad87ad0ffa) (w 0x3084092812f00be 0x145c61f87090e0e 0x192458684f90a02 0x5e0338085044e)) (q (w 0xfa43bd832b176d 0x804053836b07ca 0xfec16b80990cce 0x9e2e3808500ce) (w 0x8ec10584e31a99 0x38c072856f0002 0x1b1418084cb0462 0x89c32480090286))))))) (q (q (q (q (q (w 0x1ec40c487c5058e 0x62ce859f032a 0x28c04b86150861 0x34fc2ec86e30476) (w 0x40c3fc8001037e 0xe343378027010e 0x1ca4044872515ee 0x2e4401b8bcf153a)) (q (w 0x224c44588450fa2 0x2c3427c80171122 0x1a403e80d10356 0x603380850c92) (w 0x22c060808116b5 0x21403980050002 0x1ac0338063001a 0x6012807d0356))) (q (q (w 0x21c1c682db191d 0x19c1b8800311de 0x145c61f812e8007 0x6c0ab40058a02) (w 0x19c03580390ac2 0x5406080150172 0x3a004c0250002 0x18541f98789015a)) (q (w 0x1f400c84e11616 0x1fd42b08b0d09f2 0x192469985b71116 0x22444228ac10372) (w 0x3603380390272 0xcc030804d00f5 0x3741d882470a4a 0x1814057801f085a)))) (q (q (q (w 0x1a842e38099143e 0xe42007c07d017e 0x6fc1008b4d06f2 0x18d40368471001e) (w 0x1a8400c84491112 0x211458684f90b8e 0x224401b888b0fea 0x19c32480390272)) (q (w 0x24042800d0092 0x94031806b0002 0x340ae803a801b 0x401c81391116) (w 0x19c0358009010a 0x1acc30a4001804a 0x57a004c47507e6 0xb8c3c4400d8c16))) (q (q (w 0x30fc002870b0096 0x11c32986551116 0x15c02a856109c2 0x162db82f90d72) (w 0x1d404581490d05 0x3404d81ad000a 0x2c340338001000e 0x16dc03181ab00d6)) (q (w 0x9402480d100fa 0x3448940058142 0x1c05581d300c6 0x36c11f400d8002) (w 0xb043a480fb0046 0x1c40aa802f1cb6 0x264160860f07d6 0x1c344488845173e))))) (q (q (q (q (w 0x2e40d6856106e2 0xeb400680670092 0x2ac01c83130e92 0x1c0028015003a) (w 0x287401040058002 0x4c008808b18ee 0x6fc01681ad00fa 0x19c2f080630162)) (q (w 0x1c01580e900d6 0x940d58001000a 0xdc403b870c801b 0x158404580b9035a) (w 0x3401c8015003a 0x3a4012806700d6 0x400380050056 0x205c0b5806a800b))) (q (q (w 0x140128072801b 0x461d68c8e801f 0xb9403e84e110d5 0x16dc09c846d1116) (w 0x14000808500d6 0x19c00780390092 0x13c021400f804a 0x3f404581f3026e)) (q (w 0x2d40db800b157a 0x1ac03380d50132 0x3c0028313010a 0x6ac0318001000e) (w 0x6b2005c02501a2 0x3404c83fb0006 0x1ac0d580d10016 0x19240008007001e)))) (q (q (w 0x940338005010a 0x34fc01e80088007 0x13e403580990942 0x14042864900c6) (w 0xb6c008400980ce 0x21143fa80190012 0x158409c88911116 0x21403380030072)) (w 0x940028001000e 0x1e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2300147 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z4161,Z952,Z952⟩,(R u65 Z1676 65),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z301 71),Z3862,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2817⟩,⟨⟨(R u44 Z540 44),(R Z3959 u107 107),(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1346 u59 59),(R u44 Z2128 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4043,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1511 96),Z2374,Z3382⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,Z1746,Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3884,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2843⟩,⟨⟨(R Z601 u5 5),Z3979,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R u44 Z2227 44),Z3211⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1561 96),Z2422,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u100 Z1848 100),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z412 65),Z3917,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u96 Z1207 96),(R u71 Z2003 71),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z642 6),Z4003,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,(R Z2301 u61 61),Z3292⟩,⟨⟨(R u50 Z863 50),Z4087,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1586,(R u57 Z2502 57),Z3522⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3826,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),Z1884,Z2793⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,(R Z1263 u90 90),(R u57 Z2076 57),Z2911⟩,⟨⟨Z686,Z4021,Z686,Z686⟩,(R Z1476 u125 125),(R u48 Z2332 48),Z3327⟩,⟨⟨Z924,(R Z4130 u107 107),Z924,Z924⟩,(R u96 Z1633 96),Z2594,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z975 u52 52),Z4165,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1684 65),Z2691⟩,⟨⟨(R u71 Z310 71),Z3868,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2823⟩,⟨⟨Z556,Z3967,Z556,Z556⟩,(R Z1370 u123 123),Z2161,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4047,Z739,Z739⟩,(R u96 Z1523 96),Z2382,Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3735,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1013,(R Z1769 u36 36),Z2739⟩,⟨⟨(R u1 Z377 1),Z3898,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1176,(R u7 Z1976 7),Z2847⟩,⟨⟨Z612,(R Z3983 u90 90),Z612,Z612⟩,(R u96 Z1406 96),(R u48 (R u44 Z2235 44) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4071,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1565 96),(R (R Z2431 u107 107) u112 112),Z3479⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,(R Z1053 u69 69),Z1852,(R u50 Z2764 50)⟩,⟨⟨Z431,Z3921,Z431,Z431⟩,(R u57 Z1223 57),(R u48 Z2019 48),Z2887⟩,⟨⟨(R u6 Z653 6),Z4007,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),Z2306,(R u96 Z3299 96)⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z4114,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u96 Z1617 96),(R u121 Z2528 121),Z3547⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3830,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z1892,(R Z2802 u114 114)⟩,⟨⟨Z495,Z3942,Z495,Z495⟩,Z1275,(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),Z2339,Z3335⟩,⟨⟨Z929,Z4136,Z929,Z929⟩,(R u96 Z1637 96),(R (R Z2618 u52 52) u59 59),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u50 Z1701 50),Z2700⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3876,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2834⟩,⟨⟨(R Z576 u108 108),Z3971,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1374 u123 123),(R (R Z2167 u108 108) u122 122),Z3198⟩,⟨⟨(R u96 Z777 96),(R (R Z4053 u90 90) u107 107),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1546,(R u48 Z2388 48),Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3749,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),(R Z1798 u107 107),(R Z2750 u125 125)⟩,⟨⟨Z391,Z3903,Z391,Z391⟩,Z1190,(R u71 Z1988 71),Z2854⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1410,Z2276,Z3247⟩,⟨⟨(R u65 Z837 65),Z4075,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1570 96),(R u48 (R u44 Z2440 44) 48),Z3501⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3789,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),Z1864,Z2768⟩,⟨⟨Z443,Z3929,Z443,Z443⟩,(R u57 Z1231 57),(R u100 Z2043 100),Z2892⟩,⟨⟨(R u70 Z668 70),Z4011,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R Z2323 u125 125),(R u96 Z3308 96)⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,(R u96 Z1622 96),(R Z2537 u114 114),Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1905,Z2807⟩,⟨⟨Z506,Z3946,Z506,Z506⟩,(R Z1292 u58 58),(R u121 Z2100 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4031,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2348,Z3352⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,(R u1 Z1644 1),(R Z2641 u123 123),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,(R u100 Z1721 100),Z2713⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3880,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z1958,Z2838⟩,⟨⟨Z580,Z3975,Z580,Z580⟩,Z1379,(R u44 Z2179 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),(R Z4059 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,Z2396,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,(R u100 Z1837 100),(R u50 Z2754 50)⟩,⟨⟨(R u65 Z405 65),(R Z3907 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1198 96),(R u71 Z1997 71),Z2859⟩,⟨⟨(R Z632 u69 69),(R Z3995 u107 107),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1420 96),Z2287,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u50 Z854 50),Z4081,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1575,(R u57 (R u50 Z2493 50) 57),Z3515⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3805,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2782⟩,⟨⟨(R Z468 u90 90),Z3933,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u121 Z1257 121),(R u57 Z2067 57),Z2907⟩,⟨⟨(R u70 Z676 70),Z4015,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R Z2328 u125 125),Z3319⟩,⟨⟨Z913,(R Z4126 u107 107),Z913,Z913⟩,(R u96 Z1627 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3858,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u6 Z1915 6),Z2812⟩,⟨⟨(R Z526 u107 107),Z3951,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1322,Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4037,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2362,Z3375⟩,⟨⟨Z947,Z4157,Z947,Z947⟩,(R u1 Z1656 1),(R Z2646 u123 123),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z4162,Z956,Z956⟩,(R u65 Z1679 65),Z2682⟩,⟨⟨(R u71 Z303 71),Z3863,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2818⟩,⟨⟨(R u44 Z543 44),(R Z3960 u107 107),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1353,(R u44 Z2130 44),Z3158⟩,⟨⟨(R u71 Z730 71),Z4044,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R Z2377 u112 112),Z3384⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,Z1760,Z2730⟩,⟨⟨Z368,Z3885,Z368,Z368⟩,Z1158,(R u7 Z1971 7),Z2844⟩,⟨⟨(R Z602 u5 5),Z3980,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u48 (R u44 Z2229 44) 48),Z3231⟩,⟨⟨(R u65 Z824 65),Z4066,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1562 96),Z2424,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,(R (R u100 Z1849 100) u108 108),(R u50 Z2760 50)⟩,⟨⟨Z417,Z3918,Z417,Z417⟩,Z1212,(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R Z2302 u61 61),(R u96 Z3294 96)⟩,⟨⟨Z866,Z4088,Z866,Z866⟩,(R u96 Z1614 96),(R u57 Z2503 57),Z3524⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3827,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),Z1886,Z2794⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,Z1270,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z694 7),(R Z4022 u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R u48 Z2333 48),Z3328⟩,⟨⟨Z925,(R Z4131 u107 107),Z925,Z925⟩,(R u96 Z1634 96),Z2607,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u52 52),Z4166,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1687,(R u100 Z2692 100)⟩,⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2824⟩,⟨⟨Z567,Z3968,Z567,Z567⟩,(R Z1371 u123 123),(R (R Z2164 u108 108) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z760 u32 32),(R Z4048 u90 90),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1532 u90 90),(R u48 Z2383 48),Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3737,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1019,(R u100 Z1773 100),Z2745⟩,⟨⟨(R u1 Z379 1),Z3899,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1184 u32 32),(R u7 Z1977 7),Z2849⟩,⟨⟨Z616,(R Z3984 u90 90),Z616,Z616⟩,(R u96 Z1407 96),(R u48 (R u44 Z2236 44) 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4072,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1566 96),(R (R Z2433 u107 107) u112 112),Z3491⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3784,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1054 u69 69),Z1858,(R u50 Z2765 50)⟩,⟨⟨Z433,Z3922,Z433,Z433⟩,(R u57 Z1225 57),(R u48 Z2025 48),Z2888⟩,⟨⟨(R u70 Z661 70),Z4008,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2311,Z3301⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4117,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R u96 Z1618 96),(R u121 Z2529 121),Z3550⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3833,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),Z1895,(R Z2804 u114 114)⟩,⟨⟨Z496,Z3943,Z496,Z496⟩,Z1280,Z2086,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R u48 Z2341 48),Z3339⟩,⟨⟨Z931,Z4137,Z931,Z931⟩,(R u96 Z1638 96),(R (R Z2619 u52 52) u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R u50 Z1710 50),Z2703⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3877,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2835⟩,⟨⟨(R Z577 u108 108),Z3972,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1375,(R Z2168 u122 122),Z3200⟩,⟨⟨(R Z787 u112 112),(R Z4054 u90 90),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1547,(R u48 Z2390 48),Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1028 u5 5),(R u100 Z1828 100),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1191 96),(R u71 Z1991 71),Z2855⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,Z1411,Z2278,Z3257⟩,⟨⟨Z840,Z4076,Z840,Z840⟩,Z1571,(R (R u48 Z2459 48) u64 64),Z3509⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3792,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),Z1866,(R u50 Z2770 50)⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u57 Z1232 57),(R u100 Z2049 100),Z2896⟩,⟨⟨(R u70 Z670 70),Z4012,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R Z2325 u125 125),(R Z3311 u112 112)⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,(R u96 Z1623 96),(R u50 Z2548 50),Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u6 Z1909 6),Z2808⟩,⟨⟨Z512,(R Z3947 u90 90),Z512,Z512⟩,(R Z1293 u58 58),(R u121 Z2107 121),Z3052⟩,⟨⟨(R u71 Z714 71),(R Z4032 u90 90),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2354,Z3353⟩,⟨⟨Z939,Z4154,Z939,Z939⟩,(R u1 Z1647 1),(R Z2642 u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1724,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3881,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2839⟩,⟨⟨Z590,Z3976,Z590,Z590⟩,Z1383,(R Z2196 u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),(R Z4060 u90 90),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1553,Z2398,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,(R u100 Z1841 100),Z2755⟩,⟨⟨(R u65 Z408 65),(R Z3908 u90 90),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1200 96),(R u71 Z1999 71),Z2862⟩,⟨⟨Z633,(R Z3996 u107 107),Z633,Z633⟩,Z1421,(R Z2297 u61 61),(R Z3262 u123 123)⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,Z1576,(R u57 (R u50 Z2496 50) 57),Z3517⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3806,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),Z1880,Z2783⟩,⟨⟨(R Z472 u90 90),Z3934,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u121 Z1258 121),(R u57 Z2070 57),Z2908⟩,⟨⟨(R u70 Z677 70),(R Z4016 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2329,Z3320⟩,⟨⟨Z916,(R Z4127 u107 107),Z916,Z916⟩,(R u96 Z1628 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3859,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1113 7),(R u6 Z1918 6),Z2813⟩,⟨⟨Z527,Z3952,Z527,Z527⟩,Z1328,(R u44 Z2121 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z4038 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1505 u32 32),Z2363,Z3376⟩,⟨⟨Z949,Z4158,Z949,Z949⟩,(R u1 Z1659 1),Z2678,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z973 u52 52),Z4163,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1681 65),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z308 71),Z3864,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2820⟩,⟨⟨Z554,Z3961,Z554,Z554⟩,Z1354,(R u44 Z2132 44),Z3178⟩,⟨⟨(R u71 Z732 71),Z4045,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,(R Z2379 u112 112),Z3385⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,Z1004,Z1763,Z2736⟩,⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u7 Z1973 7),Z2845⟩,⟨⟨Z609,Z3981,Z609,Z609⟩,Z1391,(R u48 (R u44 Z2230 44) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z4067 u107 107),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1563 96),(R (R Z2429 u107 107) u112 112),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,(R (R u100 Z1850 100) u108 108),Z2761⟩,⟨⟨Z421,(R Z3919 u107 107),Z421,Z421⟩,Z1216,Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4005,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2303,Z3295⟩,⟨⟨Z872,Z4089,Z872,Z872⟩,(R u96 Z1615 96),(R u57 Z2505 57),Z3545⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),Z1889,(R Z2800 u114 114)⟩,⟨⟨Z490,Z3939,Z490,Z490⟩,Z1271,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z695 7),Z4023,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),Z2335,Z3331⟩,⟨⟨Z926,Z4134,Z926,Z926⟩,(R u96 Z1635 96),(R (R Z2615 u52 52) u59 59),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u52 52),Z4167,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1693,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2829⟩,⟨⟨Z574,Z3969,Z574,Z574⟩,(R Z1372 u123 123),(R Z2165 u108 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z766,(R Z4049 u90 90),Z766,Z766⟩,Z1534,(R u48 Z2385 48),Z3410⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3739,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1022,(R u100 Z1775 100),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3901,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1187 u32 32),(R u7 Z1978 7),Z2850⟩,⟨⟨Z618,Z3985,Z618,Z618⟩,(R u96 Z1408 96),(R u48 (R u44 Z2242 44) 48),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z834 65),Z4073,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1567 96),(R u48 (R u44 Z2436 44) 48),Z3498⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3786,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1056 u69 69),Z1860,(R u50 Z2766 50)⟩,⟨⟨Z437,Z3927,Z437,Z437⟩,(R u57 Z1226 57),(R Z2034 u36 36),Z2889⟩,⟨⟨(R u70 Z664 70),Z4009,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2315,(R u96 Z3303 96)⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,(R u96 Z1620 96),(R u121 Z2531 121),Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z501,Z3944,Z501,Z501⟩,Z1286,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R u48 Z2343 48),Z3341⟩,⟨⟨Z933,Z4138,Z933,Z933⟩,(R u96 Z1639 96),Z2624,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R Z1715 u36 36),Z2706⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3878,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1951 70),Z2836⟩,⟨⟨(R Z578 u108 108),Z3973,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1377,(R (R Z2169 u108 108) u122 122),Z3204⟩,⟨⟨Z792,(R Z4057 u90 90),Z792,Z792⟩,Z1549,(R u48 Z2392 48),Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R u100 Z1829 100),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1194 96),(R u71 Z1993 71),Z2856⟩,⟨⟨(R Z627 u69 69),Z3993,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1418 96),Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1572,Z2488,Z3510⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3801,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),Z1869,(R u50 Z2771 50)⟩,⟨⟨Z454,Z3931,Z454,Z454⟩,(R u57 Z1234 57),(R Z2061 u112 112),Z2898⟩,⟨⟨(R u70 Z673 70),Z4013,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R Z2326 u125 125),Z3317⟩,⟨⟨Z905,Z4122,Z905,Z905⟩,(R u96 Z1625 96),(R u50 Z2551 50),Z3570⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3841,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2810⟩,⟨⟨(R Z522 u107 107),(R Z3948 u90 90),(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1294 u58 58),(R u121 Z2109 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4033,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2360,Z3372⟩,⟨⟨Z942,Z4155,Z942,Z942⟩,(R u1 Z1649 1),(R Z2644 u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,(R u100 Z1730 100),(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3882,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2840⟩,⟨⟨Z596,Z3977,Z596,Z596⟩,Z1384,(R u48 (R u44 Z2224 44) 48),(R Z3208 u125 125)⟩,⟨⟨(R u1 Z811 1),(R Z4061 u90 90),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1555 u32 32),Z2399,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R (R u100 Z1846 100) u108 108),Z2756⟩,⟨⟨(R u65 Z409 65),Z3910,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1202,(R u71 Z2000 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3997,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R Z2299 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u50 Z858 50),Z4085,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1578,(R u57 (R u50 Z2497 50) 57),Z3519⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3823,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),Z1881,Z2787⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z2909⟩,⟨⟨(R u70 Z679 70),Z4017,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R u48 Z2330 48),Z3321⟩,⟨⟨Z919,(R Z4128 u107 107),Z919,Z919⟩,(R u96 Z1629 96),(R (R u50 Z2566 50) u58 58),Z3577⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3860,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2814⟩,⟨⟨Z529,Z3957,Z529,Z529⟩,(R Z1344 u59 59),Z2124,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4039,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1509 96),Z2365,Z3378⟩,⟨⟨Z950,Z4159,Z950,Z950⟩,(R u65 Z1670 65),(R u100 Z2679 100),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z974 u52 52),Z4164,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1682 65),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2821⟩,⟨⟨Z555,Z3962,Z555,Z555⟩,Z1365,(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z735,Z4046,Z735,Z735⟩,(R u96 Z1522 96),(R Z2381 u112 112),Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3733,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1009,(R Z1768 u36 36),Z2738⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,(R u7 Z1974 7),Z2846⟩,⟨⟨Z610,Z3982,Z610,Z610⟩,Z1395,(R u44 Z2233 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4068,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1564 96),(R (R Z2430 u107 107) u112 112),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R (R u100 Z1851 100) u108 108),Z2762⟩,⟨⟨Z424,(R Z3920 u107 107),Z424,Z424⟩,(R u57 Z1220 57),Z2011,Z2886⟩,⟨⟨(R u6 Z651 6),Z4006,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),Z2304,(R u96 Z3297 96)⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4113 u107 107),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R u96 Z1616 96),(R u121 Z2525 121),Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3829,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),Z1890,(R Z2801 u114 114)⟩,⟨⟨Z493,Z3941,Z493,Z493⟩,Z1274,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z4026,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),Z2337,Z3333⟩,⟨⟨Z928,Z4135,Z928,Z928⟩,(R u96 Z1636 96),(R (R Z2616 u52 52) u59 59),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R u50 Z1699 50),(R Z2695 u114 114)⟩,⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2833⟩,⟨⟨(R Z575 u108 108),Z3970,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1373 u123 123),(R (R Z2166 u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u96 Z771 96),(R Z4052 u90 90),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1545,(R u48 Z2386 48),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3741,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),(R u100 Z1778 100),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3902,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1189 u32 32),Z1979,Z2853⟩,⟨⟨Z619,Z3986,Z619,Z619⟩,Z1409,(R u44 (R Z2247 u36 36) 44),Z3245⟩,⟨⟨(R u65 Z835 65),Z4074,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1569 96),(R u48 Z2437 48),Z3500⟩⟩,⟨⟨⟨Z188,Z3787,Z188,Z188⟩,Z1057,Z1863,Z2767⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R u57 Z1229 57),(R u100 Z2038 100),Z2890⟩,⟨⟨(R u70 Z667 70),Z4010,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2317,(R u96 Z3305 96)⟩,⟨⟨Z900,Z4119,Z900,Z900⟩,(R u96 Z1621 96),(R u121 Z2532 121),Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2806⟩,⟨⟨Z503,Z3945,Z503,Z503⟩,(R Z1291 u58 58),(R u121 Z2098 121),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z704 7),Z4030,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R u48 Z2345 48),Z3351⟩,⟨⟨Z935,Z4139,Z935,Z935⟩,Z1640,Z2627,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u100 Z1720 100),Z2707⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3879,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),Z1952,Z2837⟩,⟨⟨(R Z579 u108 108),Z3974,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,(R u44 Z2175 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),(R Z4058 u90 90),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2394,Z3425⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,Z1034,(R u100 Z1832 100),Z2753⟩,⟨⟨(R u65 Z402 65),Z3906,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1196,(R u71 Z1994 71),Z2857⟩,⟨⟨(R Z628 u69 69),Z3994,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1419 96),Z2283,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4080 u107 107),Z847,Z847⟩,Z1573,(R u57 (R u50 Z2490 50) 57),Z3512⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3803,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2781⟩,⟨⟨Z460,Z3932,Z460,Z460⟩,(R u121 Z1255 121),Z2064,Z2906⟩,⟨⟨(R u70 Z674 70),Z4014,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R Z2327 u125 125),Z3318⟩,⟨⟨Z907,(R Z4123 u107 107),Z907,Z907⟩,(R u96 Z1626 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u6 Z1914 6),Z2811⟩,⟨⟨(R Z525 u107 107),Z3950,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1295 u58 58),(R Z2112 u107 107),Z3096⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2361,Z3373⟩,⟨⟨Z945,Z4156,Z945,Z945⟩,(R u1 Z1650 1),(R Z2645 u123 123),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R Z1744 u114 114),(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3883,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2841⟩,⟨⟨Z599,Z3978,Z599,Z599⟩,Z1385,(R u44 Z2226 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z814,(R Z4062 u90 90),Z814,Z814⟩,(R Z1558 u32 32),Z2401,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R (R u100 Z1847 100) u108 108),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z411 65),Z3912,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1204 96),(R u71 Z2002 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3998,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R Z2300 u61 61),Z3291⟩,⟨⟨(R u50 Z860 50),Z4086,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1579,(R u57 Z2499 57),Z3521⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3824,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),Z1883,Z2788⟩,⟨⟨Z477,Z3936,Z477,Z477⟩,(R u121 Z1261 121),(R u57 Z2074 57),Z2910⟩,⟨⟨Z682,Z4018,Z682,Z682⟩,Z1471,(R u48 Z2331 48),Z3323⟩,⟨⟨Z921,(R Z4129 u107 107),Z921,Z921⟩,(R u96 Z1632 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3579⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3861,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2815⟩,⟨⟨(R u44 Z531 44),Z3958,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1345 u59 59),Z2126,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4042,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1510 96),Z2372,Z3380⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,(R u65 Z1673 65),Z2680,Z3642⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
