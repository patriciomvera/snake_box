import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2443930 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 15906218149) (lf 16711884953) (lf 3211535)) (node (node (lf 401425) (lf 139654083887216) (lf 401425) (lf 401425)) (lf 3825655849) (lf 130857454854310) (lf 3473729)) (node (lf 10805813397) (lf 34638576148527) (lf 69826572574823) (lf 3506545)) (node (lf 100616656707747) (lf 8560262142083443753096) (lf 141303956054201) (lf 1105937))) (node (node (node (lf 73735) (lf 12214550582) (lf 73735) (lf 73735)) (lf 11745452199) (lf 8523604059) (lf 3424537)) (node (lf 1286293) (lf 12416524441) (lf 1080992019110232232) (lf 3539273)) (node (lf 10671579287) (lf 4228358193) (lf 132507192090855) (lf 3375485)) (node (lf 31338833174537) (lf 630853) (lf 210015244632158) (lf 15435874311))) (node (node (node (lf 7379454313395251101828) (lf 13422477384) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691405347) (lf 17047478430) (lf 3309863)) (node (lf 1253401) (lf 11584834533905444192282) (lf 1941613) (lf 3408225)) (node (lf 1335331) (lf 11953832472922519257092) (lf 1974385) (lf 139269)) (node (lf 58826892337187) (lf 7449731143) (lf 141304291885304) (lf 12214255633))) (node (node (node (lf 385041) (lf 15704342618) (lf 385041) (lf 385041)) (lf 31339772698647) (lf 7315431461) (lf 3408183)) (node (lf 50031738707987) (lf 16980091067) (lf 110016824881924623630434348) (lf 3506535)) (node (lf 11342749859) (lf 126457663250566) (lf 9445818464107210014896) (lf 737285)) (node (lf 3288703019) (lf 7583965257) (lf 3449251) (lf 16643981329)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 6107521051) (lf 3326223)) (node (lf 1450129) (lf 66524279136281) (lf 136905372803303) (lf 3178821)) (node (lf 1302559) (lf 69823216672815) (lf 69826572574767) (lf 3424627)) (node (lf 127005875314855) (lf 58829979607107) (lf 140754200232120) (lf 11274616839))) (node (node (node (lf 1122439) (lf 136351656640566) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 6376054815) (lf 3162395)) (node (lf 30238650343447) (lf 1116994424628641944) (lf 59930564976683) (lf 3178833)) (node (lf 14966579351) (lf 1441185969646010416) (lf 132507192058031) (lf 3539325)) (node (lf 10920724715757726105608) (lf 13758980293) (lf 141304358887647) (lf 16107044871))) (node (node (node (lf 237573) (lf 131954818023496) (lf 237573) (lf 237573)) (lf 11289668611578869858322) (lf 6376005665) (lf 3457321)) (node (lf 10330428900450345582600) (lf 103366643761306) (lf 62129722712109) (lf 3514795)) (node (lf 2886000675) (lf 43435608825923) (lf 1657386792662171728) (lf 10200743941)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 3162371) (lf 13422362641))) (node (node (node (lf 1433745) (lf 17046683738) (lf 1433745) (lf 1433745)) (lf 34638307581975) (lf 1603340847549022244) (lf 3522871)) (node (lf 12483526811) (lf 16980091037) (lf 139104127639757) (lf 3441003)) (node (lf 1368103) (lf 44535120453641) (lf 9445818463007429755056) (lf 15704342533)) (node (lf 7315267629) (lf 1080978823360118928) (lf 3383707) (lf 17046683665)))) (node (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 7449468971) (lf 745501) (lf 3195157)) (node (lf 3422740499) (lf 66524279021593) (lf 136904835915945) (lf 3342661)) (node (lf 2080595991) (lf 140200551866551) (lf 69826438324303) (lf 3408249)) (node (lf 127005875364007) (lf 13826097355) (lf 208915598770236) (lf 12482723847))) (node (node (node (lf 1122313) (lf 12482953274) (lf 1122313) (lf 1122313)) (lf 7583703087) (lf 69825364451415) (lf 3522847)) (node (lf 47830836371475) (lf 33539064487963) (lf 13355929156955920744490) (lf 3408215)) (node (lf 2214846489) (lf 1441184869865881632) (lf 131407411994831) (lf 3441023)) (node (lf 128104447402149) (lf 15906480325) (lf 140754603065566) (lf 16912449543))) (node (node (node (lf 1417361) (lf 737366) (lf 1417361) (lf 1417361)) (lf 12684927125) (lf 876643) (lf 3195179)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 68726792478765) (lf 3424613)) (node (lf 11476967587) (lf 56630687899719) (lf 1657386792661942320) (lf 12214255621)) (node (lf 129205167038635) (lf 16040714439) (lf 3227907) (lf 737297))) (node (node (node (lf 1695879) (lf 138553901154406) (lf 1695879) (lf 1695879)) (lf 11437260579666835849238) (lf 61029808136231) (lf 3440955)) (node (lf 237595) (lf 4228341807) (lf 1080994218401956012) (lf 3285391)) (node (lf 56628003282983) (lf 1477224663142137864) (lf 3080313) (lf 16643981317)) (node (lf 11879686315) (lf 52232641372183) (lf 3326217) (lf 102264782405656)))) (node (node (node (node (lf 1220741) (lf 139649252048936) (lf 1220741) (lf 1220741)) (lf 91277957943850287122169894) (lf 1024029) (lf 3211543)) (node (lf 1243008891927830532) (lf 16711622839) (lf 132506789159081) (lf 3408201)) (node (lf 6375858207) (lf 140200551833759) (lf 110620845065368920025317422) (lf 3506553)) (node (lf 1384489) (lf 5167996997) (lf 17181941948) (lf 704519))) (node (node (node (lf 79791760605864921497911300) (lf 131953878499386) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 69825364418639) (lf 3309861)) (node (lf 84023517546404981246148614) (lf 32439015923739) (lf 130857723322570) (lf 3539287)) (node (lf 270365) (lf 11880144576919061954627) (lf 140203773452495) (lf 57349)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 141304359002361) (lf 10200743953))) (node (node (node (lf 1679517) (lf 16643981398) (lf 1679517) (lf 1679517)) (lf 12617810068) (lf 6913024067) (lf 3211569)) (node (lf 1269787) (lf 8389107741) (lf 68727060930637) (lf 3359079)) (node (lf 24741763391523) (lf 98531217785703672605851654) (lf 141303419363561) (lf 13422362629)) (node (lf 129205167022243) (lf 5436465225) (lf 3318163) (lf 15704342545))) (node (node (node (lf 927837191354318982) (lf 138554169589866) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465954168982) (lf 1612345298024710182) (lf 3350935)) (node (lf 237589) (lf 4228309023) (lf 62129856929895) (lf 3408241)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 25233924152) (lf 17046683653)) (node (lf 11879686309) (lf 1540282755446259734) (lf 3260685) (lf 126454038577176))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 15906349229) (lf 136903761928345) (lf 3244303)) (node (node (lf 663569) (lf 138555109113976) (lf 663569) (lf 663569)) (lf 3825655833) (lf 127558852591782) (lf 3522881)) (node (lf 12684894365) (lf 69823216705591) (lf 62129856897103) (lf 3539313)) (node (lf 127004935774371) (lf 1663051) (lf 136904835801273) (lf 1187975))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 12819226795) (lf 6376087583) (lf 3473689)) (node (lf 1237015) (lf 16711622825) (lf 1117024664621220008) (lf 3162443)) (node (lf 12819095707) (lf 4228259873) (lf 140203907735787) (lf 3391869)) (node (lf 26940786647049) (lf 7315497029) (lf 210015244632126) (lf 15436144742))) (node (node (node (lf 237585) (lf 13422510152) (lf 237585) (lf 237585)) (lf 3691405331) (lf 139652943691934) (lf 3375401)) (node (lf 10330428900450345598996) (lf 105016045559979) (lf 7584194667) (lf 3440993)) (node (lf 2617548835) (lf 13758963909) (lf 62129856946257) (lf 1187845)) (node (lf 58827831877675) (lf 7449862223) (lf 141304291885296) (lf 12215001142))) (node (node (node (lf 647185) (lf 16107044954) (lf 647185) (lf 647185)) (lf 34638307680295) (lf 195720318304324) (lf 3424567)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 139104396091627) (lf 3539303)) (node (lf 11611185315) (lf 1646665) (lf 8892402629997261095088) (lf 1089626)) (node (lf 3020251173) (lf 101553901283135817486237712) (lf 3482023) (lf 16644186232)))) (node (node (node (node (lf 10872733828) (lf 11274993704) (lf 10872733828) (lf 10872733828)) (lf 7449485359) (lf 1558297154224209946) (lf 3358995)) (node (lf 1712273) (lf 3825541145) (lf 132506789404873) (lf 3195205)) (node (lf 2214846491) (lf 69823216672799) (lf 69826438324327) (lf 3473779)) (node (lf 100617059360931) (lf 12175256455500821782594) (lf 136904768684216) (lf 11275395112))) (node (node (node (lf 1237127) (lf 138550679928886) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 8523604047) (lf 3195163)) (node (lf 47830836387863) (lf 1531963) (lf 13355938164705535475786) (lf 3211601)) (node (lf 14966841503) (lf 1441185969646010400) (lf 140203907735759) (lf 3359103)) (node (lf 10920724719606218145800) (lf 15906480331) (lf 141304358887615) (lf 16107233392))) (node (node (node (lf 368645) (lf 136352864600136) (lf 368645) (lf 368645)) (lf 12685090981) (lf 663585) (lf 3506473)) (node (lf 119309428007061) (lf 104466155389082) (lf 8389501035) (lf 3539297)) (node (lf 3422871587) (lf 47833655337027) (lf 1657386792662171696) (lf 10201636888)) (node (lf 10994736874783114616866) (lf 14966972619) (lf 3187075) (lf 13422960712))) (node (node (node (lf 1695889) (lf 128658296356966) (lf 1695889) (lf 1695889)) (lf 11437260579666835947558) (lf 195720318058532) (lf 3178809)) (node (lf 12483543195) (lf 1135011022429847708) (lf 139104127639725) (lf 3457387)) (node (lf 30239321546787) (lf 1477224663142154308) (lf 811059) (lf 15704563818)) (node (lf 4094009381) (lf 1777813) (lf 3178761) (lf 17046839422)))) (node (node (node (node (lf 303109) (lf 131952670539816) (lf 303109) (lf 303109)) (lf 4228243495) (lf 8389353549) (lf 3227925)) (node (lf 10109040946669330530323) (lf 11511308765289750265880) (lf 128108608430249) (lf 3162439)) (node (lf 4228112411) (lf 140200551866543) (lf 69826438324271) (lf 3424633)) (node (lf 6715398561535624495238) (lf 15705145547) (lf 141304224653501) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 12482986042) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 52232909938719) (lf 3522851)) (node (lf 47832446984211) (lf 33539064422427) (lf 13355938164155175485482) (lf 3424599)) (node (lf 2214846489) (lf 4765294659) (lf 131407411994799) (lf 3473791)) (node (lf 128104447385737) (lf 1062963875027697860) (lf 140754603065534) (lf 16912539772))) (node (node (node (lf 1679505) (lf 15435874390) (lf 1679505) (lf 1679505)) (lf 12617973924) (lf 811075) (lf 3260715)) (node (lf 7969822186296669536392) (lf 8389107771) (lf 8389533805) (lf 3457381)) (node (lf 11476983971) (lf 47834057990211) (lf 1657386792527724592) (lf 12214902838)) (node (lf 102816082649251) (lf 16040845519) (lf 3260675) (lf 1187930))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 11437260579116744491030) (lf 1612349146651181126) (lf 3178813)) (node (lf 4093911069) (lf 4228341791) (lf 1135037413930401964) (lf 3309935)) (node (lf 56628540153895) (lf 128106595147973) (lf 25233924152) (lf 16644087928)) (node (lf 11611234469) (lf 188022797295686) (lf 3178765) (lf 109961363914776)))) (node (node (node (node (lf 1351813) (lf 102266795671606) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 1826911) (lf 3277079)) (node (lf 10537345173) (lf 101717107875993) (lf 136904835670185) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 860289795624386718) (lf 110621361578709332567638062) (lf 3539321)) (node (lf 26940786663461) (lf 630859) (lf 16980476092) (lf 1106006))) (node (node (node (lf 110512261243017) (lf 136351925076026) (lf 110512261243017) (lf 110512261243017)) (lf 797232803100295312) (lf 69825364418591) (lf 3162407)) (node (lf 100615985504407) (lf 11584834534455804051498) (lf 130857723322538) (lf 3391835)) (node (lf 270361) (lf 1613893) (lf 140203773452463) (lf 1105925)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 141304359002353) (lf 10201735192))) (node (node (node (lf 1679533) (lf 16912449622) (lf 1679533) (lf 1679533)) (lf 103366442385556) (lf 6913024035) (lf 3244337)) (node (lf 50031738724379) (lf 11658900734477227884572) (lf 68727060930605) (lf 3408231)) (node (lf 2751766563) (lf 98531217821735768159698950) (lf 141303419347177) (lf 13422862408)) (node (lf 837765199746654370) (lf 7583965263) (lf 3326211) (lf 15704662122))) (node (node (node (lf 1187857) (lf 139653681234026) (lf 1187857) (lf 1187857)) (lf 101167352037526) (lf 1612349146650951718) (lf 3375425)) (node (lf 499741) (lf 8523341879) (lf 69826572574827) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 25233924152) (lf 17046741118)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3293453) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 136354006106264) (lf 3260687)) (node (node (lf 1187977) (lf 139654620758136) (lf 1187977) (lf 1187977)) (lf 8120639543) (lf 1071984270166769830) (lf 3547567)) (node (lf 12684861589) (lf 69823216705583) (lf 62129856897071) (lf 3359091)) (node (lf 100617059377319) (lf 58829979623499) (lf 140754200363224) (lf 10200743943))) (node (node (node (lf 319495) (lf 128655075131446) (lf 319495) (lf 319495)) (lf 16040452267) (lf 6376054863) (lf 3490073)) (node (lf 30238247673875) (lf 16711622809) (lf 1925227) (lf 3195211)) (node (lf 14966579355) (lf 4094107697) (lf 140203907735783) (lf 3416479)) (node (lf 10920724719606218145828) (lf 893005) (lf 210015244501054) (lf 15704342535))) (node (node (node (lf 368657) (lf 126457259802696) (lf 368657) (lf 368657)) (lf 3959840803) (lf 778321) (lf 3408169)) (node (lf 10330428896601853558792) (lf 104466222637226) (lf 68727060930667) (lf 3473761)) (node (lf 2885984291) (lf 112163609419908) (lf 62129856946225) (lf 1089553)) (node (lf 58827831894059) (lf 14027448519) (lf 141304291852528) (lf 12482723857))) (node (node (node (lf 9961593105864873607174) (lf 16643981402) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307680279) (lf 195720318304292) (lf 3473719)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 132507057873101) (lf 3359083)) (node (lf 11611218085) (lf 44535120453701) (lf 9445818464107209818288) (lf 15435874309)) (node (lf 3288703013) (lf 132505178579145) (lf 3514795) (lf 16912449553)))) (node (node (node (node (lf 1089541) (lf 11275026472) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 745549) (lf 3424531)) (node (lf 1543675923) (lf 8120639529) (lf 132506789404841) (lf 3227973)) (node (lf 2214846487) (lf 105015911309487) (lf 61030076833871) (lf 3252619)) (node (lf 127005338427555) (lf 12175328513094859710530) (lf 2072701) (lf 12214255623))) (node (node (node (lf 1368199) (lf 139650191573046) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 8523603999) (lf 3277083)) (node (lf 47832447000599) (lf 34638710399027) (lf 13355938164705535475754) (lf 3342673)) (node (lf 8191210140627843104918) (lf 1441185969645944864) (lf 140203907735727) (lf 3383707)) (node (lf 10920724719606218129416) (lf 14027432133) (lf 141304358756543) (lf 16643981319))) (node (node (node (lf 630789) (lf 138551887888456) (lf 630789) (lf 630789)) (lf 12685090965) (lf 193520355377184) (lf 3522857)) (node (lf 6789122479188201341064) (lf 1548349) (lf 7315742797) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 47834058006599) (lf 13577312605488510795824) (lf 11274616837)) (node (lf 10994736881380184383522) (lf 16040714443) (lf 3195139) (lf 704529))) (node (node (node (lf 1302663) (lf 131956831289446) (lf 1302663) (lf 1302663)) (lf 11437260579666835947542) (lf 1892455) (lf 3359035)) (node (lf 1286173) (lf 1564735) (lf 139104396091597) (lf 3342701)) (node (lf 56627600613411) (lf 1477220814650114056) (lf 24831082546) (lf 16107044869)) (node (lf 7315365933) (lf 1613973) (lf 3211529) (lf 92369177608216)))) (node (node (node (node (lf 565253) (lf 136350717116456) (lf 565253) (lf 565253)) (lf 7449468967) (lf 8389353501) (lf 3277077)) (node (lf 1220629) (lf 12416639145) (lf 136905372803273) (lf 3342663)) (node (lf 4228112407) (lf 140200551866527) (lf 69826438291535) (lf 3449251)) (node (lf 8486285992611741450374) (lf 15705161931) (lf 17181941996) (lf 13422362631))) (node (node (node (lf 79790579942186610048679940) (lf 126456320278586) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703085) (lf 69825364451407) (lf 3178789)) (node (lf 47832447049751) (lf 34638576115755) (lf 131407546245323) (lf 3473751)) (node (lf 270367) (lf 5033730115) (lf 140203773485263) (lf 3506559)) (node (lf 6789194545579406164104) (lf 1695823) (lf 140754602934462) (lf 17046683655))) (node (node (node (lf 1417349) (lf 15704342614) (lf 1417349) (lf 1417349)) (lf 12617973908) (lf 811043) (lf 3457325)) (node (lf 7969822190145161576584) (lf 68723570860077) (lf 7584194637) (lf 3506533)) (node (lf 93469629776035) (lf 56630687883331) (lf 132507192107241) (lf 12482723845)) (node (lf 129204361715875) (lf 8781650092566125297862) (lf 3285391) (lf 15435874321))) (node (node (node (lf 1695903) (lf 131957099724906) (lf 1695903) (lf 1695903)) (lf 105015777091751) (lf 1612349146651181094) (lf 3195197)) (node (lf 270365) (lf 8523341883) (lf 1135039063399170220) (lf 3342703)) (node (lf 56628003266595) (lf 128107668906183) (lf 25233924152) (lf 16912449541)) (node (lf 12684992683) (lf 188022797295638) (lf 3195149) (lf 10201251864)))) (node (node (node (node (lf 1613957) (lf 109963377180726) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 6376087639) (lf 3375385)) (node (lf 10537345173) (lf 136901614297257) (lf 1117024664621465800) (lf 3457353)) (node (lf 10805829783) (lf 1144019321196232862) (lf 110621361578709332299202606) (lf 3187075)) (node (lf 31338833174565) (lf 5436448837) (lf 2089087) (lf 737287))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1080961229026328720) (lf 17047478478) (lf 3211559)) (node (lf 86871620378758) (lf 11584834534455804051482) (lf 129758144315562) (lf 3318163)) (node (lf 88521290514576) (lf 4899512387) (lf 8855513644349823500462) (lf 1089543)) (node (lf 8560118009301034107016) (lf 6375989323) (lf 141304358969585) (lf 11274616849))) (node (node (node (lf 918828892453732484) (lf 17046683734) (lf 918828892453732484) (lf 918828892453732484)) (lf 1499191) (lf 7181459523) (lf 3277107)) (node (lf 50029859659795) (lf 12685107373) (lf 8389501005) (lf 3424615)) (node (lf 3020234789) (lf 127007486189767) (lf 141303419347153) (lf 704517)) (node (lf 1053937981860438178) (lf 62127843418185) (lf 3350935) (lf 16107044881))) (node (node (node (lf 139273) (lf 136355548954736) (lf 139273) (lf 139273)) (lf 104465886920854) (lf 128108608413863) (lf 3408193)) (node (lf 10537361557) (lf 8523341871) (lf 62129856929871) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 141303956185305) (lf 139271)) (node (lf 15906250925) (lf 16711885001) (lf 3326221) (lf 131951596797976))))) (node (node (node (node (node (lf 1335429) (lf 102265856147496) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 6376087627) (lf 3293455)) (node (node (lf 1319057) (lf 139654889193596) (lf 1319057) (lf 1319057)) (lf 66524279136297) (lf 130857387475110) (lf 3424579)) (node (lf 846764701413228692) (lf 69823216705567) (lf 69826572574799) (lf 3391859)) (node (lf 127005338443943) (lf 58829979639883) (lf 140754200363192) (lf 10201653272))) (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 12819226791) (lf 8523604055) (lf 3522841)) (node (lf 47830433718291) (lf 136901614182553) (lf 61030211084363) (lf 3342667)) (node (lf 12819095703) (lf 11806195463340117327904) (lf 132507192058063) (lf 3441021)) (node (lf 10920688686960707141640) (lf 14027432139) (lf 1720444884026638398) (lf 15704580202))) (node (node (node (lf 630801) (lf 128656283091016) (lf 630801) (lf 630801)) (lf 3959840787) (lf 778273) (lf 3424553)) (node (lf 10330428900450345598984) (lf 104466222637210) (lf 62129722712141) (lf 3490145)) (node (lf 3422855203) (lf 1630279) (lf 62129856716849) (lf 1187973)) (node (lf 58827831861283) (lf 14966989007) (lf 141304157634800) (lf 12483436602))) (node (node (node (lf 1302673) (lf 16912449626) (lf 1302673) (lf 1302673)) (lf 30239992635415) (lf 195719646969892) (lf 3506487)) (node (lf 10604478619) (lf 16980091053) (lf 132507057873069) (lf 3391851)) (node (lf 774711505958748292) (lf 40136939708425) (lf 9445818464106941382832) (lf 15436128358)) (node (lf 4094042157) (lf 941365585509941392) (lf 3547567) (lf 16912621692)))) (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 4228243499) (lf 1024091) (lf 3178773)) (node (lf 1812127763) (lf 8120639513) (lf 136904835915977) (lf 3293509)) (node (lf 4228128799) (lf 105015911309471) (lf 61030076833839) (lf 3375481)) (node (lf 127005875298467) (lf 129206509478091) (lf 8389500989) (lf 12214919222))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 3288719401) (lf 52232909938767) (lf 3359007)) (node (lf 30238650327059) (lf 33539064487979) (lf 13355938164705535279146) (lf 3359063)) (node (lf 1318945) (lf 1441185969377509408) (lf 140203773485287) (lf 3408255)) (node (lf 92919941079177) (lf 15906513101) (lf 140203773386943) (lf 16644104312))) (node (node (node (lf 9887797121271134814212) (lf 139651399532616) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12416491669) (lf 843875) (lf 3162411)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 7315742765) (lf 3391845)) (node (lf 11208532131) (lf 56630151028807) (lf 13577312605488510795824) (lf 11275378728)) (node (lf 102815948431523) (lf 14966972615) (lf 3219847) (lf 1187926))) (node (node (node (lf 1433735) (lf 136354877866086) (lf 1433735) (lf 1433735)) (lf 11437233557518980268054) (lf 56631493189671) (lf 3391803)) (node (lf 4093878299) (lf 4228341815) (lf 139104396091565) (lf 3211631)) (node (lf 30239724216359) (lf 1477224663142154248) (lf 2039929) (lf 16107217008)) (node (lf 90673421238059478307651620) (lf 14497120404) (lf 3227913) (lf 100065759117336)))) (node (node (node (node (lf 1122437) (lf 138549740404776) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 1024077) (lf 3162391)) (node (lf 1243008891726479364) (lf 12416639129) (lf 136905372803241) (lf 3375433)) (node (lf 6375596055) (lf 140200551833775) (lf 69826438291503) (lf 3473785)) (node (lf 8486322024707295297670) (lf 1679437) (lf 140754468831420) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 128655343566906) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7583703081) (lf 69825364451359) (lf 3227941)) (node (lf 84022336846697872777953286) (lf 34638576115739) (lf 131407546245291) (lf 3490135)) (node (lf 2214830105) (lf 5033746499) (lf 140203773485231) (lf 3539327)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 140203706269886) (lf 17046757502))) (node (node (node (lf 1417373) (lf 16107044950) (lf 1417373) (lf 1417373)) (lf 12349374612) (lf 7181492323) (lf 3457327)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 7584194605) (lf 3539301)) (node (lf 1351717) (lf 56630687948871) (lf 141303419363565) (lf 12483338298)) (node (lf 129205167055019) (lf 1712209) (lf 3293443) (lf 15436226662))) (node (node (node (lf 1695919) (lf 136355146301546) (lf 1695919) (lf 1695919)) (lf 104465954168998) (lf 13208364209366475784230) (lf 3277117)) (node (lf 4093878293) (lf 4228309039) (lf 1957999) (lf 3375473)) (node (lf 56628540137507) (lf 128106595131529) (lf 25233924152) (lf 16912523388)) (node (lf 15906218155) (lf 188022327394326) (lf 3244301) (lf 10201284632)))) (node (node (node (node (lf 1105927) (lf 12214517814) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 6376087631) (lf 3408153)) (node (lf 1253525) (lf 136901614297241) (lf 1117024664621465768) (lf 3490121)) (node (lf 12819112095) (lf 1144019320927797406) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 26940786663433) (lf 663629) (lf 69826438225983) (lf 1106010))) (node (node (node (lf 7379382255801213173892) (lf 139650460008506) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3959873587) (lf 14966964382) (lf 3227943)) (node (lf 100066162565254) (lf 11584834534455803985946) (lf 130857655943338) (lf 3375457)) (node (lf 88521156264080) (lf 5167980613) (lf 9372026984762097385646) (lf 1106053)) (node (lf 1400875) (lf 6375989319) (lf 141304224751857) (lf 11275477032))) (node (node (node (lf 253969) (lf 15435874394) (lf 253969) (lf 253969)) (lf 31339772796951) (lf 7181459491) (lf 3359031)) (node (lf 50031738740763) (lf 12685107357) (lf 8389500973) (lf 3457383)) (node (lf 10773096719422698307588) (lf 113263121064070) (lf 9445818464107210014928) (lf 1089622)) (node (lf 1053944579064430763) (lf 7583965261) (lf 3416479) (lf 16107315312))) (node (node (node (lf 270353) (lf 138554572243056) (lf 270353) (lf 270353)) (lf 1515577) (lf 130857454854342) (lf 3440961)) (node (lf 12684861595) (lf 8523341855) (lf 62129856929839) (lf 3482023)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 141303956185273) (lf 1187847)) (node (lf 12684992677) (lf 14564270233) (lf 3162383) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95a444c28d1009 0xa142bc488b813e 0x22360b082568af3 0x1c3a447c09f0016) (w 0x15b42b987050e5a 0x224e2f087269123 0x180244ac60100c9 0x1403285cd0e3e)) (q (w 0x22660bb8179112f 0x17244dc3030b45 0x11ca44ec4eb09d2 0x1c3c2b8489f8db2) (w 0x228e35788a18bd2 0x1c3c452c72d0cbd 0x172438e85f2914f 0x12454c005009e))) (q (q (w 0x13e423a45c98b92 0x13c2e785f49157 0x172457c601115b 0x12ec25f82030756) (w 0x22ce172889c9163 0x9aa44fc5e9113d 0x2b413648b582e6 0x22e62f186d2916f)) (q (w 0xd1c1ea48bb88c6 0x22f637f86de87ab 0x2cc44c48bf8cca 0x1c943884899816a) (w 0x16ec2d848c18d9e 0xeac2ca48c38a56 0x231e2de85b0918b 0x1b92464c22b00f1)))) (q (q (q (w 0x232e39086e58e5a 0x120a466c521097d 0x12b2467c1830922 0x12fa468c4510986) (w 0xf4446448d383b2 0x1a8c38e86889193 0x72610281c891ab 0x1b6246bc44f08c9)) (q (w 0x1bc432948d98e5a 0xa6413d48db8c5a 0x237e292856691bb 0x2386217835707e5) (w 0x1d64471c35106d9 0x239e38a873091cb 0xf0c23948e98d66 0x15ea475c35707e6))) (q (q (w 0x1a7a476c5e30e2e 0x23c61b688ef8bca 0x1922479c8ef0c95 0x23d60d688ed91da) (w 0x1cec187830d00f1 0x1c3431f48f78e86 0x23e637f87168c7f 0x1b3c47dc44f08cd)) (q (w 0x4c2bb87110bbe 0xd3c23948fd802a 0x240638a86fa91ff 0x1cb439549038e26) (w 0x162a483c70f120b 0x241434b49098546 0x14041b8890b8b46 0x1c142b6490d87c2))))) (q (q (q (q (w 0x119c36687058bd2 0x9ea487c0150026 0x241c2ba4911852a 0x245627b84809227) (w 0x6a247cc8f90c91 0x4c00788ed91da 0x169248cc74d122f 0x113c487491b8842)) (q (w 0x24760c4827a921f 0x16ca48fc7250e45 0x6a43a649218a4a 0x24962f186489247) (w 0x1d92493c29904f1 0xdb43a683510312 0x24ae17082c69253 0x24b62f4872b0b49))) (q (q (w 0x1692497c5070b41 0x1db2498c575120e 0x1c7c3154933892e 0x1940728601126b) (w 0xb4c1638754926f 0xf0c2d14939859a 0x126c484493b8b4a 0x24fe0b98764927b)) (q (w 0x25062f087130ae5 0x5cc3a649438cfe 0x251624484970eca 0x251e38987150cfd) (w 0x1c4a4a4c2cd0655 0x1cb433d494b8bc2 0x168a4a7c65f129b 0x1b2431248e791ce)))) (q (q (q (w 0x15d4064871912a3 0x2556277805c92a7 0x1db24abc7250d9d 0x3c4a2837107c2) (w 0x244c2d04945802a 0x179438c857492b3 0x3c24d892292b7 0x5a446e49238026)) (q (w 0x257e14c858892bb 0x249a4b0c4890b09 0x624488496385da 0x44007895292cb) (w 0x259e450872a92a7 0xa3c4a949698b46 0x16c24b5c13b12a7 0x255c322496d8a72))) (q (q (w 0x10c4105893692df 0x1ce42d285a30872 0x24de02487410002 0x24e416983110ea9) (w 0x24dc3bc85b90eea 0x24de06c832b065e 0xb1a49cc4270b49 0x24a43ac49718622)) (q (w 0x5a42c389230352 0x4c00788dd0532 0x6242404929802a 0x1a7449b892892e7) (w 0x178c395867f0c92 0x188431185e90bc2 0x4400780c90c3a 0x115c2658468926f)))))) (q (q (q (q (q (w 0xc9416d8219039a 0x12400a80130006 0x1cac2f486cd0096 0x73639985e30cae) (w 0xf8c10cc35107e5 0xcb41188427089a 0x194c0328517039a 0x175433986a90c02)) (q (w 0x18b41da85cb0b9e 0x38c47b86290c56 0x1d0400087390eaa 0x1afc33d804d0092) (w 0x1784359872b0bd2 0x140423a404d8e62 0x16fc3b681cd889e 0x1d622eac2d30eea))) (q (q (w 0x125c48483fd0432 0x1acc2ce85c3084e 0x1d942c687310bc2 0x19440e546298312) (w 0x15ac22b85cf0576 0xf6c03284750c02 0x109c1188501089a 0x18a43ba85bf0eda)) (q (w 0x1b7402685d5065a 0x178433d86bf0cde 0x1cbc39885e90bbe 0x1d0400187390e56) (w 0x6243b281690096 0x1d3446e89271272 0xdb2001c9370516 0x1db41a885011216)))) (q (q (q (w 0x1d9424d84970eb2 0x1d3446e81890b0e 0x9fc00a800f0516 0x1361fe88e48097) (w 0xd442eac44f08f1 0x62424d87650eb2 0x113c239462982d2 0x24dc001804a8c5b)) (q (w 0x4ec3ae80ad0ea2 0x392001c0a30222 0x18042e7862b081e 0x19ec196823100ca) (w 0x1243a080010e72 0xfcc20e87608093 0x24241fe875906a2 0x17a435786d90c52))) (q (q (w 0x1d541da82d30092 0xc64188876500f2 0x23744938189030a 0x1dd43b6828b0e9a) (w 0x1d0c39d85b90b7a 0x23c43704049926e 0x1d64025c62906a2 0x6242c387650936)) (q (w 0x3c145874d11ba 0x1240c2c27f002a 0x28c49b80030ef2 0x2b43a8813b0222) (w 0x1d4405189630eba 0x2552001c75d015a 0x4c47d404989da 0x177c3678601802a))))) (q (q (q (q (w 0x18a63b285710e22 0x4ec00189530ee1 0x18ae38a86468007 0x1932323c5150b41) (w 0x25bc300464d8bce 0x195e34b836c8ca7 0xdc2339c2990b15 0x249c3a8474187c2)) (q (w 0xf8449948e585f6 0x25140d483710e9a 0x191400a8013001e 0xbb447248f18d32) (w 0x54007890c91cb 0x23ee13f858891ef 0x1d52485c6010ec9 0x16e4188877505a6))) (q (q (w 0xbb419589390ef2 0x18742f4872b124e 0x32431085e10cfe 0x1d4409d800f0022) (w 0x192434e8928921b 0x3c06486230bc6 0x28c486813b0022 0x188e3ae80ad0ea2)) (q (w 0x12443ac804b0ec9 0x12e00a800f127a 0x2374025828b0e99 0x132486c27f0b16) (w 0x24e439585e90d2e 0x5400783110ef2 0x3c32b404d85da 0x15ac23c4657802a)))) (q (q (q (w 0x17a433686d9057a 0xff43ac83510cae 0xbb4026875505a6 0x23dc1fe8758809b) (w 0x16fc2dc876d0ef2 0x1d94176804d0eea 0x5a4145874d0312 0x136486892711ba)) (q (w 0x61232bc3e10899 0xc0518623009a 0xe3ae80ad0ea2 0x13619785470899) (w 0x61603285dd0c11 0x1d02304c173122d 0x1dc2311c015001e 0x18a2001c00312d6))) (q (q (w 0x134c2c846298312 0x11ca3a0c2d30cdb 0x243622b88f786a2 0x244233ac71f0ce9) (w 0x194c3b246298c52 0x168c2f187328ca7 0x180428086d38da6 0x242a494c4910eca)) (q (w 0x194c49149338912 0x23643664653891e 0x24de11b81ac9247 0xa944a2c4010b15) (w 0x2556001874912a7 0x34c1f783770081 0x24cc3b6809f1252 0x24e439585e90d9a))))))) (q (q (q (q (q (q (w 0x28c3a1873b001a 0x15f40018749054a 0x1d744aa80a311ca 0x18044ab88f091cb) (w 0x124449e87650eb2 0x123c49f865291e3 0x1d3404f80d30082 0x1d0c39d800d11e2)) (q (w 0xc3a482a50146 0x34c080813c91e3 0x12c329804101aa 0x249c46e831902d2) (w 0x23943bc88f10ea2 0x1cec00689550afa 0x1d2415280a30e86 0x1622329c75d0006))) (q (q (w 0xa9432988e58802 0x1aba329c0030e92 0x1c5435948f18e5a 0x24a647483f28d67) (w 0x24ce1a884271272 0x1dc249fc2fb0b49 0x109c49f46538ca6 0x1244487876492c7)) (q (w 0x97e12f82810e9a 0x34c080811f0279 0x3424a804101aa 0x1d2405187430e76) (w 0x242a487c57d0006 0x188c3b6496b891e 0x1b3c34f896b0eb2 0x191432585df0bca)))) (q (q (q (w 0x243c3b68237034e 0x172c33582930332 0x249c46e861702d2 0x1ce412f87510172) (w 0x28c009800f0002 0x194c13f89550006 0x248c23c40018ee2 0x113c1a886010173)) (q (w 0x124449e87650eb2 0x97e13082810e9a 0x12a130c497121d 0x27c069404b8afa) (w 0x177c367896b0082 0x1d3411b81a70c8a 0x5a4130876d0096 0x97c3a8892711ba))) (q (q (w 0x1cec009800f001a 0xc3a480a30e86 0x413f89550afa 0x1c82000c6530ee2) (w 0x1abc1f9404b920a 0x100447d425f8bd2 0x9ea130c0030e92 0x4130429382d2)) (q (w 0x161a000c7710ca6 0xa942c44261854a 0x3c11b88f48c2f 0x5a424046538026) (w 0xbec2d1466b922e 0x13dc29287790d3f 0x1cac47ac66b0e73 0x15d43b2870f0bd2))))) (q (q (q (q (w 0x1d44329876d0c12 0x1d24150874d052e 0x1db247dc0010006 0x1d9433586530e72) (w 0x34c01d874d0c12 0x1c3c2f4872b013e 0x1d2405180010aea 0x102487c8fb0006)) (q (w 0x34c4878923911e 0x1d0c39d800d013e 0x23ec00187490146 0x9540978948921f) (w 0x178433f809f01a2 0x9e417685750e26 0x1d24051890f0ea2 0x243e47d80010006))) (q (q (w 0x238e00a800f11c5 0x24624a4c3031271 0x28c13d81690312 0x149424049198002) (w 0x2c4b1814f0ef2 0x1d9448c875104ae 0x1d64311876d11c6 0x1cac34e809f07fe)) (q (w 0x1c3c38b85e90bc6 0x1cec006875d0aea 0x23ec00080030e92 0xd1c24348fb921e) (w 0x122c3ac836d121f 0x1db43b281690ab2 0x1d343298609122e 0x3c14b82a10ea2)))) (q (q (q (w 0x1a740018749002a 0x42b987170bc6 0xfbc1bb89228c13 0x3404f860901a6) (w 0x1d2405187430e76 0x121a304c8fb0006 0x12343a6891702d2 0x1d941a3876d0ab2)) (q (w 0x1d64471836d0c46 0x178c34e875d07fe 0x3c304857b0e2e 0x40018749002a) (w 0xa343a6460991f6 0x194e37f869c8c47 0x15c247dc9670b49 0x1d4248bc5df0e22))) (q (q (w 0x182405182850c52 0x430486230002 0x188e260846a8c13 0x1d22314c8c10ae1) (w 0x223a48cc0030542 0xc3a4873b001a 0x13dc2d0488f9232 0x1db424588f49233)) (q (w 0x6b40b982370eca 0x178c39586490352 0x15ec38787170bd2 0x4c00782970ea2) (w 0x1d3414680030e92 0x120247ac001111e 0x23f400049238916 0x1d4408f827891fb)))))) (q (q (q (q (q (w 0x14a4293873900f2 0x8dc3b6848b0cd6 0x178c3958649035a 0x15ec38787170bd2) (w 0x1d941ff809f01a2 0x4c00788f511fa 0x1d2405187430e76 0x1d34000828d0006)) (q (w 0x188c2b2466b911e 0x1d2414b87510e72 0x1c3c2f4872b0006 0x8b438885df0d9e) (w 0xdc41eb88e30eca 0x8dc3b680150d3a 0x1c5c2f18649035a 0x4c146800f0af6))) (q (q (w 0x1d3433587590eba 0x18260008609111e 0x17a43958739090d 0x1d940d481690e1e) (w 0x1a741b6834711c6 0x6b411b876d002a 0x15ec38b85e30c92 0x1d741468013001e)) (q (w 0x19ac000874d0eb2 0x9ec3a84623911e 0x5a405186090c46 0x1c5c2f186490352) (w 0xa3400780130af6 0x6447874d0002 0x14c04584f30ad1 0x23141c845e380a2)))) (q (q (q (w 0x188e0c481ba8c13 0x1bca324c71d0d45 0x19428c86070d7a 0x19ae2b487de8a33) (w 0x1efa2e4c5cb0b91 0x1f0a34ec4930522 0x1f8a351c1bb0312 0x17cc02747398ae2)) (q (w 0x2242dd88de911f 0x4ec06148c58116 0x16cc2dd87de91bf 0xdea471c4f709f2) (w 0x1e0c24c88f586c2 0x11b4045808500d6 0x255615181bc91fb 0x25ae0448085092e))) (q (q (w 0x11cc4b7c3510f9d 0x25de170859892eb 0x25e603480670636 0x25e428588e30fd5) (w 0x13dc2b284f3052a 0x224029805112ea 0x1c3c2f486d90116 0x1f2c4b587e30aee)) (q (w 0x11440ab833b11fa 0x25bc23c48e38fb6 0x1b6447181b502d2 0x2142bb870f0bd2) (w 0x1f2c4b587e30112 0x11440ab833b11fa 0x222c3dd48e38fb6 0x1b6247ec27f051e))))) (q (q (q (q (w 0x238a450c4751142 0x118c4b587e311fa 0x1b3c0ab87db08a2 0x1f0c11f87c691c7) (w 0x11442b6829505c2 0x5a445048fd8e0e 0x1f8c2cb88fd036a 0x15a43f384f7092e)) (q (w 0x238c26084cb0aca 0x11440458089010a 0x1f4a450c1570fb6 0x16ec471c7e7081e) (w 0x1b6423a850b0fd6 0x1f8c2b8870f0bd2 0x6d40de81690afa 0x23f62288089010a))) (q (q (w 0x25ae09a82f9065d 0x17fc32c80650472 0x143c28685cb0b9e 0x13c4ba85f30bea) (w 0x118c1d082d905ae 0x1d0c03d84cb0b22 0x1c8c36784510efe 0x1b6413f85410332)) (q (w 0x178433f870f0bd2 0x16043f185710e26 0x1a7a286c2950f86 0x13dc23b45cf8a16) (w 0x6dc2b1834702d2 0x1f2c19d849906f6 0x13cc265850d08c6 0x173c3f585bb0fce)))) (q (q (q (w 0x14c02882950f86 0x11440458089010a 0x17a439586d90d9e 0x16043f185710e1e) (w 0x55c45087db11fa 0x1e0c24d88f488ef 0x1436045808500d6 0xf842a4889f0ded)) (q (w 0x1f2c3e785cf86a2 0x143619d846d0a1a 0x18e42ec868f0681 0xe741b281e502be) (w 0x15242a581430666 0x1b6437d847508e6 0x1c3c38985e90bc2 0x118c28687e30ae2))) (q (q (w 0x13e40cc86cf0e86 0x114423b87df0986 0x79419844778fb6 0x1774353450d83d6) (w 0x258c3e745d98716 0x17d605683f68bbb 0xdec44fc34707ed 0x23d62c887e69143)) (q (w 0x1f3c1fa841d0fa5 0x7ac0f2832891fb 0x21404f80cc92eb 0x22bc0324979810e) (w 0x28c1508978915f 0x1abc47e80ad0f76 0x1f3c2b8870f0bd2 0x173638f85cc91fb)))))))) (q (q (q (q (q (q (q (w 0x6d24bcc2ed04f9 0x23f43e18189052a 0x1f5c0ab8089010a 0x130c23148fd88ee) (w 0x239c331497b88a2 0x12444aa497d84d6 0x11dc3eb88fd0fc6 0x11de0ab8089010a)) (q (w 0x154c47ec9010c41 0x1f0c0568237018e 0x1652480c27f0532 0xb8418e89558b72) (w 0x249c47a806900ce 0xa6412982cd017a 0x23d620080670f06 0x16444bfc2cd04a5))) (q (q (w 0x240609d89009303 0xb843e3823f0ad9 0x260412987e71307 0x13c447a87c31202) (w 0x14c028854107c2 0x1c1c0ab87db08a2 0xcc3e784610e46 0x11dc3df84010f76)) (q (w 0x24062df859491eb 0x1faa4c0c3eb04ad 0x5cc17d87d7118a 0x176a462c26f04da) (w 0x141de841d0bb2 0x231412184ab07ea 0x18742f4865f0d5e 0x13dc056813b018e)))) (q (q (q (w 0xa642b385e30f86 0x260413f85810b06 0x1eec01988f50fbe 0x22419f833d0802) (w 0x11443bf87430116 0x56c37381570fb6 0x1f3c23084770f7e 0x2142c188a08bb3)) (q (w 0xff43e548a18116 0x132c2c845d98bb2 0x19aa47ac7e7118b 0x22c04484c10986) (w 0x261604a82568cd7 0x1f9c480c9010fbd 0x118c26084cb0986 0x18724c3c7db08a2))) (q (q (w 0x161a32fc65f0e5a 0x261a4c4c4890b7e 0x3222ecc6cf0bb2 0x19fc31283310346) (w 0x1c4c38c85e10bca 0x2614148813b0af6 0x5cc23c45e5859a 0x2616260859a8c4b)) (q (w 0xa5c12c89830f85 0x17943f140cb8196 0x1efc44587bb0bb2 0x9b22f2c15708ee) (w 0x94a4c1c0ad05de 0xdb22f2c1570bca 0x118a4c3c33d0696 0xfac12c498b867e))))) (q (q (q (q (w 0x27c12c498d82ae 0x23d40ab80ca931f 0x1f5a065c2cd08a2 0x16cc27b852508ea) (w 0x66c3f587df0b76 0xcc417682f5046e 0xb843e3813b0656 0x1b6422888c50fce)) (q (w 0x178433f870f0bd2 0xb3413f85770e26 0x17944c680cb0f76 0x11dc3df85d90fc6) (w 0x32e3ed87070e46 0x32a23bc50b08e9 0xa740de45d9922e 0x154a2f2c089010a))) (q (q (w 0xf842a448f587c2 0x263614c8252922f 0x1f5a449c8930da1 0x125c24887df1156) (w 0x2140da81bd02d2 0x66c2a549918112 0x265611f826c9327 0x1f9c23188931189)) (q (w 0x19ac22882cd05c2 0x23d43e549978fb6 0xcec3ef88a1046e 0x96417089970bc6) (w 0x1f3c05688df012a 0x1ac430f81570112 0x1604335827f0df2 0x1f0c15187bf0b06)))) (q (q (q (w 0x177c15287bb0532 0x17643f187db0196 0x22861a384828cd7 0x9b44cbc0ad0f9d) (w 0x1f1c177823f1333 0xa943e187bb0cd6 0x177c330827f0532 0x19ae2ec87e30196)) (q (w 0x3224cdc15704ad 0x68c193499d8516 0xbb409d828b0192 0x94c3e182cd04f2) (w 0xa2c46f80a3015a 0x266c04a87cf02ae 0x10043dd499b8f7e 0x11440ab89911336))) (q (q (w 0x1b6c2ec87e30cd6 0x32c2ef861f0cfa 0x109c2d040cb8fb6 0x264627b87eb0cd7) (w 0x266e2f086d108c9 0x1f9c26588c50e4e 0x267e06587db08a2 0x1fac4d0c4fb0cd5)) (q (w 0x268e2df85b90fbe 0x1f0a4d2c24d0b0d 0xfe40b980a311ba 0x16c424b841b0f7e) (w 0x142c27c87eb0fbe 0x11e4239816909ee 0x13c42ca49a786a2 0x1f2c4d387d70912)))))) (q (q (q (q (q (w 0x17a435786d907fa 0x1444d284650d9a 0x32c3ed845100a6 0x11924d2c2cd133e) (w 0x268c39585e90d9a 0x32c3ed8451134a 0x1a0a4d1c2cd133e 0x130c48045e78bce)) (q (w 0x1f6c4cf89a30982 0x15da341c7cf059a 0x177c3888901851e 0x1f6c22884650d9e) (w 0x267e34187e30196 0xcaa4d1c5bb0b29 0x269e17a89a58276 0x268c3f549a9851e))) (q (q (w 0x1c4c2f0867f1352 0x1f7c17087c71202 0x130426584c30fce 0xb3434187e3133e) (w 0x16ec2cb46838fb6 0x267e17a891a8e27 0x1304265859b0fcd 0x11924d4c6830fb6)) (q (w 0x32c3ed89ab88a2 0x166a4d6c6291352 0x26b43f185bf09e2 0x26b6341805300a2) (w 0x11924d7c13b0cad 0x26b42cc46d38da6 0x63c24346838d06 0x26c63148464935b)))) (q (q (q (w 0x1a8a4d9c7db08a2 0x224042827f0512 0x13dc47b87d68d47 0x2242f185650912) (w 0x13cc3ed84510116 0x11322f1c05300a2 0x106c03281338266 0x17cc2e585b10bfe)) (q (w 0x13f427d804f0fd6 0x152410581e709ee 0x178c3ef83e111ea 0x1f6c3bf874300f6) (w 0x30c08b844c8bc7 0x17fc09d832500ca 0x13f402785f30b96 0x23d42a4820b03ce))) (q (q (w 0x1dfc3a1807b07c2 0x158c2de899083cf 0x178c2be81e70fbe 0x105c1fe87cb0f9e) (w 0x1be439388c501f6 0x1b64395861f0d82 0x1b442f485df0bc2 0x22423286cd0d9e)) (q (w 0x14c02884f30116 0x1f6c22880cb0fce 0xc96151858683cf 0x1a0c4d981e70fc5) (w 0x79e04a80cb1352 0x1eea279c2cd0b35 0x9ea0f3c1e7013e 0x13dc2d845cb853a))))) (q (q (q (q (w 0xbb42d245df8836 0x17a627d85a08bc7 0x224042829d0c45 0x187e11b854a8be7) (w 0x22429184e30ac9 0x256c35b46838116 0x2f2367c3f50d83 0xfd247bc0670f06)) (q (w 0xa643e1495b815a 0x26a604a82549323 0x6aa4dac8f10e1d 0xb344d449b7846e) (w 0x1adc36486669353 0x113c0bb84749373 0x26ee38a86dc82ef 0x1c5433149bd8e62))) (q (q (w 0x11d24dfc7310cc7 0x1cc42d049c182e6 0x16822f0c6dd0bc2 0x12242b349c38a02) (w 0x22c04485bf138b 0x27264b385a0938f 0xaa24e5c33b06f1 0x32c4d949cd813e)) (q (w 0x273e04f80d69367 0xaa412b49d18f76 0x152c27b85b293a7 0x14044e449d585da) (w 0x25064a0872693af 0x1cac4ecc72d0ded 0x1afa4edc5490e57 0x28c1fa49dd91e2)))) (q (q (q (w 0xa9420089ce93bf 0x12b24f0c087010a 0x130c23248cb9196 0x27961bc87ca93c7) (w 0x1efa363c6c90d8d 0x15ea351c2910d46 0x1b7c23949e78512 0xfcc35a86df8dfe)) (q (w 0xfda4f5c35113d3 0x180c03249ed86a2 0x9b444c826a8c07 0x130c2ec89aa93df) (w 0x24a42d045d98fb6 0x26aa4f8c50106a2 0x1f7c3ed80cb0986 0x18b24d5c5250a5e))) (q (q (w 0xbd42d1462d86a2 0x27d637f86fc93e7 0x9da4fbc5010fbd 0x14843ed49f985da) (w 0x22426084cb0ac6 0x27d434049fb8116 0x159427187da93fb 0x22c04484f70a16)) (q (w 0x1ac1b0837e93ff 0x280604580850f06 0x16c2501c8bd0d69 0x168a502c5bb0a4a) (w 0x14bc2d84a0785da 0x19a634286689413 0x1cca34dc7150d35 0x1c5431046df8dbe))))))) (q (q (q (q (q (q (w 0x1b2439a85a08c43 0x1c543684a0b8d6e 0xd1c1a889e48da3 0x154a4f2c08b010a) (w 0x283e2608a0d846e 0x16c2500c4951401 0x55c1294a118b72 0x2856188827c9427)) (q (w 0x285e26b82350aa5 0x2dc30286f10c35 0x171c2d8460580ca 0x21941fe88428c37) (w 0x22ee45d870a9433 0x21aa2ffc71d0bfd 0x15b250dc44f08a2 0xc4c2d948bb9176))) (q (q (w 0x125c1924a1d8a5a 0x1c94383856c943f 0x1662510c6610e0f 0xbbc1354a2385d2) (w 0x289e140823f144b 0x1612514c3af07cd 0xedc1f94a2b8b7a 0x28be212844d145b)) (q (w 0xd7c1e283d10ac5 0x239e47386dc9463 0x1aba4edc9db1135 0x4ec4ad832b129a) (w 0x15c27846af8506 0x63c13e494d80b2 0x8fc18182bc9467 0x1c5436e8474946b)))) (q (q (q (w 0x28de0c482768dbb 0x119423584530681 0x1a4e38e86929473 0xb2c16280ff1161) (w 0x164448f86f89477 0x113c23a4a3d8a96 0x1b664ec86d8947f 0x134c51e49d98a92)) (q (w 0x290e30e80c69483 0x2722522c1d90589 0x142c2d04a478842 0x272621389c89493) (w 0x16da525c4f70b6d 0x1c8c2c84a4d8a5e 0x23a44ad4a4f8e4a 0x13dc1a3847e94a3))) (q (q (w 0x29560ee82c494a7 0x33252bc1530589 0x1c7c3454a598076 0x824103826a8d17) (w 0x1a36386868c94b7 0x12347c6bd0d1d 0x194c1b745cd8b9a 0x1bf437f86c494bb)) (q (w 0x1c94391866c8dfb 0x1c8e21883f28cdb 0x17ee02786bd0bf5 0xc2e185842d0b49) (w 0x297e10b821504d5 0x192530c1f703b9 0x74416245ff8bfe 0x1394273805c83a3))))) (q (q (q (q (w 0x299609282c694c7 0x1b9a527ca4f0e21 0xec06b46e78e4a 0x293e527857494cf) (w 0x168a375c6ff0dd5 0x10844984a698e56 0x7c60f8823c94d7 0x15ac120815f08c9)) (q (w 0x5a444f848494db 0x6c0b34a6f84e2 0xd1600e834482cf 0x65a0cac02d0329) (w 0x21c09e4197805a 0x8f6044823c827b 0x64a05fc02b017d 0xac05e4193805a))) (q (q (w 0x232601788c8817b 0xfa0e4c1e10391 0x21c09f403f8052 0xf6014803c827f) (w 0xfa211dc0890475 0x22c1f343e98116 0x106014804087cf 0xd821afc02f06bd)) (q (w 0x12442f94361805e 0x1a0e2dd86828be7 0x7c2514c08b1451 0x3c01c41f18112) (w 0xf8e04183e28073 0xd204cc0110131 0x3c01b4035801e 0xd0600a8340806f)))) (q (q (q (w 0xd6a1acc02706b1 0x940bf435b804e 0x5ee012817a82ff 0x2da0bec02502f9) (w 0x4c0af40b78046 0x25e008809682bf 0x243211cc0810471 0xff45004a7189f2)) (q (w 0x28c60178a309403 0x1244cc0231131 0x174c00245d18ba2 0x175e2eb80048ba7) (w 0x13a002c5db0009 0x17dc02745db8bf2 0x13e2fe804e8bef 0x24a032c60700c9))) (q (q (w 0x183404945f98c16 0x17f6317811a8127 0x53208dc6310235 0x19540f7414d8c66) (w 0x92632e824883df 0x15b219cc6870671 0x1c242b646078e16 0x7be37f81ee8adb)) (q (w 0x189a305c6c90d6d 0x1a1408d460d8d0a 0x536342814c8237 0x17f22fcc72d0bf1) (w 0x1c9433745fd8e5a 0x18be39286ba8c4f 0xce2049c7150125 0x1c542b643398e2a)))))) (q (q (q (q (q (w 0x18c638e863a8adb 0x1842319c71d0c9d 0x1c7c32846118e3e 0x193e38f86a48c77) (w 0x184a2f7c70d0bdd 0x1c3431b46138e1a 0x174638685d08c6f 0x176a2e9c6f10ba5)) (q (w 0x1af42eb45db8de2 0x19635e80648baf 0x122f8c6790be1 0x19e402740058cf2) (w 0xae015800a809f 0x2a038c0710015 0x7c00546518e76 0xa6014800a803f))) (q (q (w 0x2a016c02d0015 0x1b4005402f805e 0x1be037800a80db 0x2a32ac7810015) (w 0x1e7c005465d8f06 0x19e63c9800a8cdf 0x2a342c78b0015 0x1e1c00546878f46)) (q (w 0x1ade3cb800a8d4b 0x2a35dc7a70015 0x1ebc00546bd8f6e 0x1bc63d9800a8d93) (w 0x2a37fc78f0015 0x1eac00547098f36 0x2600480788017 0xe203cc73f00f1)))) (q (q (q (w 0x8401a40398042 0xde0108036806b 0xd201cc07d0071 0x1f401b403580fa) (w 0xfe00b803e806f 0x10201ec0170079 0x86c0f84041802e 0x86e006865083e3)) (q (w 0xa200fc73d003d 0x1d1432a4029802e 0x19563a3865c8ca3 0x19ba03cc74700f1) (w 0x1d5c33c465d8ec6 0x19e63a786848cdf 0x1a92342c7670d0d 0x1d6c35b46878e96))) (q (q (w 0x1ade3b586ba8d4b 0x1b2235dc77b0d79 0x1ddc37846bd8ee6 0x1bc63a986fe8d93) (w 0x2a37fc75f0e11 0x57446b400b8ede 0x6ac4ad80368e13 0xca2385c28102e6)) (q (w 0x5cc135870d929e 0x1c5611f82ef0502 0x1c7609d828b0661 0x1c7e25c81f7097d) (w 0x1c9617782810651 0xff4396c48f0b15 0x9540ff81668e77 0x113c383473f84ae))))) (q (q (q (q (w 0xbc01684868e8f 0x121c1ba84a28eb7 0x103c32e47638902 0x34604f80d08ed7) (w 0x1dce3fb80ad1041 0x1dde14582810fdd 0x1ddc40282830fd9 0x10604280408eef)) (q (w 0x2f23c0c34306f1 0x156c25c47838252 0x1d421e45598ab2 0x6412b443d8882) (w 0xcc1b744418036 0xc0c2d2478787c2 0x134c26588748f17 0x1e4e22884628f1f))) (q (q (w 0x12aa3cbc93f1035 0x2204439879b89f2 0xbd42d2479f90f6 0x21823cbc7970f47) (w 0x115c23b47a7881e 0x1eae245847e88ef 0xf2c25f871f03b5 0x63424347af80ee)) (q (w 0x8941148154831b 0x1ede20788688f67 0x22ba539c0ad07f1 0x28ea53ac3df07b6) (w 0x8fc1354a3b83b2 0x217420e886894ef 0x1084213885094f3 0x225253cca7914f7)))) (q (q (q (w 0x1d1c3884a7d926a 0x1a5600286948e8f 0x38a0f7c4cf03dd 0x8dc38a40e394fa) (w 0x1f4c004865c8e2b 0x20c03f844c8fa7 0xff4247858494fb 0x2a06177882c94ff)) (q (w 0x17da541c3e106dd 0x3844544a858c26 0x2a260518278950f 0x2a2e200829f0b11) (w 0xb3c11981c303dd 0x12242c341ef82ba 0xc1c18288ae951b 0x225426688ac860f))) (q (q (w 0x8dc47a4a8f88ca 0xf461e8835e9523 0x27aa549c30304d9 0x179c39b4a9588ae) (w 0x21d41f08846952f 0x2a6e11b85509533 0x1a2254ec2370e39 0x50c0bf46938d26)) (q (w 0xca254fc1ad0356 0x10344474aa1846e 0x5c40b688969547 0x2a9e27c861e954b) (w 0x2aa63ea87a1115d 0x1e2e2b989070f15 0x1bb21adc33306b5 0x24c2270c4e1009e))))))))) (q (q (q (q (q (q (q (q (w 0x11fa376c2f5051a 0x116c44b49078a42 0x2aae19d846a9263 0x2a3e2288513151d) (w 0x2ab626a83df0a91 0x1fb2557c03306e1 0x236c0e54ab1815a 0xd9422648db81ca)) (q (w 0x82c10a81a486cb 0x2ad622888769567 0x2ade03e80810359 0x76a55cc8a307e9) (w 0x109c1fa4abb82a6 0x10e44948646957b 0x2b061e083f2957f 0x312561c08f07e9))) (q (q (w 0x46008800f0006 0x1132062c4010fe9 0x142c4374ac587b2 0x2b2604683f4958f) (w 0x19e2565c0090d79 0x109444a4acd8012 0xd341b74acf8232 0x23c07243d987b2)) (q (w 0x1df4002408f8222 0x161c686a7009e 0x1642072c2d31349 0x392088c2d509be) (w 0x8fc54946a785ea 0x2a4e26f87088efb 0x29da568c03506dd 0x229e0b98573114e)))) (q (q (q (w 0x9c0108a830f29 0xdbc1ad83709507 0xe7c226435b8066 0x2b56019836c95a7) (w 0xf761ee84c70a91 0x113256bc303116d 0x2b6e1f08ad981ea 0x2a0a396c4030e59)) (q (w 0x2a0e1fc86b50ca6 0x191a56ec08314e9 0x1b7e28a834f0dbe 0x152256fc34b07e5) (w 0x17da1d1c3df0746 0xea41a24ae18bde 0x116c0b6847495c7 0x2b960b98a7688b7))) (q (q (w 0x2b9e145813b065d 0x734269899311ad 0xb5426d85909327 0x106420b888e85ab) (w 0x67419442d585aa 0x2ba614586a6833b 0x22a2575c4890b15 0x115c3834aed8742)) (q (w 0x2bc627d85a295df 0xc1618285090b45 0x2bce04180810aa1 0x86257ac9f50a91) (w 0x8c41944af78d66 0x2bee269855295f3 0x31c57ec60d0d71 0x5140f181ca95ff))))) (q (q (q (q (w 0x72e21a85a0828b 0x20c03e83710f91 0x6400e83ee83c7 0x2c062908480803b) (w 0xaa581c4350c8d 0x115c4554b058012 0x9b4109826e9157 0xefc08c8894960f)) (q (w 0x73436c854a9613 0x140426982130412 0x2c264568b089617 0x2c362fd863902bd) (w 0x7ac0a183a101f6 0x7344c9859115e6 0x27d446b84630c02 0x1ccc36889bb123e))) (q (q (w 0x113c26987310e5e 0x11142a449938a02 0x14044c985a109a6 0x2c260138b08961f) (w 0x1f04588c29904ed 0x15c42b687e104c6 0xe8407d81eb1612 0x18040e6859102d2)) (q (w 0x252c48f88d708c6 0x1bec37c86d11376 0x168422784d3161e 0x264c2d18b0b05da) (w 0xc842a54b0b8a02 0x26ec48f86fb0b22 0x168c58584730db6 0x134c22785011326)))) (q (q (q (w 0x264e0b489f88643 0xb12585c3990681 0xc3c05e4b0f8622 0x2c4e14c88dd04ee) (w 0x9b458382f90bfd 0x2c5e4ab86f8962b 0xb1c164822314c1 0x240e48185729633)) (q (w 0x7d41654b1b8a92 0x2b44014b1d858e 0xb9c174805c963f 0xd541ab88969643) (w 0xf161e283609647 0x6ac063832304e1 0x1ae4492860d0cd2 0xd4401985f50d6a))) (q (q (w 0x11e2592c173015a 0x2c9e1fb8a039406 0x55c594c2cd04b1 0x8bc10b8ab3064e) (w 0x2cb604f82549657 0x109c3cb4b2f854a 0x199c305895a9663 0x27a2599c0ad04da)) (q (w 0x126c2c54b3588ae 0x2ce629785b2966f 0x35c069811d0279 0x1c9611b87249677) (w 0x162259ec2370349 0x11542e44b3f854e 0x19b433e4b4188a6 0x120c29481928cdb)))))) (q (q (q (q (q (w 0x14ac03c452988fe 0x252c48040798a5a 0x2d0e09d832b0cfe 0x168a5a2c2fb04d5) (w 0x16425a3c30914be 0x297c2a54b4985a6 0x3d41954a5f8462 0xcbc07983289697)) (q (w 0x2d361668a4e81e7 0x256a5a7c7050e1d 0x2d41fa4b51936a 0x2d5619a838a96a7) (w 0xc0c11f84271665 0x176c33b4b338eae 0x2d5e4da83f68cef 0x2d6619f839f06d5))) (q (q (w 0x2b125adc5110bfd 0x1c3b54ac5884a 0x2d7e20e895a96bb 0x2fa5b0c4910b15) (w 0x106c2d8411d823a 0x10e41a683f296c7 0x15d44a3832a96cb 0x2da6115831e96cf)) (q (w 0xd25b5c3bf08e5 0xf842a84ae195c2 0x1cc44b14b6d846e 0x25862df896096df) (w 0x1b225b8c27f0881 0x2b41384b7396ba 0xb8412c4b758d0e 0x2de600c801b16ef)))) (q (q (q (w 0x24825bdc66f16e6 0x1acc5374b7d85da 0xb344d24a6f8cc6 0x2e0633f825916ff) (w 0x2b42c08b7d14de 0x1d7c00382a50d0e 0x6c12b85830a4a 0x1d4c5b8801d0032)) (q (w 0x9c43318b8096fb 0x2dc41528687015a 0x95c151867902e6 0x1a143a980190036) (w 0x1c37f800716fa 0x77409282ca96fb 0x28742da80790a46 0xbb4177866f0b66))) (q (q (w 0x1d4c02a800716fa 0x6400d82570b02 0x2ccc3af4055803a 0x1dec5ae86c905c2) (w 0x9645b8875300aa 0x6c12b82a50d0e 0xca202ac0070032 0x19bc5bc86c90cda)) (q (w 0xb345b88753047e 0x154005823704b2 0x6c12b82a30cf2 0x9b203cc0070032) (w 0x1d4c05680790e1a 0x1a1c12c82cd16e2 0x1540058237054a 0x6c12b82a30cf2))))) (q (q (q (q (w 0x1c37f80070032 0x1e61778b7a80ab 0x1563a9800700aa 0x1e600380790ea5) (w 0x962336c35107c5 0x9c2386c0190036 0x3340da80a302d2 0x4ec3a7874b0542)) (q (w 0xcac1168237025e 0x179c38682cd0652 0x15e4387871b114a 0x2dc400c80170036) (w 0x15435e80790ea6 0x6c5944579800e 0xf643af470d8032 0x17fc32c8239033e))) (q (q (w 0x1cf4006888f115a 0x81c09a85790e8a 0x2de436446598272 0x1c5c32986589653) (w 0xca40f486598656 0x15d438d85e70e1a 0x1e400380550d7a 0x17fa599c3a516e2)) (q (w 0x8bc1b8836d076e 0xcf4233815f0346 0x15ac12182410ba2 0x2ccc138826b021a) (w 0xe942fb888f0c6e 0x1cf400681e901ea 0x194c38889570e8a 0xca438788a50e2e)))) (q (q (q (w 0x1c6c2f3870d0656 0x2dc403c87530aea 0x3d600380550d7a 0x29dc3378a4f1651) (w 0x15d438788a500f2 0x1c02a86bd16e2 0x3d432c81a38ea6 0x1c6c2f3870d0652)) (q (w 0x1c02a86bd0aea 0x6da1b6cb7100f2 0x235c3a78767091a 0x5c00d81e50466) (w 0x1c444ab85790ede 0x1c6c2f38329045a 0x5a45b880790aea 0x1af438680f50346))) (q (q (w 0x196a1b8c00700aa 0x113c0be82390c7e 0x11ac23181430336 0x81c1b8836d067e) (w 0x255c2bc80f50346 0x179c38683290e22 0x15435e85750e36 0x3d65b88079000e)) (q (w 0x5c00d8499036d 0x6c1ff89d28337 0x68e02a801d0032 0x1a9211cc2430e0d) (w 0x68e00380f50346 0x6f40b482a116e9 0x1d7c0d184990336 0xca411680f50d4a))))))) (q (q (q (q (q (q (w 0x1c6c45285e70e1a 0x5c00d85750e1e 0x1dbc03c875316e2 0x1c02a86bd0af2) (w 0x15614a8276802f 0x1e610982070651 0x3d616682ed1349 0x6520cdc91f0cf9)) (q (w 0xc442db41a3844e 0xdc620e83f486db 0x16ca2bcc4310b49 0x10c41fa46598622) (w 0xa4e05182928cb7 0x1d3e19e845308cd 0x8b61eb822d0ac5 0x2c8a3a9c50b0b45))) (q (q (w 0x105444749d3814e 0x246a594c4df09ba 0x2cce2b8870f120a 0x6925aecb4f0ae1) (w 0xfd25bac23302ba 0xbcc08d4b7b8866 0x2ac5bd4b7d81be 0x2dd459588ae96f7)) (q (w 0x10442068aa508ea 0x3409d80ab014e 0x113c3a2873d0032 0x72006c0070cf2) (w 0x1974006874b07fe 0x8641fa83550d4a 0x179c4928b7107e6 0x1c3c47888eb0e36)))) (q (q (q (w 0x1af42b88717117a 0x36003844f0ebe 0x1d7c006841d0cb9 0x5c2208299000e) (w 0x7620e83f2801b 0xa54006473d86a2 0x25ca006c441002e 0x10c42f44745891a)) (q (w 0x2cae09080bc8ebf 0x2e0626f82d70b21 0x16ca5b9c00716e5 0x1d9c29280f50b76) (w 0x15ec38d85e7001a 0x110400b82990d7a 0x6c12c8b71000e 0x1dec3b78b730032))) (q (q (w 0xcac19882f5046e 0x19e42bd871b0bce 0x1c14c86bd052a 0x2de43ab870d16e2) (w 0x4ec220801716e6 0x1c14b874a800f 0x30a003c0170882 0x56c454400d815a)) (q (w 0x11d200cc15d002f 0x22b200dc1711566 0x2a9444a81a503d2 0x235c384801681eb) (w 0xfdc1df83f4802f 0x5c00d80f4877f 0x96207ac44f0032 0xa8c0b384418142))))) (q (q (q (q (w 0xf844ed470985d2 0x126c34286a50a02 0x24ac0dd866f0922 0x95412980fd02ce) (w 0x1aec18f823d0e12 0x1304036806f0052 0xba4271800b09d6 0x23743788655113a)) (q (w 0x1c26003802b005a 0x95412c82a302cd 0x1c242dc85988e1b 0x1c32a889d05d2) (w 0x2b7405a86fe8e13 0x86c58d854b046a 0x1c5c4fa80ed003e 0x11023a5c2850ae6))) (q (q (w 0x121c34288d702ae 0x13dc174802d005e 0xa142b9871112ae 0x195444e84c1000e) (w 0x1d5e00387090d7a 0xa3c12a809b0d0d 0x2b9c343476784fe 0x19e41768297046e)) (q (w 0xac488827d04f6 0x2c523b7c007005a 0x17ec3a5863914da 0xf6c1188235111e) (w 0x2c6c2a5861f155a 0x86c3b786f10eae 0x3b4260801f0ca2 0x1c2435e8655113a)))) (q (q (q (w 0x1c444ab84e30016 0x1c3c452871713ea 0x15ec003871b0bce 0x1d2e29784868bf7) (w 0x227417487670bf5 0x1c38486bd0caa 0x1af60b382528bf7 0x2d0a0edc1f303b5)) (q (w 0xea41c84709851e 0x1d5e1ff80ce8753 0x16823b3c45116b9 0x2bd438b476f8862) (w 0x22a61d883448ef7 0x22ca4edc6c107e5 0x1c44e48b3800e 0x22c600388b0913b))) (q (q (w 0x12202ec00700b9 0x1c5314049800e 0x1d6e003875a94c7 0xb2017c007005d) (w 0x1c038402d800e 0xae003802a80e3 0x1ba036c00700d9 0x1c51d406f800e)) (q (w 0x2c160038b049477 0xcc2003c0071641 0x13042a2859b059a 0x17c40ad80389643) (w 0xd0434486910b92 0x32405383670742 0x4ec3bf87430186 0xccc2bd871912a2)))))) (q (q (q (q (q (w 0x2b2407c8aec9687 0x19543e98141083a 0x1d0c03583331686 0x1dfc03d806900ce) (w 0x4ec286870f11e2 0x3e62bd871b0bce 0x1ac1f9841d0fa5 0xfca564c06900ce)) (q (w 0x8d44574aed8666 0x13ce279832a9687 0x4ec2bd871b0bce 0x160c4c04b71851e) (w 0x2b9441845838362 0x2b43fc4ae590a6 0x2b94135826d02e6 0xe041e2837c96e7))) (q (q (w 0x2de609380bc878b 0x1a1a5c1c27704f6 0x39a343c7bb0012 0x23044bd4b858142) (w 0x9042e84b878ae6 0x63c01742398472 0x11aa5c4c48108fe 0x20aa00ac0150026)) (q (w 0x2d9a512c83d144a 0x243784b8b888e 0x13744c54b8d8f86 0x61e0c38480971f) (w 0x122511ca231139 0x2e462cc859505ca 0x102c08980f101c5 0xa8c152803c81c7)))) (q (q (q (w 0x44e248890881e3 0x1725c9c1850de9 0xb7c02e4b958406 0x2e5e12982dd85ba) (w 0x95c12981051729 0x2e660ec84bc972b 0x68e13d81a304f1 0xb125cdc4c30955)) (q (w 0xa742c34b9d85c2 0xdfa5d0c497173f 0xa5c05f4ba386c2 0x21403380d7019e) (w 0x28cc3e14ba5810e 0x10c42bc893f05da 0x1f5c47b87d30caa 0x2e9e034806700d6))) (q (q (w 0xfcc17f82fd13a5 0x10c42bc865b0282 0x1d0c03587d30caa 0x1dfc03d806900ce) (w 0x274e5d287bb174e 0x15e452382171645 0x1f4c05580a70282 0x1ac56483f50caa)) (q (w 0x1ec03480670e86 0x1c3c47889050efe 0xf8c2264ba58ae2 0x28c1f68756974f) (w 0x8641fa89e50f96 0x1eec04380851592 0x15c438788f1174a 0x1a8c4e843ed884e))))) (q (q (q (q (w 0x276c043808504fe 0x22c042837f068e 0x1d5e1f684270fae 0x121c4e8c18f0ca9) (w 0x27961b985a109ee 0x11f623e85e304f9 0x1f0c23e89e506f1 0x109c0458085015a)) (q (w 0x33a23ec0a30fae 0x21423e87bb013e 0x1c3c48280a3010e 0xfd41f687570ae2) (w 0x109c2b8870f11e2 0x11f62138ab8819f 0x92205fc0bf01a9 0xc8c06442498ba6))) (q (q (w 0x274c01981ab012a 0x9fc14b87bf0f76 0x9f413c81690312 0xbb438c89510146) (w 0x1c5c49288f10b4a 0x109c06787cb08fa 0x1f5c2b8870f120a 0x241449f87c307da)) (q (w 0x33e21385710e1e 0x2fa1f6c905125d 0x2fe043808500ce 0x14bc2a584c50fb5) (w 0x198445b447d89ee 0x55c4bf44c58e0e 0x1f6c06589e28ba7 0x198635583e28bc7)))) (q (q (q (w 0x119a3abc4cb08c9 0xca245bc5711182 0x13042a2859b059a 0x24be0f483288a8b) (w 0x26c24bfc28f1349 0xbfc5ad49d38986 0xb844c249e385fa 0x27564ea832893cb)) (q (w 0x15225d2c4fb13e5 0xca21dcc3b90786 0xa2c49b4ba985ae 0xbfc44a49378066) (w 0x2eae3bf807b05fa 0xfd2560c3c31581 0x1a5a21dc0ab0876 0x27125d6c35104be))) (q (q (w 0x271604580890a4a 0x3525a1c2311685 0x21c04282a513be 0x6242514baf8f9e) (w 0x19525d8c48708fe 0x1ac029839111a6 0x2ece21882188cab 0x24f234ec69d0d45)) (q (w 0x1afc22646a387fa 0xbec09d892d176b 0xa9c05f4bb7884e 0x1f3c5db87bb0802) (w 0x1f0c35187cb07c2 0x256c3598b6e817f 0x1c3c48285dc96df 0x1f8c5dbc2850ae6)))))))) (q (q (q (q (q (q (q (w 0x1a7e34f87c29773 0x2fe3e180bf1771 0xa8c48381e70199 0x1eec1a380a31212) (w 0x2144ad83f307ea 0x79e3598497010e 0x1f3a483c4270f9d 0x6ec0b0819703ce)) (q (w 0x1cc448382a3037a 0x1f0c044808500d2 0x168c05f87df092e 0x1a7a0cbc7c305f6) (w 0x1f8c14281bd9226 0x17020cbc7c3032e 0x2242b3856309c6 0x108449f41e78116))) (q (q (w 0x1a7e5db87c28b83 0x1f9c5dbc40f0fa5 0x1f8c24b85670b7e 0x1f7c0cb84f70d3e) (w 0x1a4033806b017e 0x187a05fc08b0112 0x112c197419794d2 0x17762ee87c28d3f)) (q (w 0x11243e58403175d 0xcbc50688f50f76 0x1f7c11b854515ce 0x1acc27b82fb138e) (w 0x1cdc2f3873313ea 0x1cc44a585730fc6 0x2fc3df82810bba 0x27fa224c8e30f86)))) (q (q (q (w 0x27fe28087df0b7e 0x1f8c4ff84490fad 0x1774398894b0ae6 0x1f0c05f87bf0502) (w 0x19d444a444991c6 0x166c26081968bbb 0xa0417d8329059a 0x8dc22488e30f86)) (q (w 0x169a0cbc0bf0f7e 0x65c33d8905120e 0x65e22487c305f6 0x1f6c26084510da5) (w 0x258429085690196 0x2244e384890b7e 0x65c3ef45698116 0x238c3e182fb0ad2))) (q (q (w 0x239c23a41978892 0x15a617d844f02e6 0x1f8a33ac4d7111d 0x15a43eb8197037a) (w 0x2fc3df82810892 0x2af43e740bf8f86 0x1cc435989270146 0xaac18e85a3032f)) (q (w 0x2fc03380690b3a 0x11261468572837b 0x16fc260861f0fbd 0x1f1c17085990b36) (w 0x1f8c39989f5037a 0x168c398894b0892 0x1b4e0a78166837b 0x114446285d308c9))))) (q (q (q (q (w 0x12244fd45d38996 0x2c4a483c4d30fbe 0x1f1c4f08167029e 0xb34169829904a6) (w 0x6f43f389070b22 0x252c48f84490fc6 0x6642d187310e5e 0x1f8a0dec0bf00a2)) (q (w 0x6f43df85f312d2 0x28c46e41bd817e 0x5a43e780bf157a 0x1cc435989bb08ea) (w 0x1f8c3e784270b4e 0x6f43eb844f12d2 0x258621085a0837b 0xbb40cb866b0f9d))) (q (q (w 0x1f3a0cbc1bd017e 0x65e0cb87e31392 0x158c0f384c11365 0x6f63f1808b0112) (w 0x2a3c1f9813906c9 0x144445b8465099e 0x1d0c3ed80cb08a2 0x255c0cb877f00f6)) (q (w 0x1b1c38788f10e22 0x33c21385710e32 0x24e43e3865505fe 0x15c438789050f46) (w 0x1f2c213819709ee 0x13dc2ce81bd0916 0x6f63f180cf032e 0xd8c1f983471761)))) (q (q (q (w 0x33c1ff87ba86cb 0x7ac51c466b8f96 0xbfc5d58a750d16 0x150c198832f01f6) (w 0xa3c22683df0a8e 0x14241b2866b0276 0x109c0de87df0a0e 0x255c3bf807b0e86)) (q (w 0x1b1c38788f10e22 0x15c438d85e70e32 0x1f8c05f819709ee 0xd9607d88ac837b) (w 0x10b42a3c2ff0b49 0x25a614b82788cd7 0xcc20dec1bd0f9d 0x1f2a4d9c1e903da))) (q (q (w 0x1eec1f9835107fe 0x1c3c4788ad30276 0x271e2b887190d8e 0x12643df828d16e9) (w 0xfcc23883510f96 0x4e409a85ff111e 0x11c63bf807b0e86 0x614356866d07e5)) (q (w 0x24e224cc77f00f6 0x241424c866d85fe 0x33c4e38471089a 0x1c5c492870f11e2) (w 0x13dc28587db03ce 0x145c28087df0b3a 0x1c6436381970a2a 0x1f8c0de87d70ae2)))))) (q (q (q (q (q (w 0x27da067c7cf084e 0x2baa0dec7d71402 0x278406741e78802 0x6f42478b8888e3) (w 0x33c0cb84f7017e 0x2abc23088f4837b 0x18ac34d89f5035a 0xf8422686c30d8a)) (q (w 0xcc145813b046e 0x271e1af847e8933 0x1f1a4e4c06b0912 0x97c33d86a70caa) (w 0x27fc1a887db0fce 0x1f7c4e487d70a16 0x13dc3df828b0932 0x11c43dd8427032e))) (q (q (w 0x11c606781bd0f96 0x13040b480b908c9 0x17942b181bb02ae 0x113c1a887df092e) (w 0x17cc14e87d70a02 0x2fc0458089010a 0x1f2c067819709ee 0x2e63e78471037a)) (q (w 0xfba05fc9bd0b4d 0x255c23140cf868a 0x26c20cbc711089e 0x84c51f41bd82ae) (w 0x17fc109c5170b46 0x11c62928922868b 0x1f3a2b1c45113a5 0x121c20d834714e6)))) (q (q (q (w 0x1f6c2f2c52f0b6e 0x15ec38788f10ac6 0x2e43f584710fbe 0x1b344788ac88cab) (w 0x1f6c269845108d2 0xcec1a3852f0fce 0xe041bf84810b72 0xff424787cf0b0a)) (q (w 0x22c04286550fc6 0x2e43f584710fbe 0x118c58b847c88d3 0x1f6c11b84d308a2) (w 0xcec29787bf0fce 0xe0424081b70b72 0x2141fe848f0b0a 0x11c43ef808b0112))) (q (q (w 0x1f3a044c0b90fd6 0x11f61a381b79592 0x17645c3833b06f2 0x255c04580850fb6) (w 0x15ec38788f10e22 0x15ec38788f10bca 0x11a40ab80890fc6 0x11c43ef826d05da)) (q (w 0x1ac2044c0b90fd6 0x5a404444698e0e 0x118c19d83808113 0x130c35889570bc6) (w 0x14bc1a387db07ee 0x123c3e784810906 0x11c43ef808b010a 0x1f3a2f2c0b90fd6))))) (q (q (q (q (w 0x2e1a32ac34707ee 0x14bc3ed85d91396 0x255c4788655090e 0x1f8c2bd87110e1e) (w 0x214044856b0bca 0x5a423887df0116 0x22605c87eb0506 0x1f8c24786550905)) (q (w 0x19a4305871b0aea 0xa0c4cb80890cce 0xbb4588408982d2 0x1c0c2f38ae70bcb) (w 0x14bc3ed84c30a96 0x1efc240823709ee 0x11c43ef85f3091e 0x25ea333c0b90fd6))) (q (q (w 0x14bc3ed85d91396 0x1f7c0458085090e 0x176605c87eb08e2 0xcbc11b89110f7d) (w 0x28c13e82ed0276 0x23c42f385d90caa 0x1c44387871b12ae 0x1f7c33387e30aea)) (q (w 0x1a7405c87eb08e2 0x1f0c2ecc6670fc6 0xcaa044c1690112 0x25442f380c31352) (w 0x15d409d87190e36 0xa54051827705da 0x1efc14781691222 0x1f7c2dd85988cab)))) (q (q (q (w 0xb3416982370fce 0xc44195832f0f8e 0x31c051827d05da 0x1c6438d89510bce) (w 0xa3c0b4813b0af6 0x195401980b90fd6 0x283232ac0890f96 0x284437d87e709a6)) (q (w 0x12641b7841b0d36 0xd1c24487df07c2 0x1fac0b484870902 0x17cc3df80330172) (w 0x2243e586550fc6 0x25406580ce8ccf 0x188431580c9035a 0xf8411b85510df6))) (q (q (w 0x13dc292852f0fbe 0x4ec14580330cce 0x19543f185f30f7e 0x1f2c05c87eb00a6) (w 0xdc43e941ad8112 0x1acc3e780ad0cab 0x1bec034806700d6 0x1f6c1f084c30a92)) (q (w 0x13dc292852f0fbe 0x6b43e180890f96 0x1f9a0d6c0b90fd6 0x1fac260890712aa) (w 0xd9419546678172 0x16dc28f82ed0dde 0x8d4226841b0772 0x11b403d87430276))))))) (q (q (q (q (q (w 0xd962a987eb094a 0x1ec34ecb930a3d 0x50c23246a78efe 0x1ac1af414388aa) (w 0x5a40d68487120f 0x16f44e240898112 0x1ac21f85b0835b 0x149405c87eb00ce)) (q (w 0x25a491c0b90fd6 0x105c20c85db0c2a 0x324046807b0e86 0x2240198b75018e) (w 0x249409d85bb0fce 0x15ec38c89510e2e 0x1fac0d687e3051e 0x11fa4d4c9230172))) (q (q (w 0x26a43df848d08fa 0xa3c2bd870f11e2 0x1fac29281ad0fc6 0x177c22641ad8172) (w 0x1c644fa86c70a92 0x4ec147857b0e2e 0x1fac3f384d30b8e 0x1f7c2b783e10172)) (q (w 0xd94278447d835a 0x121c1a38b7116b2 0x194c02880530312 0x28343df871b0bce) (w 0x16dc17685530462 0x1c5c4fa854909ee 0x106c05c87eb08fa 0x15ec38c86c7089a)))) (q (q (q (w 0x1f7c1f0813b051e 0x2a42ee4365835a 0x1f0c53b827105b6 0xbb419580fb06ca) (w 0x13dc11882350b6e 0x1ec2a485530772 0x11f42c680890efe 0x1c5c4fa80b90fd6)) (q (w 0x1c6c2f3870f114a 0x1c64363844d0836 0xf8409d828f0af6 0x13ca1b2c1ad0fbe) (w 0x1f6c29785b705da 0x106c1b284c10986 0x1c6c36385e7089a 0x4ec147857b0e32))) (q (q (w 0x11f40d687df07c2 0x2c221b2c0b90fd6 0x3dc19f81ed042e 0x1c7457385530aa2) (w 0x1bec0648aaf06de 0x18ac4a888ef0d02 0x12640d5864b124a 0x1d0c1458033046e)) (q (w 0x3de09d83e100f6 0x11f6035852f138d 0x178c0618095019d 0x152437d86d10c42) (w 0x2b4483847f09ee 0x11f43ed84510f9e 0x17cc3e182830cce 0x4ec07b87bf0922))))) (q (q (q (q (w 0x1f7c1f083650fc6 0x1fac0298363035a 0x238a044c0890172 0x123c1fe85850b72) (w 0x2e43f580890f96 0x6b632a87ce81ef 0x265c4f3870f11e2 0x1a4033806b0f86)) (q (w 0x176207bc0f70fc6 0x2243e580f713a2 0x3de03583608113 0x6dc07cc0f90f9d) (w 0x4ec59088d708c6 0x179c38788f1089e 0x2243eb85710e36 0x235c07c846286cb))) (q (q (w 0x3e604487d7089e 0xbbc3df80550f85 0xcac3e3823705da 0x166c16682e10662) (w 0x11cc0b480f90982 0x113c09d8365147e 0x1c6c2f38717117a 0xa3c04487d70ae2)) (q (w 0x160c47b88dc80ab 0xa2c14187bf0f86 0x30413f85870b12 0xff425040f98b72) (w 0x161c47b88dd0b06 0x224060829912be 0x19fc331899886cb 0x1f0c11f82ef0656)))) (q (q (w 0x150417087c706ca 0x16e42cc80f9059a 0xd9609d80b90fd6 0x15647180550fc6) (w 0xde223ec4c11345 0x118c065833b06c2 0x22c042806b11ae 0x165426087d7089e)) (q (w 0x2e43f586830b76 0x16c427b89ea89e7 0x1f3c3e9843f083a 0x1ac2dd84f30f96) (w 0x2e43f5806900ce 0x1f7c04487d7089e 0x2ac8e300aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(1,1677910021),(2,17613853160288775911932482322849480708),(3,139101912670352),(4,927837191689978000),(5,16107454576),(6,84628017358724685541613588),(8,153935386189829),(10,23891640325),(11,484580037162635844347011856612615077806084),(12,1541626550355567458638367574507524),(13,886454532439454422123831173156),(14,188022595969094),(15,1327111),(20,1327241),(21,1327255),(22,1368226),(23,1630370),(26,145138219417609),(27,145140366901257),(28,145140367032329),(30,92369178460297),(31,109961364504713),(32,13423149193),(36,1139543212781961360),(37,3137917),(38,871606505891940995761164451872),(39,15089778950057228369924),(42,23891943449),(46,112161730035856),(50,14942214005766452543494),(54,1327263),(55,1433762),(56,1695906),(60,1441184869865873447),(71,1270064574820999191),(73,15532383704339938705427),(75,151734483853330),(76,151734483877909),(91,10256632915856673923090),(92,1187967),(94,10604445847),(95,1616862092597116990),(98,136903760986136),(101,128657424261157),(103,118760947646612),(104,972878685320454294),(113,470966416093421721140699818178605127696390),(114,11806479191216354689049),(120,136901613977737),(121,1441185969377509405),(122,2194800032385321308686015562851482927395126465505192361988),(123,15436669073),(124,9408979025196524970009),(136,208915598368813),(137,136904701575337),(141,130869688240410236721250326),(142,12215132311),(153,1585318751249883161),(158,10805821596),(159,10805805208),(161,195720317820963),(162,1342130966160039973),(166,130869835760325128897200163),(175,1315075283132653602),(179,94569275629730),(187,1612349146650828835),(189,10846928735012546469922),(190,10847144907794660253730),(191,10847144912193109418018),(194,15089787958356128956422),(195,1071984270166581417),(198,1071983718196175011),(201,819750800968704162),(202,1035923583082487970),(203,207265190436932),(205,3121473),(206,96716353235677842633973797),(209,8486331036854419472534),(214,12618500783608687632406),(219,22952419398),(222,90717830348898),(228,1342104578082299938),(229,1720444884026613839),(230,1612358493171146790),(232,1058450378654703789),(237,837765199679496354),(241,180333329285137),(243,1121528813870055577),(247,1914088669464338473),(248,16107577515),(265,1720571878760570927),(268,1540287703718486089),(269,1327109),(278,8892402629997260054577),(284,1032561982267463007473930125316),(285,97318457409704),(286,131953275027628),(292,163425616602532670644250787844),(303,227055460081734),(304,140754200363161),(329,101167350997015),(362,117279824591127128993562628),(366,112162871140496),(386,1720444884227678255),(387,21103076649220553042591711637287256068),(389,210015244181535),(400,69827377897575),(402,140754200363177),(412,15532599903513553174595),(416,1459208065542299714),(418,7890803230214060617863181629521926),(428,12027736546106405347394),(429,6653437517734143567478510691098649),(431,13826064583),(432,15436726471),(434,1139547604654104601),(438,1148548761762881719),(440,188022595969046),(465,1657386792661917765),(468,13826089157),(476,1657386792527847503),(479,188022327468054),(482,8560325196876273451144),(488,16040657095),(490,8781650092566125297735),(492,1477228511835529224),(494,13577312605488443662409),(497,12396716465226540220488),(499,114912791199944),(500,131955422773452),(502,1860056472676450383),(541,1540300897387798553),(542,2080991),(544,12617810077),(548,25233924137),(557,1612349146650714147),(564,23019143218),(568,1148550411634417830),(571,1612358492768493606),(574,140204713058413),(588,508958439838654489),(610,29621892593281207156228121),(624,2515296122368746694291070814126084),(646,1441182670104338464),(652,2271904730338006148787891343589382),(660,72846340961471986796920994),(674,96723400130639419113193528),(675,210015244501023),(684,1157557611157856458),(689,66528037658660),(692,572017632728244265),(694,28253634610),(700,1720444882751512638),(736,210015244476471),(740,14351864145614343290884),(741,1121496923871953046),(742,14499438098204019703812),(743,34156213174254881469030473),(744,14647012050793696116740),(745,1711563583819587691),(746,196819494158374),(747,14942159955973048942596),(749,14794631044877875544068),(752,197370860912734),(754,136901479940159),(755,3547457),(756,1720444884228071518),(759,3252489),(760,3350793),(762,1540278906014588953),(763,14610163604140780027908),(764,15237235799160585879571),(765,139104127639714),(766,124825059142337090847719446),(767,14351918195407746891782),(768,23891599365),(769,14610172612439680614406),(770,1582161660512826952449269436645382),(771,28454961202),(772,140754468585675),(773,3514711),(774,3547417),(776,3219733),(777,3252501),(779,140754200232089),(781,9408974521053518610654),(783,1657386792662171689),(784,3449113),(785,70126220762173494508462216),(786,13208332681418425950249),(787,3416379),(788,2924665),(789,3449129),(790,1612349146651091017),(791,3416411),(792,3186983),(793,3186987),(795,3252517),(797,3219755),(799,3252519),(803,1720444883556876367),(804,3187019),(806,3547433),(807,3219787),(808,1327121),(809,3481929),(811,1585329197550215200),(812,1153061708312830135),(813,1540300897656692758),(814,1327194),(815,2547993),(816,14462751801482010001480),(817,3449143),(820,3547447),(821,25636626463),(822,210015244443679),(823,12483575866),(825,136904768684215),(826,117269973957713831009583108),(827,11695578040494670872580),(828,11275616296),(833,1148557009375551633),(834,15436365926),(835,927837191354384408),(837,3219781),(838,3252549),(839,3318085),(841,2679109),(842,12064467880474358890500),(845,3449161),(846,2555858464789129534723152861593606),(847,1441196415140692016),(849,16711753897),(850,13423099976),(851,359040696651732762544098885662),(855,3468379733113864380441),(857,3449175),(859,15704801386),(861,17046978686),(862,846777896559509666),(864,23019331640),(867,3514721),(868,16912760956),(871,544987237797265430),(872,3449189),(873,94569275646117),(876,3023207),(878,1896075923175522342),(879,4685936919366223913033),(882,3383659),(883,3416427),(885,3481963),(886,572023679438250025),(888,12215140406),(894,3023201),(895,1327190),(898,27716763698),(899,27985199154),(900,66524614721561),(901,56830501066711308511998840672438583337),(902,1121499672852316308),(905,1148557009375559868),(906,4169428064409286533161),(910,1441184869328953369),(911,130857655943341),(913,1540300897656692806),(914,11806425146921314607145),(917,3137905),(918,1121523314298650777),(924,25234964625),(925,136904701452472),(926,1540287703517159497),(927,101166345371796),(928,208915598811195),(930,1085498367583641769),(931,25300885554),(933,1148547113099509926),(935,195717969240100),(937,1720444883825385534),(939,1603350194002083876),(941,15973802146),(943,14093884491596361850967),(945,74962256325246108887744678),(947,8121049138),(949,1327229),(951,1720444884026613847),(953,819738701105651735),(955,100066833662009),(957,1697919189308506192),(958,11437553315291949621270),(960,7969930301278451712136),(961,14966522007),(963,12101573059248231096345),(965,4686017981958144327735),(967,131957099831405),(969,195720318378052),(971,1720477324451766366),(973,109411956125732189210689610),(975,7342861222606044955649991049494602),(977,210015244501051),(979,15704498282),(981,1085498367583789254),(983,8781708647607618191522),(985,131403384914083),(987,17046683773),(1001,113261375897690),(1092,819747499278802998),(1093,12349374617),(1094,101166412488852),(1095,14315015698961427202052),(1096,66527030607922),(1097,3121509),(1098,14462598659850004201478),(1099,1582191371073917402547305542893572),(1100,2089303614319446410256819423412228),(1101,1720444884026351671),(1102,1139541013624488080),(1103,188029843726358),(1104,127558852329543),(1105,2809977),(1106,3383607),(1107,36573806351877332951031849),(1108,15906439365),(1109,1612350796187099174),(1110,14499483139698522718212),(1111,1582216129875072045039775274549252),(1112,8781708628913437245584),(1113,9335119983614021296272),(1114,93695551328666912121307177),(1115,66527030706212),(1116,3481957),(1117,59380205125682),(1118,3481959),(1119,2941239),(1120,3088741),(1121,1148557009375445199),(1122,208915598762044),(1123,1148554810352320734),(1124,1076469725167599760),(1125,14056914439506498437162),(1126,1085496718316355754),(1127,1121523314097201315),(1128,1630365194897940522),(1129,1071985917487964323),(1130,2711877),(1131,195720318345252),(1132,3383655),(1133,17614096474918247351157474233877225490),(1134,136901479940246),(1135,1261038683667218452),(1136,1540287703517159503),(1137,2064529),(1138,140754199969945),(1139,197370860912702),(1140,3137879),(1141,13209409044480025878607),(1142,4464364289959383040008),(1143,3514697),(1144,3383639),(1145,2695465),(1146,1657386792527667248),(1148,3088681),(1149,69827109306430),(1150,3023129),(1151,13208364209366475857993),(1152,25233924121),(1153,24764162104),(1154,3383679),(1156,136904768684201),(1157,23892639749),(1158,13208364211565834723401),(1159,130857387212871),(1160,100616656699542),(1161,25703686200),(1162,127558852329583),(1163,1657386792662171721),(1164,210022760964190),(1165,210015244476478),(1166,1040432681274646678),(1167,3416445),(1168,1153061708514517182),(1169,140753663484049),(1170,3481897),(1171,136901949841558),(1172,210562785665094),(1173,139100973129882),(1174,227057674731582),(1175,11806407133622383869997),(1176,17115818597420148480787023611411087364),(1177,572013783363952702),(1178,3219739),(1179,10920981438528873594905),(1180,210015244443710),(1181,210015244378174),(1182,136903694819497),(1183,210015244501047),(1184,25569468472),(1185,21542936632),(1186,136904768422041),(1187,3088705),(1188,1720444882482847799),(1189,3449209),(1190,131957302050973),(1191,2629943),(1192,3514649),(1193,16712007833),(1194,140204713124076),(1195,3416421),(1196,572023680512278584),(1197,1540282755446136857),(1198,136901479809063),(1199,140754200232119),(1200,210015244632155),(1201,210015244443703),(1202,127005875314838),(1203,3137657),(1204,104465886814358),(1205,1441182670775517215),(1206,1153061707843354831),(1207,79721505824839),(1208,1148521271623344282),(1209,1071984270166646953),(1210,1441185969377484837),(1211,17181941947),(1212,100616455241791),(1213,195720653922372),(1214,38387453335714659312222246),(1215,1441218405373280281),(1216,14564130980),(1217,93694961019345754533543961),(1218,16980082797),(1219,1477228511432826888),(1220,1139547611097522360),(1221,1603340847549096009),(1222,136901815623844),(1223,12617810073),(1224,136901613985846),(1225,101167351193639),(1226,11437260581316170539030),(1229,231454446207012),(1230,10330361346455935025160),(1231,210015244476475),(1232,1720444884228071511),(1233,140204713058540),(1234,1441185969646010393),(1235,11806488197316097802265),(1237,13135230329793323671697),(1238,1071983718196240547),(1239,1585329197550215193),(1240,66527702040612),(1241,1441211807900737568),(1242,3088727),(1243,10920981429183024775176),(1244,2810167),(1245,3449191),(1247,3137847),(1248,13208364209366475661353),(1249,1720444884228038750),(1251,1071984270166835400),(1254,1116994424628641941),(1255,972878685320454280),(1258,7464719093149618163168518513033264),(1259,572023680713678942),(1260,1616854396015837264),(1261,544987237797380152),(1262,2892119),(1263,188026622558295),(1264,16711360657),(1265,117572721930475796204486662),(1266,16980074605),(1268,4058747620860099223622),(1270,1540287703248609302),(1271,3456755716564354659121853792878012350811127812),(1272,4685981958111276752969),(1273,210015244632123),(1274,3481969),(1276,101167352037439),(1278,3023169),(1281,1544791303614152742),(1282,1148557009375518942),(1283,210019539738734),(1284,1153061708111864030),(1285,188574767890526),(1286,1657386792527724585),(1287,1657454962584191017),(1288,1148557009912447198),(1289,12617973797),(1290,1148520721598955670),(1291,202317723467821),(1292,119305065414728),(1293,15705358435),(1294,1153061708514156719),(1295,140754200436905),(1296,20871659570),(1297,1153060608734486672),(1298,767598993546580010801077567526),(1299,1396148323769196582),(1300,130306155331784),(1301,1148554810352271576),(1302,1540282755446349903),(1303,1585455091161882656),(1304,8892393620596835541168),(1305,1040435979809480854),(1306,11585127268431583174682),(1307,1040435979876753577),(1308,107606351922292306368299012),(1309,8781708629464333967504),(1310,4612194985665668546608),(1311,196819964190758),(1312,563012083210747952),(1313,15200369335909667225608),(1314,1058450378654703779),(1315,69827109437531),(1316,1720444883825385566),(1317,140202632265839),(1318,1148547113099706558),(1319,563016481123041336),(1320,1724930340168327193),(1321,127558851878983),(1322,70729171056983362311127202),(1323,855787295844130979),(1324,60755311598650549368701076),(1325,11437233557518980358191),(1326,1914073826997092360),(1327,911217564834510596294926811183),(1328,1067481766225600674),(1329,1085497818096042128),(1330,1004407183126257823),(1331,65289410679062857581273236),(1333,572023679236948024),(1334,881501563540767069599198150660),(1335,8539483772722273414750446920589334),(1336,13208377722364716834889),(1338,2292112845403273363680678060802052),(1339,11437260581316170539046),(1340,2080863),(1341,1040479),(1342,23623090193),(1343,140754200355017),(1344,1144014369366466619),(1345,60450460368278315520409607),(1346,10219838514597906743300),(1347,123875410563966681466545386598760192196612),(1348,104465954168855),(1349,140754199961753),(1350,1153058409979633848),(1352,1657386792527667241),(1353,1603350193733214249),(1354,4058765638007387775049),(1355,3137857),(1356,1080992566852010065),(1357,1657386792661942313),(1358,1441214007192395801),(1359,6004321182253668927820097734909960),(1360,11806425148020893351977),(1361,14315083252955837759492),(1362,17115392637100354808231985657279463428),(1363,13577312604388932247593),(1364,4665206772184756009858194104090628),(1365,195726291075108),(1366,202317723713613),(1367,12101424440460393652249),(1368,6198790603742216781847),(1369,10920972421984172711972),(1370,136355146301539),(1371,1333096278779002897),(1372,66526762426390),(1373,837765199746654375),(1375,572013783364001862),(1376,188023938146383),(1377,1540282755445907475),(1378,1585314902892421152),(1379,9150620958301275152491),(1381,9150512897751291920504),(1382,7600842277073078845480),(1383,118478235595455469220659206),(1384,99141657449598618031161368),(1385,193520355352608),(1386,12101392913613734617113),(1387,767561210961707746907247755289),(1388,193520355377181),(1389,1585329197550215197),(1390,279798931323641768027426439172),(1391,1540282755446284355),(1392,188180185631259202587132502020),(1393,13624737989),(1394,767592344454139750691528695849),(1395,1441185968840581145),(1396,11806488233050225582105),(1397,1121528813870317752),(1398,1540282755446251587),(1399,229255355883570),(1400,1720444884228071486),(1401,202317723713553),(1402,1914091971422290000),(1403,1896072074280755273),(1404,11806425148020893351983),(1405,1657393389933035568),(1406,2810137),(1407,12654718653737749102600),(1408,1085496718383702182),(1409,1720444883556851791),(1410,927837191354376336),(1411,11437233557518980341782),(1412,1927017100693637863179502787624964),(1413,1459207515786485826),(1414,188180185631299740482142339076),(1415,1148521271623344298),(1416,136901949841574),(1418,7890624882220976496232911356428294),(1420,8744810636617775857818),(1421,4464621033075992297528),(1422,104466155413658),(1423,9371630605862884007959),(1425,17115575191167699038926681480905146372),(1426,31133049917339089525612569),(1427,3800470679781103681558),(1428,14315236411081524117508),(1429,10403119255),(1430,12617973913),(1431,16711647385),(1432,1720477324451766359),(1433,69827109281854),(1434,4058765638007387775046),(1435,1121515067961442473),(1436,1153061708111863998),(1437,7969822187946138304648),(1438,10920981429183024775204),(1439,1153058408301404313),(1440,1751954682080706564),(1441,2292105426830165765949484571869188),(1442,11437553313642615029798),(1443,115463853326510728799469615),(1444,208915598770235),(1445,1441185969646010397),(1446,851249057170817080),(1447,25300844594),(1448,1697908742404104217),(1449,1540282755446136863),(1450,12175256455500821782597),(1451,207263780880406),(1453,963155738054457713162245505030),(1454,8120975410),(1455,1540281106178695193),(1456,1121523315305283753),(1457,140754603065439),(1458,1540300897388191817),(1459,544969643799281696),(1460,1144045709810909342),(1461,13208364209366475989071),(1462,1657386792661884969),(1463,572008835561480217),(1465,6288116485770747807882732737282089),(1466,1333096279047479334),(1467,139100771614868),(1468,12819038359),(1469,1540281106178498585),(1470,130869688371029469389119510),(1471,1441255788768591897),(1472,25502392365),(1473,101167352037528),(1474,10604470421),(1476,130857454854327),(1477,544987785875390520),(1478,927841590474686518),(1479,1603350193397932105),(1480,1153060609002528912),(1482,1067465274222215312),(1483,918837140670152848),(1484,1062978718233223331),(1485,13355951676603929215050),(1486,139100973129898),(1487,1153058409375260841),(1488,1153058409979240617),(1489,70126184012814281074090120),(1490,1720444884228071483),(1491,871611341558249396141625507872),(1492,11806479191216153296941),(1494,1481740908562669641),(1497,12618144960200965808201),(1498,226505704210464),(1499,113261375897725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443930,get4 s2443930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac47185b90e71 0x15445c87170172 0xbbc4c885868113 0xb843ef87c70aaa) (w 0xcac17685b306ca 0x166416680f90276 0x179c2b887e30b2a 0x15445c87170dae)) (q (w 0x238c05c87eb0112 0x23c44b781b680ab 0xde2044c5710e1e 0x119419d80cb01ee) (w 0x1f2c2ca84c108c6 0x15c438889570112 0x1f6c228808b010a 0x11b405c87eb0d06))) (q (q (w 0x22449187d68113 0x1f5c4d58b628113 0x113c4ab88f107ea 0x15c44d887110e1e) (w 0x28c3e7888b02ae 0xa8404f80d7019a 0x1543dd8087010a 0x2e43f585950982)) (q (w 0x240c506408b8fc6 0x130404587bf051a 0x2243ef83e10b2a 0x179c4ea408b8fc6) (w 0x8dc38b871b13ea 0x2e43f5828d0ae2 0xffc04f8a668197 0xbbc4ca40f78542)))) (q (q (q (w 0x6de4da837081f3 0xb3406580f70f7d 0x21c2ca85990982 0x2243ef80550f76) (w 0x32e0c082768113 0x1f8c04580890f95 0x76425d408991c6 0x3de33b82da8117)) (q (w 0x5bc19480f316ea 0x163403d874305ee 0x1c6c2f38717124a 0x238c2dd87df046e) (w 0xb6e05c87eb0112 0x5cc2f580370355 0x25ac16d86a70bfe 0x23d425283bb07be))) (q (q (w 0x130427885530a96 0xb843df859b046e 0x1ec02880530542 0x1f7c02a87bb0efe) (w 0x1c5c49289f50b76 0x238c2b8871b0bce 0x1f8c05c87eb0112 0x1f0a028c2ab04fe)) (q (w 0x1543dd8051052e 0x15414b87ba80a3 0x166c53a8a0e80a7 0xb3416782d112d6) (w 0x1d0c392823702de 0x1c5c4fa877f00f6 0x1f0c13f871b0bce 0x1ec15087be80f7))))) (q (q (q (q (w 0x1f0c11f82ef04d6 0x9fc02887c700a6 0x16ec3ef80550f76 0x238c2b8870f114a) (w 0x1f8c05c87eb0112 0x14e170859a80a3 0x2cb203dc15102cd 0x22602a87bb00a2)) (q (w 0x94406680a30359 0x214034806700d6 0x15c438788f1010e 0x1543dd87e300a2) (w 0x1543dd888b0112 0x28c1b8405180a2 0x1a64fa8a0c80cf 0x1543dd89e100a1))) (q (q (w 0x1560b4891480a3 0x27c035c2a104ad 0x21e2158646810b 0x2261fc88e91271) (w 0x6a205cc31104ed 0x188431580c70526 0xb341768328835b 0xb2149c25504ee)) (q (w 0x243ad42db8012 0x24342436580a2 0x5440ed437980a2 0x13ce1108aba83b7) (w 0x1eba19ac3351615 0x11445cd455587a6 0x17663b28aa88b07 0x2a922eec4f91529)))) (q (q (q (w 0x9c59145df804a 0x17ce1408b248bc7 0x8e200cc0130031 0x3f402e42398ad6) (w 0x14416d465580a2 0x2322333c22905b7 0x243644677824e 0x8ac29e468380a2)) (q (w 0xb2c0a981948d0b 0x113c23146a7853a 0x1d0e0288b048e73 0x1d6e14182ef01c9) (w 0x1dfe09d8283018d 0x1e8a3d7c50b0ad1 0x1202025cb490096 0x60c0dc47bb8322))) (q (q (w 0x1f0e09a8adc8f7f 0x1f1e2bb823f169d 0x17fc31b8a6d14bd 0x18d23e5c88f0bee) (w 0x28fc0af817b0c62 0x8d44fa88bd0c3e 0x152c2568143041a 0x13e42618563147e)) (q (w 0x83645e89f5089e 0x15c2318c9411691 0x8d43e547478e8e 0x1f5e11f87668f9f) (w 0x3ec0f5842d115d 0x132c2898465171e 0x16da3edc451118a 0xf241c847df8a76)))))) (q (q (q (q (q (w 0x1f9e21389f08fc7 0x1fae0288a230b29 0x222e177828513dd 0x22e602880090cdd) (w 0x2fe28080bf0399 0x135c19982390bed 0x119c23c826b09aa 0x255c46c88a511ae)) (q (w 0x55c0d286450c86 0x1dd4227817304a6 0xb3407987e50f62 0x2b9c40082a50652) (w 0x4ac5324239846e 0x190e2b8882888cf 0x9ec24186770901 0x144566467780a2))) (q (q (w 0xb7602882dc9193 0x9f2471c9130af1 0x2b2a333c5b30cce 0x80412c48f780a2) (w 0x1d5e2288756920f 0xaa489c1031659 0x121248ac25702c2 0x14416d8009005e)) (q (w 0x219c2bc88869247 0x25be1ae84849283 0x2272459c0511165 0x144458489d80a2) (w 0x176028805c9163 0xf201fc051007d 0x144024403d80a2 0x26460288a628093)))) (q (q (q (w 0x28ea004c0510011 0x144003499580a2 0x265e0288b90800f 0x2e524ccc051172d) (w 0x14407849a980a2 0x9040b58b4480a3 0x7b449740f18502 0x168c49d851882d7)) (q (w 0x1466146880a83db 0x245428c492f8302 0x24bc13d8b83013e 0x207a28cc27f0dfe) (w 0x121a28cc519050a 0x24be29c85b7079e 0x232a4d5c5190ae5 0x232e22888c50996))) (q (q (w 0x26d62ce8a790b41 0xb1c4decb8504b1 0x1f6c16685a505da 0x1f343cc875d118a) (w 0x1d4420851102a2 0x215c240848b06be 0x142c429848709f6 0x1bfc0a981d910aa)) (q (w 0x156c02947db89ee 0x12043ed885b132e 0x142c27d885310ae 0x247c4ab89b509ee) (w 0x26ac38789050e22 0x1bfc0ec885502a6 0x24ac09283648fb7 0x215c27c8853125e))))) (q (q (q (q (w 0x13dc2db85b30b76 0x94c4e682589257 0x24ac18882c3125f 0x54c0a881d30332) (w 0xb0e37f81d910aa 0x30c20880a90f95 0x158c1cb83870a1a 0x17425888570276)) (q (w 0x13042dd881f0fea 0xa5415080950142 0x94c12c80530b32 0x1f343cc875d05c2) (w 0x1c4437389570a32 0x1c3c452871713ea 0x1c6c2f3871912a2 0x21440a881bf1356))) (q (q (w 0x21740ec885508a2 0x202c37f81cf0fb6 0x1f6c42e856f0586 0xb0e2dd8996839f) (w 0xb0c42b81cf11a1 0x6fc4d587110dce 0x217437f81d910aa 0x103c42d41cf8fb6)) (q (w 0x21420e7c851039e 0x1f3c2a947cb881e 0x10342228423141a 0x3b446983830816) (w 0x364073894d0b56 0x1d74164859b0b32 0x146442887cd0f32 0xed4188881f10ae)))) (q (q (q (w 0xc4c37f83150012 0x1c44317895705c2 0x1c3c452871713ea 0x73c3e5885b1356) (w 0x73c3e5885b173a 0x18242d58b9c81b3 0x215425d8b990a6a 0x215c06c84c10986)) (q (w 0x1f2c42d81cf0dfe 0x3663e5885b0586 0x142c0908a3310a5 0x2654172885501ce) (w 0xbb427b82c50596 0x24fc48d85a1103e 0x217442886ff14f2 0x46421a83448587))) (q (q (w 0x14842d185a110a6 0x105425d888f09ee 0x215426084df09ba 0x1e643ae88c50b22) (w 0x29e42d242e58f9a 0xb9416682c505da 0x1c4448f82c310b6 0x1c3c4828717117a)) (q (w 0x217442881cf1356 0x63c18f42c381b2 0x234c3f18487031a 0x13ec280885510a6) (w 0x39c2d1805909ee 0xb24162812305da 0x63642b885d0dfe 0x22cc10183ab09e9))))))) (q (q (q (q (q (q (w 0x722101c8d30976 0x152c10288950c76 0x13ec2568437086a 0xb9622884c30bd2) (w 0x14fc51982fb103d 0x39c03a80730242 0x168c17682cb01fe 0xb9442a820309ee)) (q (w 0x21741618857031a 0x1f343cc81cf01b2 0xaac37f814110a2 0x1c5c4fa87110dce) (w 0x3664d5870f120a 0x39a0c6c385115d 0xb1416481cf862a 0xb0e09180e68407))) (q (q (w 0x14ec2d942e58592 0x95c04f87f4868b 0x15d420ac27f051e 0x252c224880b02c2) (w 0x217417a891b0e62 0x36441886ff1346 0xb9c12c44df90a2 0x63c429416382c6)) (q (w 0x202c376885c8a33 0x16640b085bb14f2 0x13b402480070882 0x36441886ff09be) (w 0x154c1ce846a89bf 0x17fc2a282cf111e 0xc142d1832901e6 0x255c4fa89050bce)))) (q (q (q (w 0x1c3c38d8437086a 0x15cc37687110e2e 0xc16146823705ea 0x9443928293103d) (w 0x94611b82cd0496 0x147c1a0868f0de5 0x2acc1dd83e1073a 0x11ac46b845308a2)) (q (w 0x1304232861f0aa6 0x24942f382510b36 0x1c5c38d895713ea 0x15cc11b81570e22) (w 0x1e643ae828d060a 0x36441888510f9a 0x53c0ab84df10ae 0x94637f81611016))) (q (q (w 0xa5c4058a9d0fe9 0x207c13b82950527 0x2e0a182c2ed05de 0x202c14a8257013e) (w 0xca411f8237103e 0x5540df83050576 0x10fc2db43058dfe 0x1dc03987b30446)) (q (w 0x166c0fb889d03be 0x55418282cd0882 0x1462111c8310dfe 0x1c1411f881f041a) (w 0x166c44e885508a2 0x1c3c38b86ff0882 0x179c11186e712ae 0x15cc38886270e36))))) (q (q (q (q (w 0x137c42b82511062 0x9e440f420d81b2 0x30c17682ef0146 0x9343fa813b0656) (w 0x20c41668095013e 0x604405430581b2 0xca453b8237103e 0x604149439d82d2)) (q (w 0x95c1ce82ef103e 0x88c10682cd060a 0x189c45289510bce 0x1c4438787190e36) (w 0x215c12886ff0ae6 0x105406c883109be 0x1054535420d84a2 0x217417a825110a2))) (q (q (w 0x36606c8831041a 0x216a106c1d50011 0x36606c82238f96 0x94624083d10905) (w 0x16642ca84ed000d 0xc160b082528527 0x21521cec23715cd 0x178423b43d18986)) (q (w 0xc5c3ef44158a16 0x137e0fa81de886b 0x14661fe84951455 0x1fba28fc28f0ff5) (w 0x26a22f0c28f050a 0xa742c545e9852a 0x742304c49b07fa 0x1c7c27941d185c6)))) (q (q (q (w 0x14ac3a142e3897e 0x15c2376ca1d0b66 0x144c5ad46f396ae 0x1f3e0b3825a8f67) (w 0x1f6e29c853b0e85 0xa46148803311d9 0x8f2495c5350b6d 0x26ae0dd81b903f2)) (q (w 0x2b724a1c9430739 0x2437f49b585a2 0x271611b8a3c8dff 0x8ea4e4c295146d) (w 0x7f62b3855f03fa 0x157e29985310e85 0x21fa4b7c53912dd 0x272e40b88010f0e))) (q (q (w 0x2a824e6c5bb0525 0x36c54349d1851a 0x240e48188f493a7 0x2b823e1c7c3065d) (w 0x240a4eac1390276 0x1efa481c28d046e 0x2435d47bf82c2 0x89e113831e93c3)) (q (w 0x279e09381210595 0x27ae42b897b10a9 0x21624f7c451116d 0x177443949f7884e) (w 0x27ee427888110f6 0x27fe43683511091 0x2204436841510e9 0x27fc2858b34882b)))))) (q (q (q (q (q (w 0x215c440886d10ea 0x283e54b839c9403 0x203c43587f91342 0x2172511c87310a6) (w 0x109c42b49fb93f6 0x214a531c8811477 0x109c42d4a65884e 0xc12534c88714cf)) (q (w 0x2b1c43b43058546 0x29d622b847494e7 0xe72543c3211071 0x14045324a8f8bce) (w 0x16942d18a6314cb 0x2a562f0857294c7 0x1e3c43c84c310fd 0xc4c18a80088f1f))) (q (q (w 0x74e0e981549543 0x1622552ca9715d1 0x16c1754aa98b86 0x25ec4404ab380b2) (w 0x5cc4554abb90f6 0x2b1e1508254957b 0x2b2643c850b10e1 0xd7a552caa50f45)) (q (w 0x1dc18d437386e6 0x272e4e5884c9597 0x202a008c0110e91 0x20e2566c81f15ca) (w 0x962570c8350a02 0x229c40b4ae585ba 0x20f441588711106 0x2ba614b8256914f)))) (q (q (q (w 0x16c24a1c28f1285 0x2b43f8422b8456 0x142c43a4b059062 0x13ec4354b0b90da) (w 0x229a585cb0b0a02 0x205c415828705de 0x1e0a453c83d1106 0xbd441b4b13852e)) (q (w 0x35c08e80d2962f 0x2c8654b89a6823b 0x2c4e13e8b1304ed 0x2132591c2ef1055) (w 0x2c9642d88710432 0x16ca59ac2fb1035 0x5941294b4f8b8e 0x14fe039853e96af))) (q (q (w 0x2d6625c82250979 0x166a5adc70f1529 0x8fc4144b63800e 0x2e1e177882696e3) (w 0x208a5c7c18b04f9 0x2b325c8c81d0432 0x2b36418881f05de 0x7a62a881e90a91)) (q (w 0x2e4e429895b0ff1 0x20c25cac29504a5 0x2e6617a8b97884e 0x20fa5cdc2f51069) (w 0x23bc3804a819502 0x2ebe04a82589757 0x169458b850b1735 0x2ec617a882e9737))))) (q (q (q (q (w 0x289a5dcc0bb0e85 0xbbc4114a2782e6 0x198c33f82389777 0x215a5dec2ef0502) (w 0x1cc43cb4bbf93fe 0x2f0e0c882769783 0x205c41585010ad1 0x225e2c87110fe)) (q (w 0xbec41441d383a6 0x21543d7881e978f 0xb2a3d7c8531016 0x2e4440f4bc983b2) (w 0x2f3637384ac9797 0x221a5e7c2fb1045 0x288a5e8c87f09f6 0x288e439886d179e))) (q (q (w 0x2f3e1e783d3090d 0x28725e9cb0b0b41 0xf4c2b24bd58b7a 0x64c5e74bd7878e) (w 0x2226142888897b3 0x21e25cdcb9b0b41 0x187c40b4bdb88a2 0x2f7e24c880097bb)) (q (w 0x2a02591cb231079 0xd4442d4be185ea 0x2f1c4424be3909a 0x2bd61f08af4978f) (w 0x11ca568c5ef15a1 0xb4c4e2445988b2 0x2f9605385e2938b 0x2f9e41389d11009)))) (q (q (q (w 0x2fa6146828f0fd9 0x174a5f5c0a304f5 0x16925f6c957123e 0x1ea4f1c5a113c6) (w 0x1064456407b83e6 0x2ea61198ba883e7 0x2fbe013802508f1 0x255c26e83a10e71)) (q (w 0x179c16c8b4a89bb 0xe942314b4b8e36 0x5c428b8a3e97e3 0x10b40f9889497e7) (w 0x5ac23241f38856 0x2fde35483e297eb 0xeca183c419060d 0xedc23943b387ca))) (q (q (w 0x1fc040832e876f 0x2a4c4498b8087cb 0x22541f181329127 0x14541ab84728267) (w 0x22b435681329527 0x259c3d14133809e 0x446088830697f3 0x20c2183c2a10ffd)) (q (w 0x156c2cd4bfb8f46 0x40c12a4bfd8b32 0x7640aa41018202 0x275e4eb887097ff) (w 0x26c20deca1b0379 0x22cc2cc4c01889e 0x28fc103854a9167 0x81e45e89f50a0a)))))))) (q (q (q (q (q (q (q (w 0x32601c5bb0fd5 0xc5c2d94c058276 0x11e41338704980f 0xc4437686669813) (w 0x1bb651388288ccf 0x1892296c52d0b65 0x21ba312ca27117e 0x49c06a46ed8dda)) (q (w 0x7d417548bf823e 0x8fc4454c0b9162 0x1e6e22b879a9117 0x303603a80730a79) (w 0x2e32607c44f1121 0xe845f84c1185de 0x81408588da97e3 0x16da085c3290656))) (q (q (w 0x1d45654205862e 0x20c460287f091b7 0x13e442b4acb9036 0x301642b858310a6) (w 0x1fea609c7090ff9 0x187c4034c158276 0x19c415e4c179072 0x306637286f68ce3)) (q (w 0x213a60dc8990ba9 0x179260ec8470a16 0x1cbc23b875302d2 0x9c223bcbed0db6) (w 0x100408e45e5937e 0x289a08ec09f054a 0x2a1c41f46db929e 0x187c36c89c08ea7)))) (q (q (q (w 0x2a1e004800a8db3 0x307e58584f910f5 0x221a03ac0750a7d 0xdba29fc87f0a02) (w 0x16fc1494bab9756 0x308e261861e9843 0x162a612c2a70b15 0xa0c4c14c278806)) (q (w 0xa642c34983847e 0x253e4a789829853 0x12f2615c2ef0fdd 0x15225accb5903b6) (w 0x2e4c4114c2d8982 0x309e1528c269727 0x29d2524c4271491 0x2fe2617c50f02f2))) (q (q (w 0x140c44a4bf9884e 0x141403c84749863 0x14140ba847480f3 0x1fc040833082eb) (w 0xbcc09a8b669867 0x22540ba85c896cf 0x2d520bac8ad111e 0xaac5f043998732)) (q (w 0x2f862368c1e96ab 0x17ea598c2ab1661 0x3c4ea4c1f8012 0x29b600a8a6c93ab) (w 0xfb255fc357157d 0x5451c43ed8872 0x1c2e10c870a8873 0x4ca00bc015002d))))) (q (q (q (q (w 0x15045f0413394fa 0x275603f89d49473 0x8e2531c59d14c5 0xebc1f442398502) (w 0x30d624d8b9e97c3 0x14b2352c0090d49 0x28a42b0452d8b7a 0x100c49e45618ace)) (q (w 0x24f60b48b108acf 0x2372296c3170a59 0x260a514c74305b6 0x1faa4dcc95b1372) (w 0x197c0064c378b72 0x197e09d82831306 0x30e620184950b15 0x168417684f71329))) (q (q (w 0x1a9c13e4c3b8b4a 0x276453846a784f2 0x11324ecc4f907c2 0x2c42e84c3d826a) (w 0x152c4fe8330987f 0x310e214844c9883 0x1e1a486c90d10f1 0xd5422c478786a2)) (q (w 0xf845a1855088b3 0xbdc118832e988b 0x2c7658e81dc988f 0x2b463298ad10c05) (w 0xb6c3a18a151719 0x2f765ee887e942b 0x312627c86d9102d 0x20aa0cdc19b0e39)))) (q (q (q (w 0x287a624c8791892 0x1ec1624c4b8b7a 0x22ce4598594989b 0x209a627c49b0b09) (w 0x203a628c8250986 0x2042629c86d1846 0x21d442387fb0932 0x305454c844c98ab)) (q (w 0x20bc5b688069533 0x316617f8adc98af 0xdfc1be83ad07d1 0xdfe36e872686fb) (w 0x307440485691039 0x125433943ad908a 0x30764df879687d3 0x1da43d287d9115d))) (q (q (w 0x16402b84f48f4b 0x205c2f9882a8fb3 0x216c438884d1002 0x5cc280897c98b7) (w 0x115e22b84ac98bb 0x317e1af802d0905 0x31861e683c908fd 0x12441af88cf18bd)) (q (w 0xb40178482919f 0xf341e489ac98bf 0x212427d884698c7 0x2c7658e82ca98cb) (w 0x319e1e783d308fd 0x1f7a634c2fb1055 0x40409e4c6b8626 0x31b6152872c8203)))))) (q (q (q (q (q (w 0x2f7e40b8bdf1099 0x209a491c5251245 0x28da637c83914ee 0x28de0c4829d0cee) (w 0x248a0c3c533030d 0xff462745338912 0x209c2f988129247 0x173c3fe887513b2)) (q (w 0x2cfe2008b3e989f 0x17ce08e85f30d0d 0x1132638c44f0b9d 0x304445c4c7393ba) (w 0x292e1768a4a9173 0xdf2608cb2b04f9 0x6244d5436186c2 0xd1618b834498eb))) (q (q (w 0x2a3263bc525118d 0x253c1ce4a8d8b7a 0x205c41e880105de 0x160a4a7c82b10b6) (w 0x30ac3f84c799832 0x21dc26588829857 0x130c3bd857098f7 0x207439288088ef7)) (q (w 0x65e0cb857098fb 0x33263fc1351685 0xc1c40a4c818082 0xc1e41486ed1306) (w 0x8622fac3510be9 0x17fc16a46ed91e2 0x20bc31688309907 0x321e0cc892e990b)))) (q (q (q (w 0x322624f803d06f5 0x241e5b18007120d 0xe6619a88d50731 0x235609d82830019) (w 0x2e3a645c1bf095d 0x6244b74b8f862e 0x23d463f844c991b 0x61a63fc3e1069a)) (q (w 0x8c30241878922 0x244648888c88c0b 0x323e07d82cf1159 0x2d0c45682cf0651) (w 0x11644454c9187ca 0x1c5c38788bd114a 0x3112445c2850af6 0x10a45a943dd87ba))) (q (q (w 0x1dee27e877a9927 0x9c01186f30f31 0x20dc17788248de7 0x172405983be992b) (w 0xfdc3cc43bf8bfe 0x25a264bc0270046 0x306446849698176 0x130c27f81c50c3e)) (q (w 0x30660bc8a3e91a3 0x326611a84c90a95 0x2c1a079c0f30f85 0x223c2e883bf0166) (w 0xc641b247c38bee 0x64a583ca4d0a5e 0x8fc3a3419382a6 0x30662828c188e8f))))) (q (q (q (q (w 0x5e418080b304e5 0x5dc22c83bf0b92 0x14ac2e34177847e 0x9ce248832482f3) (w 0x16d2180c0090d6d 0xc5c58343bf8622 0x14dc10246b7949a 0x1d0c16d8910840b)) (q (w 0x2c1e14187fe9223 0x43e087810d04d9 0x4b62d485ab0259 0x194212835307e5) (w 0x5f431e86410b9a 0x16642ab859a84db 0x30c57e837086a7 0x1722abc09510d2))) (q (q (w 0x9544cc80a10402 0x100448980d68c7b 0x2b9a489c0a1054a 0x6e24ccc22f05e2) (w 0x10fa0dcc1610302 0x1cac4f94afd8252 0x22fe45f81009937 0xdc4051892701aa)) (q (w 0x46a06ac2990082 0x17fc2e8813501ba 0x2a4c22c82ed0146 0x5c44dd827704f6) (w 0x1cc439b816902da 0x2f4c585841510da 0x10743b687a90fba 0x1cc44f1411b9102)))) (q (q (q (w 0x46c63680d50d66 0x664252888f0bee 0x10743b687a90fba 0x104408dc8810532) (w 0x114420086170b72 0x12943c784cd099e 0xdc4051891c82db 0x159c424873d10da)) (q (w 0x277c4934171853e 0x1ac420e85a505da 0x103c43f44158e5e 0x24742dc8a8a923b) (w 0x1a20ac4151102 0x574129811b072e 0x16e4208845102ae 0xa7c4ab85d310fe))) (q (q (w 0x10542008617123e 0x255c228816d08ca 0x2d84500411b882a 0x16e408d88130ace) (w 0x100430b85d310fe 0x129420a8957123e 0x11e208dc29f083a 0x24cc45e82ed127a)) (q (w 0x22040b8844f0d6a 0x2d842dc886d13fe 0x159c424829f0c2e 0xb8435e416d8802) (w 0x20e427b899503a2 0x16943d185a105da 0x1c1a183ee82e3 0x1056597809f03a3))))))) (q (q (q (q (q (q (w 0x5c439886b301aa 0x100430b85b91102 0x21d414f841d02da 0x22fc06b40d58236) (w 0x162c0d881b304ee 0xa7c04f8401010a 0x35606a891c81af 0x1c1a08dc4910b0d)) (q (w 0x2c7c42e416d88be 0x26e441641718802 0x1a5c478873c8367 0x17d635985f48ba7) (w 0x168233ac4d50ce9 0x242235ec8870a7e 0x2d5453b48bf892e 0x278e17d8820927b))) (q (q (w 0x2182500c77310a1 0x9c258fc8670996 0x2cd25e9ca77160a 0xb14540ca8116aa) (w 0x48c5b44b3585da 0x20925aac2c9058a 0x4ec5214b6988a2 0x20343b98033125a)) (q (w 0x286443488510fee 0x216c17d86ae8ee7 0x1abe400882b110e 0x103c43489e30ee5) (w 0x29e4200856f0d5e 0x12242c3827f1842 0x16044c046af859a 0x1b4c12846af8d5e)))) (q (q (q (w 0xff424486af03fe 0x80451885288d5f 0x944369814f03f2 0x290a0fcc3fd0912) (w 0xa0c01980ad125a 0x216c42682fb0276 0x205c415888714d2 0x2b0c04945299002)) (q (w 0x174404c82430166 0x2ea456f85f70c26 0x1fb43c287f301e2 0x179c0088a7d12b6) (w 0x188433186b30d8e 0x109c39887350e6e 0x322049c2fb12c6 0x16943988621175e))) (q (q (w 0xccc34a40998276 0xdbc557835b014a 0x198c34d80c701e2 0x296019813b0c42) (w 0x2ea4573822f03e5 0x111421580a50cfe 0x31442080330132 0x1f343cc875d1016)) (q (w 0xff420082fb0126 0x1ddc41084170832 0x24e207840108da 0x1ddc09d855704b1) (w 0x20b442e880302e2 0x7e429484010126 0x308420083fd0d5e 0x278c52885a48127))))) (q (q (q (q (w 0x21a441088510fee 0x2bac152840f14f2 0x67c13840998126 0x1cc419780c70cc6) (w 0x2b449c867b0c3a 0xbec534885b125a 0x205c41588870276 0x9fc15280991002)) (q (w 0x24e610809315d6 0x2d7c01980ad15fd 0x219c426885b0276 0x26640088171056) (w 0x23c4463841b12b5 0x4ec05680c70c3a 0x1fdc40688510066 0x15bc2078a191042))) (q (q (w 0x146413f82a50132 0x24c5468a2b0a4a 0x2dba049c4891842 0x29a45b74099884e) (w 0x26435d40a5910e 0x200420787f682e3 0xfc3df822302e2 0xa8c4c482a30d46)) (q (w 0x5c624480931896 0x67e415840f1041 0x24c151898902e2 0x24c24489090802) (w 0x24c2448a368127 0x7ce3db888682e3 0x20340fcc28b11bd 0x7e440b435b8fee)))) (q (q (q (w 0x7e61ad840f1002 0x23c42d08a5307f1 0x2540fc861d120a 0x249c0c780a30e7e) (w 0xb20fcc2991622 0x7e433b802d831e 0x2a3453c822303e6 0x5c424481e71312)) (q (w 0x271a049c0930532 0x294415417198c2 0x19dc13b40a59002 0x16c11d41e7831e) (w 0x174c3c341f987ce 0xf9e20e882086b7 0x11162bb88c10ead 0x7e62b081f903f9))) (q (q (w 0x289441e823f1055 0x11e428289308a53 0x11ee059889908f6 0x2aa2052c0a510b5) (w 0x2b7c44b4557917e 0x158634d86b307b2 0x1a1a2e9c9390dfd 0xa42f94677823a)) (q (w 0x2437f8a29171a 0x19e2299c53306f2 0x14ce00485331896 0x2451480290239) (w 0x28a404c8b8c8be7 0x17cc343853313c2 0x2d7c33b45338dfe 0x2e342e087310d66)))))) (q (q (q (q (q (w 0x14644f086ff1452 0x2429986a50052 0x1bc2299c0090cba 0x17cc343465d91ba) (w 0x1f4c20e84988be7 0x14cc00586ff0be6 0x233c33c45f38012 0x17ce00483630be6)) (q (w 0x28442ca84f71859 0x27d43b586c90b72 0x1bfc3e9873d0d6a 0x17cc1bc83e1087e) (w 0x19de00485330016 0xde433b87e713c1 0x24299800b0be6 0x226432e45f38dfe))) (q (q (w 0x1acc1fa844f08ea 0xb6c2d08abf0e62 0x24328821b0e86 0x26ec37f8459084e) (w 0x278421385a10e62 0x123c62f465d8dfe 0x19dc32e83788cef 0x140400485f30d4a)) (q (w 0x2c4f0867706f2 0x17cc35280090a66 0x28443f5853c8cbb 0x14cc5db86c90b72) (w 0x24236865d087e 0x17cc1fe86a48a7b 0x14f41bc848f06fa 0xbc01485f30d4a)))) (q (q (q (w 0x27c21bec5330012 0x10c450545338862 0x15c447b453d8cb6 0x22742cd45f386fa) (w 0x19de21386fe8cbb 0x24fc2d289790de1 0x2414004874305b6 0x17ce2f986770e1e)) (q (w 0x38c1f983370719 0x2ca452743378862 0x23dc3e986510436 0x223a1c6c00906fa) (w 0xe3416b82d90826 0x1d2c1bc88e10bfe 0x194410d801f05b6 0x23c43e98009005e))) (q (q (w 0x285414285710e1e 0xdf447b85f313c2 0x15c16f8a54803f 0xb7e0048b1d01ce) (w 0x285417b82f9003e 0x7e2f989e105da 0x7c1c6c9111171 0x17ec029401f8332)) (q (w 0x1b241c6800905be 0xbb40cc8009003e 0x7e1be88f701b2 0xb7e2f989cd13c1) (w 0x2e341c6cb5f01b1 0xb9c0428b950d0e 0x1c3c47887d302ca 0x104e1be88f70ae2))))) (q (q (q (q (w 0xcac0a182d11619 0x2e3409d897514ee 0x6d45ca868704fe 0xe5c0ab866f010a) (w 0x253427885630406 0x130460f830114c2 0xa410d82db0b36 0x255c00f81990ca2)) (q (w 0x179c38788a50e22 0x17cc4f085710e36 0xdf447b80090016 0x6d616f8413047a) (w 0xdf447b801f12fd 0x27c08080cc803f 0xb3400f86870542 0x179c0148743036a))) (q (q (w 0x23dc00485710e36 0x103c341401f86fa 0x1a1a00fc7d3003e 0x68c17682971286) (w 0x1d0c00482db04fa 0x7c464837d11ee 0x289c029866e8053 0x7c4648009171a)) (q (w 0x2a1c5bf87128203 0x23dc464828d0052 0xb6c13e82ed06fa 0x1d0c0d182970d0e) (w 0x11b40808009003e 0x1c6c2f3870f114a 0x23241be88f70892 0x27345434029803e)))) (q (q (q (w 0x130460f8301154e 0x112438b89f50052 0xdf447b801f1192 0xa45db86828053) (w 0xdf414688f68053 0x1bfa080c01f1192 0x15ac49f847907e2 0x5cc17d8271168a)) (q (w 0x22944828717117a 0xa44f0857b0e1e 0x23dc00f88c9051a 0x24142e941a386fa) (w 0xa44f0857b0e1e 0x23dc00f88c9051a 0x68c378897906fa 0xa6004874305b6))) (q (q (w 0x245db89cd0d91 0xd920d1c5f313c2 0x1c5c4fa861f09ee 0xdf447b81010aee) (w 0xc040d1800b0986 0xb6c2f989e10e96 0x24017802906f2 0x211a004c01f1192)) (q (w 0xb9c2cb401f8986 0x48c0ee8b9c805f 0x13a458c80e700e6 0x2d5c12a863d0142) (w 0x40617082a3060a 0x2840d1c2e51739 0xb84129825500f6 0x68e17081a2836b))))))))) (q (q (q (q (q (q (q (q (w 0x68a101c2e1165d 0x68e029805703ee 0x2e8c5c288a907dd 0x89c03b8be10902) (w 0x15fc2c08b55063e 0xb24091829900a2 0x21b44d788448437 0x2e1412a42278ff2)) (q (w 0x2e7416481230436 0x14c2df85b905c2 0x8840dd421b92ee 0x54403d84e903ba) (w 0xff4129863d007e 0x80c17085810afa 0x6ee4bb85bf03e2 0x298438680a11139))) (q (q (w 0x7c6170822102a6 0x227427480a1019d 0x1ebc62783ac819f 0x27ec50d8a231616) (w 0x6d42bf867304a2 0x80c067810114f2 0x14c26085bf0b72 0x15fc1c040cf92ee)) (q (w 0xebc080803d036a 0x4064bb82030762 0x13c405081d90e19 0x7c4067810100ba) (w 0x16fc170821b0376 0x33e0d1805312ee 0x40611b828b0349 0x241a0d1c0991041)))) (q (q (q (w 0xf4c2da41b580b6 0x220ddc8db0b66 0x13cc25f41f18632 0xc6464680088407) (w 0x24a42bc421b862e 0x23a432d423d8862 0xe2407142718af2 0x38e12082430ba2)) (q (w 0xb6e418823f103d 0x20d441189830ff1 0xb961ae87aa85bf 0xc060c4848d1601) (w 0xfba182c3a70971 0x12d423f431f880a 0x1c4037800886cb 0x158c431406d80da))) (q (q (w 0x13ec43e406f90c2 0xde617688fa80e3 0x13d21bec6fd0a9d 0x1f8c1b243a78402) (w 0x80c3a543658756 0x8040b342038a5e 0xfc65ec8008875b 0x104e40184fb0ff5)) (q (w 0x21c2164c1d90591 0x10b464144b58d7a 0xc54189800889eb 0x213419088448627) (w 0x5a44db457d9092 0x287409580088b03 0xe422cbc5b10b66 0x16fe25d84bf0756))))) (q (q (q (q (w 0xf3625d83cd0979 0x174e11f8a2114ed 0xede28183b70a91 0x31c064808d012d) (w 0x162424a85c2811b 0x4a400445f38b16 0x326c5b645fb879e 0x19be20e89b88ca3)) (q (w 0x22621380a30111 0x101e09d84070899 0x16cc60683d3087d 0x10fa33bc5b90b6a) (w 0x2a5c57346798256 0x26d2341c2f5133e 0x1a1e17882f3059e 0x204234ac4310f45))) (q (q (w 0x2a241b846a58996 0x1aee4cd86fa8d5f 0x1af62d9812b0b61 0x200a364c2f51065) (w 0x203a0d9c83f0366 0x1bc6404880b0432 0x8622e9c2ef0ba5 0x26b237fc3511406)) (q (w 0x10fc0dd8555079e 0x2ce42978a090256 0x1fd424c880a8aab 0xe1c0c6470d90ae) (w 0x14d429b8008831b 0x11344ee895a870f 0xc5618a80088e27 0x2d8a3a1c2a31119)))) (q (q (q (w 0x213a3b5c059129a 0x1ff23b9c8191522 0x170c19247878276 0x10041538b608f5f) (w 0xf9e1f3881e8fa7 0x30923d7c0930f5d 0xff42f947e38802 0x1a44208804e911b)) (q (w 0x1a4648e8862809f 0x47244cc40f10c5 0x35408e48b98082 0x215c3e9804110c6) (w 0x100c20a40d598da 0x17ca464c87f023b 0x103c46445f38806 0x1d0c00548c990c6))) (q (q (w 0x162c06b84a08017 0x232406a8401053e 0x35e04f8ae881ab 0x232404f800b1171) (w 0x2b4c5d3400b81aa 0x80e38f820281ab 0x1a0a38fc41d10c5 0x217c40787f9046e)) (q (w 0x20ba464c86d106a 0x2b43f948cf98fa 0x2e4c5c883f50432 0x23de207884291bf) (w 0x221a483c13b1001 0x317442f491198d2 0x2c3fe4929901a 0x16843d18ae0925b)))))) (q (q (q (q (q (w 0x2134299885a9263 0x21fc443887110ce 0x24fe3f388508a67 0x218c434885f1086) (w 0x12d653484b4929b 0x25de433841d10b5 0x8124bcc43316a5 0x81603b8073087e)) (q (w 0xa4640b82911099 0x2b5a4bfc52f0971 0x14bc1014981847e 0x24f612e893c8407) (w 0x1b623dbc0990f6d 0x308433b46d9889e 0xede22783b68cef 0x11ea4c4c44f1891))) (q (q (w 0x2fbc0ba447b816a 0x266e1f0887e82eb 0x16ca4dac44f0dfd 0x19040be49c78b72) (w 0xe7426b8c5882fb 0x2fcc60b85510822 0x1cdc4dd89f50bce 0x1e442d087310e66)) (q (w 0x140440382370eaa 0x103c41e49e19072 0x17fa4fdc5b913e3 0x154c1dc820b8416) (w 0x82a501c3e1122e 0x1084498420b8786 0x15ac237826e8787 0xd8403b89aa84df)))) (q (q (q (w 0x321401d84030936 0x7340b482a7106a 0x1cc44dd88390a02 0x20fc4198c210786) (w 0x27c44194361906a 0xd842dc88e48787 0x206a1e1c2a70786 0x201c36c846f8532)) (q (w 0x1b6641b84f90986 0x17dc1b88459187d 0x135c2a8883115ba 0x305c11b8bf308b6) (w 0x1f143c88361100e 0x104455686b30eaa 0x1cc44dd873313ea 0x20fc21085010b42))) (q (q (w 0x20e441a8753107a 0x256c304881a86c3 0x1fc44f08831190a 0x1cc44dd86b306c2) (w 0x20d441c85010b42 0xd86419883f0842 0x2a043cb82810bc9 0x20d440d8173107e)) (q (w 0x155e14e85568b43 0x20bc49989931369 0x109c6108299111a 0x20c441f8361106a) (w 0x20c42138bc106c3 0x2b7c60d45e5907e 0x179435989bb07f2 0x1d543e283510dbe))))) (q (q (q (q (w 0xd8440d8835089e 0xfe6418883f084e 0x20c42b380990fe1 0x178c2ea45679036) (w 0x168407880b50166 0x1f1433189bb17e6 0x20c441f84270eaa 0x179441a881b02e6)) (q (w 0xfe44178567100e 0x27c205ac361107e 0x1b6441980f18fd6 0x20d441c83fd0b12) (w 0xd8605a883313f6 0x1004418835b0fe1 0x20bc25089fb0b0a 0x20cc41a883906c2))) (q (q (w 0x27c21b0c807016a 0xd8641983611842 0x16c42d981bb0cf1 0x1ad445e8c8509ee) (w 0x20c4582835107ee 0x20bc40d83c3106a 0x27ec05a83611246 0x2e821e1c0b51066)) (q (w 0x3c441b43f98b7a 0x20cc418841d0bba 0xfe441c8609105e 0x20cc1b083c313f6) (w 0x1cf205ac835016a 0x17fc33a40f193ba 0x2d0c62285530a12 0x10b461e436187c2)))) (q (q (q (w 0x4ec1f68bb48787 0x2d43e987f11062 0x20c21fcc42b07c2 0xd8c62b86f707da) (w 0x22e21f6c3f90a0e 0x141e05a83f98fa6 0x2e5c226812f139d 0x10040208507053e)) (q (w 0x159e1b180b50fa6 0x1fc409d8b970899 0xf8438086c70ace 0x26cc2c780f68acf) (w 0x8dc09d85e70e3a 0xf0c1b045a18516 0x201c50685a10d96 0xf843aa87c50f22))) (q (q (w 0x26840c388368b43 0x1afc14e890518ea 0x109c04c844d1036 0x4ec2d084911062) (w 0x150405a87f1007e 0x159c1f683e106c6 0x4d4166832c830f 0x170c1b0859b05fe)) (q (w 0x1b2c2f385071516 0x16743aa87c50f22 0x2834260823707da 0x1f4c2b383e1100e) (w 0xd8c2a080b5030e 0x1f143c88360830f 0x159c0c383c30eaa 0x2d20c3c3e107da))))))) (q (q (q (q (q (q (w 0x264237432d98da 0x1fc405a873b1062 0x61e0c3882f065a 0x201c24c86170fe1) (w 0x20c420e85850922 0x20f42dc8a7f105e 0xcb605a8833081e 0x2834403829d0235)) (q (w 0x1c4c362881b13ea 0xf8405a813b089a 0x20bc19684010fe2 0x1304418841d14fe) (w 0x103c41e85b90b2a 0x20ca08dc0b51066 0x1034419429d8822 0x46c41f829d030e))) (q (q (w 0x46c04988388237 0x2de446e40b5816a 0x1b414c818f04ee 0x273c05d813c8237) (w 0x27c02080d31226 0xa6439d87d30802 0x61e63688b88177 0x10dc2a3429d8fa6)) (q (w 0x191c28a8b6a865b 0xfb609080e68787 0x24142ba89f70b49 0x10de39387211296) (w 0x2002237c4cb0ff5 0x11ba265c8170516 0x11be26586a50516 0x27c20089131675)))) (q (q (q (w 0x141e61c80410997 0x1e3c28ac28d18f6 0x151e352846f04fe 0x1e3c2a38515102d) (w 0x5b228ac46f04fe 0x26fc4a4416d8482 0x16342078b1e8a8f 0x12340c484848acf)) (q (w 0x168614b8b2c890b 0x11ce23c821508e5 0x16d22eec3fd0ce5 0x1dba18ac52b062a) (w 0x12444b9452b8e56 0x185e2508c288bcb 0x1c4a323c5051861 0x10cc301467987c2))) (q (q (w 0x1ecc0e5442f885e 0x30a20e5c32d0bfe 0x14fc43844338b86 0x11de14c84768a7f) (w 0x21c443f84f910f1 0x1b66207885e8d4b 0x123c35286df89f2 0x1c8624786a50f4e)) (q (w 0x123c395c8990d49 0x13e442347218e42 0x1b643524753908a 0x1b6427c87a68db3) (w 0x21ca36cc72b0d4a 0xa94265472b9472 0x2e04542808c8997 0x1bec37c8621123e))))) (q (q (q (q (w 0x2834145813b0066 0x1d8442187f707c2 0x106420b84cb0fa2 0x272a3c8c041081e) (w 0x574208840d1612 0x2f7c4008937073a 0x132c315869b0bce 0xf8450686fb0e06)) (q (w 0x1dd43f28867109a 0x1e463c780410f22 0x205c44cc40f1019 0x1c8424884ff0f22) (w 0x21e2348c6910db2 0x196a348c6910f4e 0x126440c46d9815a 0x2174390c41d1102))) (q (q (w 0x10443484cb1006 0x1cac247884f0922 0x26b403647919102 0x301c00483cf0942) (w 0x244e50885b90d7a 0x244c499c3fd12bd 0x244e34884f70b72 0x215a2e5c7830b95)) (q (w 0x256e424886d0dfe 0x25ce27c86ff10a9 0x23d45a180ab16f9 0x1b1436589f50822) (w 0x214c3fc813b044e 0x1d943ea87a110be 0xe5c4ad875312e6 0x172c0b481b10bd2)))) (q (q (q (w 0x124450d85950982 0x284420d8913186a 0xed44e38311016a 0x16e435e8c070012) (w 0x16e454584f70d22 0x6ea0d8c7910d22 0x284421f85b9019e 0x236a2e5c5b90d7a)) (q (w 0x10fc0d889c7019e 0x1a442dc86bd1422 0x31520d8c79109ee 0x21822f4c8610842) (w 0x2a8a348c86309f6 0x72e11981cb0822 0x123c02084cb0bd1 0x17a60d88b0b0922))) (q (q (w 0x72a3a9caff0cb5 0x25740d441cb8e62 0x2a7c0e5856102b6 0x974210876d08da) (w 0x19432080a70146 0xa2c09d87530156 0x204c2478c650066 0x24b43488b0b0922)) (q (w 0x13ec3d485110fba 0x6a60d885e90a26 0x25440e5c4110119 0x17fc30781a90c96) (w 0x144c42b87530156 0xcc3ee87a90a22 0x1a4424888130516 0x4ec585848f18ca)))))) (q (q (q (q (q (w 0x6c42f484fb125a 0x209c04c870c8353 0x2c34884210352 0x13ec496848f18ca) (w 0x6c458584910bd2 0x21520d4c9530017 0x31520d8c8250132 0x1a4421085dd09f6)) (q (w 0x16740d484130362 0x6c42f2800b09f6 0x167427b81a90826 0x10ea0d8c4fb1616) (w 0x209a209c66d11d2 0x215c2e180991852 0x16340d8892d0016 0x5640a6443b8b3a))) (q (q (w 0x5a422f81c1048a 0x23742e6888f1026 0x2b7c2ff889512ca 0x1acc20980a3014e) (w 0x1cdc208840d04e2 0x267c42b8c650e62 0x19cc05a83fd05ea 0x1f743b687a9019e)) (q (w 0x21d42888513125a 0x1a44585800b0842 0x5360d8843b10fe 0x534413809910ad) (w 0x10fa0a6c1b1125a 0x1af40678c290376 0x24742dc81599422 0x220443184f70016)))) (q (q (q (w 0x1b7c3d341b1829a 0x13dc0ac41c18362 0x70400586a50b72 0x5660a681b10e56) (w 0x7061b788f3136d 0x104e42e8a790e25 0x200c09d85e5105a 0xf840ac84f70fa6)) (q (w 0x10ee0a6884f0362 0x5341f0813b0825 0x132c40144138362 0x10ec020882d0826) (w 0x2512209c14d109e 0x5a40e0445f853e 0x1c8443441c1868e 0x10ec209845f1006))) (q (q (w 0x534005884f10ba 0x11fc0e084808827 0x2c27b80330516 0x7060d883e102b2) (w 0x13dc0058b8902b1 0x1a603486c48877 0x13ee42089af0fe9 0x4c412180970019)) (q (w 0x223c30985ff162a 0x25e05682830bee 0xa8c098c7bf00d9 0x1fdc0e0880d0ac3) (w 0x2c0ac88f7081e 0x241c33c41c1807e 0x213441589771002 0x10ec27b85cb0382))))) (q (q (q (q (w 0x10ec1fc81b10826 0x10ec2e5822302b2 0x2aaa0e0c4f70826 0x25c1c0833103d6) (w 0x255c30686690bce 0x1ae4208840d07ae 0x2d7c38982370d62 0x1444008907102e)) (q (w 0x1ec43ba8c6d0d46 0x1cec13f83fd0fca 0x5640e0878f1056 0x13fc4bb88670016) (w 0x1460d8887909fa 0x29e463680cf0365 0x7ae0e08159029a 0x271c0958c67087d))) (q (q (w 0x1440f583f99422 0x14627b800b02b2 0x1420f5c2990e75 0x86c4e440518876) (w 0x1eec2fd89268827 0x2c2db84f708fe 0x1cea21dc15909ee 0xc64004896f04ea)) (q (w 0x564005843b062e 0x163400584330382 0x10fc635427580a2 0x2a72219c07700e6) (w 0x198c2f3809705ae 0x10ee39387290c42 0xbe44b58a6f0cfd 0x164416b888f0bfe)))) (q (q (q (w 0x20843fb8a010876 0x105c3e887610f3a 0x13f411b840f0832 0x1e3c27b87a709fe) (w 0x5640d8800b0eee 0x6a413a80510b1a 0x702028c0511132 0x14415181590e76)) (q (w 0x216a0d4c7cb00a3 0x14442e81a907f2 0x5640a6800b09ee 0x188c10f8c748017) (w 0x29c44b40518bca 0xc34004414d8156 0x15420acc2c5061e 0x22c416441a98a56))) (q (q (w 0x31a0d8c06d03b2 0x22020e0c13b0516 0x104265421f8cae 0xb2653c849884eb) (w 0x213c40c8c211102 0xc360f982751006 0x2dec1b8899917c9 0x1b2c35985e7003a)) (q (w 0x6400d430f8d86 0xdc41aa80a7029a 0x18ac35989bb003a 0x1a1c38e401b889e) (w 0xf6c00d867f073a 0xc3c208844d15a6 0x21a40a0813b0516 0x105453c806d1006)))))))) (q (q (q (q (q (q (q (w 0xc343f487790f6a 0x33c05a885d10e6 0x20646108881046e 0xa64446830d07fa) (w 0x33c443401b861a 0x20b453c87b70366 0x6c0d9c80310ba 0x10ee15285f287f3)) (q (w 0x10ec06785d30169 0x5cc227830d07f2 0x6c416828110e6 0x31b40d9401b9032) (w 0x6c0f5801b061a 0x260c42b401b861a 0x239a0d9c7fd104e 0x7ae5f9851705fa))) (q (q (w 0xc365e18bb904f1 0x1c121fcc3db0ef5 0xcd221dc455048a 0x1e7c5568c99009e) (w 0x130c3f487790e56 0x27d443d84511102 0xd6434983408a2f 0x741d08aed06b3)) (q (w 0x145c236885d14f2 0x1c5c38786e711e2 0xd8c2b883f90e22 0x21ec442888110d2) (w 0x22143f586291576 0x280c44745178b8a 0x4ec10f84110846 0x8d43f487790f6a)))) (q (q (q (w 0x14ae440884f11ea 0x55c29580851005 0x130c2b1833f0ee6 0x1fac434887b1576) (w 0x1c5c4fa871112ae 0x17142b887190d8e 0x221428b884f1102 0x29c0ba451783e6)) (q (w 0xcec1f7452b8822 0x1cf44ee821e8b97 0x308410fc86914f2 0xff4427885d03e6) (w 0x1004401813b10e6 0x100401f856083e7 0x6c0f9849107fa 0x158600d88bf03e7))) (q (q (w 0x1ad4282850315a1 0x1cf44f481350276 0x1fa44348a79043e 0xd4444083e10f6a) (w 0x113c351884f10ba 0x21cc2b0801b0332 0x6e00d81f30226 0x44e431872310ad)) (q (w 0x7ce243855f04f5 0x87e064809f0f71 0x1fc2bb871912a2 0x30ca2afc09500fa) (w 0xb342b0c573128e 0x55c2af85d384b2 0x15cc38b8925156e 0x1a842f383268abf))))) (q (q (q (q (w 0x49c0f9834706de 0xa6446e82cd05da 0x1fc041898d1622 0x87a093c08100fa) (w 0x1f403f86a10c1a 0x23f406441f3812a 0x22e427b87b90a9a 0xdbc2308347090e)) (q (w 0x20c04a81f303c6 0x49c040807d00fe 0x1f920f1c7c902ae 0x121c3f584f71482) (w 0x1f4041836f068e 0xc9a0f9c7c90102 0x18342f380c704d2 0x15fc3dc81f30d42))) (q (q (w 0x1fc0f18257054a 0x12243ee808100fa 0x1f240ab81270f82 0x962063c2cd091e) (w 0x2adc063815703c6 0x664040807d0356 0x1f8424784890fba 0x13dc57940c78abe)) (q (w 0x1bec1b78347090e 0x31c325862b11de 0x12243ee807d0106 0x157c3f0848f0f92) (w 0x29f42cf801a818f 0x1fac2dc832f15e6 0x1f92093c08100fe 0x1a0437d812715f6)))) (q (q (q (w 0x192c492862b0d8e 0x20c06381690356 0x12243ee808100fa 0x1f02063c55f0fc2) (w 0x103c3e84127931a 0x1ee20f9c7e503c7 0x87e020828b0996 0x9a60638199091e)) (q (w 0x1f82063c28d018d 0x2c02063c0c704d2 0x1c5c49281ab02d2 0x31c040807d0ae6) (w 0x9a661087e1051a 0x15657980550355 0x15cc38b89f5124a 0x31c040807d051a))) (q (q (w 0x49a193c2690fba 0x2adc197815705de 0x1bec381862b0bce 0x20c2cd84c10aa6) (w 0x33c3e2808100fe 0x18ac4fa8054824f 0x20403e867f0d02 0xb340934055818e)) (q (w 0x9a43ee80551866 0x87a02ac3270fc2 0xa2c2c587b90806 0xc9c3f0805504fe) (w 0x2ada02ac0c70332 0x7ca063c57311f2 0x3243dc405580aa 0x87e14685d2824f)))))) (q (q (q (q (q (w 0x30ca134c567149d 0x98c5ae4327859a 0x94c14b87c107ca 0x6ac06487b9064e) (w 0x1c6c49289510bce 0x11442b887170e32 0x1e94040807d00fe 0x184021805f00aa)) (q (w 0x2540228063008e 0x153a10fc28d043e 0x20404182638986 0x1bec310899c864f) (w 0x1ee404a807d00fe 0x2c19343e5813e 0x10c02f87a50a82 0x114031804700c2))) (q (q (w 0xc9c04987dc864f 0x1f8402a83e5064f 0x27d419343e5843e 0x9fc1668c330d02) (w 0x1f841f2825704b2 0x1f7210fc055043e 0x1d5c2a887e51842 0x1a6434d89570df6)) (q (w 0x1ee2193c0810106 0xdbc3e4872d0516 0x12041a384f7064e 0x1e9403e80830906) (w 0x10c10f815700aa 0x11c02f806100c6 0x69c0b4827f008a 0x87c0ab808100fa)))) (q (q (q (w 0x1f4421087e8834f 0x29f43ab87e50b72 0x191432589570d8e 0x1543d28587034e) (w 0x18c021821f02ae 0x114023805f00c2 0x1aec2a641a784fe 0x12243ee800b0986)) (q (w 0x55c0408083034e 0x1543d28451043e 0x11c030804300be 0x98a0d3c04500c6) (w 0x1f9461087dd0016 0x18ac4ab86fb0eae 0x2040418ab70c8a 0x184021805f0f4a))) (q (q (w 0x69c0228063008e 0x15602a821f02ae 0x87c0ab828d018d 0x1f0202ac0550fc2) (w 0x20c0d440c782e6 0x2c420d3c5010102 0x27040b487c1140e 0x1bec4dd844f039a)) (q (w 0x140457986f7120a 0x78c3f28c210fba 0x10c02380550bb2 0x17c030804500c6) (w 0x270449987c0839b 0x2bcc37d89bb089e 0x1542ec8c210fba 0x1140318043008e))))) (q (q (q (q (w 0x1fa42dc805f00c2 0x87e0f187e5039a 0x87c6108c370015 0x78c3f281cd0fd2) (w 0x1ee41ad87cc839b 0x30843ee819904ea 0x1542ec81e30fca 0x1140318043008e)) (q (w 0x7343e4805f00c2 0xa5c09341cd8fa2 0x254412c8253012a 0x15cc2b08719059a) (w 0x1f84146807d00fe 0xa3455b8157039a 0x1122093c1cd0fc2 0x7343f089250e2e))) (q (q (w 0x6ac09380c6843f 0x20403e828d043e 0x10c02380550bb2 0x17c030804500c6) (w 0x1b202ac1cd0fc2 0x206042807d82c2 0x11343e8841d0f99 0x1fc04187190d8e)) (q (w 0x107453e407f8ae2 0x15415187bc8107 0xc92042c07f0fc2 0x1fa40f187e50b72) (w 0x1ef403f87e10922 0x1443e040c780aa 0x1ee43e6803f0132 0x1f8424887d30e76)))) (q (q (q (w 0x31c02a87bd00fe 0x1fc3f08c21010a 0x1fc3f084910f5e 0x31c2ce80550f7a) (w 0x1440d385d880a3 0x1140318043008e 0x1f743e6805f00c2 0x21603f87e11842)) (q (w 0x248c3e480f10105 0x1ef404287e90b72 0x176403f87e100aa 0x18c021804700a2) (w 0x1f3402f8061008a 0x22ba021c1f30fa2 0x3e021800f0042 0x11600d86a30af9))) (q (q (w 0x1b2023c05b09e5 0x15624080518306 0x12ea02fc4910a5e 0x2192030c4bf06ca) (w 0x2c9a031c8631842 0x940118027089e 0x24c3d440258f32 0x2a0a03fc0250f42)) (q (w 0x8c013879d083a 0x9e03f83630f32 0x1e140e086090f11 0x1e54010802318da) (w 0x187401287a1004e 0x84011877e80ff 0x8463687848043 0x943d0807f0f1a))))))) (q (q (q (q (q (w 0x8630e80270f2a 0x8601088f1192d 0x8601086f30f59 0xaec16080ef011d) (w 0x12fc1e585be8047 0x9e5b8883a804b 0x237458883190179 0x24b4337885680ff)) (q (w 0x21609180ea8107 0x18b2047c0210491 0x2643f940c79376 0x3be063873081d7) (w 0x223a078c0430bbd 0x10c45641238086 0x69e02185f6824f 0x1920d5c0430bb5))) (q (q (w 0x612032c0210086 0x17fa0c2c0210086 0x180a0e6c0430042 0x22520f1c0210086) (w 0x17220f9c0210086 0x842e8421f8042 0x98e01085cc8493 0x2b3a160c0210bad)) (q (w 0x2b72192c0210086 0x10c2f143278042 0xb5602182d486b7 0x5e0218021002d) (w 0x3d6021802101e9 0x6601080430031 0x1eca07bc04301ed 0x2d021f2c0210086)))) (q (q (q (w 0x10c4e944038042 0x840f644618042 0x8409941ed8086 0x10c01081108267) (w 0x840218b428223 0x121e02184e08907 0x31120bac04302e9 0x1812270c0210086)) (q (w 0x10c1ee454d8086 0x10c44543dd8042 0x8463f454f8042 0x84079455f8086) (w 0x15860108c9081e7 0x161e01080430f85 0x5de010804302ed 0x9b22e4c0431619))) (q (q (w 0x11ea136c0210086 0xcda23dc0430042 0x1a7219bc0430042 0x13d22e6c0430042) (w 0x19d227ac0210086 0x8434345d18086 0x175e0218c8e8ba7 0x38e021802101c5)) (q (w 0x82e02180210415 0xd86010804306c1 0x63602180210319 0x191a027c043009d) (w 0x25a2ecc0210086 0x53204bc0430042 0xc3a0a6c0210086 0x10c217430f8086))))) (q (q (q (w 0x10c29540218042 0x1cc42b586dc8087 0x14ae0e68122885f 0x21022edc21f0245) (w 0xb7c42940eb81d6 0x217c10c884285bf 0x178e60483f68bbf 0x1c3c4788717117a)) (q (w 0x216420e88648bcb 0x17ce46288828bd3 0x1c6005807110ed 0x87a2fbc3ff07dd) (w 0x17fe0e680b18162 0xcc2301c1350905 0x27408346058ba6 0x195c30188f4820f))) (w 0x7c2307c6fb0d86 0xcc0e541f1862e 0x9420e5c801120e 0x6298306))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(1,1677910021),(2,17613853160288775911932482322849480708),(3,16980213949),(4,13825851550),(5,136905305702511),(6,84628017358724685541613588),(7,23576857594774246886965257),(8,153941828894725),(10,23891640325),(11,881445952768691939758376714258),(12,2804202359321729925138),(13,17047691390),(14,188022595969094),(15,1053952271551668296),(16,1783477685348655150),(17,777511577262194832877031866391),(18,130857656115370),(19,1116994974384062515),(20,113261375897703),(21,1327255),(22,15503646887),(23,140754468831405),(26,145138219417609),(27,145140366901257),(28,145140367032329),(30,11275534473),(31,13423018121),(32,13423149193),(33,267897727120140614330815743119015908875266169868836868),(34,76776087826070366254866504),(35,112712425496743),(36,139104396091548),(37,572025879401316411),(38,871606505891940995761164451872),(39,1463719911775109124),(40,15503532199),(41,16980476091),(42,130857454854313),(46,13691617436),(47,1148554809949610153),(48,1071985919501590698),(49,139096274894938),(50,222656339492894),(51,188026622533719),(52,1589832798117167145),(53,92919739654292),(54,162),(55,1080992561550278692),(56,1080992561953177711),(58,1144046262788341919),(60,886461786363329532461824016431),(61,11476992165),(62,1384613),(63,1148554806459416728),(64,1384601),(65,9187559474196684169271),(66,12819316891),(67,210015244574799),(68,680113368560353342),(69,1071986469458370723),(70,84634990227971903099969544),(71,19949416089176351397003268),(73,16712081639),(75,421996659726578943885579914384633883729924),(76,69824827285529),(82,1144052856032264316),(88,117571245988247781886844932),(90,16711630906),(91,10256632915856673923090),(92,1148520721666203814),(93,136904701304985),(94,10604445847),(95,4685981958111276548134),(98,136903760986136),(99,1896075923175432265),(101,855785096552456355),(103,16980582587),(104,972878685320454294),(106,106397868842559740739911712),(107,12282265753),(108,991318),(113,4427168890484478487882929972658343405343326212),(114,11806479191216354689049),(117,900803496881225783),(119,1724939137335353417),(120,255039224581425708654999519236),(121,6490650872100448527294598884982788),(122,32705069070835729072779648942522450199650622390276),(123,37479504587904174327562244),(124,1396148323836420118),(128,10920981420936486223897),(131,846764701413228697),(133,3568263526443546791099684667418792828747341842),(135,11437233557518980227103),(136,940872817863699114383624331268),(137,1540363022479786054),(141,136904701304984),(142,139104932667545),(145,1747438439814627332),(147,1769956437951479812),(150,77682892826165798889537686),(152,1044962119492378760),(153,479136183723361989740284750751041939775492),(158,10805821596),(159,10805805208),(161,195720317820963),(162,1342130966160039973),(166,215425143324316055107249823748),(172,927844889882189994),(175,1315075283132653602),(177,139099832082580),(179,94569275629730),(181,1441211808303480877),(182,229255355490339),(184,1071984270166810824),(186,3991987215282628121533946897725072046939062276),(187,529538852819143264656812015817269616820228),(188,9482775010346799063247),(189,10846928735012546469922),(190,14905428604010761609250),(191,10847144912193109418018),(194,224855362748446),(195,1121523313023451289),(198,264946674236686412472698241028),(201,819750801170038951),(202,1035923583082487970),(203,66527702081604),(205,1715904446598553625),(206,96716353235677842633973797),(207,16912924726),(209,819724957210304537),(211,1783467236833591300),(212,38387564232371127284531248),(213,1805985234970443780),(214,8539350060382232735795873960894472),(216,1071985916481077402),(217,11438062289676250513467),(218,16979959956),(219,207264049455126),(220,8560118013149324796040),(221,1153061706232447158),(222,1053968767715844204),(224,1261030437330010120),(228,1342104578082299938),(229,5679758108092088253033406859247657),(230,213860246470686),(231,1148522920890564763),(232,1139529466470965396),(233,7600900822769125843102),(237,102266259726501),(241,217708537167902),(243,1044962119492493475),(244,1657386792661942317),(245,69825900961833),(246,945824577541351404649922805790),(247,1914088669464338473),(248,140201558532279),(249,215509513912350),(252,633898146676441609618545033384),(254,77380144857964063808143528),(257,9408897950511454011578),(258,140203504623791),(259,1914091971288031279),(261,1751961284318208030),(262,1058459173606678686),(265,1720571878760570927),(268,1540287703718486089),(269,77077581330124838779936937),(271,1751936541212688388),(273,2064470),(275,106394327599180623618293854),(277,1153061707239121071),(278,8892402629997260054577),(284,6490995070208541939826002567290921),(285,97318457409704),(286,572007186294161470),(292,1787965338231652356),(296,127558852608166),(303,227055460081734),(304,140754200363161),(305,1769950939722170372),(308,1053911040402096184),(310,56826565841000196995517915490515304452),(311,93695551495308344738373654),(312,572007186294095894),(313,140754200354985),(314,136902620807321),(328,623982232289476911651101114393),(329,17181942001),(334,136904701296793),(352,1823994135250616324),(353,12819071131),(356,1143976432658358297),(362,14316384837784073363460),(365,102266795900979),(366,13691756731),(367,11438017255881013657702),(369,1071985917487956135),(370,1085498367583838409),(384,1085496718316200105),(386,1071986469458550989),(387,767597786244087417347357990971),(389,210015244181535),(390,8523323608043005337753),(391,7159945633243404843426568395235332),(393,140201558532283),(394,77380661380312775788028078),(399,1117002671905243284),(400,69827377897575),(402,1765463286570541102),(403,34155142983842989261160452),(406,210015244476447),(410,178125917454405),(411,31608786783903552322944493797692688067226759446546),(412,15532599903513553174595),(416,1459208065542299714),(418,1153061707843035311),(425,139104396107964),(428,30830486434561701509111874),(429,255041944849009797557095907332),(431,13826064583),(432,7464241205068825641104891594375172),(434,1067482319874220235),(438,1148548761762881719),(440,188022595969046),(441,128106930692293),(444,105011884269662),(446,13023910283277224247344),(447,1715931938080702502),(451,140203773485214),(454,1540297599121547289),(460,405366852450582597),(462,1441214007326613529),(465,1657386792661917765),(467,1135039063399170213),(468,13826089157),(470,130303403532450),(473,8892393605753562800324),(475,13578415989046484197455),(476,1657386792527847503),(479,1153061707239088311),(481,14094924830806597451855),(482,8560325196876273451144),(486,129758144356522),(488,128650444644438),(490,8781650092566125297735),(492,1477228511835529224),(494,7464206541842101205909696946601988),(497,12396716465226540220488),(498,1751970081485447198),(499,12214591542),(500,1121528812863561911),(502,10470252695),(504,69823694150352510267965598),(508,66528037658703),(513,213861655527428),(515,1585317101982801945),(521,9408884439712504668329),(522,1139547609419554969),(535,1724939137335058470),(537,140203236221103),(538,1148544913472151727),(539,1716007805993336888),(540,13135541006139197554724),(541,27716444195),(542,2080991),(544,12617810077),(546,563016481055899684),(548,25233924137),(555,13355938164705535516714),(556,1612349146651091011),(557,1612349146650714147),(559,136904768413849),(560,225328059175747842285173432324),(563,122608164495519),(564,23019143218),(567,9298212947831596884025),(568,1148550411634417830),(569,1612345298024710191),(571,9187302777266543353959),(573,59485244978702143058575590560891068420),(574,140204713058413),(577,34155032438489284604035076),(578,8892402627246200119465),(579,307042983687591149205452980228),(588,508958439838654489),(602,14094456525174022652028),(610,29621892593281207156228121),(613,16711360648),(622,229256563843149),(623,1053946229137195179),(624,7464206541841031285746222537867268),(633,102266125508775),(634,7707630123940714502692449447952388),(637,12987408631387466219606),(643,1121528810715807897),(646,1441182670104338464),(650,1135035760232996921),(651,139654621692030),(652,140204444623049),(655,1053925883809447993),(660,93701049016916505224740902),(661,23576857594774246886965252),(662,1148554810351870127),(665,9372081028507381596284),(670,572017631923200022),(671,9372081028507380973679),(674,96723400130639419113193528),(675,1400689308939542583),(678,23576045938027306682605586),(679,299614738767522564064554704900),(682,1153061708111863994),(683,9372081033454244257961),(684,1157557611157856458),(687,500954132431615663190586426421952435683332),(688,534977052211652088029986547080335158640644),(689,66528037658660),(691,15704498285),(692,572017632728244265),(694,28253634610),(700,1720444882751512638),(702,9298240003517442941000),(704,10921224654899990831112),(705,1630365194897940554),(707,31243054231884714816414943071674862451413695561732),(715,9445881516151394648251),(720,12617965721),(735,130857655976106),(736,210015244476471),(740,22971214066320769101824004),(741,14496727109),(742,38085258972482823352860702),(743,34156213174254881469030473),(744,1747458785141817348),(745,4169328986866886074372),(746,196819494158374),(747,1769956439092584452),(748,1765473183786131486),(749,22972025741072761161400324),(750,136904768561335),(751,12618608884289100267607),(752,100065759666233),(753,1022646683928616487438674083895),(754,13909308956220529885239),(755,3547457),(756,16643981407),(759,3252489),(760,3350793),(761,14020660539472852377660),(762,15532622428658716827673),(763,110514073182356),(764,15237235799160585879571),(765,122608902586519),(766,124825059142337090847719446),(767,963143647578591810421214339076),(768,23891599365),(769,34155032438489284805361668),(770,6490650872100485434297943366828036),(771,28454961202),(772,136902688039081),(773,3514711),(774,3547417),(775,8518891840627045542803375130902532),(776,3219733),(777,3252501),(779,77380440014875342367285416),(781,9408974521053518610654),(783,1657386792662171689),(784,3449113),(785,70126220762173494508462216),(786,3800470670434516787241),(787,3416379),(788,1044962120566120611),(789,3449129),(790,1612349146651091017),(791,3416411),(792,563016481123033144),(793,3186987),(795,3252517),(797,3219755),(798,1067465274490839224),(799,3252519),(801,206724830511158),(804,3187019),(806,3547433),(807,3219787),(808,4685981961958157934633),(809,3481929),(810,112161730027669),(811,1585329197550215200),(812,1153061708312830135),(813,1540300897656692758),(814,139103993036956),(815,391845606865444884),(816,14462751801482010001480),(817,3449143),(819,77380661380294631497326750),(820,3547447),(821,25636626463),(824,15495544278082228994074),(825,136904768684215),(827,9408979025202499076286),(833,4685882854727131406361),(834,8855513644349823500479),(837,3219781),(838,3252549),(839,3318085),(842,1720444882751512635),(845,3449161),(847,1441196415140692016),(849,16711753897),(851,616563659809352239834249511062),(855,12618428731513885122647),(857,3449175),(859,9408897950512796254391),(862,140754603065503),(864,23019331640),(867,3514721),(868,102263104946239),(871,544987237797265430),(872,3449189),(873,94569275646117),(876,12618144953603627343897),(877,1445712109194633257),(882,3383659),(883,3416427),(885,3481963),(886,1860043277261791305),(888,12618608884294066356264),(894,3023201),(895,3800470683630535516198),(898,27716763698),(899,27985199154),(900,66524614721561),(901,6937317024745032777343607339614249),(905,3468379743009133297689),(906,4169428064409286533161),(910,1441184869328953369),(911,131948912304215),(913,1540300897656692806),(914,11806425146921314607145),(924,195720318345284),(925,136904701452472),(926,1540287703517159497),(927,101166345371796),(928,208915598811195),(929,136900540391572),(930,1085498367583641769),(931,66527366176823),(933,1148547113099509926),(935,195717969240100),(939,195721459228708),(941,1441220604195168281),(943,14093884491596361850967),(945,74962256325246108887744678),(947,8121049138),(949,139104328958109),(951,1720444884026613847),(955,100066833662009),(958,11437553315291949621270),(960,7969930301278451712136),(961,14966522007),(963,131951596797985),(965,4686017981958144327735),(967,138554573144173),(969,195720318378052),(971,1720477324451766366),(973,13355951675504417628234),(977,210015244501051),(981,1085498367583789254),(987,1143983030667763737),(995,544989434941472823),(999,6936804528615503184020),(1001,136904701190297),(1003,66527634612279),(1004,138554573168797),(1005,1148549312122437783),(1007,1148544913472209071),(1009,136904768299161),(1011,572019281995948105),(1013,17181941995),(1092,100066833408057),(1094,1144052860528959672),(1096,66527030607922),(1097,68726389317673),(1101,1720444884026351671),(1102,139104127639708),(1103,188029843726358),(1104,127558852329543),(1105,2809977),(1106,3383607),(1107,76171477256712379035877500),(1108,15906439365),(1109,1612350796187099174),(1112,1071985916615409820),(1113,140754468823227),(1114,93695551328666912121307177),(1115,66527030706212),(1116,1121506270593220761),(1117,59380205125682),(1118,3481959),(1120,3088741),(1121,1148557009375445199),(1122,208915598762044),(1123,1148554810352320734),(1124,72544035516913556745347174),(1125,563010433741979690),(1126,1085496718316355754),(1127,792342078296632650312870068284),(1128,508965585724760105),(1129,1071985917487964323),(1130,1261055728110739476),(1131,195720318345252),(1132,3383655),(1133,113812272791734),(1134,136901479940246),(1135,103371643980144692064665687),(1136,1540287703517159503),(1137,4686017980310755983416),(1138,140754199969945),(1140,3137879),(1141,13209409044480025878607),(1142,4464364289959383040008),(1144,3383639),(1146,1657386792527667248),(1149,69827109306430),(1151,13208364209366475857993),(1152,25233924121),(1153,544997684567154729),(1154,3383679),(1155,138548666662945),(1156,136904768684201),(1157,23892639749),(1158,886441239088602731795695984713),(1159,130857387212871),(1160,1144052856032034879),(1162,101166412390548),(1163,1657386792662171721),(1164,210022760964190),(1165,210015244476478),(1167,3416445),(1168,1153061708514517182),(1169,140754200109225),(1170,3481897),(1171,136901949841558),(1172,4665370195080648227563423639461938),(1173,1148547112495603902),(1174,136905304703000),(1175,1116996073896083620),(1176,14094393462680986837086),(1178,3219739),(1179,10920981438528873594905),(1180,210015244443710),(1181,210015244378174),(1182,11438125272444625674278),(1183,572019281995972681),(1184,14094456525166236852286),(1185,544997681479884825),(1186,136904768422041),(1188,1720444882482847799),(1189,3449209),(1190,1144046262184116314),(1191,76169189644264559319416945),(1192,3514649),(1193,16712007833),(1194,140204713124076),(1195,3416421),(1196,572023680512278584),(1199,140754200232119),(1200,210015244632155),(1201,210015244443703),(1202,127005875314838),(1203,3137657),(1204,104465886863513),(1205,1441182670775517215),(1206,1153061707843354831),(1208,1148521271623344282),(1210,1441185969377484837),(1211,16912449631),(1212,1540281106178695199),(1213,195720653922372),(1214,38387453335714659312222246),(1215,1148547663124029642),(1216,93696436884974090198638617),(1218,16980082797),(1219,1477228511432826888),(1220,623992508675650630100859060327),(1221,1603340847549096009),(1222,136901815623844),(1223,12617810073),(1224,132507057873052),(1226,1071985916682657955),(1227,140754468872379),(1228,1441184319506030617),(1229,1135039055814860873),(1231,210015244476475),(1233,140204713058540),(1234,1441185969646010393),(1235,11806488197316097802265),(1236,130305819607204),(1238,1071983718196240547),(1240,66527702040612),(1241,1441211807900737568),(1242,463922444504735782),(1244,423386197688508441),(1245,3449191),(1246,103365100159131),(1247,3137847),(1248,13208364209366475661353),(1249,1720444884228038750),(1250,4612194985665668538409),(1251,1148557009912447166),(1252,127006345191593),(1254,17114833137),(1256,11806461204855593074729),(1258,342297763620593673),(1259,76170812710020874918305886),(1260,4169450608248899690569),(1261,544987237797380152),(1263,188026622558295),(1265,100064081690687),(1266,16980074605),(1267,102815747006615),(1268,4058747620860099223622),(1269,1603413424443408452),(1270,1540287703248609302),(1271,66527634685988),(1273,210015244632123),(1274,3481969),(1276,101167352037439),(1278,3023169),(1279,8855473093253559672903),(1282,1148557009375518942),(1284,1153061708111864030),(1286,1657386792527724585),(1287,1724940783850954777),(1289,12617973797),(1291,202317723467821),(1292,119305065414728),(1293,15705358435),(1295,140754200436905),(1302,1540282755446349903),(1303,1585455091161882656),(1305,1040435979809480854),(1306,11585127268431583174682),(1309,131949919076447),(1310,4612194985665668546608),(1311,196819964190758),(1314,1058450378654703779),(1315,69827109437531),(1316,1720444883825385559),(1317,140202631618623),(1318,1148547113099706558),(1319,563016481123041336),(1323,855787295844130979),(1324,60755311598650549368701076),(1325,11437233557518980358191),(1326,1914073826997092360),(1327,911217564834510596294926811183),(1328,1067481766225600674),(1329,1720507014486941758),(1330,1035897740867788895),(1331,138546988941407),(1332,139654889177183),(1333,572023679236948024),(1334,107605171330660042675683368),(1336,13208377722364716834889),(1337,9150639029325103300719),(1338,1612349146919657510),(1339,11437260581316170539046),(1340,2080863),(1341,1040479),(1343,140754200355017),(1344,139650460467263),(1349,140754199961753),(1351,1950120765219479577),(1353,13208440770560141221967),(1354,206720401080441),(1355,3137857),(1356,106394327617195022127808606),(1357,1657386792661942313),(1358,1441214007192395801),(1359,6004321182253668927820097734909960),(1360,1148531167496462499),(1362,4686035996356653686809),(1363,13577312604388932247593),(1365,195726291075108),(1366,202317723713613),(1368,6198790603742216781847),(1369,138552223965370),(1370,136355146301539),(1372,66526762426390),(1374,13208377722364716572713),(1376,188023938146383),(1378,1585314902892421152),(1379,103365435662484),(1380,9298212981914779746415),(1381,84631670381558161140547604),(1382,93700237360177264957505592),(1385,193520355352608),(1386,12101392913613734617113),(1388,193520355377181),(1389,1585329197550215197),(1391,1540282755446284355),(1393,13624737989),(1394,112162736734356),(1395,1441185968840581145),(1398,1540282755446251587),(1399,229255355883570),(1400,1720444884228071486),(1402,1914091971422289993),(1403,1896072074280755273),(1404,11806425148020893351983),(1406,14966964375),(1408,1085496718383702182),(1409,1720444883556851791),(1411,1116976278525124663),(1415,1148521271623344298),(1416,136901949841574),(1417,122608298680486),(1419,1053944575909773375),(1421,4464621033075992297528),(1422,8633932013241286017178),(1423,138554169466970),(1424,14130777950603501305881),(1425,1135009372893577279),(1426,12618707979980690653278),(1427,3800470679781103681558),(1429,10403119255),(1430,12617973913),(1432,1720475121737195579),(1433,69827109281854),(1434,1144017671660322879),(1435,1121515067961442473),(1438,10920981429183024775204),(1439,140754199847065),(1442,11437553313642615029798),(1443,115463853326510728799469615),(1444,208915598770235),(1445,1697925783156621341),(1446,851249057170817080),(1447,9408974521053518610622),(1448,1697908742404104217),(1452,1062978718233215141),(1453,226511610380409),(1454,8120975410),(1455,1540281106178695193),(1457,16980476108),(1458,1540300897388191817),(1459,544968544220545055),(1460,128655075074102),(1462,1657386792661884969),(1465,6288116485770747807882732737282089),(1466,1333096279047479334),(1467,139100771614868),(1468,12819038359),(1469,1540281106178498585),(1473,101167352037528),(1474,10604470421),(1475,1080963973643755579),(1477,544987785875390520),(1479,1148518522038804630),(1482,103366375317668),(1484,102263104987199),(1485,14094366441083222614110),(1486,139100973129898),(1487,1153058409375260841),(1490,1720444884228071483),(1493,1661872247864344584),(1494,1481740908562669641),(1496,900822188578897983),(1497,12618144960200965808201),(1501,1035927976698961979),(1502,6308453383775676906010477104390185),(1503,1080990367828803655),(1506,76171182108804999719936124),(1507,1144050657008746559),(1508,1058450378587398298),(1509,12618608884295005880374),(1510,15385080012813586153514),(1511,127008559980710),(1512,9372081028500267327595),(1513,93698613893510412972253222),(1514,1148554810351902895),(1515,9445818463006825767088),(1517,138554169589859),(1518,111230473644515311555035244),(1519,76169706090039430431514718),(1521,1135017065582485575),(1523,792354167407191767778211627062),(1524,92369178271801),(1525,101167352037399),(1526,229260523446379),(1528,23891558477),(1530,107606204303296022763118628),(1531,14315177848892333588552),(1532,69827109249083),(1533,1720477320760508502),(1534,139104396058812),(1535,1058448727910678691),(1536,66527702081572),(1537,140204713058539),(1538,13356523699727302836298),(1541,9298230999066229555356),(1543,66527366152242),(1544,855784545655677080),(1545,8855121769051915272252),(1546,128653061865505),(1548,1612350795918270511),(1550,1400721750908461150),(1552,16980582641),(1553,1657386792662163497),(1555,136904768561305),(1556,140754200363191),(1557,837769596450103320),(1559,1612347497383387183),(1565,14094370921041806483550),(1568,34156213174231239150141472),(1569,1585314902959194143),(1571,11806425144722022850592),(1573,140204444623017),(1574,855787295844139173),(1576,1080992565644075062),(1577,111230030877621545312542822),(1581,76170813038815536707993724),(1584,127558852665547),(1585,1040445327000658083),(1589,1148544913472184495),(1590,136904701452441),(1591,767595366769121160316886384678),(1592,4169459615997910245449),(1593,188572553052192),(1594,594281345077744705445953872008),(1595,1148554810352263390),(1596,1661890392289534026),(1597,1135043461243666541),(1600,60453080139243292447654036),(1603,1116996073896050729),(1604,5030631862445380626379100524970136),(1605,13356212885382383886410),(1609,188022327271455),(1610,1053944579600760895),(1612,1657386792662163501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1916036818f04a1 0xeca2ebc5d703e5 0x34a1d9c4ed0686 0xa841ff803b122a) (w 0xdf422640d3813e 0x2411585b486fb 0x3cc0d4422b887e 0x8dc24082cf09ee)) (q (w 0x1fb40b4816f0e4a 0x26045e987490fee 0xf9c24c881c8353 0xb3e41387ef100a) (w 0x12fa24cc71f10ad 0x53c12b45318a62 0xc4460889708b6b 0x101e1f084068c8f))) (q (q (w 0x192e09c813507b9 0x308411586850d79 0x245a115c6770b72 0x19be113866d8dfa) (w 0x210448b86fd080d 0x3161fe8851018a 0x48a18ec0750639 0x1a8c5df46498c92)) (q (w 0x5cc37f46759842 0x7e41e381fc8cf3 0x7c20fcc5bd118e 0x1fda0fec31d0a6a) (w 0x70c0c6431d883a 0x23c42f1418d838a 0x18fc0bd45e391b2 0x1cc21f417b83c6)))) (q (q (q (w 0x31cc10c407380ee 0x4a409286a6887f 0x16cc1e9852d0cce 0x19e442846678622) (w 0x2f5418a85b08d0b 0x10bc2d14315816a 0x20844f181731252 0x10be42f8501101a)) (q (w 0x15bc4218a19166d 0x210c30481a28d0f 0x124409841a38fce 0x304351803f0546) (w 0x16e40d1801a8263 0x120a304c56f00c6 0x1bec56288f51886 0x17d41f084d30d86))) (q (q (w 0x1edc62588630276 0x182443384170832 0x4c442f88210ec2 0x4c642882a30d0e) (w 0x2534036818100fd 0x1fe06086a30262 0x1fc24b81b900d9 0x1a8c01f82a30262)) (q (w 0x1d0c036407f8182 0x188c10e8c748beb 0x1fc04984911392 0xa8c351803f0262) (w 0x4c6139807f8182 0x1304269859510cd 0x18266388862843b 0x16c420d813b087d))))) (q (q (q (q (w 0x6c10e860909ee 0x218c42883e10346 0x210c098885f143e 0x86203fc07f1246) (w 0x23d424188510852 0x1b0c36286b313ea 0x78a098c4d30ec2 0x4d401a81a38bde)) (q (w 0xd442268bad06de 0xd45d5421d87c2 0x73424185eb11ea 0x21441a8821d0852) (w 0x1d8428285030262 0xf843e9885f0332 0x106420b82a70d0e 0x2cfc2dc886709a6))) (q (q (w 0x1fdc3f1849710c6 0x173c428403580fe 0x16e443384d3006a 0x113c1538687167e) (w 0x125c43187d310be 0xd603f87f70fc6 0x1a1c01a893f0035 0x218c3e9885f054e)) (q (w 0x1fc3fb87e3092e 0x1fe06780b4806b 0x25aa098c09910a1 0x2832153c66b152e) (w 0x21422e7c1cd0ba2 0x182633d890512c6 0x188e1ce81870fed 0xa0421782fb0c12)))) (q (q (q (w 0xd400d825d101a 0x1cec1648842885f 0x203405d82990fee 0x135c0794609806a) (w 0x27d42f3861f0aa2 0x7ac4f987330e6e 0x1d84304885f0a02 0x208401a880d046e)) (q (w 0x6c36480b5085e 0x100420a827481e7 0xd4406828b0fee 0x105406780f2882b) (w 0x132c16487f681e7 0x170c53f88430082 0x3cc433832110be 0x6c01a880d0a82))) (q (q (w 0x30ec47485de81e7 0xb2653c806d10a2 0x3cc431801b0126 0x11dc2b48820882b) (w 0x10be01a880d0a16 0x217c217841510c1 0x18c43388630126 0x105600d856f01e6)) (q (w 0x223415281310fed 0x3cc0318821082a 0xb22098c01b0ade 0x21840988299111a) (w 0x218c049885f085e 0x15bc079806310ce 0x106429541318036 0x10ac21684170593)))))) (q (q (q (q (q (w 0x1d84552889303d6 0x4c405a8035101a 0x219c431809310be 0x6c2b780f300c6) (w 0x1fdc152850680c7 0x3cc431803500c6 0x3ce36d875a80c7 0xc5420d86851431)) (q (w 0x16143fb882101e6 0x20342b782611852 0x219c03185bd006a 0x24c42f844f1842) (w 0x199c342882081e7 0x203415583150836 0x113c03185bd006a 0x1254421809310be))) (q (q (w 0xd44428413181e6 0x113c01a880d0c4a 0x1254421809310be 0xc5609880b501e6) (w 0xd4079849504e9 0x11cc0ad814c882b 0x6b40e083d9130e 0x113c310869b1376)) (q (w 0xd44019813b0516 0xbcc119852a835b 0xcac1988999158a 0x10640d6867f0d86) (w 0x4ec14582d3082e 0xa6420a87f710a2 0x4c405a83151042 0x1d8407984951086)))) (q (q (q (w 0x30844338035101a 0x2352079c09310be 0x208412c8851012a 0xa9414c81570fee) (w 0x1b443108bed0eae 0x28f437d86f9059a 0x218400582370c3e 0x218c2698035101a)) (q (w 0x2914036413181e6 0xb342f38ae705da 0x187c51e80b50e06 0x1b20d6c237138a) (w 0x2d41768233932a 0x247c2f3874115ce 0xc5611b86f90e06 0x1b40d882c31489))) (q (q (w 0x10e40ab82590142 0xb5c16c81a70d1a 0x66c2c842c3859a 0x1e0c49388208337) (w 0xbb410b85b7012e 0x22944a885e715ce 0x214436686d50dae 0xb5c16c80b50586)) (q (w 0xf7c1ed819b05a6 0x13dc18a8a0d11ea 0x134c3b087f7035a 0x218c11b80630262) (w 0x4c601a880d01e6 0x25140d6c37707dd 0x27c15284010082 0x4c601a81310996))))) (q (q (q (q (w 0x219a161c9691041 0xc56031813112aa 0x219c18a84e9000d 0x219c2dc85990262) (w 0x128218ac0630262 0x30a454583fd0236 0x188c42f437792be 0xddc4108abd05de)) (q (w 0x179c37d89bb0b72 0x130c11b854b0e06 0x18c00580cf016a 0x3cc4318035101a) (w 0x4c4433831510c2 0xd42b88864806b 0xb5c4d98a4e81e7 0x2ab402783348263))) (q (q (w 0x11aa027c4f90f36 0x9ea18ac5731182 0xf7e14d83d98056 0x28ea20ac0950b95) (w 0x17fc344442f94ca 0x65c10383a10682 0x283221cc5710e2e 0x11ec0bd828d0a8a)) (q (w 0x5041f0836b067a 0x1bd42e3851b00da 0x16dc0c285b105da 0x29e408b84f7085e) (w 0x18b42ea84730836 0x12941a8821913da 0x1c6c2f3865313ea 0x23ac38889570c02)))) (q (q (q (w 0x23c42278717117a 0xd6a08bc5710e1e 0x107401a4185985e 0x5f6160817c885f) (w 0x214a239c42f1015 0x120c1984477885e 0x141e07f83ec88f7 0x132a13ac7d304e9)) (q (w 0x1ad4329836f0062 0xd442d8be30e7a 0x213413a88711336 0x17c4bb8bde8063) (w 0x17e438803110fe 0x1b9c36384070b05 0x1e3c2a486f90e02 0xd402f88790016))) (q (q (w 0x213401888011336 0x10fc42d405f90fe 0xc44cd890712ee 0x702018c05f109a) (w 0x2394400405f8066 0xa6446e80a300be 0x5a40b9860d1056 0x21c459289b50d72)) (q (w 0x16f424b8489102e 0x213442d89770062 0x31dc03981f880bf 0x16f413041c18a4a) (w 0x148c48642618062 0x316c29681f909ee 0x2c9435a88bd04c2 0x25dc01881c110e2))))))) (q (q (q (q (q (q (w 0x312c02f884d10b6 0x126c1bb40318062 0x265202fc031092a 0xe4425e41c18622) (w 0xbac4d4853503ea 0x95c0828ab31816 0x53c0ca41f5931a 0x12ec1d583a683f3)) (q (w 0x7e458885ab097e 0xfb45e4426180f6 0xc4405c8927032a 0x263412b81f5020a) (w 0x1254102810584c2 0x123c02f857f0936 0xabc0ce41f58062 0x1c1423282ed016a))) (q (q (w 0x115c0b48b110172 0x26ec37385e71156 0x1be437b87030da2 0x2c3c78aa70df6) (w 0x17c2bf81f510f2 0x21fc24d8817046e 0x123c438844f092a 0x306404b405f8062)) (q (w 0x22f4306866916ea 0x1ad435c83db124a 0x2d7c3898411073e 0x1dd404bc801120e) (w 0x205c415828102e6 0xa940cec85b12ee 0x123c438887f006a 0xc424d805f092a)))) (q (q (q (w 0x2d45de852883eb 0x986415828102e6 0x17ac17b83db0399 0x1c2c11c82758aa2) (w 0x182c32685e70df6 0x1b8437189bb0212 0x14dc29a89c10012 0x123c438844f09ee)) (q (w 0x21fc11b805f1056 0xc424d8817092a 0x9d2157c85b12ee 0x1bec385823912d6) (w 0x26ec305864d0bce 0x113c4e086e10dc6 0x68a13ac281046e 0x19342f3870b12d6))) (q (q (w 0xa0437086e30c16 0x265404f873e8347 0x9840fa823905da 0x205c02f882b055e) (w 0x21c424a887f0936 0x17e211cc031091e 0x254057824301ba 0x17b412b8263039a)) (q (w 0x1c2c0ab815b0bd6 0x19ec31586b3167a 0x11e41aa82390cfe 0x9d428185050346) (w 0x21c40b9844f0eea 0x125443f8237091e 0x205c02f882b0502 0x25dc0fa80310936))))) (q (q (q (q (w 0x216c04b803510b6 0xd43ba828112ee 0x20ac0b9849510fe 0x205c247887100be) (w 0x262204bc0310936 0x21c424d887f00be 0x125404b878f091e 0x29fc018405f8062)) (q (w 0xb346268ae4812f 0x2a741a1809505da 0x179c1c0800d073a 0x1c4c35c83d70c1a) (w 0x9fc415894f16be 0x1cec40b803d0ce6 0x25dc42d86a307fa 0xc401a8801120e))) (q (q (w 0x25c2de887f00be 0x25e1108192801b 0x360188c6d0019 0x2be02f8c270061) (w 0x1be43758c99009d 0x113c38386071176 0x21fc0ce8034809f 0x242400680af10e2)) (q (w 0x177401883fd00be 0xc428c803100be 0x22e424a8bc4801b 0x61c4a9800d110e) (w 0x3424485c28063 0x17e0188a8b08be 0x1acc1fd888d17c5 0x28c17689410e62)))) (q (q (q (w 0x2374588885b14ce 0x27c06b873f029e 0x34018829f110e 0x2cfa018c05f10e2) (w 0x343f184970b86 0x3429940318062 0x17c1b1804480bf 0x1ccc25a4045801a)) (q (w 0x53429e405f917a 0x116c42d8a9308b2 0xc4400877500be 0x7ac031844f0a7e) (w 0x205c006888710e2 0x151c3be4045808a 0x170c53f8bde80bf 0x11443f80310332))) (q (q (w 0x292031c00d14d2 0xc400685c3173e 0x11403188170922 0x18e0e68bf6808b) (w 0x112057c0930089 0x105456a404587d2 0x97c30e86970192 0x1144268be30066)) (q (w 0x21c44838887084e 0x155c40b828b015e 0xce0188801001a 0x3444384271369) (w 0x21c401983fd109a 0xbb40444045815e 0x112044c8dd1622 0x221c5f1808902d2)))))) (q (q (q (q (q (w 0x21c401983fd001a 0x292019c85b015e 0x360198031001a 0xc6284816f12f9) (w 0xe241c281c30bb5 0x1c1425584ad048a 0x2c0c0e640338dca 0x25d46004045865a)) (q (w 0x18fc0d3408982d6 0x82419840a582fe 0xbe4087832a815f 0x1c6c2f3870f114a) (w 0x12141e781f081bb 0x43e50285251242 0xd20adcbd71185 0x27c2fa417f881e))) (q (q (w 0x64e207882a830f 0x20840c388b9023a 0xf9c21f881e823b 0x6760bf882a830f) (w 0x308441383e1030d 0x4ec411881d033a 0x61e351811d0fde 0x16e44168b3100fd)) (q (w 0x4ec22686bf120a 0x207c1f0817f1056 0x9cc1f3811d0fde 0x1a8c40e407f830e) (w 0x24c413407f80fe 0x1fe0c3807f033b 0x33c5408a0f0f2d 0x1fc402811d0fde)))) (q (q (q (w 0x20b40ce818787ce 0xb3a0d1c17f1056 0x5fc41585b914fe 0x4740ce85410346) (w 0x16740c3407f80fe 0x5fc4158c21104e 0x1fac0dd822a823b 0x20b403f85b9019e)) (q (w 0x1fe4108193023a 0x27340c9411d8c86 0x1820c3c82102ff 0x1862978763012e) (w 0x184411873d01b1 0x23c4410881d0946 0x66444485730e1e 0x18603f8829030e))) (q (q (w 0x206c2cd80590c79 0xb3422685d30cba 0xf9c54e813b073a 0x1841ff87ef0552) (w 0x1c6438d86c70bce 0x209c0cf88890ae6 0x1fc4148751030e 0x1fc20240618332)) (q (w 0x25c2498054812f 0x15603088050a5e 0x235c413850d02e9 0x113c3a884c109c6) (w 0xb3423d8826812f 0x2b4c04b859b1346 0xd540c9828f0276 0x2dec4708411014e))))) (q (q (q (q (w 0x1b1c2f38371003a 0x1c6c4ab88bd11e2 0x1c4438b870f0e32 0x1fc4148751023a) (w 0xf9c40f87ef1042 0xcba02ac0551046 0x1443a540979496 0x207c00e8bcb068e)) (q (w 0xffc1f388a31042 0x20a4030880500aa 0x7a4093405180fe 0x2dc2a6861909fe) (w 0x154048876680ab 0xf8456d8657021a 0x103403f88290ea2 0x1540bf882680ab))) (q (q (w 0x1b1c1b8801d069a 0x1c3c38c89f511e2 0x2074410811d0e2e 0x209406083e7103e) (w 0x120c04b405580a2 0x106c20f842307ba 0x179c32b8411081a 0x1c6438d89f50d8e)) (q (w 0xa3c09d857b0e2e 0x1543f78187104e 0x208403f88290ea2 0x15640e8051104a) (w 0xd62030c4ff03e5 0x25ec19983a10872 0x15c40a3871112ae 0x1c14628856307f2)))) (q (q (q (w 0xd8c412875116d2 0x2084478801d06e2 0x207c413807f1052 0x1c3c08e4097830e) (w 0x1460288055012e 0xfcc1fb80ad0639 0x3642ba870f11e2 0xee45168b1a80ab)) (q (w 0x23c438b89f51582 0x141c16240b78e1e 0x4365f8800e8183 0x2a45c289711041) (w 0x324061810d0212 0x25404f87f70276 0xedc129825904fe 0x27d445e820712a2))) (q (q (w 0x1c4438b871912ae 0xd443282cd0ae2 0xb641908869089e 0x55c169883305ae) (w 0xd4432844f1362 0x50c120826a8153 0x43616187f68193 0x219414780810fed)) (q (w 0xa34406411d806a 0x47601a8865023a 0x21920a1c1611019 0xc120bac0350ae6) (w 0x19241c5417f875e 0x12bc22e839b077a 0x64e1078187895a 0x5640cec5070595)))))))) (q (q (q (q (q (q (q (w 0x20844e4880c833f 0xd44328285051a 0x45408c83f48347 0x1c5c4fa8c228233) (w 0x48413c827f0af6 0x6240c7880d163a 0xc44526886109ee 0x14e4004852510c6)) (q (w 0xd4432836d18d6 0x25c417085c68377 0x240dd827d0242 0xefc1b685390a4a) (w 0x6ee01a8c6b0622 0x2a6c4a185d31539 0x27244b4880d0fee 0x14e429d81f10012))) (q (q (w 0xd4432876109ee 0x1c6c2f3871713ea 0x2e540ab806e83d7 0xe74195880d059a) (w 0xd443285410276 0xac44f89ac83eb 0xa5c428827b0146 0x16dc17681f50fee)) (q (w 0x1c6c47885e703d6 0xae0dd88330e1e 0x164c0ed8b950945 0xd741e4897f097e) (w 0x28243a5861b0902 0x16dc18b81f10056 0xd42a0817503d6 0x35a015c1bb1066)))) (q (q (q (w 0x20343fb83df02c2 0x2194015828d051e 0xf244bf402b806a 0x218426086b70e96) (w 0x1c4448f88c51692 0x219c08e82d302ea 0x20cc0158863140a 0x2192015c02d0376)) (q (w 0xf7a016c035051a 0x7c42d783cf135a 0x62414781a30fee 0xd4432802d101a) (w 0x284c0d2402d8056 0x20344e88237059a 0xa5c1ec81690312 0x24942f381f50fee))) (q (q (w 0x26b40ba87170e36 0x27341e7855510c6 0xc440f885af0b5a 0x2194016802b05da) (w 0x28c36741a3806a 0x214420d81a584f2 0xd4432802d0056 0x16ec49041bb8346)) (q (w 0x143407d80f683b7 0x179c0808ad30662 0x1c6438d89250d8e 0x218c0ba82370e2e) (w 0xac20d876103b6 0x5a40d1802d0b1a 0x1fdc09d8189101a 0x113207bc1bb052e))))) (q (q (q (q (w 0x1c6c36385e70c0a 0x5d411b89430e32 0x4ec07b89cd10c6 0x20340dd82970fee) (w 0xac20d87610312 0xb601a8865005a 0xb40d18b130055 0x63c5e78afc805b)) (q (w 0x3de015806d1466 0x3dc2d68555163d 0x1c4448f82ab1692 0xb4433811d0aea) (w 0x3de01a88650056 0x55c23389bd12e1 0x247c4628445059a 0x219c08e85750e22))) (q (q (w 0xd4432802b005a 0x8ca015c0f71066 0xc4401588610a5e 0x1fda015c0f71066) (w 0x20344a1889d013a 0x156c0c188630b8e 0x12ec4b68c610e96 0xbb455083c9004a)) (q (w 0x21944ca88d303b2 0x362016c52f006a 0x219404f87f70cbe 0xac4108095006a) (w 0x83204ec02d1066 0x940958153179e 0x2d1c27a81ec81ef 0x10ac3878905114a)))) (q (q (q (w 0x1e2c21b8575085a 0x47401a88650ec2 0x1b3a07dc23f0606 0xd443280d914f2) (w 0x63c051827704fe 0x136c16441759466 0x218c2c8830909b2 0x1484166842b0b46)) (q (w 0x291461d830b09ee 0x20cc48f8905132a 0x15d407d87110e1e 0x11b42528761023a) (w 0x171207dc03510ca 0x68e4ca88b30a42 0x2194482894901b1 0x21942ba870f006a))) (q (q (w 0x219c01a81a31066 0x21a40ba882101f6 0x21940ba8821050a 0xa1443240fb806a) (w 0x28c55c4175806a 0x63c13d80d914f2 0x219413f81751042 0x24e406c41a3806a)) (q (w 0x15d438789050377 0xd443288690346 0x2b9207dc0fb05da 0x229453b8833005a) (w 0xa1c1d5857b0e1e 0x54c40684bb097e 0x1d2c0b48183029e 0x2084297803510ca)))))) (q (q (q (q (q (w 0xfba016c0fb0056 0x120404ec09d06ea 0x16fc1af83a902a6 0x68e07d852f0792) (w 0xc6c02a811f020d 0x21940ba889d0b26 0xd1c0158821006a 0x754469808512fe)) (q (w 0x282401681a3097e 0x171c07d852f05da 0x234c17184810ab2 0xd4504802d0346) (w 0x3dc17680fb0a5e 0x272016c0fb0a5e 0x12045e7835f06e6 0x293401281530e96))) (q (q (w 0xb607d852f005a 0xd4432811d181d 0x208411f802d10be 0x217c014812904fa) (w 0x940a981d5005a 0x18c2014c9951066 0xd44328867023a 0x1102042c4c11066)) (q (w 0x21404ec89d0b26 0xf2c25c843d0b66 0x940a889950052 0xa6291843c804b) (w 0x2161e980750885 0x5dc1fa80a70219 0x23c416a8459043e 0x1c3c48f88bd114a)))) (q (q (q (w 0x4742ba87110e2e 0x42401a88650ec2 0x3dc3f5886681ef 0x2142d4838710a2) (w 0x504419802910c6 0x13dc20d802d10be 0x3fc0734025804a 0x29145e481250053)) (q (w 0x7645ce4025804a 0x3c40a18154810b 0x28fc084824702d2 0xe1c4758b5d08b2) (w 0x113c3b085b709ee 0x1c3c4788717117a 0x9401a88650ae2 0x20cc016885f10a2))) (q (q (w 0x32c40640e7810a 0x9fc0ba828d1042 0x5ea078c03510ca 0x25a403c87f7153a) (w 0x153c2cd8821059a 0x12dc4758109147e 0x24ac2db820d09ee 0x218c22781410ec2)) (q (w 0x214401287eb0b76 0x1c3c4788717117a 0x21942b8871b0bce 0x20cc016885f006a) (w 0x1e607880e7010a 0x2164828a7b0f45 0xd443285730e1e 0x95c04f87f681cf))))) (q (q (q (q (w 0x2194073827f051e 0x5444198869006a 0x217a073c07903b2 0x12ea078c8691386) (w 0x3c443184e31232 0x39c03c8869005a 0x29e4079870f120a 0x444419407980f2)) (q (w 0x36453c89391876 0x1d8443484dd010e 0x1c3c4828711123e 0x1e4433811d0ae6) (w 0xd4432802d10be 0x134c0548590810f 0x21c2db852310c6 0x15cc388891f004a))) (q (q (w 0x217c03c8867023a 0x9601a8865005a 0x21a401a81bb10c9 0x21944b3802505da) (w 0x321c2e44079806a 0x300420b82cd02ae 0x2d2c04484c10b22 0x2a8418885350976)) (q (w 0xbb40a0876103b2 0x247c08e8079004a 0x217c38d85e70e22 0x21e01a8865005a) (w 0xffc14b80a301a1 0x1fdc09783f50bbe 0xb4c072832b1716 0x2d74419823f1042)))) (q (q (q (w 0x217c06c844f010e 0x219401282ed005a 0x23c4433811d006a 0x15d438d85e70e1e) (w 0x21e01a8865023a 0x22dc2d08157125d 0xfbc4e8833b059a 0xffc040809f101a)) (q (w 0x166a054c03510ca 0x20341668161013a 0x2a43fb89430e12 0x218c22781171086) (w 0xb442f87eb139a 0x36403c802505da 0x179c043803510ca 0x4742ba40258e36))) (q (q (w 0xd44328025005b 0xe646458154804b 0x13e453a8a7102d2 0x1c5c45e87110dce) (w 0x21943eb883280f3 0x1fda043c861006a 0x2ddc04a809f11aa 0x217c0158821010e)) (q (w 0xfe44bd815700f2 0x2734431806f0986 0x219406c802510c2 0x25443888957006a) (w 0x28ca015c0f30e32 0x217c17689e30146 0x23c452485a507ea 0x1c3c016406f920a))))))) (q (q (q (q (q (q (w 0xac4348a7900de 0x219406c802510c2 0x49c192402b806a 0x2e2c20b84d105e2) (w 0xb620c82d31692 0x64a037c0af1715 0x7240c34079842e 0x163c03c832f0416)) (q (w 0x48c31981cd00de 0x106420b84470262 0x1c6c2f387110dce 0x1094214802d0aea) (w 0xb62ba8711123e 0x1be012802b163d 0x24410f83330f25 0x255c3b084510e0e))) (q (q (w 0x1bc2c882d70246 0x105c01683f507e6 0x1c3c48f88f10832 0x219c08e85750e22) (w 0x21943b080d90056 0x944308141006a 0xae13783f6804b 0x2a72016c3a10681)) (q (w 0x26142a94035855a 0x250c54e82cd0ba6 0x94036406f846e 0x1e604f8ac6804b) (w 0x1d2a043c2e10b41 0x49c33040a982d2 0x2b645f88122815f 0x39620681a681a3)))) (q (q (q (w 0x108c20f8bf10a55 0x39e12483890816 0x39438282b1048e 0x4ec4cc832b05a2) (w 0x1c4431789570e1e 0x1c5c0f7871b0bce 0x39c07240f188a2 0x1144388862f12ae)) (q (w 0x39e223840a81cb 0x3ce1c483850bb5 0x39c197822f01c9 0xb4415682b101e6) (w 0x1c6c2f387110c5e 0x396123871703de 0x20ea073c01b1109 0xbfc19540f7816a))) (q (q (w 0x15b433840fb826a 0x33e067800c81ff 0x215a083c40f0049 0x426405884116da) (w 0x295a067c107019d 0x32086c153033a 0x11a41fa4111881e 0x130c57a8606822f)) (q (w 0x24b43fd87f308a2 0x130c336411d8016 0x215442b884109f6 0x15b422887fa823f) (w 0x92094c6b316be 0x236c11541318222 0x2b320a1c0cf0cee 0x8fc5b9877d1562))))) (q (q (q (q (w 0x5d606780b500fe 0x340fc8229138d 0xb4c58880e7131a 0x1c7417682f5059a) (w 0x33c05a856f073a 0x14043284177846e 0x1fc3bb80f882f7 0x1ae433480cf016a)) (q (w 0x61e08d802506e2 0x39c0c9c5b90221 0x9cc049800b0ede 0xdc43598731030e) (w 0x4720c3c0250ade 0x1fc11f80930d46 0x1bea08ec0cf016a 0x130c005861f0252))) (q (q (w 0x33c05a823f0a82 0x24c041811d0fda 0x2d403f80ad0ff6 0x46c0c38025019e) (w 0x2ee05d829c8107 0x2ec08d40838106 0x123c3bb81a88237 0x179c33180bb0d46)) (q (w 0x2d44a487310e6e 0x47608d807f019e 0x10345b28c9306c1 0x10443a4811d01d6) (w 0x1acc4fa81b316be 0x252439887330cc6 0x1fac2dc801b1502 0x33c05d80b50262)))) (q (q (q (w 0x46c03f8083004a 0x18a403640838126 0x269a049c4910d46 0xa0c09d8c470bae) (w 0x21040a28936823b 0x24d431d848f0046 0x5a427b81f30902 0x1df444d8af11276)) (q (w 0x198c3138905127a 0x19fc33e867b0c56 0xa9c2ce839d0d06 0xbd416d8031046e) (w 0x33c05a807f0502 0x1fd2011cc2110ae 0x24c40580230176 0x8e08d80830262))) (q (q (w 0xc6256818d0955 0x1fc38182ef151d 0x29fc1bb87f50212 0x16e42aa800b0176) (w 0x24c405802301ce 0x33c05a856f10ae 0x8e0988c210106 0x132a041c1390c05)) (q (w 0x10041528945035a 0x17d40204093813e 0x106265809f0126 0x5d2049c12d070d) (w 0x26fc0ba40bb983a 0x2a043bb80ba8213 0x2e0a05dc01b019e 0x1b42c583eb0b6a)))))) (q (q (q (q (q (w 0x46e61082990942 0x11cc24c817b08ed 0x46c03f80bb01d6 0x6c61080410046) (w 0x2d409887eb0b72 0x2ab408e411b819e 0x10ac216875d0fea 0x47606780b5085e)) (q (w 0x140408e80c709f5 0x1b1c2f381b305be 0x1cd439b866313ea 0x3ac53187310e66) (w 0x6c011807f1502 0x13ea063c0cf016a 0x1cc439a8af70d8e 0x19d408940eb9262))) (q (q (w 0x1fac2dc801b1842 0x2fc0b48b828227 0x1acc08980eb1762 0xa8c53c89310e62) (w 0x16e406380cf0036 0x46c0208c210fd6 0x1b1c11380230262 0x8c53c89310e6a)) (q (w 0x16e400d8c210082 0x2fe06781310fd6 0x6c540810914c5 0x33c61087eb0b72) (w 0x2fc35187770046 0x412063c1310082 0x249c05e80750b72 0x263405088b103fa)))) (q (q (q (w 0x53c0a9818b04ae 0x19cc03684951706 0xff4063829912be 0x8c06780bf0d46) (w 0x2c4e040758082 0x22f40888a1b1842 0x1d401188b50cca 0x33c05a807f047e)) (q (w 0x33c05a82ef0eee 0x308409840bd80fe 0x204c261804e817f 0x1d3440880bf0016) (w 0x8fc03a8363017a 0x1a8c06780b500fe 0x2f64fe8176809f 0x5a446e8b791621))) (q (q (w 0x24c439889bb08ea 0x286c067801b0842 0x2fe03a800b0046 0x257c33984950326) (w 0x13e012804f07fa 0x2c43680bd18a5 0x203c03a886b1842 0x146443640bd8046)) (q (w 0xb4c0cd8237111a 0x203c05e800d0ace 0x8c03a80cf016a 0x13c3fc86a30532) (w 0x131442940bd8046 0xa0c06780b5047e 0x1fe405e807f1776 0x33c05a8a1b009e))))) (q (q (q (q (w 0x185a027c0750046 0x1fe02780231842 0x1fc2dc8c21017d 0x16e400d88c9004a) (w 0x308401180cf00fe 0x6c21080ba80ff 0x50c03f80250046 0x4c403a802300fe)) (q (w 0x2ac374803080ff 0x57a05dc1170ada 0x1b3437b84651932 0x91c16080330c72) (w 0x211c20880bb048a 0xd441aa87f30eb2 0x2d421789e90cea 0xce50d8199019e))) (q (q (w 0x215c0628c79122d 0x2ee005884110aa 0xcc422866f10d9 0x165426080bb085e) (w 0x9415185b90b12 0x312c0058023009e 0x94088807500fe 0x47c5d982268177)) (q (w 0x15f400f8032817b 0x2f442288491082 0x1acc027800b004a 0x2e6c39a86c70e62) (w 0x33c00d807f14f6 0x2e03a80230176 0x308400685670095 0x2ec00d8a7b0016)))) (q (q (q (w 0x10403a80cf016a 0x36230840a8017 0x121200dc00b0a2d 0xe4046401f8a4a) (w 0x1aac35686110be2 0x7c438821907c6 0x28bc00e844d068e 0x103447889510d8e)) (q (w 0x15d438787190822 0x216c012890712ee 0x6642a08801051e 0x352011c00b1106) (w 0xa5c3234033920e 0x3f40eb87cf032a 0xe616e8971161e 0xb2a020c00b169d))) (q (q (w 0x92014c2c50052 0x279c014404b86e2 0x77402b83ec809f 0x28cc0364075963a) (w 0x103c438407f8622 0x1c5c45e8475016b 0x17ca05dca1b0ae6 0x2ec43b886f06fe)) (q (w 0xb34092836d09ee 0x54c52b80290596 0x9403f81951436 0x9e413f827d02d2) (w 0x9e2014c00b0622 0xa60148311052a 0x1d658e80750181 0x544090817903a5))))))))) (q (q (q (q (q (q (q (q (w 0xefc1b6810d009e 0xc44065829b0f06 0x2f6c5e6407f8016 0x15cc527871110f2) (w 0x220c46588768177 0x1e3c05d40bd8016 0xb3405e82690046 0x13dc13f804f037e)) (q (w 0x32c14d878306da 0x1fc4b840bb8622 0x3f4572407f8176 0x13c0a883ed00b2) (w 0x2ee188802900ea 0x9a440b81b70891 0x1fc051802501b2 0x2ec16382cd04fe))) (q (q (w 0xa403a810d0172 0x2c4c1b6407f8622 0x43403f80bd09ee 0xa403a804f037e) (w 0xc4405d82c7059a 0x894039836c8053 0xa403b8311033e 0x13c5c7806c809f)) (q (w 0x2c2e340298052 0x17845838828809f 0x5143a740758016 0x161a03bc633043e) (w 0x20aa03fc45308aa 0x220a05cc8710e8e 0x300c05dc025081e 0x234c1f840bd8016)))) (q (q (q (w 0x165c2d9812b0796 0x12342ad86590b62 0x228c00e40bf8a46 0x31620780c190b6) (w 0xd1c05e8c03004a 0x148c21980bf08fe 0x119c5a68022817f 0x240ca827f0536)) (q (w 0x17ec1e7827d04f2 0xec01140098622 0x2f8c19d803906f6 0x13944c88871032e) (w 0x19642ae855b09ce 0xdb40e082050012 0x300c26080bd0a46 0x300c01280c5081e))) (q (q (w 0x48a004c0bf017a 0xdc41d082650112 0x90c47885e7043e 0x1c3c38d8355028e) (w 0x15c42f28c0116ba 0x21c40cb8285089e 0x103c3ba885b1056 0x300c01280bf0012)) (q (w 0x2f44c880ed0982 0x103c05c883c8013 0xee00580ba8073 0x40c12d40398072) (w 0xa5c04d881714b2 0x2c941d080a30032 0x55c123837115da 0x1c3c6008b5d11e2))))) (q (q (q (q (w 0x21c42b88197089e 0x3b441e885b12ee 0x264405d8039081e 0x9460184c10012) (w 0x2bb400c40898016 0x103412388f10137 0x205c6008b5d0e1e 0x8c2278571032e)) (q (w 0x20f442d897710e2 0xe4044803b081e 0x3b42608c03004a 0x233201cc0091322) (w 0x156c1b28b0109e6 0x139c00480390aaa 0x1d2c1e4835e8013 0xe6004897f08e2))) (q (q (w 0x12ec01c815300d9 0x121a004c0090a46 0x3d400b811502d6 0xa341aa8b5d0122) (w 0x103400e8371089e 0x1c444ab88170822 0x179c38b88bd124a 0x1c3c47888e10e36)) (q (w 0x242c111840f0ae2 0x12942b8871112ae 0x2c05d8025016a 0x15c45a8882a802f) (w 0xe64bb80231002 0x5c01d8223081e 0x9460180090a82 0x2265f180c08077)))) (q (q (q (w 0x150400b80810075 0x216a004cc030012 0x2c24f40178072 0xee00584a28073) (w 0x21ba05ac00b0939 0x2c3ff40b98016 0x2f600588588177 0x220a05fc00b1095)) (q (w 0x2c43e40c58016 0x32e0058828818f 0x1712067c00b10ed 0x2c3b840d58016) (w 0x40e005881481d7 0x1d8a082c00b0551 0x2c49741098016 0x44600588a6821b))) (q (q (w 0x31ea089c00b178d 0x2c18341178016 0x4760058c888237 0x9a08fc00b1569) (w 0x2c18f40278016 0x49600585e88243 0xcc2005c00b14e5 0x4ec147844d045a)) (q (w 0x21fc4eb80c48253 0x4b628f80ce8257 0xb92098c4930435 0xa540dc41438a4e) (w 0x51e2498412828b 0x532009c0130b91 0xccc1ac40038006 0x5465f380ca829b)))))) (q (q (q (q (q (w 0x56a0a9c2910189 0x304062415b8b76 0x22604480c48183 0x43a03fc56b00fd) (w 0x22c036410f8b76 0x5ae2b585e28117 0x38a0bac0751595 0xa0408140e3847e)) (q (w 0x20a0bbc8890196 0x5e61f0844d081a 0x108c20f8411001d 0xdac1d189d50cae) (w 0x8c40f48a9b06de 0x120a007c3e10aa2 0x108c1d2817b8822 0x1544007834f02f2))) (q (q (w 0x342007c3e10a92 0xb439c84d70a86 0x140c2ec81cd0d16 0x8bc2a6402d8a0a) (w 0x173410b854481a3 0x741a6855f09c2 0x23c438b89f50b3a 0x103438d85e70e1e)) (q (w 0x4d41f08ad9004a 0x15ec38c86c70cae 0x192c093806082f3 0x18626484c70272) (w 0x245a0bdc40d02f5 0xf8456c860f09fa 0xfd457680b0830f 0x18d431b81cd0042)))) (q (q (q (w 0x25fc1c78b628163 0xe440238b128317 0x13c0c581f10d6e 0x12ec4bf80090aaa) (w 0x14bc04580478a5e 0x276c062404f8982 0x14943c7418b90b6 0x20020c6cb130b6e)) (q (w 0xd9c476415382a6 0x205c42680c113de 0x45c2b3851510f2 0x272414b830d0286) (w 0x122c2b381528327 0x9fc2b3818a82a7 0x11fc1a385fb04f2 0x27240ab819302a6))) (q (q (w 0x9fc4ed41538836 0x106c1a385fb04f2 0x184c0e5884c8317 0x10440c581a70f56) (w 0x1c644a8885b0eea 0x133428a80d70ae6 0x159c43c8817099e 0x14942db8153022e)) (q (w 0x6340b481910f1e 0x54e4e4804f004a 0x2404078843b0e1d 0x94011846f102e) (w 0x20f443c878f022e 0x159c40087750052 0x62e20881228047 0xd2c1238245043e))))) (q (q (q (q (w 0x133428a80c11122 0x2f6c42d884d099e 0x50c43c883d0eea 0x45c3c785670e8a) (w 0x940a981f10b56 0x16820a1c04f0052 0x7c11d802303f6 0x14e4260878f0aca)) (q (w 0x7c44b683cf078e 0x1e3a00fc34505da 0x13c0a1801f1242 0x8e1b887f4803f) (w 0x185405783690119 0x10440d5844d145e 0x7426784cd0276 0x21d442b84990ffa))) (q (q (w 0x137c0aa408d8022 0x1f7c2cd80530496 0x1b40c782771626 0x50e00f804f0982) (w 0x54e06784c3018d 0x16ec0ad802f0475 0xc5c0a9802f821e 0xf62087c4c103e2)) (q (w 0x1fec01b82970b02 0x2044146894302f2 0xd1c2f68965135a 0xdc400e81270146) (w 0x1c3c49288f10822 0xf442b8841d0e2e 0x11b401284d709aa 0x14e43b4810f05da)))) (q (q (q (w 0x13c00f84c303e2 0x3cc006415b8286 0x10ec123841115be 0x1c3c5ae862f11e2) (w 0x3ce22885710e22 0x2d9c1b880d10651 0x39447885e701e2 0x1c3c38d8247048a)) (q (w 0x204c2b88b5d051a 0x133407988490262 0x126441c8451099e 0x56c43a876d10ae) (w 0xc441da802f021e 0x50c17681f1062e 0x130412e8025003e 0x1074079401f809e))) (q (q (w 0x1fec4a18810805f 0x130c3c3404f8986 0x130c3fe40d1982a 0x232072c12d051e) (w 0x1c6447889510d8e 0x54c14789010e1e 0x10ec006408d8ffa 0xc4453a8839094e)) (q (w 0x28c13d827902d2 0x23c400e837106aa 0x1c3c14b862f117a 0x15c404687110e2e) (w 0x126443684cd099e 0x9443a876d10ae 0x32046c153003e 0xd5421d8411000a))))))) (q (q (q (q (q (q (w 0x1c1c43588370122 0x107426184d709aa 0x23c400e83710c5e 0x9e40f88311076a) (w 0x23c41b880a30002 0x286c01287110e1e 0x54c14b8571000b 0x54c072857a801b)) (q (w 0x28bc1aa804281cb 0x34443587fb022a 0x130c26b84d5009e 0xa541b8801d0022) (w 0x23c44a886c704fe 0x1c3c38c8005117a 0xf4400680e50e2e 0x286c0128153011a))) (q (q (w 0x268c43c4005803e 0x87c0a58a3e801b 0xd5457781330a1e 0x1044091873d06ae) (w 0x268c4384043883a 0x13342678043009f 0xdc400e80a7001a 0x1c442a084c1004a)) (q (w 0x1c3c4788717117a 0x362b887190d8e 0x130400689a31001 0x15c438889571216) (w 0x1304027400d8ace 0x27bc1ff85ca8087 0x35c04f81570112 0x10c23e8879004a)))) (q (q (q (w 0x216a006c567001a 0x362b3800d139a 0x10e0a989cd022d 0xce2027c72f133d) (w 0x11840f9833d0692 0x12a40e281c701be 0x49c22882bb057a 0x102a046c4cd099e)) (q (w 0x104409381f301be 0x10842888513094e 0xe541d940d18c5e 0x2341da8007017e) (w 0x37c15c82b303e6 0x1044205859b024e 0x114426084b3038a 0x18bc313811702a6))) (q (q (w 0x3442d387310dce 0x3ac06784cd099e 0x10c07382f50842 0x166c16682be811b) (w 0x189c04684a90812 0xbd408b80cf0982 0x39c027804301ce 0x279407b40438086)) (q (w 0x62a021c1170086 0xb844c7404f87ca 0x4e409a852a811b 0x2c0778a4881a3) (w 0x92072c0cf0172 0x103423040438086 0x2fc07580bd15be 0x3c621181f281df))))) (q (q (q (q (w 0x2e0a079c42112b1 0x140c47f410f831e 0x2040bb4115889e 0x1974005407580ea) (w 0x2cac07e807b12ca 0xb1c5ce825504a6 0xbd407b82e1010e 0x9429e827105da)) (q (w 0x2e073807504fe 0x166c050804901a9 0x2c05e40fd8b32 0x1ad41f08a5c8017) (w 0x113c59383f70342 0x79c05e80b906a2 0x35c2d081ff02ce 0x664145803b0176))) (q (q (w 0x31c05f807504fe 0x6045c14117939a 0x4c60368081025b 0x2c08b81338206) (w 0x1d2005c07504fe 0x74208bc27f0262 0x2ec04f85a107fe 0x2c08b81030516)) (q (w 0x3542cc400b80ea 0x2ec14581328287 0x9ea099c27f00ea 0x7fc08b814b8da6) (w 0x28c09980d70b42 0x2e03a827f0016 0x28402e816517d1 0x1c2d0825504a6)))) (q (q (q (w 0x45e005807504fe 0x4ce50d80051361 0x7c4099889d0799 0x28c17682710036) (w 0x9406c827b04ee 0x1ec005815700b2 0x79c06b805b0da6 0x27c13f873f0076)) (q (w 0x17da02cc075022e 0xa3440c405b8686 0x202c5fc88068267 0x1644e68133051a) (w 0x16c0058075010e 0x9fc0988117013e 0x4b4036405980ea 0x4b617a8270822f))) (q (q (w 0x2fa2099cb331005 0x1d400580590262 0x1184012400b84fe 0xaec56f81490386) (w 0xb345a280bf146a 0x9c07b839700b6 0x2c0298b630b36 0x27c09282fb01d6)) (q (w 0x1acc33180990176 0x258c39786270e62 0x16606780cb017a 0x1b4128814f0881) (w 0x1d605e80bf01ca 0x263c1f781571555 0x156c2c9807507fe 0x10c14980590092)))))) (q (q (q (q (q (w 0x1b4404c80bb013e 0x32c05e89630e62 0x4e4018802480b3 0xb8419580fb01ee) (w 0x166417d80eb059a 0x167408f800b01aa 0x1b9c39b85e70086 0x32c17d8af10e5e)) (q (w 0x16403880c7019e 0x96403e810480b3 0xb8404a807184aa 0x26e430680f711aa) (w 0x2f40928b5f0d72 0x1d601280cb0176 0x3dc23281570119 0x1acc3738c930062))) (q (q (w 0x1bec37c84110da2 0x942018c0eb122e 0x6d4369807d8076 0x27c4e6808d00f2) (w 0x263c0a7807c81f7 0x1f64e6806d0102 0x120c2b089fd0aa5 0x3fc06f80db03e6)) (q (w 0x9c07b839705de 0x1f416682e1000e 0x2e401884ff09fa 0x3ac05f83e113b2) (w 0x2f44e680c70196 0x6d402e4031804a 0x1d404f803100b6 0x10c067800b0ed6)))) (q (q (q (w 0x16407389cd023e 0x32c04c80bc8063 0x1664e680e70176 0x4e40f080ef0215) (w 0xaec19583290292 0x189c2f3826b146a 0x1cdc05986630d66 0x2cc402f87310e5e)) (q (w 0x16c16680bd024a 0x2d8c2cd802701ee 0x16404f80cb00a6 0x273427180e70226) (w 0x9e01884a50016 0x284029c8a90241 0x40c227867880b3 0x2f407d80790172))) (q (q (w 0x94408d405d817e 0x1b4c50686fb0cc6 0x263c59681030076 0x130405e80c700f2) (w 0x2fc1f0805d01ee 0x15c09280c70196 0x173202bc59b0cba 0x187c0b7817307b6)) (q (w 0x1be459e896b141a 0x1b5c4ab864d0bce 0x55c19d823708d6 0x34c4c783ef0206) (w 0x166c260805707fe 0x167406384a50196 0x14bc0b84057813e 0x1c5405c805d92fe))))) (q (q (q (q (w 0x31c04081030076 0x1c2c980f700b6 0x32c02b82cd05c2 0x35403a809f0fd6) (w 0x9c01887eb0016 0x9540b08104804f 0x166c02c80488063 0x269c042867a80af)) (q (w 0x17e16682e101ee 0x39c05d800b00ae 0xf5411e4057939a 0x941768393087a) (w 0x2ba03ac159173a 0x1b1c569844d145e 0x1ccc39a86b303de 0x1d203ec7a30e62))) (q (q (w 0x3dc4cb83530aba 0x1ec05e812500fa 0x96412a82950206 0x12427680ed0142) (w 0x33c01380eb0b36 0x39c2a080bb0276 0x17c02b8363139a 0x2ec00589cd01ce)) (q (w 0x17e14a813080af 0xc4452b822114c1 0x9a03ac647161e 0x174c1be407d80be) (w 0x2c4c2db84f71882 0x2a9c052408585da 0x18ac4fa81ef0202 0x2141ce867f0d02)))) (q (q (q (w 0x55c36983970282 0x6d412c84f102ce 0x8dc2cd813b04ba 0x1a4226409991a2) (w 0x2a740f7868080d3 0x29617985d3064e 0x7bc06180ab064d 0xe7433f86810c42)) (q (w 0x26404a8069014a 0x104403e810311a2 0x2f4092807501ee 0x2c0a180250b36) (w 0x10c067802701d6 0x15c06380bb0276 0x37c05585fc8133 0x19ec05281ef064e))) (q (q (w 0x234454e80690d02 0x94208807d0206 0xb8407b80bd024a 0x15c0638099059a) (w 0x33c07580bb0276 0x25940a540578086 0x394012812d0146 0x3dc01389cd01ce)) (q (w 0x4c401d864480fb 0x1f406389d90172 0x1c05e805b017e 0x21c14b85a103fe) (w 0x9c02b80d7013e 0x1972021c043019e 0x10c2d0859b00b2 0x138c2cd4057804e)))))))) (q (q (q (q (w 0x10c02cc7eb01aa 0xe441e4811c80fb 0x13dc1f784bf0212 0x27d4235861f0676) (w 0xe7433f86810da2 0x191c1eb80f7010a 0x1b4c03d8069046e 0x55c14a81250206)) (q (w 0x13a4050825904aa 0x166c32e84c109d6 0x168405d813b01d6 0x2c03e89cd018e) (w 0x15e02b80270086 0x1a625f8c630721 0x1b41fa814f17d5 0x269c05d80d7052e))) (q (q (w 0x1cc439b86b30bce 0xbd405e81251272 0x87203ec0f701ce 0x140c4fa86c30b9e) (w 0x1acc10a813b026a 0x10fc20889e90d6a 0x113c1a8873d136a 0x2f409280470172)) (q (w 0x944e680c707c2 0x1f607580bf00fa 0x24e202dc09f00b5 0xb3407382f51642) (w 0x2ec05e82e101ee 0x472042c00700b6 0x1acc1eb83f3068e 0x2a74187867f089a)))) (q (q (q (w 0x4ec06380eb0206 0x50402f80b90176 0x2734092804700da 0x2f402d8085004a) (w 0x164c07b807d0686 0x15c16682e1000e 0x2c01380430fd6 0x10e50d89b0804f)) (q (w 0x55c0a7805784a2 0x1304013806d0882 0x166406a80490ab6 0x6cc41c407d8b36) (w 0x2c5c3af8838810b 0x21e21885790f46 0x215442b8ba51061 0x25d45364087810e))) (q (q (w 0x23c31a819904ca 0x55c048821f021a 0x1e4c4d88b5d15da 0xdc420e8a9908a2) (w 0xaac03680d90282 0x1c64363870f11e2 0x255c00a871b0bce 0x1304012857b0e22)) (w 0x11f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(1,26297014565956549695709207),(2,1148549862079783021),(3,16980213949),(4,17114734827),(5,2072633),(6,77077913385044906815201389),(7,7464798343067558291738958108368900),(8,153941828894725),(9,2804103279580172009500),(10,23891640325),(11,77078319244906188631933049),(12,2804202359321729925138),(13,17047617662),(14,188022595969094),(15,140203236188269),(16,1783477685348655150),(17,1540314641551523862),(18,90),(19,2072696),(20,1148556459149582519),(21,846844682422695425171832365078),(22,484620578819418047305069161113657410830340),(23,2454436508716531664691792819093508),(24,6936795517567622119572),(25,7140240152359722769202143128305736),(26,96718234817090207875407897),(27,145140366901257),(28,131957033582760),(29,131957033337000),(30,11275534473),(31,13423018121),(32,1148556459552653502),(33,1053968764762947620),(34,14353287334229588009006),(35,9408902456312050696375),(36,139104396091548),(37,22951944214),(38,871606505891940995761164451872),(39,314470321617993996908305301508),(40,140202296655926),(41,130305550909588),(42,684613668511875127),(43,70730720637517201012523044),(44,139654957195452),(45,13758963865),(46,9408902456312118173896),(47,1499305),(48,7464206541539869751006039854268420),(49,33852911673072115048103966),(50,222656339492894),(51,188026622533719),(52,71939757277228755775209635),(53,92919739654292),(54,162),(55,7464719092237980071018853161967620),(56,103366308069524),(57,1826991),(58,77077765811069227663548568),(59,7890738781167698637282868291846148),(60,12617851033),(61,11476992165),(62,1144053409278132412),(63,465557787540854458807979369365235665436676),(64,1384601),(65,4169315483214024024068),(66,11438062291877287362672),(67,14094393464880010092635),(68,1135017065582485595),(69,130857723322555),(70,139100771614873),(71,39881647384039933246361432329359925304),(73,77682892826207030642688150),(75,15238159151445419933750),(77,6936816843473197728969946137067538),(78,1157564208361857188),(84,1148547113099509799),(88,6937309544818164998851397186502660),(90,131957033582792),(91,113945723119710774787432504),(96,138546787344454),(98,16912449656),(100,107605835413450544845873187),(104,2878034374362090708996),(105,13490266265),(106,17249059056),(107,12282265753),(108,991318),(110,13909115278344661123103),(113,540425889951718565415396725176370899304452),(120,1765463286839099438),(121,572023680512254008),(122,32705069070835729072779648942522450199650622390276),(124,1396148323836420118),(125,77078356093375384623997081),(126,139654956810389),(131,125),(132,8855509139100055961766),(134,103366308200612),(135,1040432681274597528),(136,9298194943330705801340),(138,1612350795918467145),(139,101167352062104),(140,188022327336991),(142,594280739766361240182206038168),(144,109964317360276),(145,1747438439814627332),(147,1769956437951479812),(148,58492522782368505672031641141240102937),(149,9298240003512543969374),(153,9371630603114373431320),(158,10805821596),(159,10805805208),(161,139654957236412),(162,1044935730206630024),(163,1148544912062865577),(166,3763487113593957703749),(168,96722920826073209880674358),(172,927844889882189994),(175,1315075283132653602),(177,139099832082580),(181,15237474523479162675251),(182,229255355490339),(186,10331014450873798967316),(188,347130053549175299228151078683338055548932),(189,4169374031108691443716),(190,252559716987521837669936152580),(191,130857656000717),(194,59485123284244520890231058257175265284),(195,69791934576986170938456366819899416580),(203,66527702081604),(210,57430765657739269484765240),(211,1783467236833591300),(216,1071985916481077402),(218,16979959956),(222,1053968767715844204),(231,1148522920890564763),(241,217708537167902),(249,215509513912350),(257,9408897950511454011578),(265,1720571878760570927),(271,1751936541212688388),(275,106394327599180623618293854),(292,1787965338231652356),(296,127558852608166),(305,1769950939722170372),(310,56826565841000196995517915490515304452),(365,102266795900979),(366,13691756731),(384,1085496718316200105),(393,140201558532283),(394,544994933103591460),(406,210015244476447),(410,178125917454405),(411,31608786783903552322944493797692688067226759446546),(425,139104396107964),(429,255041944849009797557095907332),(440,188022595969046),(444,105011884269662),(451,140203773485214),(454,1540297599121547289),(470,130303403532450),(473,1139543210634854601),(481,14094924830806597451855),(482,8560325196876273451144),(508,66528037658703),(513,213861655527428),(538,1148544913472151727),(541,27716444195),(544,12617810077),(577,34155032438489284604035076),(646,1441182670104338464),(660,93701049016916505224740902),(664,1058472919918264490),(687,500954132431615663190586426421952435683332),(720,12617965721),(736,210015244476471),(742,38085258972482823352860702),(744,1747458785141817348),(749,22972025741072761161400324),(755,3547457),(759,3252489),(775,8518891840627045542803375130902532),(787,3416379),(791,3416411),(802,127558852608183),(807,3219787),(809,3481929),(810,112161730027669),(813,1540300897656692758),(814,139103993036956),(839,3318085),(842,1720444882751512635),(847,1441196415140692016),(855,12618428731513885122647),(864,23019331640),(867,3514721),(873,94569275646117),(876,12618144953603627343897),(882,3383659),(883,3416427),(886,1860043277261791305),(888,12618608884294066356264),(898,27716763698),(899,27985199154),(900,66524614721561),(913,1540300897656692806),(914,11806425146921314607145),(926,1540287703517159497),(927,101166345371796),(933,1148547113099509926),(947,8121049138),(960,7969930301278451712136),(967,138554573144173),(969,195720318378052),(977,210015244501051),(995,544989434941472823),(1004,138554573168797),(1005,1148549312122437783),(1013,17181941995),(1096,66527030607922),(1104,127558852329543),(1106,3383607),(1118,3481959),(1127,792342078296632650312870068284),(1130,1261055728110739476),(1135,103371643980144692064665687),(1136,1540287703517159503),(1137,4686017980310755983416),(1144,3383639),(1149,69827109306430),(1153,544997684567154729),(1154,3383679),(1155,138548666662945),(1159,130857387212871),(1160,1144052856032034879),(1165,210015244476478),(1170,3481897),(1180,210015244443710),(1189,3449209),(1192,3514649),(1195,3416421),(1200,210015244632155),(1201,210015244443703),(1202,127005875314838),(1204,104465886863513),(1210,1441185969377484837),(1212,1540281106178695199),(1213,195720653922372),(1221,1603340847549096009),(1223,12617810073),(1226,1071985916682657955),(1229,1135039055814860873),(1234,1441185969646010393),(1240,66527702040612),(1252,127006345191593),(1254,17114833137),(1256,11806461204855593074729),(1263,188026622558295),(1269,1603413424443408452),(1271,66527634685988),(1274,3481969),(1276,101167352037439),(1279,8855473093253559672903),(1286,1657386792527724585),(1291,202317723467821),(1293,15705358435),(1303,1585455091161882656),(1305,1040435979809480854),(1315,69827109437531),(1325,11437233557518980358191),(1327,911217564834510596294926811183),(1332,139654889177183),(1333,572023679236948024),(1339,11437260581316170539046),(1344,139650460467263),(1354,206720401080441),(1356,106394327617195022127808606),(1358,1441214007192395801),(1359,6004321182253668927820097734909960),(1363,13577312604388932247593),(1376,188023938146383),(1380,9298212981914779746415),(1385,193520355352608),(1391,1540282755446284355),(1393,13624737989),(1398,1540282755446251587),(1400,1720444884228071486),(1404,11806425148020893351983),(1415,1148521271623344298),(1425,1135009372893577279),(1430,12617973913),(1434,1144017671660322879),(1452,1062978718233215141),(1453,226511610380409),(1454,8120975410),(1455,1540281106178695193),(1459,544968544220545055),(1469,1540281106178498585),(1473,101167352037528),(1475,1080963973643755579),(1484,102263104987199),(1485,14094366441083222614110),(1486,139100973129898),(1512,9372081028500267327595),(1513,93698613893510412972253222),(1517,138554169589859),(1518,111230473644515311555035244),(1525,101167352037399),(1530,107606204303296022763118628),(1533,1720477320760508502),(1534,139104396058812),(1535,1058448727910678691),(1536,66527702081572),(1538,13356523699727302836298),(1545,8855121769051915272252),(1548,1612350795918270511),(1557,837769596450103320),(1585,1040445327000658083),(1591,767595366769121160316886384678),(1600,60453080139243292447654036),(1609,188022327271455),(1610,1053944579600760895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x23c04680fb0379 0x13044e680270016 0x2a62046c07d0b36 0x255c3c989eb083a) (w 0x15ec38c86c70e22 0x11b4307814c811f 0x7446f83a10822 0x23c06c80b7083a)) (q (w 0x23c4452894b010a 0x1c444ab80150e1e 0x15a042c4c10af6 0x263c01d86d302ae) (w 0x27c036808102c6 0x94013800b010a 0x1f42cd84c1139a 0xa545c14057811a))) (q (q (w 0x1b4322818f0076 0x89c55389fe810b 0x107400e8a990de2 0x36404280b5028a) (w 0xfc260802500da 0x1c3c478871713ea 0x27342bd87190d8e 0x15c2d080270016)) (q (w 0x211201fc07d0b36 0x300437889ff1206 0xec128841d003a 0x274040814f02ae) (w 0x1c3c478806d01b2 0x1fac013800b0af6 0xfc2cd84e30982 0x166c0508053004a)))) (q (q (q (w 0x217201fc03f0cba 0x246c099882d16be 0x108442e40539502 0x1242cd4057883a) (w 0x2e6c5cc891a8093 0x126024814280fb 0xc603680310881 0xa5436984810085)) (q (w 0xc412c825502ae 0xd4c5fe84c109de 0x50c013859b0092 0x27bc43d403181fa) (w 0x12459a8a6a8093 0x2c1f780250676 0x1ec1ff85a1004e 0x263c0ab809f00f2))) (q (q (w 0x25a018c031007e 0x60c450404980aa 0x156249806d0092 0x112c09d85530ff9) (w 0x4c0f2850d00f3 0x235442a40138822 0x5b400940858ff6 0x7dc32a8397010a)) (q (w 0x130404a8b9d058e 0x12ac10880b08027 0x1a3c19a8c050962 0xed44ba815f0c72) (w 0x4c17683130192 0x21423188a50dca 0x13044ab801511e2 0x4e01280951436))))) (q (q (q (q (w 0x26c400987c702e9 0x1c6c4fa89510bce 0x15ec38887170e32 0x2545ad84c11436) (w 0xd8c005819900aa 0x9c5ad8097139a 0x1e02009c031007e 0x1242788347075e)) (q (w 0x2c086820107d6 0xc45ad89cd007e 0x4e009803d004e 0x7dc0ef80730869) (w 0x63c5c1824f02aa 0xfac1e2404980da 0xf401c84630676 0x15ec388895700be))) (q (q (w 0x4c03a80491436 0x273401f80270016 0x4e018859b0982 0x19c519403980e2) (w 0x23c401281090b56 0x364021857b0e1e 0x13c436983b107de 0x16642cd81b5075a)) (q (w 0x55c00280270016 0x4c12a829504b2 0x4e01889cd0072 0x16c2cd81b509e1) (w 0xc44e68013013e 0x318c2984013807e 0xe602c80128063 0x4c32e80a100e1)))) (q (q (q (w 0x10e2978068807b 0x20d4407806f0ff1 0x10c600804990da 0x255c4fa85e7002a) (w 0x2c3c38887170e36 0xa5403d83ad0af6 0xf412c825502ae 0x13a427180a10072)) (q (w 0x2c2cd865d0982 0x20c2009c013004e 0xc5200ac7f116be 0x166c1f784c10676) (w 0x55c1ff80270016 0xfc009809f04b2 0x23c402980248027 0xb842ba870f120a))) (q (q (w 0xe600580270026 0x5201ecb871071 0x52403b401585de 0x2f4c1338b5c807f) (w 0x1fbc3fa802300fe 0x8d409d81350272 0x179c00883290656 0x1c6c45288f112a2)) (q (w 0x304c54a870f0e32 0x2dec517817a8047 0x441988015103e 0x23c44a886c70bce) (w 0x4ec38787190e36 0x8c615803d152a 0x2c01c8025139a 0xe5c17082cd004e)))))) (q (q (q (q (q (w 0xcda00ac013000e 0x20c4327865b014e 0xbfc17e82f503e6 0x1fc434a88028047) (w 0x179c4d280398fea 0x10e387871b120a 0x167c51989df1061 0xbb44b0807d05ea)) (q (w 0x2b7c1a6800280a7 0xbc420e801d06e2 0xe41f884f10ba 0x504021803900a6) (w 0x14e38788f1120a 0x8c1e087231061 0xc011c96105ea 0x1c4431780430072))) (q (q (w 0x129438788f1120a 0x504012857500a6 0xb34013800b00da 0x4c003839705c2) (w 0x13b40944003802a 0x21c27b859f0916 0x102a029c96100fa 0x15c3828383056e)) (q (w 0x21ec00d84510766 0x6e4828053107e 0x4ec51780630899 0x15041788b6700ae) (w 0x8c06a883f10ba 0xe400d84a50fd6 0x241447886c70bce 0x1c6438d80430c5e)))) (q (q (q (w 0x2c2ba87110e1e 0xe5c17082cd004e 0x4c003800306c6 0xa5408b4003804a) (w 0x8e38487ec8037 0x36201ccc1313a2 0xcec090824d0d5e 0x23c40128005011e)) (q (w 0x2022021c57b0e1e 0x1cf43f98849153a 0x13a402e80d90092 0xec01c82ed0086) (w 0x25442f380110036 0x1c6438d89f511e2 0x2c2bd87170e1e 0x1c17082cd004e))) (q (q (w 0x5400189cd004a 0x17c011401b8026 0x304c38d85e713a2 0xb3400189cd002a) (w 0x18a011c0270026 0x1074517844d02f6 0xcc406c82090232 0x23c41b18397059a)) (q (w 0x1c6c2f386c70e1e 0x8c38c89510022 0x1c012801b0af6 0x4600580270026) (w 0x14008832300f1 0x15ec38b89f50046 0x2c00a8003139a 0x24c0bf4005804e))))) (q (q (q (q (w 0xdc41a380a3023a 0x36402f80e9003a 0x143f584e9008e 0xd0c2bd870f11e2) (w 0xb84013800b0036 0x4fc4e68025000e 0x4c00a800305d2 0x160f0807e8007)) (q (w 0x37415d841116ba 0x20b441f885d047e 0x179c48d83290ef2 0x189c48288a511e2) (w 0x15d4388870f0e36 0xb340058a81004a 0x1c013839705c2 0x11445fa40118026))) (q (q (w 0x213c42e887b005e 0x179c48d8779107e 0x1c3c38d8957120a 0x2fec42e40158e22) (w 0x6e17680570d5e 0xe5c1708025002a 0x241406b8157052e 0x442ba870f11e2)) (q (w 0x4c003800300b6 0x320200ac00b004e 0xdc443980a30602 0x213c42e812f0e7a) (w 0x9400d891b0656 0x179c00a87eb01aa 0x1c3c38d890511e2 0x2c00882970aea)))) (q (q (q (w 0x16c04f82e1059a 0x4c00380270006 0xfe403081868023 0x1d5441c8837105e) (w 0x1415d4015826a 0x40a8823f16ba 0x1c4431383970102 0x179c38788f1114a)) (q (w 0x4d400a857b0e36 0xe5c20e83710272 0x1c5c4fa894b004a 0x1c64363870f11e2) (w 0x1c6c2f3832b0652 0x20a002c05b0af6 0x1d7442a885707f2 0xe5c194832b000a))) (q (q (w 0x162bd871b0bce 0x1443b3826506e1 0x25ec19d83ef01b2 0x27c002803d192a) (w 0x23c43888957004a 0x5e2002c57b0e1e 0x1d5441c882f0dda 0x27fa00ac025083a)) (q (w 0x6e1a38c6f0152 0x2d64101806b0de1 0x1bb4136402395c6 0x44678a770166) (w 0x8c1f7808100a2 0x179c452809f0876 0xd1c1b8841d0e36 0x15ec38788f1003a))))))) (q (q (q (q (q (q (w 0x6c4e88231004a 0x9409a801d002a 0x129438788f1114a 0xca4170800509d2) (w 0x15ec38d85e70656 0xc02d8011139a 0x4c1668027000e 0x38401f40018016)) (q (w 0x8d415e82bb0246 0xb6c09c8a7714b6 0x210440f88571062 0xca419580010eba) (w 0x189c4ab8025072e 0x179c38788a50e22 0x14252857b0e36 0xc00889cd00b6))) (q (q (w 0x4c16682e1000e 0x5e2000c00b004e 0xbbc3a8881d0e7a 0x23c4012841d002a) (w 0x207c1778830802b 0x1294000803d002a 0x1c3c17082cd000a 0x16c00889cd0af6)) (q (w 0x2c00980070006 0x6bc0664001804e 0x9ec18c86d3027a 0x23c4025400584f2) (w 0x28c06c857b0e1e 0x406b8297000a 0xba4001809f0022 0x2c013801305ce)))) (q (q (q (w 0xe26a898a8003 0xb408c81350099 0x1c64363871112ae 0xfcc1aa871b0bce) (w 0x162ba870f11e2 0x1044226812701e1 0x286c448400781a2 0xc08a80068017)) (q (w 0x113c007850507c2 0x1e1788af88007 0x3e24185d10a95 0x1144267815d08c9) (w 0xaf4070817c8023 0x1e11f80070e4a 0x205a009c0011079 0x442d40158002))) (q (q (w 0x8e000884c8037 0x21c2013c001110d 0x443f402d8002 0xe60008800805f) (w 0x20aa01dc0010189 0x443c403d8002 0x10e0008774807f 0x442023c0010a51)) (q (w 0x43c740498002 0x1360008ac88097 0x2f72028c00114d1 0x45ed40538002) (w 0x15e000891080ab 0x266a02cc001120d 0x45e8405b8002 0x18600087d880bb))))) (q (q (q (q (w 0x102019c0010065 0x401440418002 0x18e00080c08053 0x222033c0011645) (w 0x400b40698002 0x6000812a802f 0x1c3c48280510f45 0x41c00980270ae6)) (q (w 0x94069806880d7 0x1aa037c107005a 0x5e083806f002e 0x2bb41d080910031) (w 0x10440cb8c010016 0x6c006841d06e2 0x540168009004a 0x1242b9870f11e2))) (q (q (w 0x2e00b810700d6 0x6c0a78beb06e1 0x12414b80d70e7e 0x23c4012809f01a6) (w 0x16c50b8002801b 0x22f4363800d0046 0x1c644ab89f50ca6 0x15cc38887170e1e)) (q (w 0x2c0178043004a 0x3a001c107005a 0x10ec0538005043e 0x1044470835516f6) (w 0x6c1b8841d003a 0x1c5c4fa804306c6 0x1034227870f11e2 0xb4017857b004a)))) (q (q (q (w 0x2c00980030072 0xb40128069020e 0x23c40154003820e 0x1c443878707114a) (w 0x14447d40058aee 0x10441d0809a8017 0x1c1c2328247083a 0x2401f80550f26)) (q (w 0x255c0a38015003e 0xda006c0250036 0x114454f8707006a 0x78c2e686410bde) (w 0x1c4417982f100ca 0x1c6c2f38717124a 0x1a7c1dd82370ae6 0xbc0298237141a))) (q (q (w 0x27d447885e7001a 0x1c4438b870f0e36 0xd8c0a380150ae6 0x7c12e859d08da) (w 0x85c560851c801b 0xcaa007c2b5095a 0x25d40d382d1026e 0x35c3778039001e)) (q (w 0x91c0ab82630492 0x2244232833f067a 0x2401f80550f26 0x1674021846d0a82) (w 0x10ec47886e7003e 0x255c38d85e70036 0x8c2b9870f0e22 0x243c1fb400f801a)))))) (q (q (q (q (q (w 0x259418c80a30fb6 0x5200bc1891392 0x3c01780171206 0x15cc38788f10036) (w 0x3600f800d0046 0x8fc00480551121 0xc035800d007a 0xfca007c1070026)) (q (w 0xd1c2e88a5f0042 0x1d2c16884030492 0x3e40b480070166 0x154229804700ce) (w 0x179c00d88910876 0x189c4fa88a511e2 0x1c4438b870f0e36 0x8fc007802f0ae6))) (q (q (w 0xc236800d007a 0x9408380130086 0xa3400a400380d6 0x36142803c800f) (w 0x3e01e82890071 0x2040018107000d 0xc14780388027 0x2a001c1070026)) (q (w 0x27e449c400b80ae 0x35c39f814f0036 0x1c3c4828027052e 0x2c04f80070ae6) (w 0x2e0838081004e 0x8c56f840d0bb5 0x5423f80110916 0x11fa009c41d0086)))) (q (q (q (w 0xb42928013091a 0x324c2088347030a 0x22f44788243003a 0x1c3c383816d12ae) (w 0x6c2ba87110e2e 0xfc006803d00aa 0xa401281070086 0x2e001800b0012)) (q (w 0xc444b483870081 0x14bc04540138052 0x41bc89c8802f 0x4c013801b0862) (w 0x608380030016 0x23ec00382ed0349 0x9c00d84310002 0x2c00180250026))) (q (q (w 0x9a000c297020e 0x2414083803d0b82 0xd6c0b540078e1e 0x1c14120824312f2) (w 0xbc021844f1832 0x23c438b88bd007a 0x400685730e1e 0x94083801b0016)) (q (w 0x4c00b802c8027 0xc260804b000e 0x41c000800d0ae6 0x157a003c0250016) (w 0x8c1cb841d0822 0x2cb406982dd00c6 0x27d401780430006 0x15cc38c86c70e2e))))) (q (q (q (q (w 0xa840058001001a 0x41c00d8007004a 0xf44b180268033 0x11440718704803f) (w 0x16dc2e681e30836 0x13dc17682f705f2 0x4c34f80250b3a 0x241411b801b003e)) (q (w 0x1c0298a0d0776 0x1c44317871713ea 0x179c021803d0e1e 0x400685730e36) (w 0x41c0178019002a 0x92c0ac40018016 0x63c087803117fe 0xc000806d03b2))) (q (q (w 0x26540e781b0800f 0x5c297806d00c2 0xcc1b180688017 0x150401380010842) (w 0x1aa4004802d004a 0x1b1c10983c3008a 0x1c3c38c88bd120a 0x113c14785730e2e)) (q (w 0x9c0008039005a 0x3601281070012 0x3c00d86c10db1 0x940068007007a) (w 0x41c01c8009004e 0x13407940098002 0x41c01c828f004e 0x2dec0c2400d8002)))) (q (q (q (w 0x5ac12188bd11e2 0x1438b870f0482 0xe402180ad0af6 0xf406c81070002) (w 0x94147800d0052 0x401c8003005a 0x160838009007e 0x3617689c900ad)) (q (w 0x13a007c0271236 0x164523842115a6 0xcb438c86c70086 0xa3c2b9870f120a) (w 0x4408380010072 0x1c3c482800f002a 0x15cc3888957000a 0x9c0008039051e))) (q (q (w 0x41c004803f004a 0x1c3c478838c800b 0x14014803d152a 0xe40018009004a) (w 0xf2002c1070002 0xe400d805f16be 0x3d2004c0250002 0x23841aa8b5d0122)) (q (w 0x74208837116f6 0x1034004801b002a 0x249438889570086 0x1c3c4788717117a) (w 0x401c828f0ae6 0x41c012802d089e 0x6c47180248013 0xe4147800700ae)))))))) (q (q (w 0x41c01380090002 0x2bc40068052800f 0x1c01f804b00ba 0x241438b89f5004e) (w 0xe414785730e1e 0x41c002802f0002 0x2d7c00d40078012 0x2c014803d004a)) (q (w 0x1c3c4788009000e 0xc002828f0ae6 0xec08380010072 0x25081e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h90 h105 h106 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2443930 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1102 70),(R u106 Z2265 106),Z3384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4164,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1380 32),(R (R Z2642 u113 113) u123 123),Z3617⟩,⟨(R u70 Z670 70),Z1545,Z2811,Z3831⟩,⟨Z926,Z1851,Z3097,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4068 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),(R u48 Z2385 48),Z3434⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1415 90),(R Z2696 u114 114),Z3660⟩,⟨(R u71 Z723 71),(R u32 Z1589 32),Z2833,Z3873⟩,⟨Z959,(R u46 (R u6 Z1923 6) 46),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3967⟩⟩,⟨⟨⟨Z190,(R Z4103 u107 107),Z190,Z190⟩,(R u57 Z1231 57),(R (R (R Z2431 u107 107) u109 109) u112 112),Z3505⟩,⟨Z527,(R Z1454 u61 61),Z2753,Z3759⟩,⟨Z792,(R Z1715 u42 42),Z2859,Z3899⟩,⟨Z1011,(R u7 Z1977 7),(R (R Z3313 u96 96) u112 112),Z3985⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4135 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1330,(R u50 Z2560 50),Z3574⟩,⟨Z599,(R u90 Z1514 90),Z2777,Z3791⟩,⟨(R u90 Z873 90),(R (R Z1798 u97 97) u107 107),Z2907,(R Z3921 u109 109)⟩,⟨(R u6 Z1060 6),(R u48 Z2028 48),Z3333,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u46 Z2285 46),Z3390⟩,⟨(R u71 (R u70 Z344 70) 71),Z1385,Z2678,Z3632⟩,⟨Z686,Z1552,Z2815,Z3837⟩,⟨Z933,Z1869,(R (R Z3101 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R u48 Z2389 48),Z3441⟩,⟨Z480,(R Z1426 u96 96),Z2710,Z3689⟩,⟨(R u71 Z730 71),(R (R u32 Z1609 32) u64 64),Z2839,Z3879⟩,⟨(R Z975 u52 52),(R u70 Z1938 70),Z3245,Z3971⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4109,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1237 u26 26),(R u48 Z2444 48),Z3512⟩,⟨(R Z553 u44 44),(R (R Z1479 u89 89) u125 125),Z2757,Z3763⟩,⟨(R u1 Z804 1),Z1747,(R (R Z2880 u52 52) u64 64),Z3903⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),Z3317,Z3991⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4139 u109 109),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1339,(R (R u50 Z2566 50) u58 58),Z3579⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R u90 Z1526 90),Z2787,Z3805⟩,⟨Z898,Z1806,Z2911,Z3929⟩,⟨(R u6 Z1073 6),(R Z2061 u112 112),Z3341,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1126 7),(R u48 (R u46 Z2333 46) 48),Z3413⟩,⟨(R u1 Z382 1),Z1395,Z2682,Z3641⟩,⟨(R u7 Z697 7),Z1573,Z2820,Z3859⟩,⟨Z942,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3951⟩⟩,⟨⟨⟨Z141,(R Z4080 u107 107),Z141,Z141⟩,(R u32 Z1172 32),Z2394,Z3467⟩,⟨Z487,Z1434,(R Z2725 u61 61),Z3718⟩,⟨(R u32 Z745 32),(R (R u32 Z1613 32) u64 64),Z2844,Z3883⟩,⟨Z981,(R u70 Z1950 70),(R (R Z3258 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z4123 u107 107) u109 109),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u90 Z1312 90),(R u57 (R u50 Z2493 50) 57),Z3519⟩,⟨Z576,(R u32 Z1484 32),Z2762,Z3778⟩,⟨(R u65 Z824 65),Z1754,(R (R Z2884 u52 52) u64 64),Z3909⟩,⟨Z1039,(R u71 Z2003 71),Z3321,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4156,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1347 u59 59),Z2613,Z3593⟩,⟨(R u46 (R u6 Z642 6) 46),(R u32 Z1536 32),(R Z2802 u114 114),Z3823⟩,⟨Z905,(R (R Z1825 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3933⟩,⟨(R u70 Z1086 70),Z2188,Z3359,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4047,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1132,(R u48 (R u46 Z2345 46) 48),Z3424⟩,⟨(R (R Z447 u26 26) u42 42),(R u90 Z1405 90),Z2692,Z3653⟩,⟨(R u7 Z706 7),Z1579,Z2829,Z3863⟩,⟨Z951,(R u6 Z1912 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z3959 u107 107)⟩⟩,⟨⟨⟨Z164,Z4086,Z164,Z164⟩,Z1186,Z2399,Z3495⟩,⟨Z498,Z1445,(R (R Z2747 u113 113) u125 125),Z3724⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1661 u41 41),Z2849,Z3895⟩,⟨Z1001,(R u7 Z1967 7),Z3291,Z3979⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4129 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 Z2502 57),Z3546⟩,⟨Z580,(R u32 Z1497 32),Z2767,Z3784⟩,⟨Z846,Z1769,Z2890,Z3915⟩,⟨Z1048,(R u48 Z2016 48),Z3326,Z4005⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4160,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2618 u52 52) u59 59),Z3613⟩,⟨(R u46 (R u6 Z651 6) 46),(R u32 Z1540 32),Z2807,Z3827⟩,⟨Z916,Z1847,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3937⟩,⟨(R u70 Z1095 70),(R (R Z2195 u44 44) u59 59),Z3376,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4031,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1103 70),Z2269,Z3385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4165,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1381 32),(R (R Z2644 u113 113) u123 123),Z3619⟩,⟨(R u70 Z673 70),Z1547,Z2812,Z3832⟩,⟨Z928,Z1852,Z3098,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R u48 Z2386 48),Z3436⟩,⟨Z474,(R u90 Z1416 90),(R Z2699 u114 114),Z3661⟩,⟨(R u71 Z726 71),(R u32 Z1595 32),Z2834,Z3874⟩,⟨Z963,(R u6 Z1924 6),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3968⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4104 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1232 57),(R (R Z2432 u109 109) u112 112),Z3508⟩,⟨(R Z550 u44 44),Z1456,(R u50 Z2754 50),Z3760⟩,⟨(R u1 Z795 1),(R u106 Z1730 106),Z2862,Z3900⟩,⟨Z1013,(R u7 Z1978 7),(R (R Z3314 u96 96) u112 112),Z3986⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4136 u109 109),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1333,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3575⟩,⟨(R Z601 u5 5),Z1516,Z2781,Z3792⟩,⟨(R u90 Z876 90),Z1799,Z2908,(R Z3922 u109 109)⟩,⟨(R u6 Z1063 6),Z2034,Z3335,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4038 u107 107),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1120 7),(R (R Z2302 u41 41) u61 61),Z3401⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1392 32),Z2679,Z3633⟩,⟨(R u7 Z688 7),Z1553,Z2817,Z3839⟩,⟨Z935,(R Z1874 u5 5),(R (R Z3102 u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4075,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R u48 Z2390 48),Z3443⟩,⟨Z481,Z1428,(R Z2721 u61 61),Z3690⟩,⟨(R u71 Z732 71),(R (R u32 Z1610 32) u64 64),Z2840,Z3880⟩,⟨(R Z976 u52 52),(R u70 Z1941 70),Z3246,Z3972⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4110,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u90 Z1306 90),(R u48 (R u46 Z2450 46) 48),Z3514⟩,⟨Z569,(R (R Z1480 u89 89) u125 125),(R u50 Z2758 50),Z3764⟩,⟨(R u1 Z806 1),Z1748,(R (R Z2881 u52 52) u64 64),Z3904⟩,⟨(R Z1027 u5 5),(R u71 Z1999 71),Z3318,Z3992⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4153,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1344 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3581⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R Z1531 u96 96),Z2788,Z3806⟩,⟨Z900,(R (R Z1820 u44 44) u52 52),(R u57 Z2927 57),Z3930⟩,⟨(R u6 Z1074 6),(R u106 (R u105 Z2147 105) 106),Z3351,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4044,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),(R u46 Z2337 46),Z3415⟩,⟨(R Z391 u41 41),(R Z1399 u26 26),Z2683,Z3642⟩,⟨(R u7 Z700 7),Z1575,Z2821,Z3860⟩,⟨Z945,(R (R (R Z1903 u69 69) u97 97) u109 109),Z3199,Z3952⟩⟩,⟨⟨⟨Z161,(R Z4081 u109 109),Z161,Z161⟩,(R u32 Z1174 32),Z2395,Z3486⟩,⟨Z490,Z1436,(R Z2726 u61 61),Z3719⟩,⟨(R u48 Z746 48),(R u1 Z1644 1),Z2845,Z3884⟩,⟨Z993,(R Z1952 u110 110),(R (R Z3259 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4126 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u57 (R u50 Z2496 50) 57),Z3522⟩,⟨Z577,(R u32 Z1485 32),(R u50 Z2764 50),Z3780⟩,⟨(R u65 Z830 65),Z1757,(R (R Z2885 u52 52) u64 64),Z3910⟩,⟨Z1041,(R u71 Z2004 71),Z3323,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4157,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1348 u59 59),(R (R Z2615 u52 52) u59 59),Z3598⟩,⟨(R u6 Z647 6),(R u32 Z1537 32),(R Z2804 u114 114),Z3824⟩,⟨Z907,Z1828,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3934⟩,⟨(R u70 Z1089 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3372,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4063,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),Z2382,Z3427⟩,⟨(R u90 Z459 90),Z1409,Z2693,Z3654⟩,⟨Z709,(R Z1581 u96 96),Z2830,Z3864⟩,⟨Z952,(R u46 (R u6 Z1914 6) 46),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z3960 u107 107)⟩⟩,⟨⟨⟨Z187,Z4087,Z187,Z187⟩,(R Z1210 u96 96),Z2401,Z3498⟩,⟨Z506,(R Z1450 u61 61),(R (R Z2748 u113 113) u125 125),Z3735⟩,⟨(R u48 (R u32 Z758 32) 48),Z1693,Z2850,Z3896⟩,⟨Z1002,(R u7 Z1968 7),Z3292,Z3980⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4130 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u90 Z1321 90) u122 122),(R u57 Z2503 57),Z3547⟩,⟨Z590,(R Z1506 u26 26),Z2768,Z3786⟩,⟨(R u50 Z849 50),Z1772,Z2896,Z3916⟩,⟨(R Z1051 u69 69),(R u48 Z2019 48),Z3327,Z4006⟩⟩,⟨⟨⟨Z315,Z4161,Z315,Z315⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2619 u52 52) u59 59),Z3614⟩,⟨(R u46 (R u6 Z653 6) 46),(R u32 Z1541 32),Z2808,Z3828⟩,⟨Z919,Z1848,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3938⟩,⟨(R u70 Z1097 70),(R (R Z2196 u41 41) u59 59),Z3378,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1113 7),(R (R Z2274 u107 107) u112 112),Z3386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4166,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1382 32),(R Z2645 u123 123),Z3620⟩,⟨(R u70 Z676 70),Z1549,Z2813,Z3833⟩,⟨Z929,Z1860,(R (R Z3099 u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R u48 Z2387 48),Z3437⟩,⟨Z477,(R u90 Z1417 90),Z2700,Z3663⟩,⟨(R u71 Z727 71),(R u32 Z1598 32),Z2837,Z3875⟩,⟨(R Z973 u52 52),(R u46 (R u6 Z1925 6) 46),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3969⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4107,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1234 57),(R u48 (R u46 Z2437 46) 48),Z3509⟩,⟨(R Z551 u44 44),(R (R Z1476 u89 89) u125 125),Z2755,Z3761⟩,⟨(R u1 Z798 1),(R (R Z1742 u97 97) u114 114),Z2863,Z3901⟩,⟨Z1019,(R u71 Z1991 71),(R (R Z3315 u96 96) u112 112),Z3987⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4137 u109 109),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1334,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3577⟩,⟨(R Z602 u5 5),Z1517,Z2782,Z3801⟩,⟨(R u90 Z882 90),Z1800,Z2909,Z3927⟩,⟨(R u6 Z1069 6),Z2049,Z3337,Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4039 u109 109),Z35,Z35⟩,(R u7 Z1122 7),(R u48 (R u46 Z2331 46) 48),Z3405⟩,⟨(R u1 Z370 1),(R u32 Z1393 32),Z2680,Z3635⟩,⟨(R u7 Z691 7),Z1571,Z2818,Z3854⟩,⟨Z937,(R Z1875 u5 5),Z3158,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4076,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R u48 Z2392 48),Z3446⟩,⟨Z484,Z1429,(R Z2722 u61 61),Z3696⟩,⟨Z735,(R (R u32 Z1611 32) u64 64),Z2841,Z3881⟩,⟨(R Z977 u52 52),(R u70 Z1944 70),Z3247,Z3973⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4111,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u90 Z1307 90),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3515⟩,⟨Z574,Z1481,(R u50 Z2759 50),Z3775⟩,⟨Z814,Z1751,(R Z2882 u52 52),Z3905⟩,⟨(R Z1029 u5 5),(R u71 Z2000 71),Z3319,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4154,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1345 u59 59),Z2594,Z3589⟩,⟨Z633,Z1534,Z2793,Z3817⟩,⟨Z902,(R (R Z1823 u44 44) u52 52),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3931⟩,⟨(R u6 Z1077 6),(R u106 (R u105 Z2152 105) 106),Z3352,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4045,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),(R u46 Z2339 46),Z3417⟩,⟨Z421,(R u90 Z1403 90),Z2690,Z3651⟩,⟨(R u7 Z703 7),Z1576,Z2823,Z3861⟩,⟨Z947,(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R (R Z3205 u110 110) u122 122) u125 125),Z3955⟩⟩,⟨⟨⟨Z162,Z4084,Z162,Z162⟩,(R u32 Z1178 32),Z2396,Z3488⟩,⟨Z493,Z1439,Z2729,Z3721⟩,⟨(R u48 (R u32 Z749 32) 48),(R u1 Z1647 1),Z2846,Z3885⟩,⟨Z998,Z1958,(R (R Z3260 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4127 u107 107),(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u57 (R u50 Z2497 50) 57),Z3531⟩,⟨Z578,Z1490,(R u50 Z2765 50),Z3782⟩,⟨(R (R Z840 u89 89) u113 113),Z1760,Z2886,Z3911⟩,⟨Z1043,Z2005,Z3324,Z4003⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4158,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1353,(R (R Z2616 u52 52) u59 59),Z3599⟩,⟨(R u46 (R u6 Z648 6) 46),(R u32 Z1538 32),(R Z2805 u114 114),Z3825⟩,⟨Z911,Z1833,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3935⟩,⟨(R u70 Z1091 70),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3373,(R Z4022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4065,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1144 71),(R u48 Z2383 48),Z3432⟩,⟨(R u106 Z460 106),Z1410,(R Z2694 u114 114),Z3656⟩,⟨(R u71 Z717 71),(R Z1584 u96 96),Z2831,Z3866⟩,⟨Z953,(R u6 Z1918 6),Z3211,(R Z3961 u109 109)⟩⟩,⟨⟨⟨Z188,Z4088,Z188,Z188⟩,(R Z1213 u96 96),(R (R (R Z2429 u107 107) u109 109) u112 112),Z3500⟩,⟨(R (R Z522 u73 73) u107 107),(R Z1451 u61 61),(R (R Z2751 u113 113) u125 125),Z3756⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1696 50),Z2855,Z3897⟩,⟨Z1003,(R u7 Z1973 7),Z3295,Z3981⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4131 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1322,(R u57 Z2505 57),Z3559⟩,⟨Z593,(R u90 Z1512 90),(R u50 Z2770 50),Z3787⟩,⟨(R u50 Z858 50),Z1778,Z2899,(R Z3919 u107 107)⟩,⟨(R Z1053 u69 69),Z2023,Z3328,Z4007⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4162,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2630,Z3615⟩,⟨(R u70 Z664 70),(R u32 Z1543 32),Z2809,Z3829⟩,⟨Z921,Z1849,Z3095,Z3939⟩,⟨(R u70 Z1099 70),(R u106 Z2263 106),Z3380,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),(R u46 Z2278 46),Z3388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4167,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1384,(R (R Z2646 u113 113) u123 123),Z3625⟩,⟨(R Z682 u110 110),Z1550,Z2814,Z3835⟩,⟨Z931,Z1866,(R (R Z3100 u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4073,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R u48 Z2388 48),Z3439⟩,⟨Z478,Z1421,Z2703,Z3670⟩,⟨(R u71 Z729 71),(R u32 Z1608 32),Z2838,Z3876⟩,⟨(R Z974 u52 52),(R u70 Z1935 70),(R (R Z3236 u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4108,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1235 57),(R u48 (R u46 Z2439 46) 48),Z3510⟩,⟨(R Z552 u44 44),(R (R Z1477 u89 89) u125 125),Z2756,Z3762⟩,⟨(R u1 Z800 1),Z1746,Z2869,Z3902⟩,⟨Z1022,(R u71 Z1993 71),(R (R Z3316 u96 96) u112 112),Z3988⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4138 u109 109),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1336,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3578⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R u90 Z1525 90),Z2783,Z3803⟩,⟨(R Z894 u114 114),Z1803,Z2910,Z3928⟩,⟨(R u6 Z1071 6),(R Z2059 u112 112),Z3339,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4042,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1124 7),(R u48 (R u46 Z2332 46) 48),Z3412⟩,⟨(R u1 Z379 1),(R u32 Z1394 32),Z2681,Z3639⟩,⟨(R u7 Z694 7),Z1572,Z2819,Z3858⟩,⟨Z939,Z1881,(R u46 Z3178 46),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1168 32),Z2393,Z3460⟩,⟨Z486,Z1433,(R Z2724 u61 61),Z3716⟩,⟨Z739,(R (R u32 Z1612 32) u64 64),Z2843,Z3882⟩,⟨Z980,(R u70 Z1947 70),Z3257,Z3974⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4112,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u90 Z1309 90),(R u57 (R u50 Z2490 50) 57),Z3517⟩,⟨Z575,(R u32 Z1483 32),(R u50 Z2760 50),Z3776⟩,⟨(R u65 Z821 65),Z1752,(R Z2883 u64 64),Z3906⟩,⟨Z1035,(R u71 Z2002 71),Z3320,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4155,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1346 u59 59),Z2610,Z3591⟩,⟨(R u6 Z641 6),(R u32 Z1535 32),Z2794,Z3820⟩,⟨Z903,(R (R Z1824 u44 44) u52 52),Z3052,Z3932⟩,⟨Z1079,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3353,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4046,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),(R u48 (R u46 Z2343 46) 48),Z3422⟩,⟨(R (R Z446 u26 26) u42 42),(R u90 Z1404 90),Z2691,Z3652⟩,⟨(R u7 Z704 7),Z1578,Z2824,Z3862⟩,⟨Z950,Z1905,(R (R Z3206 u122 122) u125 125),Z3956⟩⟩,⟨⟨⟨Z163,Z4085,Z163,Z163⟩,(R u32 Z1181 32),Z2398,Z3491⟩,⟨Z495,Z1440,Z2730,Z3722⟩,⟨(R u32 Z751 32),(R u1 Z1653 1),Z2847,Z3886⟩,⟨Z1000,(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4128 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u57 Z2499 57),Z3540⟩,⟨Z579,(R u32 Z1496 32),(R u50 Z2766 50),Z3783⟩,⟨Z845,Z1763,Z2887,Z3912⟩,⟨Z1045,Z2011,Z3325,Z4004⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4159,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1370 u89 89) u123 123),(R Z2617 u52 52),Z3602⟩,⟨(R u6 Z650 6),(R u32 Z1539 32),Z2806,Z3826⟩,⟨Z913,Z1841,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3936⟩,⟨(R u70 Z1093 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3375,(R Z4023 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4067 u107 107),Z88,Z88⟩,(R u71 Z1146 71),(R u48 Z2384 48),Z3433⟩,⟨(R u106 (R u90 Z463 90) 106),Z1411,(R Z2695 u114 114),Z3658⟩,⟨(R u71 Z720 71),(R Z1585 u96 96),Z2832,Z3868⟩,⟨Z957,(R u46 (R u6 Z1920 6) 46),Z3231,(R Z3962 u109 109)⟩⟩,⟨⟨⟨Z189,Z4089,Z189,Z189⟩,(R u57 Z1229 57),(R (R (R Z2430 u107 107) u109 109) u112 112),Z3501⟩,⟨(R (R Z526 u73 73) u107 107),(R Z1452 u61 61),(R (R Z2752 u113 113) u125 125),Z3758⟩,⟨(R (R Z791 u96 96) u112 112),(R u50 Z1705 50),Z2857,Z3898⟩,⟨Z1004,(R u7 Z1976 7),Z3301,Z3982⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4134 u109 109),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1325,(R u57 Z2506 57),Z3572⟩,⟨Z596,(R u90 Z1513 90),(R u50 Z2771 50),Z3789⟩,⟨(R Z866 u26 26),(R (R Z1794 u97 97) u107 107),Z2906,(R Z3920 u107 107)⟩,⟨(R Z1054 u69 69),(R u48 Z2025 48),Z3331,Z4008⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4163,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1375,(R (R Z2641 u113 113) u123 123),Z3616⟩,⟨(R u70 Z667 70),(R u32 Z1544 32),Z2810,Z3830⟩,⟨Z924,Z1850,Z3096,Z3940⟩,⟨(R u70 Z1100 70),(R u106 Z2264 106),Z3382,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
