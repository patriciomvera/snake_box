import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 127008023044291) (lf 130857387475110)) (node (lf 954862087519248530) (lf 16040452267) (lf 15906480325) (lf 110621361578709332299202606)) (node (lf 981886983952629915) (lf 3825639449) (lf 990910679573102740) (lf 2089087)) (node (lf 11476983971) (lf 69823216705567) (lf 6376087631) (lf 3326247))) (node (node (node (lf 13423149193) (lf 1490998) (lf 13423149193) (lf 13423149193)) (lf 129204227498147) (lf 128107668906183) (lf 61030211084331)) (node (lf 118208171548823) (lf 132503030833321) (lf 14966989007) (lf 140203773452495)) (node (lf 10805813397) (lf 136901614182553) (lf 122060220711062) (lf 17249059056)) (node (lf 98967322140834) (lf 34088618950688) (lf 122610245099727) (lf 3211591))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 58829979639883) (lf 7584194667)) (node (lf 252219172996677640) (lf 270246767524986916) (lf 7583965257) (lf 141303419363537)) (node (lf 6375858207) (lf 105015911211163) (lf 52232909905947) (lf 3244301)) (node (lf 127004935774371) (lf 5167947843) (lf 51683221176352) (lf 3195245))) (node (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 5167996997) (lf 62129856929871)) (node (lf 50031738740763) (lf 105015642742935) (lf 1744981) (lf 6577340466)) (node (lf 2214830105) (lf 103916332548268) (lf 6241869909) (lf 3227927)) (node (lf 252224121671548936) (lf 56629748359235) (lf 7248560164) (lf 1245208)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 1035945575865450695) (lf 136904835915977)) (node (lf 30238650343447) (lf 8781505959783715651750) (lf 5436465227) (lf 132507192090831)) (node (lf 6241361947) (lf 3825541145) (lf 51682885648454) (lf 8523595838)) (node (lf 3020202019) (lf 105015911309471) (lf 8523604055) (lf 3309867))) (node (node (node (lf 147339658756124) (lf 117660227125306) (lf 147339658756124) (lf 147339658756124)) (lf 129205167055019) (lf 128107668906181) (lf 495455339819909162)) (node (lf 118209782145171) (lf 3691421747) (lf 16040714443) (lf 9372026984762097385646)) (node (lf 14832345237) (lf 1116994424494424216) (lf 119311441666201) (lf 3195139)) (node (lf 30239321546787) (lf 5033730115) (lf 140202699612319) (lf 3244363))) (node (node (node (lf 3422740499) (lf 131955623329876) (lf 3422740499) (lf 3422740499)) (lf 3984766962290204688420) (lf 120410416455883) (lf 7584194637)) (node (lf 119307817394327) (lf 12685090997) (lf 114912791199944) (lf 141303419347121)) (node (lf 14966595743) (lf 103366643761306) (lf 414381199000682522) (lf 3162383)) (node (lf 100617059360931) (lf 5704884293) (lf 876643) (lf 3244399))) (node (node (node (lf 10182836931263069331474) (lf 139653412798566) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449485359) (lf 7315529805) (lf 62129856897071)) (node (lf 87421711769747) (lf 855785096552431766) (lf 50583239802900) (lf 16644735156)) (node (lf 10805821592) (lf 1564735) (lf 51133398294557) (lf 3195163)) (node (lf 101716168335525) (lf 56630687883331) (lf 61029808365639) (lf 102265856147496)))) (node (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 58827831894059) (lf 43985364631620) (lf 136905372803241)) (node (lf 47832446984211) (lf 7583703087) (lf 5302214727) (lf 132507192058031)) (node (lf 4093878293) (lf 101717107974313) (lf 423386199232135190) (lf 141304358756543)) (node (lf 3557105701) (lf 140200551833775) (lf 52232909938767) (lf 3195187))) (node (node (node (lf 13691617436) (lf 136351925076026) (lf 13691617436) (lf 13691617436)) (lf 1053944578930204834) (lf 7969930299079227113608) (lf 130307900137643)) (node (lf 963870386017198226) (lf 3959873587) (lf 8781650092566125297862) (lf 62129856946225)) (node (lf 2214846487) (lf 2287666513556575436826) (lf 1117012018962530504) (lf 3293443)) (node (lf 56628003266595) (lf 3615931174303144902723) (lf 1144036915530023070) (lf 3178833))) (node (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 129207314784459) (lf 132507057873069)) (node (lf 7969714099905612644488) (lf 34638307680279) (lf 5704933443) (lf 9445818464107210014928)) (node (lf 12819095703) (lf 4094124077) (lf 121510733373595) (lf 3293455)) (node (lf 819750800968704162) (lf 117111747289283) (lf 6913024067) (lf 3252619))) (node (node (node (lf 99516071190675) (lf 139653681234026) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 14027432139) (lf 61030076833871)) (node (lf 120407060603027) (lf 31339772813353) (lf 14832836821) (lf 17249018041)) (node (lf 2885984291) (lf 8523341883) (lf 121510733455565) (lf 3195173)) (node (lf 97318121824393) (lf 113812943986883) (lf 56631426072614) (lf 126455112319016)))) (node (node (node (node (lf 145140367032329) (lf 126456051843126) (lf 145140367032329) (lf 145140367032329)) (lf 96218878664867) (lf 128106595147973) (lf 1117024664621465768)) (node (lf 10256777044239291965458) (lf 11216124826914795126824) (lf 7449731143) (lf 131407411994831)) (node (lf 10805813403) (lf 136901614297257) (lf 122060287959238) (lf 140754602934462)) (node (lf 99517145063587) (lf 1144019320927797406) (lf 69825364451359) (lf 3195205))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 8560262142083443753096) (lf 1071986469458493610)) (node (lf 18143619768341) (lf 3959840787) (lf 7583965263) (lf 62129789599792)) (node (lf 4228112411) (lf 279255615845777434) (lf 1794139) (lf 3227913)) (node (lf 10847144907794660253730) (lf 111063963566275) (lf 6376005665) (lf 3277149))) (node (node (node (lf 29138736029715) (lf 1753174) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 129207314768067) (lf 131957301805228)) (node (lf 7969822190145161560200) (lf 252231819058266134) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 1318945) (lf 4094074909) (lf 999920078253801626) (lf 3227925)) (node (lf 1035927981531652258) (lf 116561924366530) (lf 7315677253) (lf 100065759117336))) (node (node (node (lf 99516339658901) (lf 139654620758136) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 14027432133) (lf 69826438291535)) (node (lf 120409073901723) (lf 3825655833) (lf 14832804037) (lf 141303956185305)) (node (lf 6644129827) (lf 8523341871) (lf 121510666272924) (lf 3162407)) (node (lf 97318121808009) (lf 127007486189767) (lf 130857454854342) (lf 139649252048936))))) (node (node (node (node (node (lf 548883) (lf 117659824472116) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 127008023109831) (lf 136905372803303)) (node (lf 954862087519273109) (lf 12819226791) (lf 15906611405) (lf 110621361574202983892762670)) (node (lf 1286173) (lf 8120639541) (lf 1761367) (lf 69826438225983)) (node (lf 93469629776035) (lf 69823216672815) (lf 8523604059) (lf 3162411))) (node (node (node (lf 368669) (lf 139650191573046) (lf 368669) (lf 368669)) (lf 129205167038635) (lf 119310502125705) (lf 61030076801067)) (node (lf 118209782161559) (lf 97318457409704) (lf 16040730831) (lf 140203773452463)) (node (lf 12684894365) (lf 1116994424628740264) (lf 119311441764553) (lf 17249009904)) (node (lf 98967590576290) (lf 32989107322912) (lf 140202699612375) (lf 3227975))) (node (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 58829979607107) (lf 62129722712109)) (node (lf 101715094462613) (lf 270246767524986900) (lf 12396716465226540220488) (lf 141303419363505)) (node (lf 10805829787) (lf 104466222637226) (lf 423388948615282762) (lf 3260685)) (node (lf 100617059377319) (lf 5704818755) (lf 6308888608) (lf 3244397))) (node (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 7315497035) (lf 62129856929839)) (node (lf 50031738707987) (lf 104465954168998) (lf 46734814781461) (lf 2040021)) (node (lf 270365) (lf 103916332548252) (lf 6241869901) (lf 3277079)) (node (lf 252227970163589128) (lf 47834058006599) (lf 6577225764) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 1035945575865442498) (lf 136904835915945)) (node (lf 47830836387863) (lf 1450033) (lf 5436465223) (lf 132507192090799)) (node (lf 2214830101) (lf 8120639529) (lf 51682885648406) (lf 69826371108926)) (node (lf 3557072931) (lf 140200551866551) (lf 6376054815) (lf 3178801))) (node (node (node (lf 1417373) (lf 126456320278586) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 128106595131529) (lf 486447590205374506)) (node (lf 118209782210711) (lf 3959857203) (lf 14966972615) (lf 9372022478413690945710)) (node (lf 14832607389) (lf 1531963) (lf 136903762043033) (lf 3219847)) (node (lf 56627600613411) (lf 5570601027) (lf 140202699579599) (lf 3260747))) (node (node (node (lf 5570224147) (lf 136353669906516) (lf 5570224147) (lf 5570224147)) (lf 11879686315) (lf 129206509478091) (lf 7584194605)) (node (lf 119309428007063) (lf 12685058197) (lf 131955422773452) (lf 141303419314385)) (node (lf 10671579287) (lf 104466155389082) (lf 423388398255423514) (lf 3211535)) (node (lf 127005338427555) (lf 11953868503918762827842) (lf 811075) (lf 3285391))) (node (node (node (lf 10182981046451145187346) (lf 131957099724906) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3154468903) (lf 6241755205) (lf 69826572574799)) (node (lf 102815008792731) (lf 104465886920854) (lf 46734747664404) (lf 2039929)) (node (lf 10805805208) (lf 4228341815) (lf 6241820749) (lf 3244315)) (node (lf 92919941079177) (lf 56630687948871) (lf 61029808136231) (lf 109962437656616)))) (node (node (node (node (lf 40134926082057) (lf 116560447045686) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 40136872591368) (lf 132506789159081)) (node (lf 47832447049751) (lf 3288703017) (lf 6375989323) (lf 140203907735759)) (node (lf 6241361941) (lf 101717107974297) (lf 122610110881991) (lf 140203773386943)) (node (lf 3557138469) (lf 140200551833759) (lf 69825364451415) (lf 3277117))) (node (node (node (lf 148439304618014) (lf 1523770) (lf 148439304618014) (lf 148439304618014)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 131407411765419)) (node (lf 963870386419859607) (lf 3691405347) (lf 1712209) (lf 62129856716849)) (node (lf 4228128799) (lf 279256166205636650) (lf 1117012018962530456) (lf 3326211)) (node (lf 56628540137507) (lf 13356277955) (lf 1144036915261587614) (lf 3211601))) (node (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 120410416439491) (lf 131957302051020)) (node (lf 7969822190145161576596) (lf 30239992635415) (lf 5704933395) (lf 9445818464107210014896)) (node (lf 14966579351) (lf 4094124061) (lf 122610245001371) (lf 3326223)) (node (lf 1035923583082487970) (lf 117111747322053) (lf 6913024035) (lf 3187075))) (node (node (node (lf 117108257235091) (lf 1966192) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 13758980293) (lf 61030076833839)) (node (lf 120409073885339) (lf 31339772813337) (lf 121510599237781) (lf 16712016089)) (node (lf 3422855203) (lf 4228309039) (lf 121510733455517) (lf 3227941)) (node (lf 128104984289447) (lf 118210990497987) (lf 131407277777095) (lf 128654135607336)))) (node (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 110514274869385) (lf 1117020816129196200)) (node (lf 100615582834835) (lf 97318524526761) (lf 7449862223) (lf 131407411994799)) (node (lf 10537361557) (lf 136901614297241) (lf 122060287959190) (lf 140203706269886)) (node (lf 99517413499043) (lf 4228259873) (lf 69825364418639) (lf 3227973))) (node (node (node (lf 13825851550) (lf 128656283091016) (lf 13825851550) (lf 13825851550)) (lf 4094009387) (lf 1663051) (lf 129758144315562)) (node (lf 252219172996694036) (lf 92484965266054652776169490) (lf 5436448841) (lf 62129655382064)) (node (lf 6375596059) (lf 105016045559979) (lf 52233044189267) (lf 3326217)) (node (lf 10847144912193109418018) (lf 1613893) (lf 6241787937) (lf 3318163))) (node (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 981897982156300482) (lf 1957999)) (node (lf 1269787) (lf 279253966913847318) (lf 6107586627) (lf 811091)) (node (lf 2214846489) (lf 11658617006051033448476) (lf 120960977551514) (lf 3277077)) (node (lf 1384489) (lf 116561924391109) (lf 6644342821) (lf 102264782405656))) (node (node (node (lf 117108525703317) (lf 2080894) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 14832771277) (lf 69826438291503)) (node (lf 120409073868947) (lf 8120639543) (lf 121510330671253) (lf 141303956185273)) (node (lf 3615787041520735256611) (lf 8523341855) (lf 121510263619740) (lf 3211559)) (node (lf 128105521160357) (lf 127008023060679) (lf 130857454854310) (lf 100067638165556))))) (node (node (node (node (node (lf 548899) (lf 126455917625396) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 963883583378350274) (lf 132506789404873)) (node (lf 1237015) (lf 16040452263) (lf 8707854109071898132676) (lf 132507192090855)) (node (lf 1946378261) (lf 66524279119913) (lf 52232641470535) (lf 8523726942)) (node (lf 1351717) (lf 69823216672799) (lf 6376087583) (lf 3195179))) (node (node (node (lf 630813) (lf 109963645616186) (lf 630813) (lf 630813)) (lf 102816082649251) (lf 128107132035269) (lf 495455339820105802)) (node (lf 100615985488019) (lf 131953275027628) (lf 13893198023) (lf 8855513644349823500462)) (node (lf 14832378013) (lf 1116994424628740248) (lf 119311441764505) (lf 3162371)) (node (lf 98967590600869) (lf 1597507) (lf 122610245099679) (lf 3342663))) (node (node (node (lf 5570207763) (lf 126458065109076) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 12175256455500821782594) (lf 7315742797)) (node (lf 119307280507029) (lf 252230719546621972) (lf 132505178595529) (lf 141303419347177)) (node (lf 10805829783) (lf 104466222637210) (lf 423388948615282714) (lf 3293453)) (node (lf 127005338443943) (lf 5167980613) (lf 6174670880) (lf 3309933))) (node (node (node (lf 46732801155093) (lf 136354877866086) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 5436448837) (lf 69826572574823)) (node (lf 10404224882845128286226) (lf 104465954168982) (lf 51132995510293) (lf 2039989)) (node (lf 270361) (lf 103916332482716) (lf 6241869853) (lf 3326231)) (node (lf 252227970163572744) (lf 56630151028807) (lf 7248314404) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 1474612) (lf 1597603) (lf 1597603)) (lf 25841543503907) (lf 1646665) (lf 128108608430249)) (node (lf 47832447000599) (lf 3288719401) (lf 6376005711) (lf 140203907735783)) (node (lf 4093911069) (lf 8120639513) (lf 47834259308566) (lf 141304358887647)) (node (lf 29140078370853) (lf 140200551866543) (lf 8523604047) (lf 3244337))) (node (node (node (lf 1679517) (lf 128655343566906) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 119311039013001) (lf 495454789460115498)) (node (lf 819742003801809042) (lf 3557187619) (lf 16040714439) (lf 1974385)) (node (lf 8117414157133615939732) (lf 34638710399027) (lf 119311307448473) (lf 3227907)) (node (lf 56628003282983) (lf 5033746499) (lf 140202699579551) (lf 3293515))) (node (node (node (lf 3025491222364862709779) (lf 1736788) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11611234469) (lf 120410282221763) (lf 13429734148749316948012)) (node (lf 119309428007061) (lf 846777897163456660) (lf 5839167571) (lf 141303419314353)) (node (lf 12819095707) (lf 1548349) (lf 122610379350219) (lf 3244303)) (node (lf 127005875298467) (lf 112713432342723) (lf 811043) (lf 3309935))) (node (node (node (lf 10182981059645553156114) (lf 136355146301546) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243499) (lf 7315497029) (lf 69826572574767)) (node (lf 120407194837147) (lf 1515577) (lf 50583239688212) (lf 17249018089)) (node (lf 1335331) (lf 4228341807) (lf 6241820701) (lf 3277083)) (node (lf 128104447402149) (lf 12027664488512367419458) (lf 60480052543558) (lf 116559507521576)))) (node (node (node (node (lf 145138219417609) (lf 117659958689846) (lf 145138219417609) (lf 145138219417609)) (lf 10994520702001000833058) (lf 43985364631560) (lf 136904835670185)) (node (lf 10256632915856673923090) (lf 7583703085) (lf 7449731147) (lf 140203907735727)) (node (lf 6241624093) (lf 136901614297269) (lf 122610110881943) (lf 140754603065566)) (node (lf 10773132750418941878306) (lf 860289795624386718) (lf 52232909938719) (lf 3350935))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 8560262138234951729288) (lf 130857723322570)) (node (lf 963870386419851410) (lf 3691405331) (lf 5436465229) (lf 62129789829200)) (node (lf 6375612447) (lf 279256166205636634) (lf 1117012018962432152) (lf 3350935)) (node (lf 56628540203047) (lf 13624713411) (lf 6376104017) (lf 3342673))) (node (node (node (lf 84672462880915) (lf 131955757547606) (lf 84672462880915) (lf 84672462880915)) (lf 12685025453) (lf 129206509461699) (lf 131957302050988)) (node (lf 7969822186296669536392) (lf 279253966913945638) (lf 6107619411) (lf 8892402629997261095088)) (node (lf 14966841503) (lf 33539064504349) (lf 122060556427466) (lf 3178773)) (node (lf 1035927981128999074) (lf 112163609419970) (lf 7181459523) (lf 3219847))) (node (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 14832738507) (lf 69826438324303)) (node (lf 102815008776339) (lf 66524279136309) (lf 14564368581) (lf 16712016057)) (node (lf 2886000675) (lf 4228309023) (lf 121510666338508) (lf 3309861)) (node (lf 128105521160359) (lf 127007083520195) (lf 128108608413863) (lf 136350717116456)))) (node (node (node (node (lf 11275534473) (lf 131953610063926) (lf 11275534473) (lf 11275534473)) (lf 129204361732267) (lf 119311039013063) (lf 1117024664621220008)) (node (lf 118207768879251) (lf 132503030849709) (lf 14027448523) (lf 140203773485263)) (node (lf 12684861595) (lf 101716973658265) (lf 118761685827734) (lf 141304358969585)) (node (lf 99517413531813) (lf 34088887451696) (lf 69825364418591) (lf 3342661))) (node (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 58829040083011) (lf 130857655943338)) (node (lf 252215324504653832) (lf 1482805) (lf 62127843418185) (lf 141303419363565)) (node (lf 4228112407) (lf 105016045559963) (lf 51133398278219) (lf 3178765)) (node (lf 96218610196643) (lf 4899512387) (lf 6308986960) (lf 3342687))) (node (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (lf 15906349229) (lf 1053955576194228418) (lf 62129856929895)) (node (lf 32437539397651) (lf 105015777091735) (lf 6107586579) (lf 811059)) (node (lf 270367) (lf 103916399665325) (lf 122060489179290) (lf 3162391)) (node (lf 22542605918217) (lf 1630279) (lf 7315431461) (lf 126454038577176))) (node (node (lf 117110136316053) (lf 11745452199) (lf 15906513101) (lf 110620845065368920025317422)) (node (lf 837756402579759250) (lf 66524279136297) (lf 14832803989) (lf 141303956054201)) (node (lf 11208532131) (lf 69823216705591) (lf 1826911) (lf 3227943)) (node (lf 128104447385737) (lf 118211393151171) (lf 127558852591782) (lf 102266661453876))))) (node (node (node (node (node (lf 141841429446674) (lf 128654940913716) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034123400) (lf 1035941177416278210) (lf 132506789404841)) (node (lf 47830433718291) (lf 16040583343) (lf 1695823) (lf 140203907735787)) (node (lf 4093878299) (lf 66524279119897) (lf 47834326425623) (lf 8523726910)) (node (lf 2751766563) (lf 105015911309487) (lf 6376054863) (lf 3244331))) (node (node (node (lf 630829) (lf 116560715481146) (lf 630829) (lf 630829)) (lf 129204361715875) (lf 114912455598217) (lf 495455339820105770)) (node (lf 118208171532435) (lf 131953275027624) (lf 14966972619) (lf 9372026984762365821102)) (node (lf 12684861589) (lf 1116994424628641944) (lf 136903762043081) (lf 3187075)) (node (lf 1368103) (lf 4765294659) (lf 140202699612367) (lf 3195211))) (node (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 12175328513094859710530) (lf 7315742765)) (node (lf 101715631349911) (lf 270246767524872212) (lf 132505178579145) (lf 141303419347153)) (node (lf 12819112095) (lf 855787295844155546) (lf 423388948615217178) (lf 3326221)) (node (lf 127005875314855) (lf 5704851525) (lf 843875) (lf 3342701))) (node (node (node (lf 46732801187861) (lf 1884262) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 6241787981) (lf 62129856897103)) (node (lf 10404368998033204142098) (lf 101167352037526) (lf 50583239802948) (lf 1745077)) (node (lf 10805821596) (lf 103915929829532) (lf 51133398294605) (lf 3162395)) (node (lf 97318121824421) (lf 56630687899719) (lf 1892455) (lf 100066832859176)))) (node (node (node (node (lf 13020446866) (lf 139650057355316) (lf 13020446866) (lf 13020446866)) (lf 58827831877675) (lf 40136939708425) (lf 136905372803273)) (node (lf 47830836371475) (lf 62125695688745) (lf 7449747535) (lf 132507192058063)) (node (lf 6241394717) (lf 66524279021593) (lf 51682885550102) (lf 141304358887615)) (node (lf 3020234789) (lf 140200551866527) (lf 8523603999) (lf 3309873))) (node (node (node (lf 1679533) (lf 131953878499386) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 131407546245323)) (node (lf 963857191877664914) (lf 3557187603) (lf 16040845519) (lf 62129856946257)) (node (lf 1302559) (lf 33539064487979) (lf 136903761928345) (lf 3260675)) (node (lf 56628540153895) (lf 5570617411) (lf 1004422578034032798) (lf 3342667))) (node (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 129206375243971) (lf 132507057873101)) (node (lf 6789122479188201341064) (lf 1499191) (lf 6107603027) (lf 141303419117745)) (node (lf 14966579355) (lf 4094124085) (lf 122610379350171) (lf 3260687)) (node (lf 127005875364007) (lf 117111478853827) (lf 7181492323) (lf 3342703))) (node (node (node (lf 86321931657363) (lf 1917034) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 7315628109) (lf 69826438324327)) (node (lf 102814874558611) (lf 3825655861) (lf 121510599237829) (lf 17249018073)) (node (lf 2617548835) (lf 4228341791) (lf 12839352759550854397980) (lf 3178789)) (node (lf 101716705222823) (lf 12027736546106405347394) (lf 60480052543526) (lf 117659019165736)))) (node (node (node (node (lf 145140366901257) (lf 119858981978166) (lf 145140366901257) (lf 145140366901257)) (lf 10994736874783114616866) (lf 43985364615176) (lf 1117024664621465800)) (node (lf 10256777031044749778962) (lf 7583703081) (lf 6375989319) (lf 140203773485287)) (node (lf 3394471143134332141588) (lf 101717107875993) (lf 122609976533143) (lf 140754603065534)) (node (lf 95119098552483) (lf 1144019321196232862) (lf 69825364451407) (lf 3178821))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 8560262142083443769480) (lf 130857723322538)) (node (lf 1253401) (lf 3959840803) (lf 5436465225) (lf 62129789829168)) (node (lf 2080595991) (lf 270248416591036442) (lf 1117012018828214424) (lf 3178761)) (node (lf 10846928735012546469922) (lf 13624729795) (lf 6376103969) (lf 3227987))) (node (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 129207314800843) (lf 130307833036972)) (node (lf 7969822190145161576584) (lf 279253966913945622) (lf 5839151171) (lf 9445818464107209818288)) (node (lf 8191210140627843104918) (lf 4094074925) (lf 122060556427418) (lf 3195157)) (node (lf 1035927981531660455) (lf 116561655931074) (lf 7181459491) (lf 92369177608216))) (node (node (node (lf 117108525670547) (lf 2031736) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 15906480331) (lf 69826438324271)) (node (lf 120407194820755) (lf 3825655849) (lf 14564368533) (lf 16711884985)) (node (lf 3422871587) (lf 8523341879) (lf 121510666338460) (lf 3326245)) (node (lf 128104447402121) (lf 118211393167559) (lf 131407143297191) (lf 1376296)))) (node (node (node (node (lf 13423018121) (lf 136351656640566) (lf 13423018121) (lf 13423018121)) (lf 102815948431523) (lf 114912455614601) (lf 1925227)) (node (lf 100615985504407) (lf 132503030849705) (lf 14027448519) (lf 140203773485231)) (node (lf 14832345243) (lf 136901614280873) (lf 999917878962077846) (lf 17249059064)) (node (lf 94569275629730) (lf 34088887451680) (lf 105785658223678075989245982) (lf 3162439))) (node (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 58829979623499) (lf 1941613)) (node (lf 252219172996694024) (lf 33538661720085) (lf 7583965261) (lf 141303419363561)) (node (lf 6375596055) (lf 103916399583387) (lf 51133398278171) (lf 3195149)) (node (lf 100616656707747) (lf 46734412128323) (lf 6308986912) (lf 3178861))) (node (node (node (lf 46732801122323) (lf 1785946) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 1679437) (lf 69826572574827)) (node (lf 50031738724379) (lf 101717107859607) (lf 102157552558725185994768402) (lf 679987)) (node (lf 2214830105) (lf 103916399665309) (lf 1810525) (lf 3211543)) (node (lf 252227970163589156) (lf 47833655337027) (lf 7248560196) (lf 136349643374616))) (node (node (lf 810733705035423890) (lf 12819226795) (lf 14832738501) (lf 110621361578709332567638062)) (node (lf 981871590655615122) (lf 3825639465) (lf 14295802005) (lf 1153058409375531192)) (node (lf 11476967587) (lf 69823216705583) (lf 6376087639) (lf 3309863)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 1071984270166769830) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f617d83030ff5 0x147243fc30b0fcd 0xed431a48818146 0x22163a580329107) (w 0xcc39487d50e95 0x6cc0da8887800e 0x222e22983b89113 0xfec28c488d87e2)) (q (w 0x22461be8706911f 0x115c449c5a70aa9 0x1d243e987b0912b 0x22660c285e0912f) (w 0x1f4c39e489b8c7e 0x227e0148725113b 0x228e03388a1800e 0x1a452c4590c75))) (q (q (w 0x19742f747258e4a 0xa4395873e914f 0x60a3a5c74b0e7f 0x11dc01848a9830a) (w 0x22ae31b863d04ba 0x227e0038193113d 0xb5a456c1af05a9 0x3ec2ab48af811a)) (q (w 0xe3c2d6871a9163 0x24c04888889167 0x22de23b855a916b 0x1c5245cc5c90c59) (w 0xa1c01d48bb8e3a 0x22fe342863c917b 0x23060e0860b0bf9 0x230e2e486410c4d)))) (q (q (q (w 0xea462c22b0c79 0x22f2463c6a3095a 0x98c10a48c9895a 0x1ca42e5800684c7) (w 0x171c2f0472b8e56 0x23361e385e29197 0x233e15482f10589 0x1422468c5230a39)) (q (w 0x13542c888d387d6 0x1e8e3e887a28b23 0xfac284849b0bd9 0x23461fd88d091ab) (w 0x178a3bec7d10ef9 0xf942f648d78b8e 0x236e2d1852091b3 0xb9a46ec6650e0d))) (q (q (w 0x11642ae48df8622 0x238e2d2852091c3 0x1c5a472c5830e11 0x115c2ae48e78d1a) (w 0xc5417248e98b42 0x142424c870491d7 0x1da63ea876891db 0x23be384849b0e0d)) (q (w 0x1e2c3b3c7d30ecd 0x23ce247870491e3 0x17b247ac58d0b86 0xa0c01d48f787ba) (w 0x23ee2c185be91f3 0x17e246fc1c711bd 0x1a8438a48fd87f6 0x1c22480c5ab11ff))))) (q (q (q (q (w 0xe2c1a249038b12 0x241e0e385fa920b 0x17b2484c5c70be1 0x2436332890b8b8e) (w 0xd2a487c6790e09 0xaa4162491181f6 0x245626085c29227 0x245e1d086b30b85)) (q (w 0x1cd601987350ea5 0x17b23a9c48d11e5 0x24662e788f387ce 0x162448dc3770e11) (w 0x247e34388ba923b 0x17ea490c1a705cd 0xddc3834923834e 0x249e13483a0924b))) (q (q (w 0xb52494c37d1205 0xf74300492b834e 0x24be2bf85be925b 0x17e2498c1a70c01) (w 0x196c38349338d1e 0x24de0e382e6926b 0x147249cc6050bf5 0x149428e493b87f6)) (q (w 0x24fe36d88cc927b 0x3024a0c3f90bf1 0x11fc1ec49438026 0x24ce2018932928b) (w 0x1a444a3c1cb0bf5 0x252e0e382069293 0xd861b1802b06c1 0xd8e1da847307b1)))) (q (q (q (w 0x2536221843f1141 0x15142a180df01c6 0x1f324a7c20f0426 0xcc33e87510f76) (w 0x25461e385de8cfb 0x14224a9c0650585 0x1c9c392495587ce 0x1c9e03284e88e4b)) (q (w 0x1cf40144957899a 0x256630685f88e7b 0x2ea4adc64112a1 0xd3c160495d82ca) (w 0x2586181895f8556 0x170a4b1c165017d 0x32c29b496582ca 0x25a603082c292cf))) (q (q (w 0x25ae0ae83750741 0x11124b6c66f1249 0x25be316862708c6 0xe8a4b8c4c10d69) (w 0x1de24b9c243047a 0xe7244ec029113a 0x25de1218975847a 0x58c3a5c74b0065)) (q (w 0x1ca63ea872892f3 0x17244bdc6410bbd 0x25fe15886e092fb 0x172432283c90bbd) (w 0x260e1b582d69303 0x135c3924985811a 0xef41ef8412930f 0x262e1e285de9313)))))) (q (q (q (q (q (w 0x1aea4c6c66f0bdd 0xac416b498f8982 0x264e2c487049323 0x156a4cac66f0bd9) (w 0xdc4472499788ba 0x266e22e855c9333 0x17824cec45d0aa9 0x253c461499f8b92)) (q (w 0x268e0e686009343 0x170a4d2c4cd0dc1 0x133427449a782b6 0x26ae18c82e69353) (w 0x1c124d6c3690e11 0x196c2f649af8cbe 0x26ce2bf85bc9363 0x139a4dac4cd09cd))) (q (q (w 0xa5c35b49b7878e 0x26ee046850a9373 0x142a4adc5c912b5 0x26fe04289bd899a) (w 0xb124e0c1650b7d 0xf7421849c38322 0x271e0c888d6938b 0x1b824e4c4cd12a9)) (q (w 0xd3c19a49cb8552 0x171c0d985ee939b 0x274605180d6939f 0x16f24e9c1910581) (w 0x6bc2f749d58982 0x276631f85de93af 0x232a4edc1910bc5 0x1f419349dd8322)))) (q (q (q (w 0x28c49e407d8646 0x26c61ee89b093bf 0x17b24f0c2a90581 0x1c124f1c65d0b9e) (w 0x1c7c36b49e58cca 0x27a6354863493cf 0x1c6a4f5c08505ad 0x3ec4cd49ed8d0e)) (q (w 0x19bc38249ef8016 0x27ce2c189c093e3 0x13044fac1650b89 0x1d363a6803293ef) (w 0x27e616b88b505a9 0x242a4fdc641133d 0xdc438349fd87ce 0xf9c260841093ff))) (q (q (w 0x280e0e085fa9403 0x1c1a4f5c9eb0a35 0xf1c2084a0586d2 0x1c52504c4c1140f) (w 0xf745034a0b8d2e 0x14c4cd4a078982 0xbd416b499b8016 0x148c4474a0d8552)) (q (w 0x284626689b6941f 0xb02509c2970d75 0xa5435d4a158556 0x1f2c3b14a178c96) (w 0x1d8e01980950e9e 0x142250cc7230e29 0xed422e4a1b8afe 0x1d263e98748943b))))) (q (q (q (q (w 0x287e2e385c910c1 0x1c62510c1510a41 0x2042511c3930b5a 0x26da512c2ab0552) (w 0x1a5436c4a27899e 0xe3438b4a29853e 0xdac16a4a2b8d2a 0x2542517c2b1145b)) (q (w 0x11f42644a318b8e 0x28d624585089467 0x27ca51bc5870b86 0x12b436a49f38ac2) (w 0x143a51cc405093e 0x7341754a3b87ce 0xac41be8334947b 0x29060e382e2947f))) (q (q (w 0x17842f285cb0795 0x1e7e3e9879e9487 0x194e329802f0ca9 0xd2c1a1811d1155) (w 0x22ae2e385ee8cab 0x1c6a522c4550771 0x8ac1a14a478b46 0x292e2c187049493)) (q (w 0x225e26188970065 0x1bfa526c58313e1 0x1c6a527c6150a4e 0x294e2be8a518d2e) (w 0x295600d852f01ad 0x33a52bc1810685 0x5fc0d14a598036 0x14408d808094b7)))) (q (q (q (w 0x185429786fe94bb 0x1e663ea879894bf 0xb52530c2290685 0x1e6a531c26704ca) (w 0x1ca4003479b8fa2 0x1b4c23e86d88e53 0x299636d85de88fb 0x1d1601487bb0e89)) (q (w 0xe14533c58f0e11 0x9cc13882d494d3 0x29b6128822e94d7 0xc23a4c7490065) (w 0xd12537c64f0ca2 0x86c1444a71829e 0x79e0f385fa94e7 0x29d60d383dd0bf9))) (q (q (w 0x22ba53bc01b01b1 0x115c25842f385e6 0x115c34c8634915f 0x29ee201860094f3) (w 0xd9a53ec4570aa9 0x4ac2bd8a7f805e 0x594180839e9503 0x6640ce822e9507)) (q (w 0x28762398a1c950b 0x296a131c23704c5 0xc8452a4a5b849a 0x297e1908a5e94ab) (w 0x1a543c65d1231 0x1cbc003472d8e5a 0x1cc639880068e5f 0xa2003c733000d))))))) (q (q (q (q (q (q (w 0x1d0401447338e86 0xa63a380288e83 0xca3a1c74f0065 0x1e4415d40338ea2) (w 0x137e3db84de8577 0x1de23a3c7d30eb9 0x1f4c3c1474f8fa6 0x1d5e3ea87568ea3)) (q (w 0x1e123aec7d50ee1 0x1f543d347718faa 0x1e0e3ea87c08ef3 0x1ce215dc7d50575) (w 0x1f443ac47398fa2 0x1d863e887608eb3 0x1cb23b9c7d10ee5 0x1f4426f472d8fa2))) (q (q (w 0x1e163e587aa89bf 0x1cca397c7cb0e5d 0x1f2c3a147338f96 0x1e463dd87ac8e87) (w 0xca398c7bb0e61 0x1e5439d40338f76 0x1e063ca87808e77 0x1dda3b2c7950ec9)) (q (w 0x1e5400347778f2a 0xa63ca8028800f 0x22b23cac18f1195 0x1e9e158836b05ee) (w 0x1eae0b283090745 0x1eb631a82510c79 0x274a3dbc4590771 0xc23ddc2ab05fe)))) (q (q (q (w 0x1f062a685730f5a 0x1f2e31a87ad0cb1 0x1b842f8850705b1 0x3f2283c5c7035e) (w 0x108430e47d1805a 0xb923e9c5fb0c02 0x15c43e047d58152 0xc2417b87d88f83)) (q (w 0x1f9c17c87d685ef 0x54c05a42f785ee 0x2a2e1e784309513 0x18d2546c153015d) (w 0x16ca547c6bf0d8a 0x12bc3548a91806a 0x130400984149527 0x2a5e1be8708952b))) (q (q (w 0x204254cc5c90bbd 0x53c07e4a9b9236 0x2a7e32e8624953b 0x2a8640e89af1035) (w 0x2a6c551c3710e11 0x26362e7898c9537 0x2ca552c4ab0815 0x18142fc4aa782a6)) (q (w 0x18f43d6822c9553 0x18d2555c039094e 0x29bc31b4aad94de 0x72c3004aaf8456) (w 0xa0414281829563 0x12fc25c874a9567 0x2ade1158654956b 0x2ae625084ab086d))))) (q (q (q (q (w 0x16ac55dc5ad0075 0x2afe10e8638957b 0x1eea560c2b105a9 0xbd43f347bb869e) (w 0xc143fd4ac38fca 0x1f92561cac305fa 0x142a3f2c30b0606 0x1da44424ac589aa)) (q (w 0x2b262e386e0958f 0x139a3d4c72d0f51 0x2b362b58acb8792 0x12441f780070f49) (w 0x1d863b0874c959f 0x922568c6470f29 0x2b1c07242498c8e 0x2b4e15586e0958f))) (q (q (w 0x1d0256ac36b1045 0x38c4504ad78eb2 0xa4c107824895b3 0x1d6a107c18f06a2) (w 0x16fa124c06b0e5e 0x172437040b98172 0x2214322873e95b7 0xa3c35c4add8bc2)) (q (w 0x2b7e2568404851f 0xb5a570c5cf0dc1 0xbfc1ce4ae386fa 0x12dc3a54ae5852e) (w 0x2ba62b084e895cf 0x20ea4a7c94f0665 0x1ae2575c86b0982 0x3844434aed852e)))) (q (q (q (w 0x1eaa070c4dd09b6 0x1e7c3cb4aef852e 0x78c0b781ba95e3 0x63416041bb83ca) (w 0x78e05182e4831b 0x16c2579c2970739 0x234447e84af02a6 0x12ec2de4af5941e)) (q (w 0x12cc2de4af78ac6 0x6b40d5888695f3 0x2bf626d86e095f7 0x28c28d4aff8baa) (w 0x1f1a581c5251603 0x1cb23e3c64d0052 0x15844db4b0589ba 0x134c3924b07899e))) (q (q (w 0x138c2f14b0989a2 0x1cfa271c2c50db6 0x2242585c56d0ad6 0x1a142fc4b0d8cbe) (w 0x2c462b38aca961f 0x2872589c6770e0d 0x6442f24b15894e 0x28560c88a14962f)) (q (w 0x2b762e4867715b9 0x2c662e486450c4d 0x2c6e32484bf0d69 0xb0a58ec013082d) (w 0x58c2df4b1f80ce 0x5741cf4b218ada 0x18da592c34f1647 0xf1c2f24b278442)))))) (q (q (q (q (q (w 0x2cae3a985bc9653 0xb5c5358761012d 0x13441df84e6965b 0x134c02f84e8877f) (w 0x2c2c1e484ec80bf 0x2cbe3a488850e7a 0x2cc6134827103bd 0x24fe1e3893f09cd)) (q (w 0xea599c3c709d5 0x14a449d4b358806 0x216a59bc0a31277 0xd3c541485b899a) (w 0x2cee3dd87f69673 0xefa59ec1810459 0x1d34396873d1616 0x1ca21dfc749110a))) (q (q (w 0x26f259fc4d109a6 0x17343954b418b12 0x2d0e1fd86008e57 0x1ca25a2c60511f9) (w 0xf241e1873d00ba 0x2c2c59f84e909ce 0x10425a3c749110a 0x18c0604b4987ba)) (q (w 0x2d3659d880c9697 0x1422595c58d1655 0x166c4764b4f8932 0x2d462958b0091db) (w 0x2852311c623042d 0x1db40734a15860a 0x1364023850a96a7 0x2d5e25b85c296ab)))) (q (q (q (w 0x2d6601f84d90a15 0x143c284804b0129 0x2b5e56b806a96b7 0x10525aec7330f71) (w 0x39a5afc4b707c6 0x13225b0c137008e 0x1dc0964b6388e2 0x2b8e1588ae296cb)) (q (w 0x28fa147c66d051d 0xd544b44b6796c2 0x11ac58b49698556 0x2dae0c88adc96d3) (w 0x1fa5b6c1af1581 0x18025b7c11b00a2 0x119c2df4b71839e 0x53c2ad4b738b86))) (q (q (w 0x2dae33a8b6a96eb 0x170a5bbc0df0a89 0x2de626089d5021e 0x277a5bbc56516ed) (w 0x19c4d44b7b87ba 0x2dd42aa4b7d8ada 0xecc20c83d496eb 0x2e0654e855a96ff)) (q (w 0x2b925c1c0410671 0x149c4474ae5869e 0x2e1e2668508970b 0x14225c4c4bb0821) (w 0xfc04b4b8b89ae 0x58c08985be971b 0x2e461ef8b8a971f 0x139a2eac5d50e59))))) (q (q (q (q (w 0x11b435a4b93899e 0x5940354b95897e 0xdb41b78886972f 0x2e6e39c87409733) (w 0x2e761da847307a9 0x2e7e2e981ab0bdd 0x104a5d0c5291601 0x5941d04ba383ba)) (q (w 0x1b6c2844ba58612 0x2ea61f38ba78bda 0x1c1a5d5c0290f69 0x19b43834bad8cbe) (w 0xf9c41b4baf86fe 0x2ece0c889fa9763 0x2ed61db84a50809 0x2ede442872b0dc1))) (q (q (w 0x2ee607180df00d5 0x2eee0b88239042d 0x133c2a24bbd8666 0x165e2cb8704977f) (w 0x17ea5e0c4d70e51 0x173c4534bc38d0a 0x2f1600d8434914f 0x2f1e16b826f05b1)) (q (w 0x2f2624b81411109 0x1c6a5e5c14b0159 0x1b825e6c5ab0d42 0x227a5e7c5cd055a) (w 0x11d4018489f8316 0x155c5e8c55d0256 0x2f5623083ca97a7 0xb025ebc38b0685)))) (q (q (q (w 0x8525ecc5e10dba 0xd2a135c26b02ea 0xd9a5edc345049e 0x102a5eec34b049e) (w 0xfac4434bdf8766 0x183c21c4be187d2 0xb4015865697c7 0x2f9e0c9899e97cb)) (q (w 0xe525f4c14902cd 0x129c2ad4beb829a 0x2fbe26689ba97db 0x2fc61e483c31141) (w 0x246a5f9c6970e2d 0x1b6c2754bf58b26 0x2fe614b81de97ef 0x2fee2e585cd0e49))) (q (q (w 0x2c243b7c76f0329 0x2ffe0c885e097fb 0x1712600c191133d 0x1a145a24c0382c2) (w 0x301e26a86e0980b 0x18da604c37705a9 0x29ac3834c0b8452 0xd5c16043838706)) (q (w 0x16343824c0d8326 0x146a608c66b181f 0x4444d44c138a52 0x42c4d44c15822a) (w 0x43e60a839f021e 0x4361d0810d0739 0x299a60bc30712a5 0xdbc59243818702)))))))) (q (q (q (q (q (q (q (w 0x2c962be871a94cf 0x155260cc5250159 0x24c2854c1b8b52 0x307e1d48444983b) (w 0x392610c7330f25 0x4fc3844c238082 0x1d221c2c38505ae 0x7443004c258cea)) (q (w 0x230e32f88c2984f 0xf8e2cd83e30a11 0xb5a2cdc359163d 0xaa417783750126) (w 0x30a61178348963f 0x30ae114838d0695 0x18da616c2870731 0x125c2f64c2f84fa))) (q (q (w 0x2e6e5cd80149863 0x260a619c2290695 0x17ea4c1c2a905de 0x2fa428d4c358c0e) (w 0x1a1c3914c3781a2 0x30ee0b1839e9873 0x1a343914c3d86b2 0x17fa61fc7190e36)) (q (w 0x25d41604c41838a 0xd5c0c6497586ae 0xaa4177892a831b 0xf0c273492b86ee) (w 0xf1c5fb89509887 0x171424684c297ef 0x311e0b782d4988b 0x312615a84d30dc1)))) (q (q (q (w 0x6da625c2650739 0x5bc160489d913a 0x9bc6254c4d82ee 0x313e15786e09897) (w 0x1c6a628c28303a5 0x1afc38c4c538716 0x9e41524c558e36 0x315e1708520854b)) (q (w 0x316609981350e11 0x316e34e85a70e35 0x155462ec4af0c69 0x31862b6873c98bf) (w 0x318e22b86890c69 0x319626a857f0a15 0x1c22633c36905c9 0xe2c38b4c698b26))) (q (q (w 0x319e0428c6698d7 0x2482636c59b0e79 0x12cc2194921810a 0xef42e585e298df) (w 0x31ce337870698e3 0x6444e186dd1199 0x74c1428c2e98eb 0x31de3438716985f)) (q (w 0x77a63cc0ab05d5 0x148263dc293031e 0x146a63ec5a5080e 0x135450d4c7f8b4a) (w 0xd5c0c982c69903 0x32160a580ae9907 0xb92605c69b1815 0x19463a4c878156))))) (q (q (q (q (w 0x322604680ba98eb 0x322e0c582ad0589 0x178439682470e81 0xb1c36e82af182a) (w 0x64464583c3058a 0x2282646c4cd09d6 0x32460c78c8f830e 0x22c28581350175)) (q (w 0x6b459885ee9927 0x77c120873e992b 0x323a64bcafb110a 0x325a647c8cb0f2a) (w 0x171c6488c8f192a 0xf241e1889e992f 0x32662c485bc913f 0x278264dc6970c01))) (q (q (w 0x8cc12f4c9d85ea 0x328632d8600993f 0x80a651c11d01f9 0x11cc22d4ca58516) (w 0x32a629680d0994f 0xd1a655c5930e09 0x2e2a656c12b023e 0xa543a54b8b874e)) (q (w 0x32c6093807e995f 0x32ce15482ef05a9 0x1db265ac2a91591 0x155a223c4470f0a) (w 0xacc396478597da 0xfd40074bed9892 0x20cc5168820996f 0x32ee2db839e9973)))) (q (q (q (w 0x181c65ec1c50bf5 0x4e40848ac6997f 0x225a084c54b0a86 0x2cac2de813904e6) (w 0xf241e38bbf0e12 0x4e62c18a4b09ce 0x2c12563c2b70dc1 0x12641f74b0589b6)) (q (w 0x33062c487050a12 0xc23e7c7350f9d 0x18ea661c35d06be 0x31441724cc58456) (w 0x19043124cc785ce 0x332e1db86349993 0x333621b8bdf0871 0x333e2f186dd0589))) (q (q (w 0x270a668c4c30b85 0x13c05a49c3860a 0x156a669c0d901ae 0x2eac2614cd581f6) (w 0x335e07d83489757 0x7d617581f505c9 0xe8a66cc2410739 0x11642aa4cdb852e)) (q (w 0x123424d86b499bb 0x1ef601487bc99bf 0x33861bc867b0e0d 0xd2a5a7c49b169d) (w 0xa446574ce38302 0x339609e850a995f 0x183447e4ce78e12 0x33ae292851a99d3)))))) (q (q (q (q (q (w 0x101a676c16f0bc1 0x160c48d4cef876e 0x33ce32f89b899e3 0x1cf267ac5c713ad) (w 0x6940c14cf78c96 0x33ee1bd870899f3 0x16345ab4cfd8b1e 0x8fe11f829896af)) (q (w 0x33fe23784690b89 0x340612082470745 0x1422681c37b1205 0x29942734d0587ba) (w 0xbce15482f294cb 0x3182683c5c70bbd 0x1a3449c4c618e4a 0x342632086b49273))) (q (q (w 0x1f3c3414d0b8982 0x33b62e68cec8d07 0x234686c2a905b1 0xe8c13382989a1f) (w 0x154c1a24d11873e 0x26461b589909a27 0x18da68ac1bf05c5 0x15c1664d178456)) (q (w 0x30841ad4d1989da 0x346e0bf819e9843 0xb9a68ec58d121d 0xb8a68fc0a30626) (w 0x5744bc4d218716 0x278617789e092f3 0xb8a691c37d1581 0x2d0442c4a05940a)))) (q (q (q (w 0x32125a0c84d10f6 0x250401d4c8580a6 0x2f2e0298bca9283 0x2cf2677c4a519dd) (w 0xea45ea4b3d84fa 0x32fe3488cbe97ab 0x2aaa4cac5cf1329 0xeb45674aab895e)) (q (w 0x63617f818c959f 0x2fb2664c5c91991 0xb42bb4bed8dba 0x191c5f345758aea) (w 0x2f9e0ed8b4c8aef 0xea692c0ab0a35 0x12b428c4d27850a 0x16ac38c871b0dde))) (q (q (w 0x34ae1c8803a9a53 0x5444644d2d8726 0x34c659c87e09a5f 0x34ce372880d0a56) (w 0x20346998b011a61 0xf62699c5ab0dca 0x34d621a843708f2 0x2554005883f0816)) (q (w 0x1bd418d801d151a 0xb8c17583190dee 0x213442c84cd10ce 0x142a37bc57d0dc6) (w 0x297c41f4d37916a 0x2ecc4ad87f71a73 0x20fc52f87e09a77 0x27744b88b390fee))))) (q (q (q (q (w 0x190432e838b1066 0x34ec3f04d3d86d2 0x146269fc36905e6 0x350e2d58d4187ee) (w 0x20ca6a2c2870d49 0x1584267838d1342 0x168c0aa885f0076 0x350c6a287150afa)) (q (w 0x21644b8883f0a4e 0x213469e88211a7e 0x1974372880d0dc6 0x21cc437864110ce) (w 0x34f639387e09343 0x217c26785611a76 0x1fda69dc7190b46 0x2fbc3f08a5f13ba))) (q (q (w 0x350e1a788329a7f 0xf9c69fcd3f107d 0x1bdc26688210a12 0x1a941428d3b10b2) (w 0x1c5c38c857d095e 0x213443786411342 0x21cc372880d0dc6 0x133465a49a190ce)) (q (w 0x14740428982996b 0xf1c260841107ba 0x1f842958a5f107e 0x1c5a69dc36b1672) (w 0x35261c68d478d3e 0x34a638c8d291575 0x352e2d5869d0e29 0xe3c69dcd3b1065)))) (q (q (q (w 0x1b8c4268d290076 0x34ea6a6c6e5101a 0x21646a58d4d1a92 0x2134372880d196a) (w 0x35246a14d3b8dc6 0x35361c78d429a93 0x20346a48d290076 0x274a6a4cd4b0dca)) (q (w 0x352469d87f705e2 0x21341548cb510b2 0xbc6372880d0dc6 0x34b438b869f1a51) (w 0xe446a349d39a96 0x351e0d388aa9a77 0x1c6432d869d0dee 0xbc441089d30e2e))) (q (q (w 0x35264d0886710e6 0xe2c6a7c7bb1065 0x1b9440687f71a92 0x21cc4d082f11042) (w 0x272469c4d4990ce 0x1c5459c857d0fc2 0xe2c01d88330d3a 0x1b8c42683690726)) (q (w 0x274c42c86e5101a 0x54c69349d39a76 0x1c6417182e50d3a 0x352418c89d30e2e) (w 0x21cc4d082f11042 0x82c31e42f190ce 0x15844a7833310de 0x169c25384cd10be))))))) (q (q (q (q (q (q (w 0xaac38a88590afa 0x20cc349834f1a66 0xe4c1c8838b0076 0x1b9440686e3109a) (w 0x254c3f049a186d2 0x28a45198a5f12a7 0x18fc4ee87f70c22 0xe5401c827f0c6e)) (q (w 0x55434382a905de 0x272469f49d3923e 0x129c42c86350c7e 0x2034371884d1a96) (w 0x274a699c57d0dca 0x554699803b1456 0x1b8c426891f0d0e 0x268441086e5101a))) (q (q (w 0x1584267894e923f 0x269442c85a310be 0xaa41b48a2b1066 0x32d442c494f8afa) (w 0x5544a7803b0b56 0x14ac4a9494f8b8e 0xbbc65a88590a36 0xa1c349803b02a2)) (q (w 0x247c437894f0e2a 0x208415486e3109a 0x247e372880d1342 0x1c542d589a510b1) (w 0x20cc1c6803b0d26 0x353415485c7069e 0x21344d08821123e 0x247e372880d0dc6)))) (q (q (q (w 0x253e1a683451a85 0xc641a5818103a5 0x208441986f705ca 0x1b9440682a90556) (w 0x1bde01d814f02a6 0x14bc16082ed01a5 0x1f8402b8067113e 0x1c9c4d489b500be)) (q (w 0x272441f894f0dee 0x53c266885f0ac2 0x21640a981490b52 0x1a542be8d290076) (w 0x247c38b8719095e 0x2034371884d05e2 0xd9a178c8670dca 0x8a432a46f7824e))) (q (q (w 0x48400d80d48cab 0x208248fc16702d2 0x1b9440682e5196a 0x25724a7c6e3109a) (w 0xb8a4a9c0650602 0x26fc4a7495d8386 0x15f4371884d10b2 0x1954570886e929f)) (q (w 0x208415489831066 0x21469e84cf03c6 0x20824d0c4cf0ac2 0x133c4d082e51396) (w 0x168c2d6803b10be 0x1c44386894f0b56 0x1b9440686e3109a 0x14224a7c6f10b8e))))) (q (q (q (q (w 0x27ac42c49a1899e 0xda417789a11397 0x15fc4e549a18552 0x26c438d83691342) (w 0xf742e382a905de 0x15845808d3c9343 0x286c42c49cb899e 0xf744d088211396)) (q (w 0x2be421749a1899e 0x20fc4da83bb1397 0x146442c857f1392 0x1b8c42685611342) (w 0x15ea4d0c6e5101a 0x15742aa811f08fe 0xf9c50449d386c6 0x127423884ca93d7))) (q (q (w 0x47c23d857a9437 0x2b8650d855d0aaa 0x1fdc14b82ff03c9 0x1f84033889f0036) (w 0x1c9c4d489b500be 0x26a642c84cd0022 0x2be61c682250685 0x14c01d80fd001e)) (q (w 0x26a428d83f30296 0x18d44f1886e9353 0x15ec24189a9095a 0x15542af8a81023e) (w 0x219c406884d0aba 0x9fc01d49a987ba 0x32d638d863702a2 0x20843f0836b1505)))) (q (q (q (w 0x20cc05580a1069e 0x1a7c3198cad0076 0xac32c8cb50e1e 0x1b8c23a857b08ba) (w 0x146c38e86e5101a 0xac07e46338dde 0x1c6c65a838d0cb2 0xec029845d0d3e)) (q (w 0xd9c57c4cad8296 0x32b4016802f01fa 0x52c029803b001e 0x102c28d86330aae) (w 0x10e44d484a5076e 0x2b844e986e5085e 0x1bbc43989a110be 0x1c74433894f0dda))) (q (q (w 0x228a319c6e305e2 0x1462451c4d10316 0x13044f588591692 0x253c319883f078e) (w 0xbc438e86ef10e6 0xbc63718867109a 0x18ce38c8d2f0e29 0x15ea4a7c05301f9)) (q (w 0xedc20549a18056 0x47c07e49a9885e 0xe524f5c55d0aaa 0xbfc3f34af982a2) (w 0x6443f44b4985de 0x32d623a845c995b 0x34a63fe82b10ff5 0x19f2699c1cb0305)))))) (q (q (q (q (q (w 0x1c142a18273092a 0xf9c4ca44958e12 0x34f612c83429a73 0x203269fc3670685) (w 0x12ac47c4d438dca 0x35260aa85fb0bf2 0x1526a6c1cf0bf5 0x33ba6a8c0a701ee)) (q (w 0x5541724d538a4e 0x28f40074d5582a6 0xc645204d5781ee 0x356e0a880549ab3) (w 0x25fa053c0a7001d 0x1a4c38a497f899a 0x357e03b80549abb 0x15242a1813b1845))) (q (q (w 0x12f41e284108277 0x6bc0d98194897b 0x1ea610987a89847 0x34a6b0c14d0aad) (w 0xd226b1c073013a 0x13c42ab4d6581e6 0x35860aa8d609acf 0x4e24a7c14b129d)) (q (w 0x292c2b084cf0cca 0x35a6351871a8273 0xe4202800b015d 0x2a41754d6b806a) (w 0x17406e804c9adb 0x17ea026c73f0e52 0x1154117405d8c16 0xedc22d40dd801a)))) (q (q (q (w 0x9fc1164d6f894a 0x35ce3438aac9ae3 0xdac6bac2fb13f1 0x18d4140822c9aef) (w 0x15c42ad422d8c76 0x29c60aa8a709af3 0x15546bdc11f129d 0x12a46bec55d11b6)) (q (w 0x17f469785fa9aff 0x14a40564d2f85ce 0x34aa6c0c5190a42 0x1c5c38a890102aa) (w 0x10bc297801c9a57 0x2eaa6c1c6090866 0xd926c2c5bd171e 0xddc43a4d878256))) (q (q (w 0x1c5c69382ea9b13 0x1cfc156818c9b17 0x16a401d4d8d8e52 0x31c1754d8f8b4e) (w 0x15c401840c785c6 0xc5c4e84d918ae6 0x17e41fc88f893a3 0x17fa6c9c68d1272)) (q (w 0x91c1604d9587f2 0x1d026cbc1931196 0xb142f1811108da 0x3cc0184d998582) (w 0xd0c1a282231b37 0x134426988889b3b 0x1a24345803a9b3f 0x3686257803a8d13))))) (q (q (q (q (w 0x368e38b87190502 0x33626d2c21f0685 0x23bc33e4cd9848e 0xc5c5464da78e0e) (w 0xe2c690871b05d6 0x36ae0e683989b53 0x1c5a6d6c3771029 0x89c01d4daf8d46)) (q (w 0x17ec56f85fc844f 0x26ce2b089b295bf 0x36c618682fb0fb1 0x155407984510061) (w 0x133c5744db38aae 0x1b34362825e95d3 0x36de349803a9b6b 0x30926dcca2b0e2e))) (q (q (w 0xa7c36a4c258cee 0x67c1664dbb8d16 0x33c08c8166833f 0x33c09181669b7b) (w 0x2af42904dbf859a 0x370e351803a9b83 0xe441714dc58d42 0x73c4a04dc7839e)) (q (w 0x4c0f04dc98bf6 0x4c05e4dcb861e 0xc444ae40bd861e 0x36de34a8db69b9b) (w 0x2ad26e7c7230e31 0xfc04c4dd186a6 0xec3508a7a8133 0xc445204dd3839a)))) (q (q (q (w 0x375e22c822c9bab 0x16b405585f70a41 0x1dce3b987409bb3 0x376e34786910075) (w 0x377634d86990075 0x2d2a6efc0a90a41 0x55445e415f82be 0x9e436b48bd895e)) (q (w 0x148c2508a8a9697 0x10043004a8b941e 0x378e3d187409bc3 0xea6f2cddb0c01) (w 0x100c6f3c3870712 0x31e61c98c789bd3 0x35b46e28de1001d 0x16ac01d4deb98f2))) (q (q (w 0x2ac6e24ded9bbe 0x37c6200800e9bdf 0x365261ac68d1869 0x2941754d958d42) (w 0xff46e040a58726 0x16b46f64dc18076 0x18346ca4ded9bbe 0xba60e182e89be7)) (q (w 0x1c926fac3930075 0x70c1754df78316 0x37ee2918d409bf3 0x37f64808d2d0e31) (w 0x3c6e082e10c01 0xe4c3878dd3166a 0x37c42904dd38722 0x374c38d8def147a))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c2fb8d6c9ba7 0xe4c59a45f79bbe 0x17de6ef85f70722 0x17de2fb8dd31bf9) (w 0x17dc2d585ad1b85 0x145c5584d2b9a56 0x2aec0e782eb1bd6 0x16ac69587110e1a)) (q (w 0x21ca2fbc5f71a57 0x8ba54ac7e1152a 0x53c1a58a71049e 0x35b604d8328849f) (w 0x2bca6e9cabd141d 0x37c56c4af38616 0x58c0b28b9a95b3 0x100c050803a9737))) (q (q (w 0x263a6f5c5190a36 0x1a5c47e4def852e 0x38e0718ace9bfb 0x156a567c2b90dc1) (w 0x139a6ffc785143a 0x233402f84ed1146 0x17ba451c3c71302 0x380e0d68e018ce6)) (q (w 0x56c2df813f017d 0x64417f81e082b7 0x52c02980b483c3 0x381e14183989c0b) (w 0x38260a8814b0695 0x29bc705ccc31ac9 0x2ab2706c6370c9e 0x21ba707c03108a2)))) (q (q (q (w 0x1c52708c87312fa 0x1c8c2d385550952 0x385615488ac9c27 0x155270bc2a905a9) (w 0x384c37185a706c6 0x21544be88529c27 0x60c0e68e069c33 0x38762e485e29c37)) (q (w 0x386e70d817d0c01 0xdc0c181bf1c0d 0x387c0cc86e89c3f 0x12bc1a08e1b0c32) (w 0x386e01b85550ab6 0x386a70fc9fb10dd 0x341b183d70832 0x33147084e1b9c26))) (q (q (w 0x215a711c3bb1c43 0x2ecc3fb4e258b12 0x389e439886f101a 0x60a714c60d0dce) (w 0x18640cb825f03e6 0x3cc01884571c52 0x388c006844907aa 0x386c3c28341067a)) (q (w 0x21bc4c6886683e7 0x386e0c181a710f6 0xd0470d86e50349 0x21ba70dccc50ab6) (w 0x386a4bdc87312f6 0xf5c01786090c2a 0x384c00683d906c6 0xf9c41e4e1383e6))))) (q (q (q (q (w 0x2a1c4334e1b90c6 0x2152711c85910de 0x2142714c8750b12 0x162442c4e2b8b12) (w 0x271c4064e2d90f6 0x21ca4e3c8670fee 0x384a711c83f1c46 0x279a0f9c1f30dc6)) (q (w 0x6142f14e138546 0x384a718c1831c5f 0xeec7184e33895e 0x184c50f81d70682) (w 0x225422483d50c0a 0xe4006838b1126 0x287c2f141d78f0a 0x21bc63988668f0b))) (q (q (w 0x181443d83691c63 0x1554224845707aa 0x38d60f981d7001a 0x38de43d857d1359) (w 0x75e71a81f303ae 0x3f41cb85a70ab1 0x241ec8363005a 0x75c01c8037001a)) (q (w 0x2124266885483e7 0x38e62e785ee9c6b 0x35406b81210101 0x35600683d48103) (w 0x1fda090c6051c21 0x1c8c50f861313b6 0x1b8c40687150242 0x112425480d50dce)))) (q (q (q (w 0xeec2d388950aaa 0x2d3441940d583e6 0x7ce08d80fc8243 0x35401b8039072d) (w 0x5342ac40d583ae 0x287c71741d782aa 0xa1c13f86369c5f 0x38a43328e2a9c77)) (q (w 0x1e12714c7090e0e 0x25f443a47859152 0x21d6384887190e2 0x38ae437864110e5) (w 0x15f471ec70910f5 0x39061c7803a9c7f 0x8940c14e43871a 0x106455887849c8b))) (q (q (w 0x37fc07e802d07aa 0xd400680090776 0x38ec13f8283050e 0x9e414389e68f0b) (w 0x35843c2803a93cf 0xe3471b478581aa 0x28742aa8d610076 0xec71d878501aa)) (q (w 0xf5a06ac0d51ac2 0xd923c2c4190766 0x1b5a1b2c02d005e 0x11e41ed4e4788f2) (w 0x2c3e84e49884a 0x1c7a3e8c3d707b6 0x392436b860f0e22 0xd43e88279050e)))))) (q (q (q (q (q (w 0x392e1dd8e108fa3 0x392a028c05103e5 0xd8c2ad85550fa2 0x1f46449803a83e7) (w 0xd8c0eb839706c6 0xbbc40f41f383e6 0x38fc2aa4e4d8606 0xd8c1b4838d1c9f)) (q (w 0x75c3e841f383e6 0xda47274e5186c6 0x7ce0f98e5106c6 0x31d2727c60b184d) (w 0x68412f4c7585fe 0x6841b0825e9ca3 0x1c5450c86cd0c26 0x3c401886e70dc6))) (q (q (w 0xe41ea800f0466 0x287423984a9076a 0x7cc6ff80d50aaa 0x109423c84c89ca7) (w 0x9e436b8e4a9cab 0x1c4c3888e550076 0x37fc0a68e530b4e 0x395e33788669ca7)) (q (w 0x14c0574e5990de 0x39761d984049cb7 0x397e01c8a1d0aa9 0x395436b86e30e3d) (w 0xe5c13c82870072 0x39860f98d611ca6 0x21d62be83bb10e9 0x21d2731c4191cb9)))) (q (q (q (w 0xda41cb8e5f1cc2 0x3a43ace531ac2 0x32b43fe4e5387fa 0xed40074cad969a) (w 0x39861c58e369cbf 0x185a3e8c38d0fa1 0x3954371871f0dae 0x3c1d983cf0c02)) (q (w 0x30b4703803904f2 0x358473087d10732 0x37fc07d8e5f0aaa 0x7ce0f9887501aa) (w 0x3623e8c0390729 0x273243ac0d105ba 0x129c66a49cd8556 0x397c2aa4c2d8076))) (q (q (w 0xa1c31a4e079162 0x398671d81f29cbf 0x7cc6b088950075 0x39846b083971cc2) (w 0x29f653e803a9ccb 0x399e1438883001d 0x15547338da10c69 0x3541b181d719aa)) (q (w 0x3a0ebce6503e6 0x7cc73288b119ba 0x22c40074e6781aa 0x39ae2d3803a9cd3) (w 0x2e742ad83410c75 0x39b41e7800e9cdb 0x398461681f301aa 0x75c6b08e651cce))))) (q (q (q (q (w 0x47c0a680fc81ab 0x287c36b897a83af 0x23e401d860104f2 0x55438887130b4e) (w 0x7ce00581d70aba 0x398642689b510b1 0x2c732c1d70ab9 0x354733c363128a)) (q (w 0xda41dd81f31c7e 0x2514724878506c6 0x28742ae41f381aa 0x1fda736c037029a) (w 0x20844338e6f8f4e 0x13e40f94e719066 0xa1c5a541f381aa 0x279e4f383969697))) (q (q (w 0x20844338b6d0fed 0x1540074b6d9066 0x35427c8e669ce7 0x34555803a9ccf) (w 0x1c4c3e04e75928a 0x397c0aa8e75072e 0x7cc06a8e670a9a 0xdc24f89e683e7)) (q (w 0x133442c49e7880e 0x2d3441a4e5f909a 0x2c22c8e649ccf 0x18d425786a89ccb) (w 0x251406a4e758a9a 0x39e62d185189cef 0x22be2d3869d115d 0x39de06a84f91ced)))) (q (q (q (w 0x2084179c2f30fc1 0x1c5273dc859101a 0x39f62d18e791192 0xf52736c1551cd9) (w 0x1a4c2584e7f8c26 0xe341c7803b0b4e 0xed41d98e491c6e 0x38de4e981f31cee)) (q (w 0x35671b84f901a9 0x368271bc38d1cd5 0x220c1a0855d02aa 0x36861da863b1c76) (w 0x36841dd80d51c21 0x30a206ac1f31cee 0x9e412f41f3870e 0x183c1ea4c2984fe))) (q (q (w 0x11fc27c83d89b43 0x218c337886a9cd7 0x199432f88609cef 0x34c44064e779cee) (w 0x64470e4e819066 0x21bc70ec7f7101a 0x181430383d70dce 0xf9c4844e838776)) (q (w 0x69c41f886710b2 0xa7c743c2891d0b 0xec11886951d13 0x155407e85a30012) (w 0x11fc6bc88931836 0xf5c30d802d005e 0x3547418b9d07aa 0x61c1f48c609d17))))))) (q (q (q (q (q (q (w 0x178c48489b5031e 0x213443387f710b2 0x253c01e82eb034e 0x156c016845f01fa) (w 0x25141ec83631836 0x117e50f83bb0dce 0x276e3fb89db1019 0x184c50f83bb08be)) (q (w 0x3a2c21484191cf2 0x2db222fc0d51d06 0x1fdc41082fd06d6 0x3a0c5b6c83310ee) (w 0x117e745845f0c26 0x20b260dc1911019 0xdc4419482d86e2 0xf5423f855498c3))) (q (q (w 0x1b9c0904e83973a 0x3a0c4e986131d17 0x3a3e07b803a9d1b 0x20c43fa87bb1015) (w 0x20cc1be88208feb 0x3a4e72c87049d23 0x3a5617d8e4d0ff5 0x20b63828e571059)) (q (w 0x181c7494e578e12 0x15f41eb887b1d16 0x16cc01c8e329d2f 0xbc4a7814f0a3a) (w 0xf641b1855b005a 0x20b471e4e33928a 0x184c7458e32905b 0x3a5c2148419084a)))) (q (q (q (w 0xbaa22fce8d08be 0x53c0284e33839e 0xd43558e129d1b 0x2e7454746ab806e) (w 0x34a274bc60517e6 0xdac4104a25944a 0x219c4aa883e9a53 0x2e7431a4e9990b2)) (q (w 0x5a274dc45f0d0e 0xac0968b3d018e 0x383c10e803a818f 0x1b9c27f8361018e) (w 0x2a3c31b83630aa6 0x1a1c62a87170b52 0x31e06a845f112a 0x2db274ecb27001d))) (q (q (w 0x117c74b8e9b0c26 0x3152063c0c701aa 0x39ac0634e9781aa 0x186c3428634818f) (w 0x3a342ad4e9b973a 0x264c41a4e8d8aaa 0x20d274fcb4d1052 0xa22750cb4d0e0a)) (q (w 0x35b40074ea3853a 0x2db46b6c2eb05c6 0xd8c11386e7185e 0x1a2431a863708ae) (w 0x3dc74e8030985f 0x3a747094ea581da 0x3a942ab815300aa 0x3a9e5ba8451006a))))) (q (q (q (q (w 0x106421485191d3d 0x3a7c2be8ea09d3f 0x1b9c27f8ea70cb6 0x18146178b7506c6) (w 0x117c06a8e9b084a 0x2411640c7818e 0x11cc741855b153a 0x39fc309802d005e)) (q (w 0x31e735845f018e 0x204222fc2270c6d 0x1c8c38b4c2f86ee 0x3a7e2548a1c9d37) (w 0x21c64388e770e09 0x3a8638d8e9f0aa9 0x1802753c0c71c95 0x396a754c6a3038a))) (q (q (w 0x70c17182eb062e 0x89c1164e5b8076 0xd8c017863b16ea 0x8b653c894507b2) (w 0x3a9c06386191d16 0x1a6c0a7803a9d57 0xf5474186351af2 0x183453c822d173a)) (q (w 0x31c06a8dce845b 0x3ab645588669af3 0x3abe34f821d0c6d 0x3ac601a86a91d49) (w 0x21ea759c1671951 0x20cc42c88211252 0x3ade06a8e5b1d6b 0x264a75cc1970305)))) (q (q (q (w 0x2164433887b0cca 0x3ac475b4ebb90e6 0x14642aa855708ae 0x274c1e98d791cd6) (w 0x8b430b84190852 0x35e60638ea71d56 0x3a6d1c7231b45 0x1a7c55f4e6b88be)) (q (w 0xec34f8e9a9d63 0x106406a88af0b52 0x3aac1168617084a 0x10966bc80c71d4e) (w 0x196c457c70510f5 0x16842be800f08be 0x3ade7538d79084a 0x3af64158a971031))) (q (q (w 0x199440e8a97105d 0x22bc43d8ebf9d7a 0x14742be8eb70152 0x10642148d79084a) (w 0x3a9c755822d0c2e 0x115c31a4eb7818e 0x109475b8a930b66 0x3a9c755822d1af2)) (q (w 0x169475d4a93818e 0x8b46bc84251526 0x31e75380c71d56 0x8b617a83070fb1) (w 0x18ea212c27d0c01 0x3a3ecc6350502 0x2ac40074a93809e 0x139a753c03b1af3)))))) (q (q (q (q (q (w 0x204a755c4eb0226 0xdac40e4eb786d6 0x1dce3b981949d77 0xea760c0f1001d) (w 0x3b0e76080311d5e 0x33a762c1c905d5 0x3abc0184ec78646 0x3a5e2d48e969d93)) (q (w 0xcdc19a826d042d 0xcde66d87f0866b 0x336e35c82410d69 0x3b2e00f832503fd) (w 0x155c2ad85a71439 0x317622b8c5c9d9b 0x317a767c2270305 0x3afc3824c5f88ae))) (q (q (w 0x216e42d884e9d7f 0x21e22acc14b0ab1 0x54c2ac48799c4a 0x2b5656a88348ab3) (w 0x2022712c053001d 0xbaa768c82f1676 0x2212061c2e30186 0x280441f4ed3827a)) (q (w 0x2806433885910e6 0x2d3276ac66513fd 0x185476bc8330dca 0x31c37180c707ae) (w 0x3b6637183d6818f 0x1e9c4114edb8c12 0x1fe641a88690ff2 0x21a63ec8c5f13d1)))) (q (q (q (w 0x37fc50e803700a1 0x199467a49e99d1a 0x21cc3fb88211dbb 0xe45484edf90ce) (w 0x18d43ec86a89523 0x3b8e3438e0e9dc3 0x3a722ce450075 0x33541dd8e219c42)) (q (w 0x1f82772c0c706c6 0x2134410885917de 0xb2c1648dbf17df 0xec72281c9016a) (w 0x15542f181850afa 0x39e401d82250686 0x10ac3c288931d2e 0x3b940078cc5143e))) (q (q (w 0xd8c1dd8cd507ae 0x39123c2c0d5018e 0x1b5a6dfc03b0392 0xec7228ab304ee) (w 0x384c25789d29d2f 0x1aac38f8e970072 0x19bc4c946ab998a 0xbc71786aa9327)) (q (w 0x33541ec800f198a 0x27c443346ab8776 0x184c3c286aa9c5f 0x39241eb83631dca) (w 0x172443746ab818e 0x1aac3028e208f0b 0x31c1b18cd50776 0x20fa355c6e507ae))))) (q (q (q (q (w 0x219c42c886f1a72 0x10a41eb4d3990f6 0x1872214c9450d56 0x1b9c21446ab9c26) (w 0x3886115834a8853 0x2072724c3771031 0x197c43d4d899b12 0x30044374e9790e6)) (q (w 0x1fda600c7f7101a 0x7b41444c1b9836 0x169c55986a49dcb 0xea773c7190e2e) (w 0x1802722ce450396 0x363a774c4ab095e 0x1a342d18e631af2 0x18145ce8cd51126))) (q (q (w 0x206c0c88c9c9af3 0x1fce43688070fe6 0x201e44284d91781 0x1a3c01c84790d55) (w 0xf5401781a51c8a 0x181c66a8d79001e 0x3a0c5ce8b750852 0xf560638e4b0c0a)) (q (w 0xd8c0a984ff00a9 0x3c07d8cd5185a 0xf540638c0b1cd2 0x21b666a800e8d57) (w 0x2f0601d80f90695 0x29e460586ab0456 0xf5606380d507aa 0x366a355c3771035)))) (q (q (q (w 0x35e62aa855708e6 0x366e2be8e9310f5 0x381c731cb1510d9 0xeec4e34e69818e) (w 0xa22775c3d50852 0x1a5411281bd053e 0x184c5ce88930076 0x3b3407c8e4b1dd6)) (q (w 0x2e7673480c701aa 0x6fc17181fb0305 0x3b3650f89da83f7 0x10a41dd8e830c26) (w 0x3b32741ce4b07aa 0x3bae21483d50776 0x156c776c0f306cd 0x10a40638e83162a))) (q (q (w 0x392c7758e7f005e 0xec2d08d389cff 0x184c73f8343044a 0x2e7473480d51dd6) (w 0x2c545ba8e4b07aa 0xa221eac0c71d06 0x2acc01d4b9d837a 0x22c412c800f156e)) (q (w 0x155422b80d50686 0x36cc111855701f2 0x30b269cc3d5018e 0x39a62d480fb1856) (w 0x18ea73fc15300a9 0x30b2741c55b067e 0xc4093800f1cfe 0x38841a582230452)))))))) (q (q (q (q (q (q (q (w 0x21b273fce830aa6 0x31c06a886d9a26 0x31c06a8a491a72 0x11cc73f4d1387aa) (w 0x35469c8d131d06 0x21b21eac3d5018e 0x21b606a80c71492 0x21b42aa84731b39)) (q (w 0x3b62436c0c701aa 0x1b8c1b14d138c1e 0x31c74183d506c7 0x287c4bd486d90da) (w 0xec25584af0c02 0x398c52b8343044a 0x2c545ba83bb1a26 0x381c6d28d789a27))) (q (q (w 0xf5406380d51a26 0x29fc6d04d1390da 0x344c58a855b01e6 0x21b4063842907aa) (w 0x3b6c2be83bb10e2 0x28aa438c3d510da 0x18540d24d398e3a 0x3b9c371825907ae)) (q (w 0xec69c8edb0dda 0x35473188710b4e 0x2c545ba83d50852 0xf5e0638d1310da) (w 0xf541eb83630aa9 0x317c3ec803a86c7 0x391c01843d596ea 0x1b5a1ebc21b0502)))) (q (q (q (w 0xd0a214c4a1095e 0xf44374486d8436 0xf546cd48718062 0xd0a62fc363076a) (w 0x344e01d84290496 0x344c14e83d704bd 0x366e0e88ee89af3 0x368636b82770c01)) (q (w 0x35e44384da58d22 0x21c26bcc00d0342 0x1b5a438c42904aa 0x1a4401882551caa) (w 0x3546bc88710076 0x2dd42ad80f30c0e 0x29fc62f8363076a 0x2dd407980d51af2))) (q (q (w 0x181c1b183b50ab6 0x344c117487198be 0x9d41eb4d13801a 0x344e1a18d1307af) (w 0x10a601d82a30851 0x10a243fc2fb10fd 0x330c1ae84791b4a 0x317c30388711a26)) (q (w 0x3cc5ba83b301aa 0xd8c1da83d50ab6 0x21844e4885290e3 0xa2262fc83b108e) (w 0x1c7c4384d138386 0xd8c1da83d51c96 0x35e613b825e90e3 0xc414d821b1d0d))))) (q (q (q (q (w 0x1a541e783d10c36 0x97c66186e89b4b 0x381e018821b053a 0x2134723c4cd1d31) (w 0x381c1e68e6390b2 0x287c6d285e3030a 0x1fca6d2c57d0776 0xd0c1a68cc31c3a)) (q (w 0x1fce30383bb07a2 0x1ba416580d117dd 0x38143f985310686 0x84300827d039e) (w 0x2fa46d286050c0e 0x15f41d980d50d2a 0x168c5ba85a70076 0x156c07983d510e2))) (q (q (w 0x1872165c363076a 0xb2c72547f39d52 0xb2e1b183b507aa 0x21c613e82810c01) (w 0x21ea5f7c65f12e1 0x36826d2c57d1cae 0x10a401c86911caa 0xecc6d286070e3e)) (q (w 0x156c0058a9d0056 0xb2c1da8b7507aa 0xed41ea8e4b06c6 0x289465c4da186c6) (w 0x13d406886e705ee 0x69c0e78e050042 0x3a2217bc61b0c02 0x1a541ed82f70c0e)))) (q (q (q (w 0x1c9415c89a485ef 0x63c0c3856b0e7a 0x21343fb88591cc2 0x184c50f85e31066) (w 0xeec17b83cf0c0a 0x3a341d983a501aa 0x8c408c8103005a 0x2c2ad8a9d0056)) (q (w 0x168c00683d50596 0xd8c1da8b750076 0xf547258da10b4e 0xb92165c363076a) (w 0xb2c2aa42f78652 0xea165c363076a 0xb2a69cc5a71a72 0x1bb42144da18dc6))) (q (q (w 0x10a630885b30072 0x1bb437283d71a7d 0x35421485a10076 0x2dd469c855b01e6) (w 0xf6c0178363076a 0xf5e165860f1b42 0x36841ed802d1701 0xf5c165860f0016)) (q (w 0x20fa165c363076a 0x392a1ebc86f17de 0xd8c1da82cb07aa 0x10a63768dae8597) (w 0x2e062d085a50075 0xf5e71583d710e5 0x15525f7c9b90fed 0xb2e1b183b50596)))))) (q (q (q (q (q (w 0x36421b1c21f0695 0xf6469cc54f17b6 0xb2c06a80c708fe 0xf6627c82ca818f) (w 0xec2d4857d115d 0x220c62e87d90cb6 0x31e06382cb0a9a 0x3982457c9c10fc1)) (q (w 0xb2c1ec855f0776 0x18141a2882c98bb 0x31742d183db10f6 0x31c2a7857d01aa) (w 0x11fc1ec857b0256 0x31c1dd8e110596 0x35613e8d78818f 0x20ca165c6871105))) (q (q (w 0x95414443db9a52 0x20b60108ec688ff 0x74a441c37115a9 0x31c4e940d581aa) (w 0x3e42ae40c787b2 0xbf470a43d98076 0x317612c836685fb 0x21dc41082fd1019)) (q (w 0x8ba17ec8670fee 0x330c1a2834904fe 0x2682694c55d08ea 0x114c01d49a1805e) (w 0x114e229800e9a7f 0x14826bcc68b0ca9 0x38ec6bc4da199de 0x369671d8a609af3)))) (q (q (q (w 0xd12446c88d001d 0x38565ed8e0797a6 0x22c45ed8bd10689 0x278c4394bd181f6) (w 0x11340184e5590de 0x395e2ab855501e6 0x22c273fc3f30771 0x1aa2694c0fb1a52)) (q (w 0x60c22b8637050a 0x3b82741ccc50456 0x11641dc8635095a 0x3a2607c803a9d0f) (w 0x2162763c34b0512 0x357276cc83f07ce 0x114c4494edb8b4e 0x30b661688b088a7))) (q (q (w 0x3352770c3b9001d 0x36442ab4ee788ba 0x3bae12883429dd3 0x1c146c486651c91) (w 0x47c2ae4d898e12 0x1484210851a9ddf 0x3bce2e885ec9de3 0x1ad277ac09b001d)) (q (w 0x1f5a575c86b15d6 0x3a3ebc30b061a 0x146277bc0a907e6 0x111445c4ef98a46) (w 0x1dc43bc83a704d6 0x125c5e485e30c8a 0xcac1bc857717fe 0x20344c689951836))))) (q (q (q (q (w 0x31843fb8e2f1cb2 0x14e4718886710de 0x191c1354e2f943e 0xc22286250c5a) (w 0x2cfc62742bb8576 0x125c0a08bc915f6 0x17b42f787050e0e 0x178c1e18c95173e)) (q (w 0xe7a316c191060a 0x1d243a28c5906b2 0x336432687bf0f8a 0x365c1578c96989f) (w 0x1d243df864d0046 0xdec6274e31860a 0x325431686791c62 0x178c1e18bff08da))) (q (q (w 0xaea182c191060a 0x318215dc7790ee2 0xebc1f6462d8656 0x2c621d7c4970a0a) (w 0x18b415d8027042a 0x1dc43d183af0dc2 0x50424b8bc90e9a 0x6b438282bd0a72)) (q (w 0x19bc45581ab035e 0x287c2068c73132a 0xebc0bb86e0804f 0x1d343bf87a3036e) (w 0x125c1bc81410066 0x22ac4ca8c7312da 0x9c38281ad8cde 0x287c30d840d0cde)))) (q (q (q (w 0x124c60f40279c5e 0x14162c78b468577 0x18b658581630b89 0x17c2013c02710cd) (w 0x19be00281ab07da 0x1ce40f287ab002d 0x1e540c78241048e 0xde45cf85050e9a)) (q (w 0xc2c2c7858d0e06 0x141666c87948483 0x1d343d1866f168e 0x162412087070cf6) (w 0x906185858f0b1a 0x346a013c02710dd 0x2c8c442424d849a 0x31a337c73f1842))) (q (q (w 0x12124ecc3bb13b2 0x11bc2ef4b1988a2 0x21341e48e611647 0x32566618d9c989f) (w 0x2132717c36918c2 0x9062e3840d0482 0x186a718c4c30b89 0x90643387f70482)) (q (w 0x33fc2e284651a0d 0xc144064efb82ca 0x171c30f87091c5e 0x1b5c13a8638860b) (w 0x193c22884c71c26 0x1c14182865b005e 0x186c426871f0d5a 0x9063fb8241004e))))))) (q (q (q (q (q (q (w 0x1f1a182c48b0bd9 0x235c1ac8e1388da 0x2ffc18582c1031a 0x904433418d8b8e) (w 0x38be11186368483 0x3a746d94efd9b22 0x196c77e8cdd1162 0x9c120857d0e0e)) (q (w 0x15f477c8e2c9d3b 0x3a7438185ed07ba 0x3a2c2e3861b0482 0x1b9c6564e9d8482) (w 0x19446c88db31196 0x9042be8e9d0c7e 0x15c42424cad804e 0x193c22884c707a6))) (q (q (w 0x32b665688669d3b 0xa4c64187ab00d5 0x3674326834d0046 0x235c0c6846d055e) (w 0x20cc4068c1b17fe 0xdec44287570f06 0x1c241b485c70c3e 0x1f9438286790cf6)) (q (w 0x1fdc27086e7169a 0x79600b81e4831b 0x90474e8cad0319 0x219c356861b004e) (w 0x6365ff87e8804f 0x36ca120c4591cfd 0x5742e042939b22 0x21da2e0c8850986)))) (q (q (q (w 0x130c4d34027804e 0xa439f87b5110a 0x1694114803a8f57 0x3ec5e888e90696) (w 0x3e45ed8ee8934f 0x39fe03180ba995b 0x17026c2c4e51b09 0x16f439f848b0f66)) (q (w 0x67412f4ef99642 0x3bf61ae82a10446 0x3bfe00a8469082d 0x2c9c0c1865b1a8d) (w 0x88c0078f01832e 0x268466e88b110ce 0x382e70580309e07 0x157231dc4510c75))) (q (q (w 0xb47074f0581e6 0x318c6bc83d89e0f 0x4ac1a44f0988b2 0x18ec2bd4f0b81e6) (w 0x356c01d463b9e16 0x115c0078d5b97a2 0x3c2e09480f30aba 0x1574786c0fb001d)) (q (w 0x8a4785857b08a2 0x15f4784863b0456 0x9c2be8f031b66 0x1cc0ec8eca8c77) (w 0x2d2c3448d5b0712 0x115c38f84c90dae 0x2f4466b855d04b2 0xbc784800f01f6))))) (q (q (q (q (w 0xa4c77e82a10446 0xa4c1118f010afa 0x184c31d88670afa 0x28c4426463b804e) (w 0xa4c5a5c867107e 0x184c31d863f0ca2 0xea31dc57d004e 0x3c0e07b8f0198c6)) (q (w 0x105a784c4590f59 0x19477f4015802a 0x1f0c39b84ed0c9a 0x13443968b0914ca) (w 0x2334273818b09a6 0x213440685c7078e 0x3682032c867107e 0x38b42ab8555129e))) (q (q (w 0x15f401386131342 0x2ab220bc02b0c76 0x134622c83b91362 0x1c1c1b481fb1d21) (w 0x7ee1108b270cb6 0x22141de8b890e7d 0x19ec4b485eb1112 0x224417a82d5165a)) (q (w 0x20cc15588211d22 0x14844f381f48bd7 0x3c01e85eb0152 0x1344373880d03f6) (w 0x171c2c4858d0b1e 0x105c433883f1c5a 0x18ec2be80270c26 0x7ee0158235018e)))) (q (q (q (w 0x375a20bc68b08bd 0x3aac3a245eb801a 0x318c20b803a8f87 0x3c44d8c00f082f) (w 0x1554228803101da 0x279e2f58d911dd2 0xccc3a1810716a5 0x22ac381867b0672)) (q (w 0x134c5fe816f02e2 0x3aac3e347038dbe 0x16342c78703159a 0x20cc30f86ad0a72) (w 0x23345a58245078e 0x213441f88670b8e 0x11bc3df864c8e07 0x62c03286e11612))) (q (q (w 0x91438182bd0556 0x20cc2e388cd1696 0x279c433883f109a 0x9c30981db0d5a) (w 0x7ec31d861f0afa 0x232c0de88a883f7 0x18c4433800f0076 0x337407680f108ae)) (q (w 0x2d2c6c88ee90aaa 0x18fc2be80270c26 0x7ee0fd8a6f0ca2 0x155407c8d3f001d) (w 0x97c10f821b0aae 0x676458835d033a 0x9ac32382390bc1 0x25bc0ba81b706fa)))))) (q (q (q (q (q (w 0x1d343b887790efa 0x125c5e483e10282 0x26344ca8c7304de 0x219c437883f1cb2) (w 0x9c30981db0a72 0x3bf20fdc1fb143e 0x33ac76542398ca2 0x7ee0fd887684d7)) (q (w 0x196c1b48f071929 0x8e40fd87050e12 0x2a8c413426f804e 0x18ee630870887c3) (w 0x1f0a137c1fb04de 0x19343df87c51612 0x64c0c5806508de 0x2d2c40683c7119a))) (q (q (w 0x1ab42e3883f109a 0x219c30f861303b6 0x156a013c02704de 0x116426880f30ae6) (w 0x54c6af836680cb 0xd145488d91185a 0x3ec5e889a717b6 0x196c1b48ab7001e)) (q (w 0x276403287050e12 0x9c0fd88670b8e 0x7ec31d402784de 0x7ec7494027804e) (w 0x36c4e64027804e 0xc0c1ce40658aae 0x138c37041fb869e 0x29bc3458abe84df)))) (q (q (q (w 0x18ee13f834489c7 0x36d2345cd6501e6 0x3be2381c21f0336 0x125e33885ed092e) (w 0x1d243d9815d1c61 0x24223dfc73d0e7e 0x2b3c39247c387ba 0x123c18248a99612)) (q (w 0x9e013887a93cf 0x1a255fc6711169 0x1140354acf89a6 0x21cc76a883296a7) (w 0x96612c8da49713 0x904007816d036d 0xcc4378bd10efe 0x6b41b4837706f2))) (q (q (w 0x2374608858f1c5a 0x22ac2e3840d0e0a 0x1c142be88730cca 0x21cc33289d91712) (w 0x185c43381db0b8e 0x60a013c0270c32 0x279443341ad8456 0x9e013887a8483)) (q (w 0x20423d6c7ad0525 0x13a25c4c9ff124a 0x166c44f4bc98dbe 0x1334569459b8dbe) (w 0x1c9c02f859a913f 0x17e1808a651196 0x1d3c3a48b1f036d 0x22ac13286b68b37))))) (q (q (q (q (w 0x3904703474f8cd2 0x318c31a854d0aa2 0x268401386871af2 0xb341898b6c98e7) (w 0x3b8c68d81290256 0x9c3438c730c6e 0x10c2639c6131342 0x3b8c0134ceb8a66)) (q (w 0x11446b94d5f9342 0x31526b9c57b1acb 0x153416683271a5a 0x318c31b86351a36) (w 0x31cc6af81290256 0x268401386870c26 0x30ac1c78f00864f 0xb408f812b1b3a))) (q (q (w 0x2740074c739ae6 0x3640678531013b 0x494166819903fa 0x17ac6b981290256) (w 0x3664d0831d18e6 0x26d4298c3c7107d 0x318c2038e7910b2 0x36429b8c730bd6)) (q (w 0x157c01383270c36 0x18d206cc84d1342 0xc9e343803108a2 0x1a1c19382231c19) (w 0x11640074327804e 0x18d41158c2d18e7 0x32547058c2b071e 0xc9c016802b01e6)))) (q (q (q (w 0xc9e06c80270d0e 0x3c0c01d85a90aad 0x18d47578459001e 0x3b8c3438b2718c6) (w 0x33aa68dc0d9004e 0x1c5c5238aa50d96 0x2db2675c02718aa 0x3b0400780550136)) (q (w 0x3a942ab4d5f80f2 0x357c6b9c4170b52 0xc9c2f5802d01b2 0x346c01580270d0e) (w 0xac6b88cea9abf 0x357c6b9801d0c36 0x17ac01680d9018e 0x18dc1938d1b0056))) (q (q (w 0x2112675c0270d0e 0x21644de850f1762 0x1542be85a3010a 0x1d4760800f0aae) (w 0x33ac3098d73001e 0x346c016802b0bd6 0x3640138687064e 0xe3c76d803a81b3)) (q (w 0x29bc0798c951856 0x168c38a43278c9e 0x1c5c76d8d2c8bd7 0x364362832716da) (w 0x2d2a193c0270d0e 0x36431f83270c26 0x1a1c71740d98dce 0x3643744327804e)))))))))) (q (q (q (q (q (w 0xf5622c83d49763 0x359264ac6870e29 0x16a44d84ceb805a 0x36446d98e6907aa) (w 0xc9e5d88027064e 0x318c01d839316d9 0x2c9c0d08db5043a 0xc9c1b086130d0e)) (q (w 0x2ec46c8802701b2 0x3b0a4d8c02718aa 0x155c68dcea5082e 0x1a1c4d88cdd112a) (w 0x26c65d88e9d004e 0x36442a68eb10075 0x36d26afc5a90b4e 0x14b40b44d65843a))) (q (q (w 0x3c403b8501025a 0x3c6b280311ae3 0x357c1ea803b1d3a 0x169c2d484170342) (w 0x2ec406386131362 0x9c06c832706c2 0x20cc4af880c9363 0x6144f683911d2a)) (q (w 0x36401383611aca 0x257e5d88d91064e 0x58c07388f10531 0xe7c198882114c6) (w 0x4bc1b48393073a 0x36d401e820b18aa 0x25842688185001e 0x171c1a783030556)))) (q (q (q (w 0x3c044338833101a 0x364411a8b2712be 0x1a1c35685390ae6 0x76c1b08bb1018e) (w 0x26c406c80270c36 0x2c6468d40e7864e 0x39c66e88950aae 0x1b2c06380270d0e)) (q (w 0x359410e8ee481cf 0x32402a44d18d9a 0x1dc280812d0a6a 0x3c268803101e2) (w 0x357c1ea8b190076 0x16a42d18711082e 0x26c430d80e70b4e 0x1a1c365832706c2))) (q (q (w 0x2ec406380d9004e 0x39e0138c950193 0x1b5c268c29f0075 0x1c5a36bc61b0992) (w 0x23c61b086871852 0x3c4788d711dc5 0x105c0d0836107aa 0x31c36b86130076)) (q (w 0x16a42d38ceb0d0e 0x2ec406480e71abe 0x326193802701b2 0x2282073cd3b0075) (w 0x135c26c818b078a 0x341c18182ab1b2e 0x3a6442c85c70bc2 0x219c419883f101a))))) (q (q (w 0x184c0738b6c864f 0x1c542be85a9064e 0x17ac31f80d91db6 0x40c01386870d8a) (w 0x3a06cc0c914de 0xf561c680e7956e 0x105e38b838d0075 0x28ac3438d8f0e29)) (q (w 0x9c06486c501b2 0x3661b48c548193 0x364412f820b0666 0x184c41f88a3109a) (w 0xaac2bb87f7030a 0x21bc1a787bb12c2 0xd842af8833101a 0x4bf)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(10,9740241199025571037208),(19,1144050660432199899),(20,224855228514332),(25,222656339492894),(38,65300049500795441116996557988826464278),(40,102265185853589),(46,1121527164602491046),(47,3984960641266121875481),(50,8191345281045746901045),(62,9150544428997608276117),(64,534854176828936405283429826696),(76,10256777044239291965461),(78,968380583385440407),(82,1148518521434792083),(83,968380583385489559),(92,423388944185614357),(94,4464440851152175808532),(97,855784545655660693),(99,129758010237125),(100,74962293205224557809197177),(106,584377218714082317750443999394),(108,1148550411768807487),(110,7637866384454172639403),(112,27506124907062259125338139),(113,252567273843949718159371812891),(115,8781708631663558746258),(132,1906771832616264286537480967405586),(134,34088618950685),(135,391859900986621981),(144,12483723432),(156,69825901322325),(157,698225990808482368784529850389),(173,414361954124242952),(175,382836756598431752),(198,6862945459537556488245),(206,4787198378338237523875143840276649),(207,56826302738952798155849876),(214,1058448727910678691),(221,727939572774482331711354249224),(235,995400533492850834),(240,29139809910792),(241,968378385838825625),(242,79791760677940109869613080),(243,8781695141204769185957),(249,579413671530262612657850040474),(250,1049443179064270998),(253,544969643732148272),(263,58827831877673),(275,1058459173606678686),(278,819738703185780789),(284,8892389092256921264297),(287,11216124833512066236456),(288,126452360945758),(292,25389877335262724433813522),(294,11476992165),(295,70730388551099426396192927),(300,8707921651519423094949),(303,23295369906023127217553550203689643528240283721826),(305,1342104578082299938),(309,2765594611086946098102204913115080323300098198),(311,3615944675205281366052),(327,572019280452116521),(329,8670969634171584471212),(338,131954214576300),(349,12175278980096028401733),(357,9408924974860211888323),(372,7010591510958125162646),(376,17114800358),(377,684594976277323829),(379,74960411403112717592232086),(382,9150620988541871915070),(386,495452590436917327),(403,4665484107629852320506863938158620),(410,737844302162181460226912567322),(411,69519433242812780967821344),(432,12685099188),(433,855786745148760218),(434,13758865594),(448,8523309087),(449,571987942693027887),(450,571987942693027871),(471,1468225710895726663),(479,210473382429295763860352106514),(490,77077802709064273244840082),(491,131957100445823),(492,8191340770308690239662),(493,12483739711),(496,954865384107524180),(497,572004986935435337),(523,9445881514499979567262),(530,1071983718196175019),(532,9408961002007694917807),(547,10441334570166161858626),(553,9408830389920308936850),(559,8781713157804248031390),(574,9445818464106941358256),(575,71938096881094993976311974),(586,2576143350272859847990536810676254),(587,152464280894354908113644054204468997505068),(606,62127574949958),(616,1085480771773603998),(623,119989208398040966321684498),(625,8892389100502855819420),(642,463904850238087209),(643,3800421123141765840937),(664,13422469189),(684,990912328102043799),(698,14832845012),(699,7181082669),(712,56630956449871),(715,69826371084367),(717,963143647578533263626461306914),(736,7951536494191245933201580775505966),(746,1787987882582229010),(757,1153061708313092311),(763,140203236450487),(785,90069069184355891866329122),(790,1769961388169855005),(793,1153061707239186583),(797,846779546028302490),(809,16108069098),(810,1071985916682657967),(823,1582216134711291949439142305562652),(830,33854018603831621241389086),(833,38085258972482823352860702),(836,132507192090782),(837,986391685037940893),(853,1053942376886517823),(891,103915929829525),(897,636374026570346760601007923363),(914,213859441066002),(915,414377900465627161),(916,216058464321554),(917,26374594578),(918,218257487577106),(919,220456510832658),(920,222655534088210),(921,220457182003228),(922,224855362748446),(924,3252489),(925,3350793),(926,213310356422684),(927,216059135492124),(928,217708402933788),(929,220457316237342),(930,222656205258780),(931,3186967),(932,213860246470686),(933,2878034374362090684444),(934,217708537167902),(935,62129655570479),(936,3186987),(937,8523489359),(939,3219733),(940,3252501),(942,3219749),(944,153387106943006),(945,23576045938027306682605586),(946,3350807),(947,3186971),(948,3219739),(951,14314907612571175788578),(952,3219755),(953,22971509232241996432949276),(955,3350821),(956,3219787),(958,3252519),(960,3350823),(961,3219821),(962,1917027),(968,3318091),(970,59380540481577),(972,3219781),(973,3252549),(975,3187015),(977,3252551),(979,56628808704041),(980,12212226498243695304722),(981,2271862631913230450842710829137945),(982,71939757236704607479611579),(987,1058466322244468931),(989,3959857193),(990,192969391308828),(991,277326376971810706704298246172),(992,8781708647608557986005),(993,13355507750),(995,4132561623149539852316),(997,1080994768224878794),(999,201765618565150),(1000,932350138709885086),(1001,74962256325246108887744678),(1002,968378385838825619),(1003,92369178271801),(1004,129758144315567),(1010,98967321780281),(1017,631424382291846668308163641519),(1018,1116994974250238072),(1020,9371981919625544007806),(1027,3210107310478574501918),(1046,5030532812734094794273749453684884),(1069,1144031967324389459),(1076,628946084214071732561180844234),(1078,855787295844196525),(1080,127006881996971),(1082,65289041739672835490742408),(1084,1144050659156230239),(1086,100067638714425),(1087,100066833408057),(1088,972895730301067417),(1089,1144016572147818555),(1090,215509513912350),(1091,2877989338365145890834),(1092,31132717844420014532444178),(1093,986402131136774339),(1094,8080606259921722556562),(1095,1040453574210543817),(1096,69826370822199),(1097,1148538865957069002),(1098,1148547112361484495),(1099,33852911673072115048103966),(1100,11073847394),(1101,15906152546),(1102,188183208167241234436258545692),(1103,441400597942853685),(1104,2804202360970796040210),(1105,32342381650907677357154348),(1106,1062978719374139562),(1107,62129588461606),(1108,14352008288843187314722),(1109,7382818854),(1110,3800308533151081578537),(1111,10201317468),(1112,999920078253678739),(1113,1148548761293119647),(1114,31133049939862585220587543),(1115,1067474072664383642),(1116,60480320782378),(1117,1148554810352320734),(1118,16040845503),(1119,1085496718316355754),(1120,1121523314097201315),(1121,69826572541994),(1122,1071985917487964323),(1123,1148549312122773662),(1124,131404995747998),(1125,7248601124),(1126,53881774612516),(1127,247727119315271700),(1128,1040449725718405270),(1129,463922444504809551),(1130,463924643528065103),(1131,6912770084),(1132,495452590436900937),(1133,1148538315932745878),(1134,69826572509246),(1135,1040432131384615062),(1136,1058467972921188506),(1137,986406529182982294),(1138,8523571262),(1139,1153061708514517182),(1140,1058466323385409690),(1141,1121500773102297238),(1142,69824827506767),(1143,8523472958),(1145,495452590436966473),(1146,8523472928),(1147,109408789782626),(1148,113262516822174),(1149,69825163124768),(1150,1071984270166909129),(1151,1153061707843354831),(1152,1153061707843297487),(1153,8523538494),(1154,1148521271623344282),(1155,1071984270166646953),(1156,6912786470),(1157,7382818886),(1158,69826572509254),(1159,69825901346895),(1160,986392784549527699),(1161,252231819259576340),(1162,62128715800608),(1163,4169464111898204504096),(1164,495454789795766345),(1165,8523595831),(1166,8523538487),(1167,65289410679062857648423062),(1168,101167350997015),(1169,130857454854183),(1170,8523726903),(1171,499933647257067552),(1172,69824827318327),(1173,91817744195637),(1174,130857387212871),(1175,50583642497056),(1176,130857387474983),(1177,1085495069049020623),(1178,16040058942),(1179,1040432681274646678),(1180,1148550411634417830),(1181,1040449724912705686),(1182,968391031161823382),(1183,50583239729188),(1184,8781695141206379839646),(1185,2693476858882863341588),(1186,121510263562434),(1187,1071984270166581411),(1188,1085495069048692899),(1189,70126220762173494508462216),(1190,32342123319906909152313362),(1191,102265051635863),(1192,59380205264969),(1193,46732801155094),(1194,463922444504809545),(1195,414379000178581529),(1196,1071983718397690025),(1197,62129588314185),(1198,855785096552505513),(1200,66524413337636),(1201,30788003479560),(1202,6308888601),(1203,9150562458240732831895),(1204,265743167897444377),(1205,30790016958495),(1206,69826169856055),(1207,817073675336435017756311044138),(1208,62129789829193),(1209,30789345779744),(1210,279253966779727917),(1211,34088618926117),(1212,351322555464122401),(1213,131957099610180),(1214,7584178244),(1215,441400597942853687),(1216,7181344845),(1217,32439284441110),(1218,3209999211993493815321),(1219,1751948089373245458),(1220,47833655304200),(1221,59380205199433),(1222,69826169856038),(1223,62129655324720),(1224,32439351566358),(1225,69826169856087),(1226,69826169856070),(1227,70730278001249820706619546),(1228,8523571259),(1229,70730351788226115544473747),(1230,70730351792736862132076738),(1231,7248633892),(1232,14832795821),(1233,1071983718196240547),(1234,53881908928562),(1235,8670956121172135600275),(1236,4706088545755149215797724833194180),(1237,1121496923871953046),(1238,12818833502),(1239,69826572542046),(1241,50033618231376),(1242,50583374045252),(1243,50583239802953),(1244,62129789829161),(1245,423386199232012313),(1246,51682885672982),(1247,83019436843093),(1248,6308986905),(1249,544964695325745172),(1250,7969930299079092404295),(1251,126455918166084),(1252,463922444504834121),(1253,70125667436420724565983324),(1254,34088820318234),(1255,60480052191267),(1256,65289927183393321821347976),(1257,122060489261253),(1258,62128715956297),(1259,495452590436704297),(1260,128107803091042),(1261,98967321591876),(1262,59380540547113),(1263,968391031162069145),(1264,32989040255012),(1265,62129588461638),(1266,69826572509278),(1267,56631426162767),(1268,8634067138823836876949),(1269,8191340768108593004690),(1271,70730351788226115544768659),(1272,69826169856094),(1273,69825095966745),(1274,6174670873),(1275,62128581582873),(1276,255041945107354301976484962354),(1277,7584178212),(1278,60480052453449),(1279,8523726907),(1280,1080990368769048644),(1281,1071984270166532259),(1282,828762947891224686),(1283,109408990961737),(1284,62128111820870),(1285,1153061708111864030),(1286,544969643463712790),(1287,1040453574143418569),(1288,50583374045257),(1289,62129655382057),(1290,544968544220520489),(1291,7583957037),(1292,1148554260529397982),(1293,16107839691),(1294,128656686538949),(1295,15705358435),(1296,999917328065355935),(1297,1153061706769293471),(1298,102266796671027),(1299,50583642480713),(1300,77380661380308926557708457),(1301,1153061708514156719),(1302,265743168031834150),(1303,32439351566374),(1304,59380540809289),(1305,130306155331784),(1306,423386199232225359),(1307,47834259382304),(1308,596758434119163686108693807280),(1309,463922444504735766),(1310,1040435979809480854),(1311,571990141984759834),(1312,1040435979876753577),(1313,11953976594708134690852),(1314,1058459725174702275),(1315,1148548761561784510),(1316,1058450378654703779),(1317,8523726939),(1318,69826169856091),(1319,9445854480257496055977),(1320,1148547113099706558),(1321,1148547113099444319),(1322,9187383865151929393302),(1323,855787295844130979),(1324,60755311598650549368701076),(1325,12080996517),(1326,116560313409685),(1327,1153058407294771353),(1328,1058450378654703791),(1329,252231819058356271),(1330,59379802611780),(1331,32439351549983),(1332,8523276319),(1333,499930348655099951),(1334,1067481766225600674),(1335,132507057873052),(1336,122608164495519),(1337,71938096872088344611627174),(1338,127558851551271),(1339,65289410679062857581273236),(1340,1062978720179642575),(1341,1071983719337287846),(1342,8670969634721742831774),(1343,112712626897052),(1344,121510263496884),(1345,34088887427097),(1346,8633891473697612832933),(1347,508965588677877833),(1348,1004420376862843026),(1349,571993285771895304358878273672),(1350,1004420374849577106),(1351,1157557611157856458),(1352,139652943757487),(1353,106663500767381),(1354,1080947478352150569),(1355,69825297080375),(1356,7248633924),(1357,102266796236894),(1358,1004404981955256466),(1359,4169450608248899780682),(1360,8855491097757471195190),(1361,8523595835),(1362,1035950524204638402),(1363,1004420376862851223),(1364,1085498367583789254),(1365,1058468521871622306),(1366,1085498367852232860),(1367,8892402629444485013660),(1368,1071983718196175011),(1369,131403384914083),(1370,4169328977519896150044),(1371,1071985916682657955),(1372,8560293671679284551816),(1373,1148540514956066990),(1374,140202699579566),(1375,274855031287450240997352857623),(1376,279255616248537126),(1377,819754099503210553),(1378,51683154124822),(1379,53881573171235),(1380,6912884786),(1381,50583239802957),(1382,5704925261),(1383,83419017873729301931819029),(1384,58830784667689),(1385,53881573171253),(1386,1144016572148334655),(1387,25390246315180194898550802),(1388,27505866598602031528951835),(1389,7181320242),(1390,314470321617935432520426569756),(1391,8560329699376322068646),(1392,1080985971058180305),(1393,571989592027619350),(1394,508940846713184297),(1395,24483552081083509158166556),(1396,6107602964),(1397,8855491107651935109226),(1398,62129789599785),(1399,62126433837081),(1400,2679109),(1401,544997681480040489),(1402,76775349875230528945955017),(1403,51683154042953),(1404,860289795624386711),(1405,31132717844412317951049746),(1406,53882177216562),(1407,58829979541554),(1408,999917878961954969),(1409,999917329071923353),(1410,218259165700130),(1411,6107603017),(1412,213860716535842),(1413,216060276678700),(1414,572019282264154167),(1415,1085496718383702214),(1416,50033483989069),(1417,69826169520175),(1418,128657827389637),(1419,59378191736873),(1421,7584202829),(1422,360328106927792153),(1423,47832447229983),(1424,6308929565),(1425,53882311516228),(1426,140203706007647),(1427,1071986469458256035),(1428,59379332751396),(1429,8523579471),(1430,18444782921879008325203193786251018258),(1431,25692551566076142780907540),(1432,499930348118155300),(1433,46734747705364),(1434,1040449724778659998),(1435,1040449724912951449),(1436,34088820318233),(1437,11274772533),(1438,102266125508775),(1439,216059739791394),(1440,139652339761174),(1441,1071983719337238694),(1442,1085498367583903945),(1443,3136297798593279180830),(1444,100066832883765),(1445,126458065911916),(1446,12080971835),(1447,61028734484559),(1448,1121518367435841689),(1449,10182981076687983411221),(1450,51682885197843),(1451,69824290562080),(1452,51682885148691),(1453,84023812842954239150112792),(1454,191869879681052),(1455,47834058006536),(1456,1270064574820999191),(1457,114912791191752),(1458,66498779238544706291056787),(1459,698236568872411421204048740375),(1460,486439892214521897),(1461,314470321617822842530077851676),(1462,1117019163908817064),(1463,98966449619093),(1464,1071983718196240559),(1465,6308864032),(1466,120960977551519),(1467,423388398255300637),(1468,62128715800605),(1469,968391030155190343),(1470,47834460495901),(1471,128106796474565),(1472,122610245099694),(1473,2287662005008608698387),(1474,1121523315708190921),(1475,51682885673030),(1476,102266796236910),(1477,51682885541955),(1478,10256777031044749778965),(1479,6308470805),(1480,51682885574723),(1481,50583642480708),(1482,62129789575237),(1483,10182981049200192692242),(1484,2877989347712672481298),(1485,342297763620593673),(1486,71938096822548198619160739),(1487,60480052076579),(1488,999917328266616985),(1489,2693539924121657597989),(1490,34088082022425),(1491,495452590168531014),(1492,495452590168531017),(1493,33852911673072115048087580),(1494,69826572542014),(1495,69826572148783),(1497,62129588052009),(1498,117661368910023),(1499,3025617336350179311634),(1500,83419239239165634297397269),(1501,1342130966160039973),(1502,737844302235972945069583220773),(1503,423388948615307290),(1504,8080601750274177351850),(1505,1085496718383702182),(1506,70125667436420724566597785),(1507,252231819058339862),(1508,50583239548948),(1509,100065961246871),(1510,1148544913002586302),(1511,5503361059),(1512,999919526551707795),(1513,999919526484476058),(1514,1459212463790161989),(1515,1148521271623344298),(1516,486421748863377444),(1517,104466155413658),(1518,7010614031155620708506),(1519,1035945575865442501),(1520,31133049908326391303356434),(1521,75264524574546076341141640),(1522,15906717853),(1523,12080078889),(1524,14966595740),(1525,860289795624386715),(1526,1787975785739903027),(1527,92366560936044),(1528,3136257265096450080786),(1529,1153061708111863998),(1530,69825095983159),(1531,59379332751380),(1532,508937546970218532),(1533,26106159122),(1534,25692736060538478311809058),(1535,59380205002793),(1536,128654941421676),(1537,50582903824409),(1538,1085496718316462281),(1539,53882177380402),(1540,571987942693027878),(1541,1062978720179380399),(1542,30789882757165),(1543,8523726927),(1544,8523751503),(1545,999917328266371222),(1546,47834460561437),(1547,4464494904794943995929),(1548,65592158773412114627485842),(1549,12080971813),(1550,423386199232012319),(1551,12175256455500821782597),(1552,2804179850670448672796),(1553,88255385108873683681992741),(1554,1751970081485447198),(1555,71939609554645283163668642),(1556,8707723493685574607012),(1557,1148547110146531482),(1558,8117553783566612283539),(1559,837769594772381754),(1560,495452590437032015),(1561,1058450378587496602),(1562,1148550411634155686),(1563,65289927061787335118192776),(1564,1157565308611715307),(1565,34088887451677),(1566,34088618991645),(1567,1148554259925287102),(1568,8781695141206178521257),(1569,50583239802947),(1570,101553901346193908850819104),(1571,2287648496959042658339),(1572,53881774465043),(1573,32989107314727),(1574,270246767524896803),(1575,117661972054093),(1576,1035932928931324066),(1577,1148548761762881719),(1578,1148550411768807614),(1579,8191322751511396016295),(1580,8523096095),(1581,1148547112294277310),(1582,103915929772188),(1583,70730646913616595026526302),(1584,12483289151),(1585,1085497268340744399),(1586,6107619350),(1587,101167351193623),(1588,69825095983166),(1589,1153061708312830135),(1590,117268940791415922133188652),(1591,8560194582591139020881),(1592,4899495972),(1593,1058466322579734674),(1594,382846104058011673),(1595,1153061708514549950),(1596,1148536114761744543),(1597,30789345812518),(1598,569518614692926630583441023126),(1599,986407080079646870),(1600,6107619398),(1601,30789882716180),(1602,117658147291287),(1603,968378385838825631),(1604,3209985700643312181268),(1605,30789882634260),(1606,26297272865415076736475156),(1607,32644797501184030200266770),(1608,2804202359321729925138),(1609,3210102794783312519188),(1611,2089281330794276368109256260681746),(1612,69825163092048),(1613,1148547113099509926),(1614,544968543952085028),(1615,4787228079226556281432398798028962),(1616,127006881923183),(1617,851282594758877330),(1618,8560050449808729636913),(1619,981897982089142466),(1620,64382716206256697879199880),(1621,69826371084375),(1622,8191340774156175630495),(1623,4169315483214023999516),(1624,851279295821291666),(1625,34088551882790),(1626,1053963822665654466),(1627,1040442028197167250),(1628,837769590007545894),(1629,427893096052129848),(1630,1071984270166581417),(1631,132506654728361),(1632,98532140231001996215779394),(1633,112162871140533),(1634,1062978718233223331),(1635,8486331036854419472534),(1636,62129789821002),(1637,1071986469458469059),(1638,574473699433001613256558190728),(1639,306275564543836180),(1640,101553901341682612642054176),(1641,534854781291855223646099546248),(1642,990912328102273171),(1643,986391685037899923),(1644,59927544922157),(1645,62129789599789),(1646,1058467972988494019),(1647,62129655504975),(1648,8523669551),(1649,855786744746107034),(1650,423386199232077855),(1651,572008835561701407),(1652,1071983719337238697),(1654,7248076835),(1655,126457461932231),(1656,8523571255),(1657,572019282331656233),(1658,60480052191273),(1659,1747458785142210588),(1660,6641602579141110317219),(1661,8523595807),(1662,1040415),(1663,7315496992),(1664,59927142178848),(1665,8523538463),(1666,109407715909714),(1667,7248601156),(1668,62129789821008),(1669,62129789821001),(1670,252231819259592726),(1671,3209985700644721573913),(1672,91882494631631095138156576),(1673,71938096854073946102120617),(1674,855785096552456355),(1675,1071986469458370723),(1676,56826302738948395008434244),(1678,8523669583),(1679,968374537346662553),(1680,1148520721666203814),(1681,571989592027619366),(1682,999917878961954975),(1683,131405465313438),(1684,579423041849062757504434585747),(1685,1148544913539522743),(1686,140201558532279),(1687,8560329686730864517286),(1688,83567044943925),(1689,1040427732599865507),(1690,70125667485961969869537416),(1691,255044061059652087295114666023),(1692,8228243272802927886523),(1693,1153061708111470767),(1694,855786745148817573),(1695,986399931912011934),(1696,999917878962151625),(1697,2039860),(1698,8855513644349823500479),(1699,11208081511),(1700,1071984270166974655),(1701,1153061708111732943),(1702,1071984270166646959),(1703,12482682921),(1704,986406526565646483),(1705,9187514495933093601479),(1706,122607896027295),(1707,571994493996662073095202496662),(1708,1121523313560445097),(1709,549711573732233570169027461267),(1710,1153061708514443471),(1712,120960977461407),(1713,65289927318509556979671187),(1715,999919528363860122),(1716,1148544913472209071),(1717,7896107292886314451095),(1718,614076899398386931573699428514),(1719,119860459299015),(1722,299612622557001889111278542898),(1723,299612622557001889111077216306),(1724,1085497268340482223),(1725,121508518387863),(1726,77077212341207866380173498),(1727,631421661544606689548570247354),(1728,67103315993896003271114898),(1729,75264155603631956639121576),(1730,2271862634028924440173300561575957),(1731,121508719968428),(1732,9372026979811073187934),(1733,77380661222659848177696918),(1734,118779765979503235483009042),(1735,140202699612334),(1736,121510733455532),(1737,77077913376038258524807326),(1738,9408884439712907468966),(1739,463901551501918253),(1740,980481457958419745531735932964),(1741,69823694262946899401441442),(1743,31132976175410885589000222),(1744,8486502191234794717334),(1745,9408956502253606625438),(1747,38387527320874626991898654),(1748,631421359017859747929111445650),(1749,76775312801574203954585758),(1750,963870384338944063),(1751,1153061707843092655),(1752,100065759666233),(1753,8670969634721742938284),(1754,77682376290325531360313508),(1755,140203907735710),(1756,9445881516148173267102),(1757,72846488553457668425375913),(1758,55616417571542299204288648),(1759,7600900832114974679198),(1760,9408807858725817925782),(1761,1148549312122831006),(1762,140203773452446),(1763,1148544910922014895),(1764,8781695141206379913374),(1765,4464440851153048338457),(1766,855784546662473897),(1767,1148554260529266878),(1768,34155143051405231082799134),(1769,9408879927317589729454),(1770,1040435979809628329),(1772,77077839584549566758051999),(1773,132507192058014),(1774,131407411994782),(1775,999917328065290387),(1776,1071983719337189542),(1777,179775251775516),(1778,1085494517078212766),(1779,113262516986039),(1780,8523364145387923792055),(1781,8523395679932774727833),(1782,9408807860375689478291),(1783,62129655324713),(1784,1040449724778561682),(1785,9408879922918737649830),(1786,1148531167496429742),(1787,1751936542487912466),(1788,855784546259771542),(1789,999917329072120009),(1790,9408897951063156121801),(1791,1053963273782206618),(1792,481941791554527270),(1793,481941791554527273),(1794,117659959255191),(1796,102815747006615),(1797,8080592741425252499626),(1799,8892402629446632571036),(1800,16108044356),(1801,4132561623149070090268),(1802,999919526551707802),(1803,279253966913970214),(1804,1080992567791370308),(1805,8855473093253559672903),(1806,98967321665604),(1807,15704399908),(1808,1058450378587398298),(1809,1080992568866160840),(1810,106663500800151),(1811,131957100282024),(1812,9372026979813220671550),(1813,16108044397),(1814,17047404639),(1817,1040435979809579158),(1818,1080981572541087827),(1819,9408843900718117511326),(1820,60480321019942),(1821,129758144225455),(1822,17046421566),(1823,17047478334),(1824,1148531167496462510),(1825,140201558532283),(1826,8523323606392395554974),(1827,8486466154184122753109),(1828,1035927978377003071),(1829,16108044485),(1830,136351656124469),(1831,616566079247609626062098907298),(1832,584364524697841972512619298978),(1833,968387732694122642),(1834,131957099651142),(1835,8191345281054673428652),(1836,128658296529007),(1837,64685132263725575039074459),(1838,963883583378350277),(1839,14363033683),(1840,117661972004932),(1841,1035945576268103774),(1842,71032583252144118314819770),(1843,1144016572014461054),(1845,71939794188732401953521810),(1846,1053962722549948575),(1847,92365889429559),(1848,126456320934056),(1849,873787398487720084),(1850,5152326321881675633142842877763758),(1851,1080992568865448047),(1852,1148538315999994054),(1853,963870387896254526),(1854,77380661281220939132428446),(1855,3136198711703888928790),(1856,102266662223934),(1857,5152326321881675633140641572356259),(1858,126458200129703),(1859,628946084214071732561113546947),(1860,986401580642582683),(1861,14295711912),(1862,990912328102264981),(1863,986401579770011795),(1864,102266796236863),(1865,128658296528990),(1866,1116992775226597433),(1867,139654083764331),(1868,1035945575461929042),(1869,1148554260529397950),(1870,8892389109851255054537),(1871,131407344656581),(1872,77077655076579184211435710),(1873,72846562137740641601667238),(1874,589330793994154389098380648603),(1875,71939609590682877617750162),(1876,1148544911861473449),(1877,46734747664413),(1878,15435939878),(1879,1148547663123570861),(1881,527423211087881405179851079816),(1882,139652339548342),(1883,954863182198333499),(1884,779216205366214819),(1885,1080963973643755579),(1886,8486340043501166444638),(1887,8855473085561676226654),(1889,42373929596208669996758931103462703259),(1890,855784546259722390),(1891,589325654989379256912983703718),(1892,9408902456310238666908),(1893,5030532812734094830307495147503768),(1894,1053968768722862148),(1895,8670897547437199876254),(1896,1080966177231274096),(1897,1765453939110952983),(1899,16711631016),(1900,117661166788679),(1901,1153061708514418895),(1902,572019281995685929),(1903,1080990366621302911),(1904,909835989534654610),(1905,9408924974309382127772),(1907,579422437386238531228627591315),(1908,999919528095088794),(1909,1067457577909444781),(1910,8080525187430774833307),(1911,999920628009615517),(1912,1049460773398061206),(1913,60480052314179),(1914,873798943896707223),(1915,7933005284633897877655),(1917,56631023476761),(1922,999919527357014173),(1924,1071985918628880557),(1926,986394983572717723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273236bcef11b41 0x36c419880d01b2 0x32450f825f0aae 0x36601386c50d9a) (w 0x259c166425f8dce 0xf741a685210a32 0x5bc10985f10666 0x61402b86df17fa)) (q (w 0x233432384ed09ce 0x20fc5a581db078e 0x20cc43382bd0c36 0x39fc3df44ed909a) (w 0x380c3f0849702ca 0x214051830b0a0a 0x184c7788b6d0fee 0x31541b484ed081a))) (q (q (w 0x219c06c8a1f0d5a 0x97c437884d1302 0x125e06480270abe 0x83c2e0858b168d) (w 0x1ca43fb87b11c06 0xadc15c86131152 0xf0c37088d5107e 0x216473084cd078e)) (q (w 0x21bc4268981092e 0x157c12f88671066 0x125e0648a1f0d5a 0xb32276c1651911) (w 0x14640c28537063a 0x186c41f8cef119a 0x13942f14505909a 0x121c0c280bb0f7e)))) (q (q (q (w 0x1f8401d82cd02ca 0xb741858e03041e 0x2db43fb80a30722 0x40c282840d0c26) (w 0x253c02980511946 0x315436b814d010a 0x287c35685570aaa 0x20cc433849701b2)) (q (w 0x97c437884d1302 0x1d2a06cc0c9004e 0x162c2f882711d56 0xf9c47983c70c8e) (w 0x260441f8b4b1d32 0x219c42684cd11aa 0x5743d98cd0892f 0x43c5a3873f0b16))) (q (q (w 0x1fdc1858e03041e 0xda424b840d0c26 0x1b8446a82b718aa 0x260406c8859099a) (w 0x219c419886f109a 0x9c50f86ad04be 0x19143a040d98192 0x184c396832704bf)) (q (w 0x62c26b84d9171e 0x15dc37082c30fee 0xc0c1a787bb12c2 0x2164419880d0556) (w 0x32450f886f0dce 0x9c06c85a30afa 0x1cb41078740864f 0xadc15c83e90fee))))) (q (q (q (q (w 0x125c37085090c26 0x21342668c4f1642 0x2164433883310de 0x3642be85a3064e) (w 0x3660648a1f004e 0x5440a686d70ab9 0x1a5401d83278b46 0x168c2f58edb18aa)) (q (w 0x1b84626880689cb 0xaac181834f14ce 0x1706373880c8a0b 0x17c433886730a0a) (w 0x219c41f83e711e6 0x139442c886f1066 0x32450f802701b2 0x17063dd85c0900f))) (q (q (w 0x20cc40386130fee 0x1a541c88716900f 0x3b6c5a3812f0076 0x1fdc15b8e03041e) (w 0x184c37088d516da 0x139442c8497099a 0x219c419886f109a 0x36450f8027100e)) (q (w 0x1a5401d40d98192 0x3b2c0cb800e825f 0x37042ae852501f6 0x2140d386d70a36) (w 0x203415482d71966 0x186c74a80271042 0x314c1b4838d0dce 0x364401388b3148e)))) (q (q (q (w 0xec421e873c89cb 0x27e43a483bd09ae 0xaa458f8cb3036a 0x21641f38c3d090e) (w 0x20fc01d8821101a 0xe341c7886f10ce 0x314c62a8e9506d2 0x222221ec6bf143e)) (q (w 0x17c437084d709b2 0xf9c1548b1f0ce2 0x203442c89fd100f 0x23c6433883f1042) (w 0x208442c84ed0fc1 0x1394373843c89db 0x3640648d91046a 0x10f636686bf004e))) (q (q (w 0x2d2c40686471145 0x287c437884d107e 0x1b7c6238bfc89cb 0xf1c32382fb09ce) (w 0x20fc5a58821119a 0x291c6298369109a 0x20fc1e38e609147 0xaf443788a3109a)) (q (w 0x287c2af843d09ca 0x9c35f80d90192 0x306221ec61b03b6 0x139636b851918a6) (w 0x33bc27288f110dd 0x287c2ab855501f2 0x314c21e88b10192 0x1ba401380d90d7e)))))) (q (q (q (q (q (w 0xec2248e0a89cb 0x155c2aa838d0682 0x1b8236bc8b3148e 0x2162169c5f105a6) (w 0x1b5c4378497892e 0x10f427286e7033a 0x1b340648a1f0c36 0x9c06c86bf0d8a)) (q (w 0x10f61b482fc833b 0x6743098c5318aa 0x139601380d90d7e 0x2445889a11a51) (w 0xe3401d83f71b02 0x1b5e62988b3148e 0x2f843a0858b1641 0x269462482b317da))) (q (q (w 0x6bc2f88c7b07d2 0x20843fb82fb1c06 0x219c4268859189e 0x9c30986bf18a6) (w 0x139437386d710de 0x3640648a1f033a 0x11720cec0270d7e 0x156c0168da90016)) (q (w 0xec6c8836704fa 0x396c5ed83450696 0x19c444485f089cb 0xf9c58f8b9109b2) (w 0x21644108e991752 0x21bc433883f101a 0x287c013861b09ca 0xd645c782c689cb)))) (q (q (q (w 0x2e2c1e5879d0052 0x15dc5ff85e30c8a 0x203442c87f71836 0x13843f285a30afa) (w 0x1394309886f081a 0x1afc06c80c9143e 0x168c2d485a70afa 0x1396013819d0e22)) (q (w 0x32342bb88d51b09 0x313c3fb8e1d099a 0x219c426880d10b2 0x103430987e510de) (w 0x287c35684e51cc6 0x6742d1857d0192 0x125c62f44e5804e 0x3b4c3374497943e))) (q (q (w 0x380c46a8ad10e7e 0x2c8426689bd0616 0x213442c8c4f0fee 0x125c309886f10ce) (w 0x168c27282bd0dce 0x287c013819d0afa 0x32606c832b0192 0x67606c8a2b0075)) (q (w 0xe3c76d812f0e29 0x9c06480d918aa 0x16a42d3819c81b3 0x32601380c901b2) (w 0x21da06cc38b1b71 0x29bc63140c98192 0x6761ae8702825f 0x22521aec4570f59))))) (q (q (q (q (w 0x125e22b812f1dde 0xea272c4750ab9 0x2f4400746bf8286 0x120c2aa46d7871e) (w 0x1eb670f88728e07 0x213442c897f1041 0x32439148a39066 0x257e00d89c491e3)) (q (w 0x1c6a3c0c7810f5d 0x8f435b4967829a 0x136026864b0bc2 0xea4bfc2b11aed) (w 0xa1c19388c91afe 0x26c622b87ca864f 0x27164788715004d 0x2c6c60f83a90f51))) (q (q (w 0xf44bd86250c4e 0x15742aa811f01fa 0x1a742548e2b10de 0x21cc29c8037090e) (w 0x39e208fc65b1066 0xa1c6fa47a98a46 0xfa44bf49ed8e32 0xf743d4885907d6)) (q (w 0x208443385c70bda 0x271432d811f13da 0x3244788617004e 0x47e43385c71066) (w 0xb3c0db8781183d 0x228c3a78ced0c4a 0x38ac4378e111afa 0x14e4243869d0952)))) (q (q (q (w 0x17b41ee88ab10e6 0x1c6230bc5c70cb6 0x1344424327864e 0xfa445a89bd0b16) (w 0xc9c42c84cd07d6 0x208415889cf036a 0x22ac2f6861713da 0x213450c865b1636)) (q (w 0x219c41985c7023e 0x18640ed802710e6 0x2a7a013c8f10192 0x117c761404d8b9e) (w 0x157423a8556823f 0x35fa193c0531336 0xd43524617895a 0x11ac5914781806e))) (q (q (w 0x23c61c8871a8f53 0x21523e8c0370fa1 0x20ba4cdc8510cba 0x2b4c40449c593f6) (w 0x2a7e6a287189013 0x2eea58cc4a908b9 0x1ddc0ca4b1f8f0e 0x9e01388768eef)) (q (w 0x2c8e2aa8d7b0ab9 0x1c5438c86171a89 0x14646778b22968f 0x2ec62c489c89697) (w 0x184601386111dad 0x146a5f6c3c71531 0x2ec44124b4b9696 0x9a5d8c829104e))))))) (q (q (q (q (q (q (w 0x5f40074c198dca 0x20fc1e38a00988f 0x306660c8120989f 0x1962627cc4f1099) (w 0x318459c4c898906 0x21ec3f0880d191b 0x199443d4c959066 0xf5c43d4ceb90e6)) (q (w 0x1bcc5a58c4e87af 0x18440138c190c2a 0x27b2013c0270dc6 0x33ca308c7150d3a) (w 0x2d345d846f38c82 0x216c4db4bb19cce 0x2d3441548419082 0x216c76e8ed090b7))) (q (q (w 0x216e5a687e91022 0x2c660058b190ab9 0x20323edc9570fb5 0x2ce44074c199672) (w 0x14bc3ed47e38fc6 0x2d345d88829104e 0x1f6e6a186e50abe 0x216471689c9107d)) (q (w 0x255c3f0480f909a 0x203c52f882990b2 0x350c2af87db109a 0x21ec6308d308fb7) (w 0x1f6c29588331763 0x2ec23edc8671a86 0x1bfc4198b4d0642 0x350c37287db004e)))) (q (q (q (w 0x2ec6414880c8fb7 0x102c104800d0345 0x2f8c21a84c50d9e 0x2ec45a6880f0036) (w 0x1b9437889d31066 0x157c013884d0dde 0x34c2367c7db1342 0x2d3453b887b06e2)) (q (w 0x15ec09481251066 0x2d2c28d8b2308ea 0x1b9437786f11a86 0x49643387db0d9e) (w 0x21ec63080651019 0x19637281251066 0x1f82092ce6f1041 0x2162367cb390642))) (q (q (w 0x14ac3f047db913e 0x20342e38b390fb6 0x20cc426887b18c2 0x19439086ff0dca) (w 0x3b7a3edc867004e 0x203218fc315063e 0x318418f81210d9e 0x1943ed883310f6)) (q (w 0xbe44c2406585e2 0x306c467431f8562 0x1c6a367c8210fee 0x2f7c25687db8fa2) (w 0x261a407c4370872 0x3bdc28c489f89b2 0x31ba467c5270a36 0x354c290498787ba))))) (q (q (q (q (w 0x287c3704a778a36 0xd3c60b88769673 0x269442b4bb18556 0x6d471c4bdf8556) (w 0x199c4424be38ce6 0x19a40d885ee982f 0x31be0ae85be989f 0x16e41d04cf38b16)) (q (w 0x221462787248b73 0x329a68dc73f0e7a 0x118460f43b5876a 0x37601c80dc983f) (w 0x220a15dc4610575 0x73c59a48838656 0x34c62928d62994f 0x33726a9c1551c6d))) (q (q (w 0x1a7c1ea4d5f9cca 0x138e01584e287ab 0x35f26b1c6051b25 0x173c7014d658b46) (w 0x2a2e1fb8a8a9ae3 0x125a4f4c4fb13d1 0x174c62744978b4e 0x93e01a824e989f)) (q (w 0x36f26adc0fb1ab5 0x19d456e4d7380a2 0x38ec23b8d6e95bb 0x180401d827f0c7a) (w 0x240438a85ad11f2 0x17ae34b85eb17e6 0x38a2127c155049d 0x6c7594d778e02)))) (q (q (q (w 0x35f603288769af7 0x35fe32581931195 0x1cfc585806709d1 0xcd2033cacd1afe) (w 0x36163b5878716c2 0x15f41788aa310f5 0x9226bec8331afa 0xbbc4f082c30316)) (q (w 0x278632e8d0a8493 0x16cc0a9814914a9 0x14bc00d86151572 0x1b6451986d28c2b) (w 0x212c5ef88309467 0x35f443285c71afa 0x219645a88a69097 0x212e43b884b1a85))) (q (q (w 0x824102827703b1 0x1164115800e83b3 0x1174006822e94ab 0x4a46ad8a5594aa) (w 0x2a044d0857b0692 0x3e42ab855d08ea 0x48c3454ab9806a 0x2a043454bdf82ce)) (q (w 0x35e43288a6f1b66 0x35e671687049a17 0xec6858d7d9cb2 0x1bac4258ab910f6) (w 0x15452a4d9385e2 0x156c1b3802d024e 0x554540834b17b6 0x2a44538814f02a6)))))) (q (q (q (q (q (w 0x1bac4258d930b66 0x3c140974a5585e2 0x35f443d4d9388ae 0x2954375884b1b26) (w 0xeec4da4d7d85e2 0x20fc297860f085e 0x219c42688291462 0x3cc31f855b0abe)) (q (w 0x212c749812f18c6 0x21ec253857d0dd6 0x35f452a84a10956 0x4be42c8d4305e2) (w 0x1c141b4865b156d 0x1bdc02a46eb8e12 0x1952414ca7117b6 0x3222518c38d0d3e))) (q (q (w 0x35e443d4a559342 0x4bc43382f119d6 0x2c6c1f483ca825f 0x318e2e388f30bda) (w 0x318c1f5859b0f2d 0x166e2e385ed0bde 0x268464483410c71 0x115c34e88930aba)) (q (w 0x18f26bcc5a718b6 0x1a7c11483d508b2 0x35f622c83d887ab 0x388401a85a90dae) (w 0x3ec6154d9d81f2 0xe3c6ce43d587aa 0x369614886b69b43 0x17e35a85b500bd)))) (q (q (q (w 0x36a6385839b0d71 0x170a6d9c3a70bc5 0x36a42e14db982ba 0x22143168cae9b53) (w 0xa446d4858f0b1a 0x5842df462d8d72 0x16a41c7871882c3 0x36f6079834a9b53)) (q (w 0x3bca6e0c91910dd 0xa441d04dd787d2 0x2f6c1174e0386e6 0x38361ac873e9c0f) (w 0x17523e7c7cf0cfd 0x307c314862502f2 0x162c3a687350f5e 0x39d44e941798b0e))) (q (q (w 0x11644348e870fb2 0x196464488b68bab 0x21a676f887a8fb3 0xf5445bcda10075) (w 0x1fdc67a88209913 0x39dc3854cf590ce 0x2fbe5f788728e17 0x234a70ec2b50e59)) (q (w 0x33d2469c4450576 0x4ba67ac87b1cb2 0x2a14126412f8dca 0x1924325862c849b) (w 0x20fc316c4c112e2 0x21ec4398a4f19d6 0x2a16190872110ce 0x383270fc8f905cd))))) (q (q (q (q (w 0x221402f8a8319b2 0x163c2c683771c06 0xc6458d8d891042 0x594316883f149e) (w 0x21cc3f08ceb0602 0x1c84433880d10f6 0x379a02fc12f150a 0xc6c180c1e30b42)) (q (w 0xe1c4d34a8396a2 0x2a1600788cf1702 0x69422b82590d51 0x8ac7418cc50c6e) (w 0x20fc09785d5150a 0x33ac4ee863f0c5a 0x21ec43988690fee 0x17e02f8867101a))) (q (q (w 0x1f6212cc30116a1 0x9741b3430184ba 0x2b22eac34304bb 0x1aa628d8d411572) (w 0x21a628c8cef0aa9 0x2132542c25b0349 0x157202fc6e500be 0x146c1db8b519796)) (q (w 0x27c43554cc58a32 0x1aae3858e490e16 0x1541a281270105 0x3ec54180a9070e) (w 0x206c320881c8e17 0x25761c3895c93e3 0x389c527c319149d 0x1c8409786e507ae)))) (q (q (q (w 0xc9c3544d8980be 0x21ea354c51b1a82 0x1b94354857d0d56 0x3624390812f14be) (w 0x155a354c05f07ae 0x2f2c355c55d196a 0x36243548cf4996b 0x149c1eb46a980be)) (q (w 0x17e097805f0d52 0x7fc12d85530fb1 0x9e41438e3b0c7a 0x28c00f82e304fe) (w 0xec1eb81c305ce 0x16942d08319149e 0x1c84097805f00ca 0x2092354c05f1dae))) (q (q (w 0x18b655186650c5a 0x3af43168aa3105d 0x2b543f143e187c2 0xf8443d462d906a) (w 0x17c032857d0d52 0x19963908a5e87c3 0x1b943328ebf0c59 0x17c032857d07c2)) (q (w 0x1b9442d43e18d52 0x1fe41f086a900be 0x17e1f086a900be 0x10dc21a84790995) (w 0x33141fb8cb487c3 0x96223cc5190a36 0x254c40642598632 0x25745c0462d8fc2)))))))) (q (q (q (q (q (q (q (w 0x2ae401d46658632 0x3ec72946a99b26 0x6fc2ae838911f2 0x26ac2908a7705ca) (w 0x18b2332c6650632 0x199404286e504b2 0x76212cc84d025e 0x246c41041a38346)) (q (w 0x199668586a88c5b 0x1996332857d0c59 0x64c584898118d9 0xb5413786e10366) (w 0x21bc1bb82a905de 0x21344338a1f1042 0x96402f86651a86 0x271a12cc87b0dca))) (q (q (w 0x9be426883f078e 0x20343fb8c75107d 0x9ba332c84d0fc2 0x3022137c2590dca) (w 0x1fdc41082a9035e 0xd22354c867101a 0x34f40d2463b8c76 0x2ae46f38dbf14b6)) (q (w 0x1b9429388cf1a82 0x3c28b8ec48fc7 0x25943f047f99a6a 0x1fe41f984370966) (w 0x15f45c083870e16 0x964541801d0fc6 0x9bc307812f0a4e 0x1aa202fc6e500be)))) (q (q (q (w 0x1b9402f887b1692 0x20ca02fc2591a86 0x387c0f14125824a 0xa7c0e1820684b3) (w 0xb9c0518c9484df 0x168418c803b0386 0x4bc02f80650b4a 0xc6c12c412f8dca)) (q (w 0x4bc09042598146 0x21ea097c6e500be 0x1942be812f1536 0xa1431e405f80be) (w 0x4be01b8ab880cb 0x22cc1c78d9d0f01 0xbc402f460f806e 0xd401b8d7c80bf))) (q (q (w 0x2f44710800e8d53 0xe7a354c6a901f2 0x395c007470b98b2 0x86e45882250436) (w 0xd26128825d0691 0xd0a3f1c86d0061 0x1fe6151824b04aa 0x21ba41acdbd18b9)) (q (w 0x21ec43987f70de6 0x216e2e786268de7 0xd0c1a582551dd9 0x1294217486d9d8e) (w 0x17ec25685fc919f 0x12a425285f892a7 0x17f469385f892cb 0x20ee504883a9357))))) (q (q (q (q (w 0x17ec0e581811781 0x20ec32f88409413 0x2154508883c9077 0x197c423483b9076) (w 0x20ee41d8849109e 0xea420c6a71c9d 0x33740078ab70d36 0x213e5e8805f0d52)) (q (w 0x17f42fc82850d4d 0x1aa4605803a9423 0xf5a53bc05f149f 0x29dc1eb4a83909e) (w 0x34ca53bca8314aa 0xfd4007834318ba 0x213c01d8a110436 0x3cc3728ab917a2))) (q (q (w 0x17c53b86091c2a 0x28441128cb68437 0x2a0452783430076 0x29dc304821b14aa) (w 0x17c3728bd11572 0x1a6466e80e68437 0x162455040e79162 0xf5a427c925102a)) (q (w 0x39e02f821b01ce 0x39c1eb8a5514f1 0x1552073c21b00be 0x17c073860912ca) (w 0x274c44649258436 0x23044a28d8294ef 0x24945e88a77001a 0x18241fc89410946)))) (q (q (q (w 0xe401b805f01ce 0xffc44540e78436 0x17c00789d30437 0xd1e54083469183) (w 0x349c11780f90dca 0x180c2fe85f90d22 0x23822fec9a100be 0x293c537800f01e6)) (q (w 0xedc00748e197a2 0x15542ab80f91356 0x120c23d86d4924b 0x3cc2fd857b04ee) (w 0xedc1ec855d0d22 0x238400789250bfa 0x17f65e8805f0c06 0x2c6058816b02ad))) (q (q (w 0xec0b5c0f91c29 0x180c2fec5fd1292 0x142442c469180be 0x1b9412e48e19c5a) (w 0x3cc30187f91472 0x7040c08a570696 0x25042fc83ff001e 0xdc01c868f12a6)) (q (w 0x2f4402f86030d22 0x24cc2fe469181ce 0x17c07386030d22 0x17f6141860081cf) (w 0x17ea143c2870d4d 0x1a464d588f91192 0x4be34886e5025d 0x3a492c0e700be)))))) (q (q (q (q (q (w 0x15ec71d81291ab6 0x155c23a845914aa 0x22924a2c0e70aba 0xd040078cdd14aa) (w 0x2516073894501f6 0x7cc1db85fd1081 0x11d44d08a8108ba 0x2514143855d0aae)) (q (w 0x17c37280e7124a 0x157c41d884e88eb 0x180472b83dd1be2 0x23e400783871852) (w 0x3e407d833d0076 0x182c37281a108ea 0x21ec32980e7050e 0x17c4928609128a))) (q (q (w 0x20ee3728ab888eb 0xec7228a851815 0x11d402f86e51076 0x210602f89250c16) (w 0x69401789a11339 0x17c372883b1c8a 0x182c23a8841001a 0x27ba23ac05f124a)) (q (w 0x29542aa44e589ca 0x7ca41dca7908ae 0x3ec45889a11502 0xdc1cc883b1182) (w 0x39c23a86e50072 0x12944d141f380be 0xd0467c483b8952 0x1b942aa855d1342)))) (q (q (q (w 0x213e34c88c49083 0x20ec4a9860b1081 0x39c02f8399039a 0x7cc23a8039006e) (w 0xe6622b884e83e7 0x15ec117812b19ad 0x180c097412b9342 0x4be0f980e700be)) (q (w 0x17e42ae83ff1e19 0x180c097868f12ca 0x29fa23ac05f03e6 0x36ac4a94841805a) (w 0x11d44a4812f006e 0x17c0f9860301ce 0x3ec27288b081cf 0x17ec1438342825f))) (q (q (w 0x18da0bfc17d02fe 0x382a0f9c2230ca2 0x8bc66b419b8336 0x3c61689a11502) (w 0xdc32980c70436 0x86c00744758072 0x1f2c52a8481185a 0xe401b847514f2)) (q (w 0x12ac25785f9094e 0x11d602f86e501ce 0x182c23a83990de5 0x39c25784ab0bf2) (w 0xa042fd439980be 0x9dc2fd447584fa 0x2444639427784f6 0x9ee34d82290c7a))))) (q (q (q (q (w 0x554240ce070695 0xe64073803b01f2 0x1a444888df089cb 0x139401a8a9108ea) (w 0xe64073805f1422 0x54c0aa882889cb 0x2dd454083449053 0x554414800f08b2)) (q (w 0x1b9407380f9109f 0x269c6f8492589ca 0x24942d989ab0d22 0xe64073805f09ca) (w 0x16cc6f889aa89cb 0xa1e14385fc924b 0x18f42a983010c75 0xc06605869b0452))) (q (q (w 0xee42fec5530695 0x21c41438911001e 0xa1e02f839901ce 0x18ec09380d70105) (w 0x3ec02a86f517be 0xa1c2898df10a2e 0xe6407385b30076 0x182430580210dca)) (q (w 0x194c063824f00be 0x1eda041c4e501ce 0x295431a80c70be6 0x20a4007845916ea) (w 0x20c180803b01f2 0x1b941cc80e709ca 0x20d40bf408380be 0xec72282250602)))) (q (q (q (w 0x1a9c50441278d22 0xd407c81551c42 0xc043794127824e 0x20c093860b0076) (w 0x17c07383990dca 0x55471086f282ff 0x49c305817f01f2 0x39c02f86e50106)) (q (w 0x12bc2fc40838732 0x2c49241278956 0x24420bfc603024e 0x3c01d828788ea) (w 0x180c093869102fe 0x17c0738083049e 0x1a4413d803a82ff 0xc061bb882084f7))) (q (q (w 0x383c079884f04f5 0x1b940bf868503e6 0x39c0418603024e 0x21044cb417f80be) (w 0x29c471086e51502 0x252401d80f902aa 0x180c093817f001a 0x20e073805f0106)) (q (w 0x3b9a073c0350901 0x17e20bfc8411502 0xea13dc6a107fe 0x3c13d86911ad2) (w 0x19921ccc08300be 0x8437786f10102 0x29740b380d08103 0x1bf406744e581e6))))))) (q (q (q (q (q (q (w 0x250404088fe8a27 0x100c05a89530382 0x17c04186a10bf2 0x20637283990076) (w 0x4aa2f9c38d1ad1 0xec2ae84570892 0x17cc00480fb1162 0xea095c05f0106)) (q (w 0x17c04185f31182 0x1bb447f46038256 0x17cc09580810076 0x17e2040c08300be) (w 0x1a9e351800f07ea 0x2042d3805f0076 0x2fa428946f38106 0x13960798a5d09ca))) (q (q (w 0x19921a3c3470ab5 0x714010834709ca 0xedc2fd84750dca 0xe3400785f90e2e) (w 0x169c02f803b0d46 0x2042d186f3016a 0x1a8c50443478106 0xa1a272c03b1c86)) (q (w 0x13941a3803b071a 0x20c04085a700be 0x1fac0c887fe850f 0x10143518ab0868f) (w 0x10a2272c00d0076 0x169c143803b071a 0x206041805f0102 0x169c01d86a31a99)))) (q (q (q (w 0x204041805f0732 0x371c37d8dae850f 0xa1c30185a70076 0x20c040838b00be) (w 0x17ec37d8716850f 0xe2c0e68dc51a42 0xf5418a817e839b 0xd142d3803b1b8e)) (q (w 0xa1c00580fb0256 0x17c040838b039a 0xe3c07340818106 0xe3c0b540e781f2) (w 0x20604180810b52 0x26aa095c69b0c79 0x29020b5c965076e 0x71c18c817f9a5e))) (q (q (w 0xa1e20289aa839b 0x32f218ac6991361 0x25942ae43998d36 0x169c47f4429824e) (w 0x20841b58e808a27 0x87414d82888c07 0x169c34e835c843b 0x1bce64282ea8537)) (q (w 0x27ac69f883b001d 0x8ce1198e508deb 0x38ca37dc3911b5d 0x3e405846fd8722) (w 0x13cc02a47eb871e 0x3ec36b80b31162 0x1a3445d40b38016 0x1b5e35087da89e7))))) (q (q (q (q (w 0x157400683b71c9d 0xd438d814d0d56 0x15741db85f88fb7 0x1ffe38d814d0d56) (w 0xa1e2d385a9050d 0x1174355802d129d 0x370c20b48299646 0x1b8c2d385a90e46)) (q (w 0x210426486d4906b 0xd2c1a180f304ba 0x1c44373847504ee 0x20d434684170076) (w 0xea20bc5a70b52 0x213e391883b9b52 0x1b8c50c86a10be6 0x32b401d4871882e))) (q (q (w 0x17cc629838b0d42 0x69c65988209177 0xda42fd86e7101a 0x22ec438868d0e36) (w 0x39744d54417882e 0xe343918dae90e3 0x1b8c10d884e9183 0x1aaa427c8350be6)) (q (w 0x213c50c86a11d12 0x20d637188350be6 0x105c41a8653018d 0x3cc5398030906b) (w 0xee42ad84850bea 0x10941a5484f818e 0x1b2c4278553076e 0x363c47386cd0d8a)))) (q (q (q (w 0x20d420b868d1aa6 0x11743738840884b 0x3c07d8cd50c76 0x169c27284250076) (w 0xe3469c44258b52 0x16a4212803b109f 0x311c6da44258b4e 0x12942248de50062)) (q (w 0xcf41a08d3f0076 0x15542ab88b101e6 0x86e10d803a924b 0x334c41082f310b1) (w 0x1b9c278880d0646 0xda445d86070042 0x1b8c492857302ce 0x105c62a838f0e2a))) (q (q (w 0x20d434684250be6 0x203460d8c9c85e7 0x390452844179042 0x1a5c1ea8d8f06ba) (w 0x273441942f385e6 0xda441ac80d084b 0x156c06d8e9b124b 0x3aa420283b70dce)) (q (w 0x1b8c35185a70c3a 0x169c2d4803b05e6 0x21cc4ea883e928b 0x25162be89450abe) (w 0x26ac34888c71d35 0x251437185a90b4e 0x25163518cbc918f 0xa2407e802b0461)))))) (q (q (q (q (q (w 0x2c1db85f50ab6 0x25260d38cb88beb 0x17d45b88601144a 0x16a436687110fca) (w 0x20b22fac6070d1a 0x140407e85350232 0x18041db8e8d0ab6 0x1bec38b8a890506)) (q (w 0x139417986e70bea 0x181c34685a70b52 0x17d637188c70016 0x31c6ff8be501f9) (w 0x1b9c2fa87f48d9b 0x16a4179800b0d9a 0x17d637188c70c0e 0x18045128ac31291))) (q (q (w 0x1fd4303868d16e2 0x231c30382f30dce 0x169c2fa84050dc6 0x12ec57345f59b1e) (w 0x16fc2de8cf302c6 0x1bee130883f10b2 0x157c6c882350076 0x169c2d4857d0bea)) (q (w 0x14d408c80ce8beb 0x3f470286e70646 0x156c1d981cf0a02 0x5ac2fc85fb1d1a) (w 0x5ae14380210016 0xec371894505e6 0x16a42d3868d0bea 0x8d437d4287918e)))) (q (q (q (w 0xec143855f1b22 0xa1e2d485a70afa 0x18921d9c6a31431 0x14d67158aeb0b92) (w 0x17d64398cc910dd 0x1fd637182871431 0x21cc416c971107d 0x1fd44cbc65b1293)) (q (w 0xedc61347f59c56 0xe4c355855d001a 0x3a2a4cec037029a 0xbcc3fa89a78c0e) (w 0x216418f88208feb 0x155c0a68690863f 0x1c8a4d8c55512ca 0xe524f7c7150dc6))) (q (q (w 0x5344838a09928a 0x1c6c3fa82f30aba 0x12942ff4a11850e 0x28241c881c70076) (w 0xdc3ff4a098e36 0xbcc5048a109473 0xa1e14387f51472 0x1fd638d86d70d21)) (q (w 0xa1e17982871d15 0x1a344a4ce2b1291 0x26aa143c2870cb6 0x9fc5f947f38fe6) (w 0x18da508c12b151e 0x23e413e8bf30d8a 0x284422c84051936 0x32fc0b58a118d2e))))) (q (q (q (q (w 0x16a46c787c1118e 0x1a5c17986e30b4e 0x1a5c4f7416b850e 0x3ba411081d0918f) (w 0x1b140a683930c6e 0x17e447c82830c0e 0x231c24b84051936 0x5ac52887151abe)) (q (w 0x5ae143869705e6 0xa1e01d86a11431 0x168c71589971431 0x17e2179c6e302d6) (w 0x3dc35549978806 0x20345ff87f6949f 0x29de5e58d6694e7 0x100c29085190a4a))) (q (q (w 0x17cc45d88b30076 0xbcc0b5868d0b46 0x168c4d389b09177 0x22ec0b5868d148e) (w 0x13c428d49a785e6 0x168c30084011052 0x1bd253fca4711f2 0xe420186d71bbe)) (q (w 0x269c53f86f58b46 0x5ac45d82f30d1a 0x28e4303899c9177 0x1a3452388bb006a) (w 0xbce0b585a305e6 0x17cc1ae88b30075 0x231a1aec6970b46 0x22ee179816b0b46)))) (q (q (q (w 0x11440a686c5023d 0x1a5c2aa85571362 0x267624b8a511abe 0x3a024d3cc191065) (w 0x51c30383231a62 0xec36a86e70726 0x2c9c71d824b001e 0x15c453784c90c6e)) (q (w 0x1b8c4ce85731b22 0xd746af83690d2e 0x22ec24b85a314a2 0x5ae0b582f30bd6) (w 0xbce0b585a31c45 0xec1128e430685 0x82412d86d486bb 0x2afc48442098542))) (q (q (w 0xf9c51d88f31722 0x216441f886f1042 0x3b8245dca1f10ce 0x3baa479c3450aa6) (w 0x28cc36a871104ba 0x18ec07d88f2933b 0x169c2d4835d071a 0xd2c13a8d8e91e7)) (q (w 0x3cc36a86d10e22 0x22ea4d8c0310cae 0x22ee2d1816b0afa 0x2672479c84111e5) (w 0x26c4015899d853a 0xec38688f30992 0x10242d488bb01b2 0xbcc0b580c90b4e))))))))) (q (q (q (q (q (q (q (q (w 0x10262d186e30dce 0xf44420835d001d 0x13244ce803087a3 0x36401d870d07a2) (w 0x3242d485a71176 0x3cc179816b0dc6 0x2c546ff8cd50dce 0x19c428240d98812)) (q (w 0xf9c4848ba705e7 0x20fc4378833101a 0x1b9c50f886710b2 0xf44130803a87a3) (w 0x16a42d3857d02d6 0x1b8c43b80d90b46 0x15f437d8d8e81b3 0x364411a855f0b46))) (q (q (w 0x57465740d981b2 0x170c3d4866107a3 0x27545bc8d090d76 0x218443184c10c82) (w 0x1c52204ca1f1072 0x5ac3718723153e 0x1c6a282c03901b2 0x1c6a37dc695071a)) (q (w 0x1b9c37d870d924a 0x1a5406c855701b6 0x196c29a45058a0a 0x1b8c2aa843b1432) (w 0x36438d453581b2 0x65c74281829073 0x1124229803105fa 0x20e41b483410076)))) (q (q (q (w 0x22c40b58db718a6 0x14142ab80f901e6 0x14d437380d90aaa 0x27f441f45058dc6) (w 0x1c6c32d886710b2 0x249441cc16b01b2 0x3642ab80db0dce 0xdac21245058a0a)) (q (w 0x218e410880d1066 0x155c06d86e71069 0x36dc5238c5306d2 0x1484292814b1796) (w 0x33bc29a850510d2 0x3640b585550aae 0x21646e0883e8a0b 0x201c406453590ce))) (q (q (w 0x216441f886f1042 0x3a22403ca1f10ce 0x314c5ed86950d26 0x5ac403853490d3) (w 0x201e41c838b0dce 0x1b54125825519ad 0x4bc58c855d093a 0x19cc179425581f6)) (q (w 0x173c1f389190be2 0x20fc437880d1066 0x201c0b5886710b2 0x14945a842f38dce) (w 0x232473e84a90a42 0x183c38c838b1a8a 0x183e37187231432 0x146476580cb0401))))) (q (q (q (q (w 0xf740d387f70a42 0x1b0c2f68e3913ae 0x1b8c52387190cb6 0x20840b588670b9e) (w 0x69c042826a900f 0xbf46598a0d0542 0x1b8c064880706d2 0x9ae410816b101a)) (q (w 0x3664370804509bd 0x6141628c710bc2 0x14e441082a904d6 0x173c281823509c2) (w 0xc0c41f816b10ce 0xe2c434426b901a 0xb14135886e858b 0x36440b582f30c1e))) (q (q (w 0x167a135c0d90a0a 0x299c24684bb0f7a 0x270416180610b8a 0xd3c155830302ca) (w 0x20fc40688330fc2 0x14e41358b4b0a4a 0x157c06c816b0e02 0xbcc2818d91046a)) (q (w 0x2d1a06cc6e70a0a 0x1b8c43b426b8e46 0x222206cc0d905e7 0x1e044b342fd86ea) (w 0x12ee18982e4891b 0x361226fc3d50075 0x62c161872d171e 0x2584181834f0326)))) (q (q (q (w 0x28ec5c886df09b2 0x216474c8833101a 0x20fc433861f0a72 0x18e412586d48a0b) (w 0x1b9c26f85048b3f 0x5ac2d185a90afa 0x219a282c0d90b4e 0x21da307c63f1a0e)) (q (w 0x35d2282c6e30a0a 0x28044108587077a 0x1a7c50c478190b2 0x1b8c28280d90f7b) (w 0x20e628289ee900f 0x36441c869d116d 0x1a7401d4869900e 0x201e40380d91072))) (q (q (w 0xaac5d4836b0f01 0x216441986111042 0x20e4433865b101a 0x21a4371872301b2) (w 0x184641f816b0a0a 0x1c646af815118f9 0x20e434e88070c22 0x3640b586e30e46)) (q (w 0x2862308c8690a0a 0x1b9c30847818cb6 0x1a1c0f982928c23 0x201e06c85050527) (w 0x2d7c41cc97f1041 0x4400f83171312 0x306c14f82030402 0x20fc4068961030a)))))) (q (q (q (q (q (w 0x1f34679803290d3 0x121c44a867f0abe 0x69c13888690076 0x187c38089fd1212) (w 0x32441f83e70d5a 0x5ac43388071066 0x19fe37180d90c22 0x2d8c32882a10da9)) (q (w 0x259a3e6c55d1dd2 0x184406c85050d0e 0x6bc052882090d3 0x194459387f7001e) (w 0x157477487cd08b2 0x14140b588670d0e 0x21a40d3803701b2 0x219c37180c91212))) (q (q (w 0xf9c33f861102d6 0x5ac433883f10b2 0x3b45378ea4814b 0x33742aa855708a2) (w 0x236c1c88a768cff 0x2d2c29284070076 0x1a1c5238d5f02d6 0x167a3e6c0d90a0a)) (q (w 0x36446b28a6f093e 0x1a1c44a84570ae6 0x1f340a888da90d3 0x291c6af8869080e) (w 0x3643438505014a 0x201c0b586e30192 0x22da052c6e70c22 0x29417940d98536)))) (q (q (q (w 0x1adc11e8c22814b 0x3a6a0b5c65d114e 0x1402179c6e3071a 0x1f8a282c0730a5a) (w 0x197468446118d16 0x10ca345c87310ce 0x20323e6c619003a 0x1e5c3f1c7ad1bee)) (q (w 0x384437083ab0796 0x10c400d86188757 0x21a65528807885e 0x17ea444c3f50771) (w 0x3a9c0e584218842 0x140444488b7801e 0x12fc1d548bb9d1a 0x21cc42c868b09b2))) (q (q (w 0xeae50f86e110de 0x1a2e23584650b79 0x23264198ad31019 0x2a92479c60d1979) (w 0xaac1d54919876e 0x30021d5c833101a 0x38ac20683ab11e6 0x168c05282f309c2)) (q (w 0x1b9c2d485a70076 0x3c44c8ab285e7 0x219c2f683dd0772 0x1a8c50f8e2b0cb6) (w 0xa04389834b0aa6 0x103427083ab05e6 0xbcc35180a50b46 0x24441d548999c96))))) (q (q (q (q (w 0x168c20684e11132 0xa0435180a50e26 0x169c01d86e705e6 0x17cc01d42f38b52) (w 0x1c4c6a28dce8e27 0x155c07c8a190952 0x226617986e30aaa 0x29cc433895f1ca9)) (q (w 0xe42658a1f1c56 0x29444c85710a5a 0x12b4251880691e7 0x136402c8c928947) (w 0x1e7c3f1874907da 0x39541d383cb0f2e 0x25f40da84b9097e 0x197411688ab0d6a))) (q (q (w 0x20343f088671042 0x8b6715886f10e6 0x2f6a3f1c38b1b9d 0x1c4a403c38f01f2) (w 0x23cc35247138d42 0x364440387130946 0x13c427c86e31432 0x8b405282f31132)) (q (w 0x201c389840d09c2 0xbcc44c8a191b22 0x1b8c3f186e3014a 0x8b6371887705e6) (w 0x148c29680090165 0x1b9c11640b3814a 0x128e226800e845b 0x128c01880ed0075)))) (q (q (q (w 0x1e042fa44a3911a 0x1554389c43b0dc6 0x75c6e7478185e6 0x1e04179822d0dc6) (w 0x75c07b828683af 0x75e37182f30766 0xbcc0eb87130ab9 0x13c428d83aa83af)) (q (w 0x29420684e11646 0x75c3c0822d05e6 0x12941db86aa850f 0x10bc29183aa8e27) (w 0xa1c50d85510e26 0x103427081d7004e 0x1e0411682f3014a 0x137c0ebc6e71c96))) (q (q (w 0x34ca116c5a90b4e 0xc4113845f04b6 0x1ec22c8451001e 0x14b428285011176) (w 0xbce22c8888850f 0x9f423a860d0fa5 0xeae746863d0a02 0x2a9c5b881cf0841)) (q (w 0x108627b88b700aa 0x3c01587d908bd 0x21f4276407f80fe 0x13c37e887708bf) (w 0x1084280805700fe 0x1b8c14383ab0aa6 0x8b42d485a70b46 0x75c34b8d8f05e6))))))) (q (q (q (q (q (q (w 0x37e2027c6e7014a 0x286c434407f8722 0x14b42808e8d08b2 0xbce1b48e80850f) (w 0x3c03b8031043a 0x1f340fe81f71d9e 0x286c48c8431085e 0x13dc746845908a2)) (q (w 0x13c14385a90b4e 0x1b8c2d180a5045a 0x3b3a03bc1d70d3e 0x3c0188197037a) (w 0x2a742ad845908a2 0x196422c8e6a83ef 0xb6016802b0f96 0x7450d89190865))) (q (q (w 0x2a740fb855b0c32 0x9fc6d1402d805a 0x2a9c02a85530c7a 0x1a7c37185a30b52) (w 0x1c8c69d41f783ae 0x1dc01681f703fb 0xa1c2d485a70d3e 0x75c2d1822d009e)) (q (w 0x169c01d86e3014a 0x202a016c6e70b52 0x1f02027ce4d10fa 0xb40eb8d8f0d3e) (w 0x9c205842e805b 0x32244a788c70a36 0x2254296850100f6 0x155450d81d719ba)))) (q (q (q (w 0x3ab203bc0a50aae 0x88432d8183034e 0x534018871b032e 0x1f34007803b01da) (w 0x337444a88c70816 0x1ef42aa8a1b08a2 0x140429186e303ae 0xb42ab807716de)) (q (w 0x3dc53e4077814a 0x75c37187bd00ee 0x1de373802d0aae 0x3b60eb86e30f79) (w 0x219a0fbc0d903ad 0x115c4f5421d9216 0xc1c687422d806e 0x21643f0880d1042))) (q (q (w 0x286432d821c84ff 0x8b4265842f07ba 0x15c405281f7004e 0x1dc46384f101da) (w 0x7de37181d7005a 0xec2178d510815 0x9c4f7869d0996 0x13f40fb800b01b2)) (q (w 0x15c405280ed09e2 0x75c0168077118e 0x1de18f8832805b 0x363c0078419128d) (w 0x16a42d386971d4e 0x1a7c307863681b3 0x169c007803b044e 0x2941e780d90b52))))) (q (q (q (q (w 0x3b60eb802d0776 0x2064415808d1305 0x341c42887dd100a 0x7de14d822c811b) (w 0x1ef401d8d611b9d 0x1b8c07681f709f2 0x1802076c02d03ae 0x7de47c869116fe)) (q (w 0x87606384750c6d 0xa1e51282d91041 0x7140e788771586 0x95c1288289034e) (w 0x7de0fb821d0cb2 0x276c10ec01b1999 0xeec43385c713b2 0x13d41e984cb154e))) (q (q (w 0x15404281f703fa 0x1a7c27f87cb0aa6 0x169c2d4803b07aa 0xf4c0eb86e30b46) (w 0x7de07680a5005a 0x1ef444a8e8f0aad 0x1b8c07681f709f2 0xb6373802d03ae)) (q (w 0x3a076c29f1a25 0x75e44489390396 0x7de0d385f110cd 0x131c3088c5d0406) (w 0x29414f801b199a 0x1ec27b838d0b4e 0xb437180c90b46 0x18fc53941fd943e)))) (q (q (q (w 0x95e50f848504a3 0x1844018833f08fd 0x1f4669841f04ae 0x1a5405281fd03aa) (w 0x16a45ef838d005a 0x168c2a9807b09ee 0x30a03ec3dd0dc6 0x287c1c6807d03ee)) (q (w 0x154c00683b907ba 0x6c6df841680fb 0xd7421a834d18ba 0x21dc03e800f154a) (w 0x1b8c2a981d70192 0x169c2d1802d014a 0x1f603d84f70b52 0x1ec03e8bdd0c75))) (q (q (w 0x32c431d407d871a 0x75a03ec07d16de 0x1a5445b8aa9076e 0x68e10481a283fb) (w 0x1844018833f1d45 0x68c0ea825701e6 0x341dc841d0846 0xb4064838d0d2a)) (q (w 0x14b437183250aa6 0x6f420b41a3814a 0xd74112834d10da 0xe3434a81a3001e) (w 0x16a403e850103fa 0x68e052802d0b4e 0x1b8c0d18e5b05ed 0x2a341c685a90b4e)))))) (q (q (q (q (q (w 0x29403e85010a5a 0x76420b41a38b46 0x26c4175842d064a 0x21041128a5b04fa) (w 0x18ec5ed834b069a 0x2a341c686950346 0x7f406485a30a5a 0x169c2d4807d0a02)) (q (w 0x21dc01686e3014a 0x72c353407d8dc6 0x2db20d1c9390c0a 0x3a3448c84350036) (w 0xa220eac52d0a02 0x28a20ecc20114b6 0x81c0ec842d0e22 0x69c5b68695053e))) (q (q (w 0x117c02b850104fe 0x168c05281d5064a 0x75601686e30192 0x113436380d50061) (w 0x3c0e1842f0342 0x1ec06189190392 0x30e29685011d1a 0x2a3406ac07f05ed)) (q (w 0x1b8c1c887170186 0xd8434a85a3014a 0x75443b40c3805a 0x68c064807d0186) (w 0x1f601686e3014a 0xc8c06940c3909e 0x2a2427e81a19af6 0x9ba0e1c52d17d2)))) (q (q (q (w 0x7620fec3170036 0xc9413f81a705e6 0x1fa0e1c1210386 0x4840e181fd151a) (w 0x30c43b829d0d2a 0x168c6c885730b52 0x15340eb86e30192 0xec052802d00fa)) (q (w 0x334a03ec5a90b4e 0x6f436a8323084e 0x21b4063829d0392 0x89412e836717d2) (w 0x1b8c1c6835d01e6 0x1a542d485a70b46 0x30e052852d005a 0x34c654801b0645))) (q (q (w 0x75e2968a890387 0x4640eb81fd1d99 0x27a43668a9d128e 0x1b8c2d485a30186) (w 0x3c01686950776 0x1f46ff80a5079e 0x39140de89c68187 0x3cc1128c5d10da)) (q (w 0x16a42d3838d06ba 0x37fc01686950776 0x8261c88ec483fb 0x30c54681fd10c6) (w 0x2941e7800f0b46 0x30e03e8dff01b6 0x7261c881c90511 0x8020fec38d06c5))))) (q (q (q (q (w 0xa7430981bd032e 0x2fa40eb83250242 0xa7410c81c903fa 0x15cc6c8854f09f6) (w 0x168c34a800f0186 0x1f41e786e3005a 0x16a42d3803b014a 0x210422e407d8dce)) (q (w 0x3ec66a838d068a 0x69c13f40c38016 0x141401681d51272 0x16a401d80c3014a) (w 0x65e2d185a700fa 0x207c3ef8e4d1309 0x6f6405883110ae 0x168c3718a25032e))) (q (q (w 0xec06180a50a0a 0x65e2d3807d0b52 0x7206ac39101a9 0x2a94118843301da) (w 0x108401784c70192 0x2a4c2ad850108ba 0x65c1c880d5190a 0x2c00485a30dc6)) (q (w 0x294282802d0d2a 0x1f42d4803b0186 0x32fc09041978b4e 0x75e00d812083ab) (w 0x7540648aa5086a 0xb437185a3014a 0x16a401d800b109e 0x1f40cb84f10b4e)))) (q (q (q (w 0x7f60e7893883ab 0x7f40648aa51395 0x13f402a81d5154e 0x168c2be80a509e2) (w 0x2c2a7855f0dc6 0x16a403e803b032e 0x65e373802d0b4e 0x2dc436a8a1f04a1)) (q (w 0x10ac20d84270646 0xa7465480d31af6 0x3220eac3d30062 0x35443141fd8c0a) (w 0x1a545f484f503aa 0x36c58a8e8d0dc6 0x37fc07880c300a6 0x1f401d80a5032e))) (q (q (w 0x1f601685a70b52 0x65a061c01b0405 0x1f6373807d09f2 0x144280852d1d01) (w 0x155c38d8369071a 0xb434a8035014a 0x1f437d419780fa 0x14b45e241d5805a)) (q (w 0x1de03b87e08433 0x48410c80ad11b6 0x15cc07e871311e2 0xd403e81d513d6) (w 0xb40fe8695032e 0x682118c6e3014a 0x11e20d0c1670a5a 0x1dc128c0a50a46)))))))) (q (q (q (q (q (q (w 0x1aac02881a100ef 0x23c4118800b064e 0x1a540cb857303aa 0x1f40528039006a) (w 0x233a0cbc6e3005a 0x3e401d81d5898a 0x2032118c5550aae 0x2d406942578d9e)) (q (w 0x95c6fd832300ae 0xec26284390036 0x1c6a12bc52d02ce 0x15cc12b425d871e) (w 0x14b41188d91058a 0x29437181fd032e 0x157212bc07d005a 0x4be09780fb03aa))) (q (q (w 0x1c6438986c1085d 0x3e41c7825d0aba 0x7f4296812f04ae 0x1f437180a5005a) (w 0x69c13f887684af 0x10cc00e8eb904df 0x112422984a50062 0x1c6c01d8341098a)) (q (w 0x22c42aa825718a6 0x148c2ab80f301f2 0x7f403e81970462 0x8c6052802d0dc6) (w 0x3e411884a90075 0x65c03e85550aae 0xd3421e83428463 0x3c10f8877082e)))) (q (q (q (w 0x7421983f907e2 0x96c1378200843f 0x131410f82a10daa 0xc946c881fd0076) (w 0x294059812e8403 0x97410040b3805a 0x2cc12b8251032e 0x1f41188d91058a)) (q (w 0x1b8c052802d03fa 0x1a4c3f5803a825f 0xb1412880b3025e 0x95c11885731b22) (w 0x1b8c052802d03fa 0x26a2059c19700fa 0x1c6438d86c10d1a 0x1444a7814d0a36))) (q (q (w 0x14b428081d500f6 0x2cc06d8862825f 0x1c320eac07d0aae 0x1f42ab80b301b6) (w 0x7a464f84a28403 0x1af43618329037e 0x53438c82eb05ca 0x804349803b01ee)) (q (w 0x14042918c8503aa 0x15542ab812f16de 0x1f437180a503fa 0x2cc0168361032e) (w 0x4be1ca871a81ef 0x15720eac07d0e35 0x7540a681e98e26 0x7f409781210432))))) (q (q (q (q (w 0x65c03e86e3005a 0x32a2097c0a50166 0x1c64319814709fa 0x86400d84390d82) (w 0x4bc34981210076 0x1f4371802d03fa 0x14b407b80b3032e 0x75c21c412f814a)) (q (w 0x87409041d5898a 0x1c6c38c868d0d82 0x2c0c0ea803b0726 0x1b8c01681fd025e) (w 0x14b4059819700fa 0x1f403b412f814a 0x7560e38d9480ef 0x806059812f05e5))) (q (q (w 0x3bec2c389690f7d 0x219c4e0830706da 0x1f844198859101a 0x349210ec8771d02) (w 0x1a4c01d821d0a46 0x1dc100871b0d1a 0x1ab4052840d0dc6 0x2cc0cb807d005a)) (q (w 0x3dc6c882350abe 0x293c01d40b3825e 0x10dc00d8ecc81ef 0xda473d412f8a5a) (w 0x37ec0978ea1032f 0x28742528965098a 0x1b8c01681fd0aaa 0x314c05280b30776)))) (q (q (q (w 0x291c05a412f80fa 0x952100cc5317a2 0x37ec70280b50692 0x294100838d0076) (w 0x1c6a05acc53005a 0x2d40d08251032e 0x15cc6c884fb04ba 0x1f40fe8c53025e)) (q (w 0x2cc1e986e3005a 0x1a4c1ec40b5814a 0xb405a8e9f0d2a 0x3a8205ac0b300fa) (w 0x155c06d80b5124a 0x682097c07d0166 0x21d20cbc7d11052 0x39b40b3819703ae))) (q (q (w 0xf3c03e86e30e36 0x15cc05a89e9014a 0x4be059812f09de 0x4bc0cbc2f30e35) (w 0x32a2097c0b500fa 0x6fc17541a18036 0x39b400781a100ee 0x1afc01d812101ee)) (q (w 0x1a54349855d1646 0x2d44f4812f1d3e 0x2cc1e7807d005a 0x137c03bc6e7014a) (w 0x18da03ec5a90b4e 0x3b8a059c6c904ea 0x140403d8a6f1d5e 0x1ee01680a50a5a)))))) (q (q (q (w 0x2db205ac0f116c9 0x154c31e827d03b2 0xd8422f8057025a 0x35451281bd064a) (w 0x7f405a80af0346 0x1f41b085a30dc6 0x1a1c05280b30e22 0x1dc03d8169005a)) (q (w 0x29bc76440af8b52 0x1dc74e80af01ab 0x169c01d802d014a 0xbcc63b40af8b52) (w 0xb403e807700f6 0x16a42d3803b015e 0x15342718d8e815f 0xb403b80af1b22))) (q (q (w 0x2e740e48b6c815f 0x1a1c06c800f044e 0x1b8c01685a90b4e 0xa1a06cc0a5079e) (w 0x18c443e8289034e 0x1542ad80850136 0x1c4403e80d901e2 0x1a1c05980af09fe)) (w 0x1dc0528e9d01aa 0xd9805a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(10,9740241199025571037208),(19,1049465171914481850),(20,224855228514332),(22,140203840463061),(25,222656339492894),(38,508966138702258250),(39,136351657132089),(40,102265185853589),(46,1121527164602491046),(47,136904634491092),(50,1058456974851915943),(51,14499649805324154191925),(59,140203437809877),(61,631420452545000097524307320985),(62,1148540515224559803),(63,1148518522038853782),(64,136903896236219),(65,1144051209248342203),(70,569517102465632858632826486852),(76,10256777044239291965461),(78,968380583385440407),(82,140202431127752),(83,968380583385489559),(87,9408843900719593980084),(88,4503224827778176739569775680880786),(89,9482711952254561558703),(90,66499000712078974854078611),(92,423388944185614357),(94,4464440851152175808532),(97,70125113921492577663877273),(99,129758010237125),(100,1117025214377279707),(106,9408924974308375519388),(108,349852647144573648455765787442585535717497),(110,932356736383549611),(112,27506124907062259125338139),(113,252567273843949718159371812891),(115,9408893440313749946527),(118,72846562137745039782396073),(132,1906771832616264286537480967405586),(134,34088618950685),(135,391859900986621981),(143,42373970163508593561573356679871053979),(144,12483723432),(146,102266796572775),(147,127558852796623),(149,1058472919582498986),(156,69825901322325),(157,698225990808482368784529850389),(173,414361954124242952),(175,382836756598431752),(176,51683220758553),(181,722991139082044855525206032421),(188,2231332483792440350210710940532754),(191,8560329682882506596518),(198,6862945459537556488245),(203,9408911456361459908760),(205,66196215737755668342677667),(206,77682376290324982141395107),(207,56826302738952798155849876),(214,1058448727910678691),(221,727939572774482331711354249224),(225,41210449397229992794262802432426950804),(230,1121523866067722409),(234,77077581330128137985908905),(240,29139809910792),(241,968378385838825625),(242,79791760677940109869613080),(243,8781695141204769185957),(244,1053964373293850778),(249,1085498367852109997),(250,1049443179064270998),(251,126455045177414),(253,544969643732148272),(254,1117025214377189577),(260,1148518522038804630),(263,58827831877673),(268,70125556755956282309288089),(269,8523382158137434161310),(275,1058459173606678686),(278,8670969634171181809810),(281,39216972425023949205077171292744253602),(284,8892389092256921264297),(287,11216124833512066236456),(288,126452360945758),(292,1703885832927842660593671384268818),(294,1053941830285353125),(295,1053964920901877919),(300,9187446935889221238937),(303,1783485383003439132),(305,1342104578082299938),(309,5172628539734844795777120380575930),(315,127558852419759),(317,1148545463832142019),(327,572019280452116521),(329,77077913389544110812733627),(338,131954214576300),(349,1486240109874995269),(357,9408924974860211888323),(361,3800470677032324751383),(372,7010591510958125162646),(376,17114800358),(382,31132717844424413652770834),(384,12214853695),(386,495452590436917327),(394,8855495628301308387532),(410,737844302162181460226912567322),(411,69519433242812780967821344),(419,900818892795478053),(432,12685099188),(434,13758865594),(448,8523309087),(449,571987942693027887),(450,571987942693027871),(460,1058473471284469929),(471,1468225710895726663),(473,9408956502256358506671),(474,119860593516741),(479,210473382429295763860352106514),(488,4169315483214024024092),(490,1148547112294113455),(491,139654084772040),(493,12483739711),(496,72544109439018734414512264),(497,572004986935435337),(516,8855491124150649274462),(530,102258742566938),(532,1044962121841500314),(547,10441334570166161858626),(574,9445818464106941358256),(576,8633932013241286017178),(582,77077876491556762013655195),(586,2576143350272859847990536810676254),(587,1148550411903000783),(605,855784546662293654),(606,62127574949958),(616,1085480771773603998),(625,1085496716369977517),(626,77077544360078247078420638),(633,1148554810352263390),(643,3800421123141765840937),(649,1153061707843330255),(664,13422469189),(666,1053968771004825710),(684,990912328102043799),(698,14832845012),(699,7181082669),(712,56630956449871),(715,69826371084367),(717,18777576760560283717241645635509485602),(719,596759038729742039197922443437),(732,427886498982330416),(736,14294671401),(746,8744612477683946045596),(757,1153061708111864023),(761,1148544913472184495),(762,131957099708490),(763,140203236450487),(766,8228234256806036594858),(769,837769598329880635),(775,15906684996),(778,76775977028498038088605849),(779,77077839544019371282784442),(785,90069069184355891866329122),(790,12214853726),(793,1153061707239186583),(797,103366643802266),(809,16108069098),(810,1071985916682657967),(818,954873084246294680),(823,1582216134711291949439142305562652),(830,33854018603831621241389086),(831,72846562340428466511110303),(833,38085258972482823352860702),(836,132507192090782),(837,6308864069),(840,1044962120968954014),(852,8670969634170040967327),(853,8634076146023695663258),(875,9408879931165477650614),(885,1058448727709048926),(889,7896062248093343768728),(890,77077544382601193487548574),(891,103915929829525),(894,1148544910854840470),(897,1067475172176011466),(901,571991241563504671),(914,213859441066002),(915,414377900465627161),(916,216058464321554),(917,26374594578),(918,218257487577106),(919,220456510832658),(920,222655534088210),(921,220457182003228),(922,224855362748446),(924,3252489),(925,3350793),(926,213310356422684),(927,216059135492124),(928,217708402933788),(929,220457316237342),(930,222656205258780),(931,3186967),(932,213860246470686),(933,2878034374362090684444),(934,217708537167902),(935,62129655570479),(936,3186987),(937,8523489359),(939,3219733),(940,3252501),(942,3219749),(944,153387106943006),(945,23576045938027306682605586),(946,3350807),(947,3186971),(948,3219739),(951,14314907612571175788578),(952,3219755),(953,22971509232241996432949276),(955,15089670863666976956450),(956,3219787),(958,3252519),(961,3219821),(962,1917027),(968,3318091),(970,59380540481577),(972,3219781),(973,3252549),(975,3187015),(977,3252551),(979,56628808704041),(980,6577430605),(981,2271862631913230450842710829137945),(982,16108044324),(987,1058466322244468931),(989,3959857193),(990,9408956502256626942127),(993,13355507750),(995,4132561623149539852316),(997,1080994768224878794),(999,38085295888491167932071966),(1000,113812272791734),(1002,968378385838825619),(1003,92369178271801),(1005,347129391308518950275121737676984262508703),(1010,98967321780281),(1017,5172628539734734007214191028854942),(1018,631421359682140714407877329054),(1020,855786745417285800),(1023,5172603779120596576276983425122463),(1028,8855247864892739960891),(1031,347126566536738914800173618847833730236552),(1044,70730351788226114873671831),(1046,109958746980460),(1050,102266661486618),(1052,55010589368450060770623547),(1053,9445881504054619103406),(1056,13758865588),(1061,8486488679886760657016),(1069,495455339820146730),(1074,279806791444591768694757449751),(1080,70126220897294129324138654),(1084,1144050659156230239),(1087,100066833408057),(1088,972895730301067417),(1089,139650191056955),(1090,215509513912350),(1091,2877989338365145890834),(1092,1040442578087477443),(1093,986402131136774339),(1095,1040453574210543817),(1096,69826370822199),(1097,1148538865957069002),(1098,1148547112361484495),(1099,33852911673072115048103966),(1101,15906152546),(1102,188183208167241234436258545692),(1103,213860850753570),(1104,2804202360970796040210),(1105,963886880973570146),(1106,1062978719374139562),(1107,62129588461606),(1108,14352008288843187314722),(1109,7382818854),(1110,3800308533151081578537),(1111,10201317468),(1112,999920078253678739),(1113,1148548761293119647),(1114,31133049939862585220587543),(1116,60480320782378),(1118,16040845503),(1119,1085496718316355754),(1120,9408956502256358219951),(1121,69826572541994),(1122,1071985917487964323),(1124,102266661781586),(1125,7248601124),(1126,53881774612516),(1128,1040449725718405270),(1129,6693450212057185072374159956811842),(1130,463924643528065103),(1131,6912770084),(1132,495452590436900937),(1133,1148538315932745878),(1134,69826572509246),(1135,1040432131384615062),(1136,139652338696262),(1137,986406529182982294),(1138,8523571262),(1139,1153061708514517182),(1140,1058466323385409690),(1141,1121500773102297238),(1142,69824827506767),(1143,8523472958),(1144,1148548761762848943),(1146,8523472928),(1147,109408789782626),(1148,113262516822174),(1149,69825163124768),(1150,1071984270166909129),(1151,1153061707843354831),(1152,1153061707843297487),(1153,8523538494),(1154,1148521271623344282),(1155,1071984270166646953),(1156,6912786470),(1158,69826572509254),(1159,69825901346895),(1161,252231819259576340),(1162,62128715800608),(1163,4169464111898204504096),(1165,8523595831),(1166,8523538487),(1167,65289410679062857648423062),(1168,101167350997015),(1169,130857454854183),(1171,499933647257067552),(1172,69824827318327),(1173,91817744195637),(1174,130857387212871),(1175,50583642497056),(1176,130857387474983),(1177,1085495069049020623),(1178,16040058942),(1179,1040432681274646678),(1180,1148550411634417830),(1181,1040449724912705686),(1182,968391031161823382),(1183,50583239729188),(1184,8781695141206379839646),(1185,2693476858882863341588),(1186,1148545463831879849),(1188,131957100445806),(1189,70126220762173494508462216),(1190,32342123319906909152313362),(1192,59380205264969),(1193,127558852665510),(1194,463922444504809545),(1195,414379000178581529),(1196,1071983718397690025),(1197,62129588314185),(1198,842274297670394025),(1200,66524413337636),(1201,30788003479560),(1202,127558852665547),(1205,30790016958495),(1206,69826169856055),(1207,817073675336435017756311044138),(1208,62129789829193),(1209,30789345779744),(1210,279253966779727917),(1211,34088618926117),(1212,351322555464122401),(1213,131957099610180),(1214,7584178244),(1215,36573806464477769666879543),(1216,7181344845),(1219,8560194581487600410695),(1220,47833655304200),(1221,59380205199433),(1222,69826169856038),(1223,62129655324720),(1224,32439351566358),(1225,69826169856087),(1226,69826169856070),(1227,1071984270166909135),(1228,8523571259),(1229,8855473100950074122326),(1231,7248633892),(1232,14832795821),(1233,1071983718196240547),(1234,53881908928562),(1235,102266661486617),(1237,1044962120969011358),(1238,12818833502),(1239,69826572542046),(1241,50033618231376),(1242,50583374045252),(1243,50583239802953),(1244,62129789829161),(1245,423386199232012313),(1246,51682885672982),(1247,83019436843093),(1248,6308986905),(1249,544964695325745172),(1250,1080966172331425828),(1252,463922444504834121),(1254,34088820318234),(1255,60480052191267),(1256,65289927183393321821347976),(1257,122060489261253),(1258,62128715956297),(1259,495452590436704297),(1262,59380540547113),(1263,968391031162069145),(1264,62129588461641),(1265,62129588461638),(1266,69826572509278),(1267,56631426162767),(1269,8191340768108593004690),(1270,9445881515050809278647),(1272,1080992565644075062),(1273,69825095966745),(1274,6174670873),(1275,62128581582873),(1276,255041945107354301976484962354),(1277,7584178212),(1279,8523726907),(1281,1071984270166532259),(1282,828762947891224686),(1283,109408990961737),(1284,5172603778516096732438677196972190),(1285,1153061708111864030),(1286,544969643463712790),(1287,1040453574143418569),(1288,347128062019673460063309584136504566210718),(1289,62129655382057),(1290,544968544220520489),(1291,7583957037),(1292,1148554260529397982),(1294,128656686538949),(1295,15705358435),(1296,999917328065355935),(1297,1153061706769293471),(1298,102266796671027),(1299,50583642480713),(1301,1153061708514156719),(1302,265743168031834150),(1303,32439351566374),(1304,140203504656559),(1306,423386199232225359),(1307,47834259382304),(1309,463922444504735766),(1310,1040435979809480854),(1311,571990141984759834),(1312,1040435979876753577),(1313,11953976594708134690852),(1314,1058459725174702275),(1315,1148548761561784510),(1316,1058450378654703779),(1317,8523726939),(1318,69826169856091),(1319,70730351788226114873450643),(1320,1148547113099706558),(1321,1148547113099444319),(1322,131957301944532),(1323,855787295844130979),(1324,60755311598650549368701076),(1326,116560313409685),(1327,1153058407294771353),(1328,1058450378654703791),(1329,252231819058356271),(1330,59379802611780),(1331,32439351549983),(1332,8523276319),(1333,499930348655099951),(1334,1067481766225600674),(1335,132507057873052),(1336,122608164495519),(1337,98967321673826),(1338,127558851551271),(1340,1062978720179642575),(1341,1071983719337287846),(1344,121510263496884),(1347,508965588677877833),(1349,69823399142077063520346248),(1354,1080947478352150569),(1355,69825297080375),(1356,7248633924),(1361,8523595835),(1364,1085498367583789254),(1365,1058468521871622306),(1366,1085498367852232860),(1367,8892402629444485013660),(1370,4169328977519896150044),(1371,1071985916682657955),(1373,1148540514956066990),(1374,140202699579566),(1376,279255616248537126),(1378,51683154124822),(1379,53881573171235),(1380,6912884786),(1381,50583239802957),(1382,5704925261),(1383,83419017873729301931819029),(1384,58830784667689),(1385,53881573171253),(1386,1144016572148334655),(1387,25390246315180194898550802),(1388,27505866598602031528951835),(1389,7181320242),(1390,38387490431858191617998876),(1391,8560329699376322068646),(1392,1080985971058180305),(1393,571989592027619350),(1394,508940846713184297),(1396,6107602964),(1398,62129789599785),(1399,62126433837081),(1400,2679109),(1401,544997681480040489),(1402,76775349875230528945955017),(1403,51683154042953),(1404,860289795624386711),(1405,31132717844412317951049746),(1406,53882177216562),(1407,58829979541554),(1408,999917878961954969),(1409,999917329071923353),(1410,218259165700130),(1411,6107603017),(1413,216060276678700),(1414,572019282264154167),(1415,1085496718383702214),(1416,50033483989069),(1417,69826169520175),(1419,59378191736873),(1421,7584202829),(1422,360328106927792153),(1423,1783483729642348581),(1424,6308929565),(1425,999919527357005975),(1426,140203706007647),(1427,1071986469458256035),(1428,59379332751396),(1429,8523579471),(1430,18444782921879008325203193786251018258),(1431,25692551566076142780907540),(1432,499930348118155300),(1433,46734747705364),(1434,1040449724778659998),(1435,1040449724912951449),(1436,128658296160306),(1437,11274772533),(1438,102266125508775),(1439,216059739791394),(1440,139652339761174),(1441,1071983719337238694),(1442,1085498367583903945),(1445,69521425968616984666505402),(1446,12080971835),(1447,61028734484559),(1449,10182981076687983411221),(1450,51682885197843),(1451,69824290562080),(1452,51682885148691),(1453,84023812842954239150112792),(1454,191869879681052),(1456,1270064574820999191),(1459,698236568872411421204048740375),(1460,486439892214521897),(1461,314470321617822842530077851676),(1462,1117019163908817064),(1463,98966449619093),(1465,6308864032),(1467,423388398255300637),(1468,62128715800605),(1469,968391030155190343),(1470,47834460495901),(1473,2287662005008608698387),(1474,1121523315708190921),(1475,51682885673030),(1476,102266796236910),(1477,51682885541955),(1478,10256777031044749778965),(1480,51682885574723),(1481,50583642480708),(1482,62129789575237),(1483,10182981049200192692242),(1484,2877989347712672481298),(1485,342297763620593673),(1487,60480052076579),(1488,999917328266616985),(1489,2693539924121657597989),(1490,34088082022425),(1491,495452590168531014),(1493,33852911673072115048087580),(1494,69826572542014),(1495,69826572148783),(1496,1116939440791920665),(1497,62129588052009),(1498,117661368910023),(1499,3025617336350179311634),(1500,83419239239165634297397269),(1501,1342130966160039973),(1502,737844302235972945069583220773),(1503,423388948615307290),(1505,1085496718383702182),(1507,252231819058339862),(1508,50583239548948),(1510,1148544913002586302),(1511,5503361059),(1513,999919526484476058),(1514,1459212463790161989),(1515,1148521271623344298),(1516,486421748863377444),(1517,104466155413658),(1520,31133049908326391303356434),(1521,58830784749615),(1522,15906717853),(1523,12080078889),(1525,860289795624386715),(1526,59380809244745),(1527,131952670523500),(1528,3136257265096450080786),(1529,1153061708111863998),(1530,69825095983159),(1531,59379332751380),(1532,508937546970218532),(1533,26106159122),(1534,25692736060538478311809058),(1535,59380205002793),(1537,50582903824409),(1538,1085496718316462281),(1539,53882177380402),(1540,571987942693027878),(1541,1062978720179380399),(1542,30789882757165),(1543,8523726927),(1544,8523751503),(1545,999917328266371222),(1546,47834460561437),(1547,14462756321575989264414),(1549,12080971813),(1550,423386199232012319),(1551,1486237360290619461),(1552,2804179850670448672796),(1554,1751970081485447198),(1557,1148547110146531482),(1559,837769594772381754),(1560,495452590437032015),(1561,1058450378587496602),(1562,1148550411634155686),(1563,65289927061787335118192776),(1564,1157565308611715307),(1565,34088887451677),(1566,34088618991645),(1567,1148554259925287102),(1568,8781695141206178521257),(1569,50583239802947),(1570,101553901346193908850819104),(1572,53881774465043),(1573,32989107314727),(1574,270246767524896803),(1575,62129319567395),(1576,1035932928931324066),(1577,1148548761762881719),(1579,8191322751511396016295),(1580,8523096095),(1581,1148547112294277310),(1583,70730646913616595026526302),(1584,12483289151),(1585,97927160848398211208609861),(1586,6107619350),(1587,101167351193623),(1588,69825095983166),(1589,1153061708312830135),(1591,6308986911),(1592,4899495972),(1596,1148536114761744543),(1597,30789345812518),(1599,986407080079646870),(1600,6107619398),(1601,30789882716180),(1602,117658147291287),(1603,968378385838825631),(1605,30789882634260),(1606,837739353639133209),(1607,32644797501184030200266770),(1608,2804202359321729925138),(1610,139650460450968),(1611,2089281330794276368109256260681746),(1612,69825163092048),(1613,1148547113099509926),(1614,544968543952085028),(1616,127006881923183),(1617,851282594758877330),(1618,8560050449808729636913),(1619,8523364145387386757278),(1621,69826371084375),(1623,4169315483214023999516),(1625,34088551882790),(1628,837769590007545894),(1629,427893096052129848),(1631,132506654728361),(1632,98532140231001996215779394),(1633,112162871140533),(1635,8486331036854419472534),(1636,62129789821002),(1637,1071986469458469059),(1639,306275564543836180),(1640,101553901341682612642054176),(1643,986391685037899923),(1644,59927544922157),(1645,62129789599789),(1646,1058467972988494019),(1647,62129655504975),(1648,8523669551),(1649,855786744746107034),(1650,423386199232077855),(1651,572008835561701407),(1652,1071983719337238697),(1653,139654083764327),(1654,7248076835),(1656,8523571255),(1657,6174728223),(1659,1747458785142210588),(1661,8523595807),(1662,1040415),(1663,7315496992),(1664,59927142178848),(1665,8523538463),(1666,109407715909714),(1667,7248601156),(1668,62129789821008),(1670,252231819259592726),(1672,91882494631631095138156576),(1674,855785096552456355),(1675,1071986469458370723),(1676,56826302738948395008434244),(1677,18777434771310937384439321413005049874),(1678,8523669583),(1679,968374537346662553),(1680,1148520721666203814),(1681,571989592027619366),(1683,131405465313438),(1684,579423041849062757504434585747),(1685,1148544913539522743),(1686,140201558532279),(1687,8560329686730864517286),(1691,255044061059652087295114666023),(1693,1153061708111470767),(1697,2039860),(1699,11208081511),(1700,1071984270166974655),(1701,1153061708111732943),(1702,1071984270166646959),(1703,12482682921),(1704,986406526565646483),(1706,122607896027295),(1707,571994493996662073095202496662),(1708,1121523313560445097),(1710,1153061708514443471),(1711,8670969634170376544442),(1713,9408924972109151068318),(1714,9408825884121323061434),(1716,1148544913472209071),(1717,7896107292886314451095),(1718,614076899398386931573699428514),(1719,119860459299015),(1720,58830784684073),(1721,56221839725553345283408008),(1723,1080990368768450622),(1724,77077876496054313656377531),(1727,62129319616557),(1728,67103315993896003271114898),(1729,75264155603631956639121576),(1731,121508719968428),(1733,77380661222659848177696918),(1734,118779765979503235483009042),(1735,140202699612334),(1736,121510733455532),(1739,463901551501918253),(1741,69823694262946899401441442),(1743,31132976175410885589000222),(1744,9408897943914652590239),(1746,62129789829167),(1747,38387527320874626991898654),(1750,963870384338944063),(1751,1153061707843092655),(1752,100065759666233),(1753,53880835039268),(1756,6308888607),(1757,72846488553457668425375913),(1762,140203773452446),(1764,8781695141206379913374),(1765,4464440851153048338457),(1766,855784546662473897),(1767,1148554260529266878),(1768,34155143051405231082799134),(1769,9408879927317589729454),(1770,1040435979809628329),(1771,60480052453443),(1772,77077839584549566758051999),(1773,132507192058014),(1774,131407411994782),(1776,1071983719337189542),(1777,179775251775516),(1778,1085494517078212766),(1779,113262516986039),(1780,8523364145387923792055),(1781,8523395679932774727833),(1782,9408807860375689478291),(1783,62129655324713),(1784,1040449724778561682),(1785,9408879922918737649830),(1786,1148531167496429742),(1787,1751936542487912466),(1789,999917329072120009),(1790,9408897951063156121801),(1792,481941791554527270),(1796,102815747006615),(1800,16108044356),(1801,4132561623149070090268),(1803,279253966913970214),(1804,1080992567791370308),(1805,8855473093253559672903),(1806,1787965339641208866),(1808,1058450378587398298),(1810,106663500800151),(1811,131957100282024),(1813,16108044397),(1814,17047404639),(1817,1040435979809579158),(1818,1080981572541087827),(1820,60480321019942),(1821,129758144225455),(1822,17046421566),(1823,17047478334),(1824,1148531167496462510),(1825,140201558532283),(1827,8486466154184122753109),(1836,128658296529007),(1839,14363033683),(1848,126456320934056),(1849,873787398487720084),(1856,102266662223934),(1861,14295711912),(1864,102266796236863),(1867,139654083764331),(1868,1035945575461929042),(1869,1148554260529397950),(1870,8892389109851255054537),(1871,131407344656581),(1876,1148544911861473449),(1877,46734747664413),(1882,139652339548342),(1883,954863182198333499),(1885,1080963973643755579),(1895,8670897547437199876254),(1899,16711631016),(1900,117661166788679),(1912,1049460773398061206),(1914,873798943896707223),(1917,56631023476761),(1924,1071985918628880557),(1926,986394983572717723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc09681590b85 0x7f406c86d5023e 0x1b8c2d485a70afa 0x13fc03e8361079e) (w 0x35434380b3015e 0xb403b80a51d3a 0x18f2059c6e310ee 0x4b40078553044e)) (q (w 0x3540598169016a 0x1dc74e868709fe 0x2bc1e785a90b4e 0xb403e8361014a) (w 0x38ec6a4860e80fb 0x1dc343807d0e2e 0x2bc1dd86e303fa 0x138a03ec02d014a))) (q (q (w 0x363c03e8d910a9a 0x1f63738077005a 0xb4343807b032d 0x1ee03b83d500fa) (w 0xd401c869114a1 0x69400d808c815f 0xa0c007880f1d9e 0xac078863f0d8e)) (q (w 0x35408f87150e36 0xd401c8e9d09ea 0x23c40fe80af07aa 0x155c03b8cdd0d0e) (w 0xeec371802d00fa 0x235a046c0a500f6 0x3c7678867030a 0x291c28d828300a6)))) (q (q (q (w 0x1ec1dd808d0a46 0x2940fe80af0072 0x337401686870dc6 0x1dc01a807d0aae) (w 0x15cc06a40538dce 0xb403b8e9d00a6 0x19fc01d4053814a 0x14c03e802d0d0e)) (q (w 0xb203dc077112a 0x115c2cf408d8526 0x15cc537803b098a 0x14c03d86871b22) (w 0x1b8c052802d03fa 0x1cc0e140b380ee 0xe4c57c8e810a5a 0x3c38d8369028e))) (q (q (w 0x1b8c052808d0166 0x2c9c784805300fa 0x1dc343857314de 0x1b9c03d8d91005a) (w 0x20dc5438844805b 0x27ea029c8431092 0x1ba203bc95b068e 0x1834620407b805a)) (q (w 0x2362668ada80fb 0x2963918d8b1041 0x263c2b7829516b9 0x1a059c9d516f2) (w 0xdac04882d519da 0x204a05ac2fb0562 0x35604280b51c66 0x84c33084910c51))))) (q (q (q (q (w 0x142c287889f07de 0xe4440940d98f3e 0x1e7406c80b501aa 0x2e2c05983cb0f2e) (w 0x179c320897d0d16 0x168c29c8843104e 0x2ad2059c02d0afa 0x3244509818f011e)) (q (w 0x20941e1807d0fd2 0x19044ad897d1302 0x1f9a047c261138a 0xae41588c910dfa) (w 0x25f44c086e10786 0x1fcc03e85c913f6 0x13343518b21011e 0x26f40428b8707ba))) (q (q (w 0x2cc2be85a90b4e 0x23e2d188591182 0xbec158893105a9 0x21437e881d1d76) (w 0x20bc5c389bd07ba 0x15f4047884910aa 0xb42d188c10d46 0x2272047c87710de)) (q (w 0x1adc67688b5052a 0x190432e88a71372 0x260446a8e1b07d2 0x13345c389bd1642) (w 0x287c2048c5f00a6 0x1e7414a877680a7 0x318c4dc86b719da 0x27ec4be865d114e)))) (q (q (q (w 0x211c42488450c82 0x2d646a88648167 0xe340428867014a 0x23c50f85a90b4e) (w 0x20ac05a8810814b 0x1ebc469804c816b 0xac415b80071032 0x2d605a86e10572)) (q (w 0x1864299801d0869 0xe44172807f0626 0xeec1e180a5016a 0x14e44c0864112fa) (w 0x13341308053143e 0x26f40428b8707ba 0x15f403d82bd0166 0x21cc047802d0b46))) (q (q (w 0x3560c485e0814b 0x24468d8be10c96 0xf8206cc3e90126 0xc4c30c8533003a) (w 0x206c1c882e51b9a 0x2c8446a8acd01b2 0x214052886b10c2 0x13345c389bd07ba)) (q (w 0x9842d380530166 0x168c50f807b057a 0x14e016857d011e 0x1adc1f682951bc5) (w 0x2c6c32083c30972 0x278459089e31a12 0x214c42a899b1c32 0x15f402988511086)))))) (q (q (q (q (q (w 0x14e2d1808f005a 0x1b7c17d82fd13f1 0x90c3a5407b89b2 0x77c2b58a37066e) (w 0x27040b2808b052e 0x229c3ee87f11642 0x1fc1768313034e 0x9841c882e505d6)) (q (w 0x23e266850b010a 0x1fb4052c60b1289 0x71402e40d98f76 0x1b9406c880080bb) (w 0x14c040805f104e 0x29403b40d9805a 0x1904052818c80ef 0x1f9a07bc7fd0b92))) (q (q (w 0x1fba08fc7fb0f76 0xdac046880315ca 0x2946a68a25023e 0x1a8c03b860901ee) (w 0x168c04080d90dca 0x21bc029802d00be 0x21ac2e4880880ef 0x1dc71a882f0dca)) (q (w 0x14c01680810b46 0xee413e85fc80a7 0x13aa03bc00f0c02 0x15402b808d8a62) (w 0x2141ee807701f6 0x13342be89bd170e 0x1a5436280c700ef 0x213451585a909ca)))) (q (q (q (w 0x168c2d38053071a 0x21c403b40a5805a 0x16a42728695014a 0x169c029838d109a) (w 0x168c42c802d0b46 0x21437e88a280ef 0x213442c89bd0f0a 0xb42d1857d00ee)) (q (w 0x2965c3885880ef 0x1a5405283dd1551 0x14c2be8077109a 0x213203bc02d0b46) (w 0x15f472340c7805a 0x216406385a300ee 0x130c6dc40d98b46 0xa439f87b5110a))) (q (q (w 0x2c841f589810aee 0x984437880d10ce 0x21345c380d9081a 0x14c016857d0d5a) (w 0x191c06a40f780ee 0x24c4428be10e7e 0x1f8206ac3eb0122 0xc4c0d38c7b0f56)) (q (w 0xb9417587f705da 0x260406a882100fe 0x21bc4338b2107d6 0x26f40428a1f04c2) (w 0x3dc1c6884d170e 0x103403b86ad0afa 0x2164016805301b2 0x173c46440538b46))))) (q (q (q (q (w 0x1f8206ac86710de 0x2f84172808b0626 0x20cc45182b70722 0x1b84024808504c2) (w 0x26f443784cd0b9e 0x3dc42680a510ce 0x168c01680530afa 0x14e2d1885900ee)) (q (w 0x213203bc2fb1581 0x326c1ee80d9814a 0x15f43918bf30506 0x3de029802d0b46) (w 0x168c5878aa91421 0x47e34f85a90b4e 0x168c2be80a5018d 0x3dc029811f07ba))) (q (q (w 0x199c26b897e81ef 0x24c5f08ba70a12 0x2b0416b81b30122 0x204c75b82fb0562) (w 0x13ac1dd87b6823f 0x133401e8b59001e 0xbb417487e4825f 0x212408f882682b3)) (q (w 0x20e4419411f9086 0x29442c83eb07d2 0x1c8c69d8867023e 0xfa441c411f84c2) (w 0x20cc43380a507d6 0x1d8a0c4c84d10b2 0x20340ac8bb114ce 0x56604282cf04c2)))) (q (q (q (w 0x2b3463d87c7191d 0x1fdc175830b034e 0x21430f81591b9a 0x13341c8812f1642) (w 0xfa44de80850412 0x1ab405283dd07d6 0x62406388671066 0xf5407b884b023e)) (q (w 0xb42be85a300a6 0xe62052c5a310b2 0xf5476b40f78c16 0x294016805f01ee) (w 0x22aa029cd8f00a6 0xedc4f540a58cd2 0x4be0058601023f 0xcc20acc3510e7d))) (q (q (w 0x6361a8839d046e 0xfa41f5807b1a6d 0x62c2cd8d0680f7 0x2cc4fd86411766) (w 0x211442388490cba 0x65e6eb897e8167 0x27c42ef89810169 0x1334285808f00f6)) (q (w 0x278c1f488a7143e 0x23e3c288a280f7 0xe405789391421 0x23c6b48283006a) (w 0x35a41d985f30722 0x2d6016850300a6 0x373a0d0c58b1839 0x17820d1c053071a))))))) (q (q (q (q (q (q (w 0x305439e82470486 0x15dc5be873e837b 0x1a5438d41c39302 0x68e0d1838d00a6) (w 0x197415c817900f5 0x21cc41988c912f6 0x1b84715826110de 0x1ee43384cd143e)) (q (w 0x140c43385c71145 0x14e403d869f11e2 0x2d402981a3005a 0x1f3c0cb407b818e) (w 0x20cc41085870b16 0x23c30f818910ce 0x1ec356869511e2 0x140c01682610e02))) (q (q (w 0x1ee05a80530346 0x21da05acb610319 0xfcc6c0407b80f6 0x47e005811e82f3) (w 0x1ec42c83b304d5 0x2ff20c4c0530346 0x104c65c816f03ba 0xbec0c688cd0dc2)) (q (w 0x10943c283c70562 0x2134419883f1042 0x236c06d83dd07f6 0xd409788290d56) (w 0xa0c1b488f10072 0x21640c48695148e 0xb4029807b0346 0x19c40448d9e825f)))) (q (q (q (w 0x101c29485ed0fc2 0x236c28d83dd023e 0x1b8465c82d7010a 0x21bc41082b105f6) (w 0x287c4268867006a 0xb402980391066 0x23c45238369025e 0x14c42c81890d2a)) (q (w 0x1ef4044c1a300f6 0x1b1471d411f80a6 0x226c6dd412f815e 0x101c211841d0406) (w 0xb5c04288db0a36 0x2db415885c705f6 0xda447880391042 0x9c6af82790506))) (q (q (w 0x1a7c5238715025e 0x1c5409788671066 0x47c03d8859148e 0x14c0d180890d3e) (w 0x226005817880f7 0x1fd203dc07b10ed 0x35a438a83910dda 0x14c04080350d46)) (q (w 0x1ee016807b00be 0x254a08fc6a10075 0xa341ce412f8382 0x17820bcc66f1842) (w 0x34220c4c64712ee 0x161c5c3418d8cc2 0x68e0e38df2832f 0x170a0e2c09f0975))))) (q (q (q (q (w 0x7262c589bd0262 0x19740ebc1b51155 0x1ab442288130166 0xa5432186b68167) (w 0x27ec033816a83b3 0x6d4442875d0c82 0x173c46a88a70342 0xfac0cb4067899a)) (q (w 0xcbc57981b682d7 0x1dec3d7896f0422 0xae415b8729000e 0x1b8415c82b71732) (w 0x7244e484c2832f 0x35c41df41dd8b16 0x43c01487b503ba 0xadc15c830b041e))) (q (q (w 0x260426685cf0dc2 0x23fc03d883a83bf 0x23c0fec72300a6 0x211a100c6ad005a) (w 0x19c41040b38166 0x804059886710de 0x20fa033c859005a 0x652059c3c71ac6)) (q (w 0x1dd415982a902f2 0xafc1ad41798e8a 0x1e4c0bc8a63073a 0x9145858733110a) (w 0x139c2f18a9909d6 0x2604243810f0166 0x208401d82fb0342 0x1ec26683690f0a)))) (q (q (q (w 0x1a3438d838f0656 0x7f443780c700a6 0x2ce016808f10b2 0x275c29a80c30fed) (w 0x1c6c38c865b0d86 0xd7c12681810162 0xe3c00483450696 0x14c01d80e701f2)) (q (w 0x1782058ca1f00f6 0xe74337823d0c8e 0x1a4c38d8369021e 0x70c0de880d0162) (w 0x26045f188850e92 0x14c437816b0342 0x287c266832b10e6 0x31c41082fb10ce))) (q (q (w 0x2cc03388730192 0x19e016808f10b2 0x39c07c800d0d55 0x1c8c349808f8076) (w 0x14c629838b0e32 0x27b2058c06700f6 0x2ce3918a1911fe 0x1d644c4801300d1)) (q (w 0x3aac27587411922 0x2b341e3820f0572 0x1fdc46686e115a6 0x1814303883f0f0a) (w 0x30e4378833099a 0x68c39e820f0fed 0xf1c1e1883f1152 0xadc56689b5021e)))))) (q (q (q (q (q (w 0x39e41984cd134a 0x1fdc46f812f1de9 0xc0c18587e1101a 0x2824449412f861a) (w 0x7220bcc71b0726 0xa3436a88850966 0x18fc0348ba50516 0x1d641e18a9909d6)) (q (w 0x2c2c39e87411152 0x15b40bc87f7041e 0xae415b855f0ad6 0x1e144d280e70556) (w 0xda44378833099a 0xec13d812f090e 0x14c346871b0726 0x14c05980c300f6))) (q (q (w 0x216406380b100ce 0x38e46eb81968167 0x2864352865d090e 0x173c26682cf10e6) (w 0x10ba061c86f10ce 0x219c2e7853511ee 0x69c71c40e790de 0x26d42af855905d6)) (q (w 0x14cc07383bb143a 0x21bc01380d5038a 0x1b0432d84cd10ce 0xec1c987190e36) (w 0x216405888330186 0xb403380c70166 0x35629c805300f6 0x307c10886731171)))) (q (q (q (w 0x1c39487af110a 0x26d467980e78786 0x1c3da81dc825f 0x1dca003c3c301ce) (w 0x1c68385e30c8e 0xadc15c8ad303be 0x15b426685cf0dc2 0xae415b812f0ad6)) (q (w 0x219c2e784cd0dc2 0xda424386ad10de 0x30c06a86930e36 0x2cc42c80b11066) (w 0x14c29c807b018e 0x21ba003c87700ce 0x316c01d40679c72 0x14c00386a900f6))) (q (q (w 0xe3c03d803a8163 0x125c50c40b18162 0x1c02980b10d3a 0x2ce6fa8a508163) (w 0x326c061c18103a1 0x181c36284050c6e 0x208206ac6970c0a 0x69c419807780ee)) (q (w 0x357c39180d50bf6 0x294434b871506d2 0x2c4003807b00a6 0x1da405a83be81ab) (w 0x6d40d988850122 0xdac516810f05ae 0x20840b581a10562 0xbec41040b5899a))))) (q (q (q (q (w 0x213441980b501cf 0x43e1588ac8816b 0x2d642c80b510cd 0x2d2097c66903ad) (w 0xb4058853901aa 0x1c6c61c8718816b 0x1c05a8df501ab 0x2ab205ac05300f6)) (q (w 0x1a74116855d01e2 0x1c54391816b88ae 0x1c02980b50d3a 0x23a003c8770162) (w 0x236a047c07b00a6 0x2c60a8814d03d2 0x20f205ace2b1059 0x38ac05a886b17da))) (q (q (w 0xec0588c3e816b 0x65e029800700f6 0xf744338a1f0bd9 0x2c452381970cb6) (w 0x1c03d803b0347 0x258c3f041bd80a6 0x14dc6d884330022 0x146474f80850142)) (q (w 0xb40de8d6511c6 0x1a94360808f004e 0x2c45238719032e 0x1c029807b0076) (w 0x2ac0d188da8023 0x14c03d803b0022 0x2846094011800e 0xf1c5d1893e811f)))) (q (q (q (w 0x30d2058c0770fee 0x2c441941978382 0x35446f88197107e 0x157c063857b0252) (w 0x15742ab83dd08a2 0x53450c8b4511b6 0x1a5c059836902a2 0xec6d0802d14a2)) (q (w 0x44029807b000e 0x357c6a8800e8163 0x69c65283a0818f 0x269a03bc07702ca) (w 0x31c5b680770332 0x4a41b48423004e 0x1f842ae84510af6 0x36c4016814d0aae))) (q (q (w 0x2c446d8407011e 0x54428d8da11abe 0x1ec01d801101aa 0x3684419800700a6) (w 0x1de03d803b0022 0x2c601685371695 0x4403b839301a9 0x4603d80530076)) (q (w 0x1de30b87d1148d 0x8bc6948a8119ad 0xb400788b11342 0x2f4a063c07b00a6) (w 0x3140ce82cd067a 0x2b42fc86e90196 0x31c0048de502fa 0x86c46d85191432)))))))) (q (q (q (q (q (q (q (w 0x2f3420186a10a26 0x274c008803700f6 0x5f6016800700a6 0x1ba40cc81f70305) (w 0x15ec24186d50546 0x26840798341018e 0x28642aa855d0192 0x12941fe849f148e)) (q (w 0x1ec02983dd095a 0x287c0168011000e 0x9340cd40c982fa 0x2d20beccc3059a) (w 0x11ec258865b0d26 0x21340be84490aaa 0x2b46c080cb018a 0x1ba444580c70012))) (q (q (w 0x274c008803700f6 0x32428c88db005a 0x2292056c00700a6 0x3ec1a0800f14de) (w 0x316c6bc88c501e6 0x2b434e845711d2 0x2b60088007005a 0x314c38c86930e45)) (q (w 0x4402980ad0716 0x1c0088077015b 0xdc37a407780a6 0x33c0f58c50816b) (w 0x59c68f8313059a 0x361c02880f10dd2 0x157459180091342 0x129405889eb0aaa)))) (q (q (q (w 0x2d401b802d07ee 0x20d2062c617148e 0x2f9436a81f9059a 0x36c0288ca301fa) (w 0xb347404051803a 0x195c09486d503f2 0x155c4d08d870af6 0x2c4219801d00a2)) (q (w 0x28c16e8449093a 0x31446d8d651bda 0xb401b807b13a6 0x5ac05a802706d2) (w 0x185c52380771432 0x2b402980070022 0x466ec8c78800f 0x1c6a003c00710ed))) (q (q (w 0x17c03d8053023e 0x1992013c007005a 0x1992028c31b0632 0x17c49b80211ae6) (w 0x144003802d0102 0x7a42528b230dca 0x86c0138395080a 0x17c03d805313a6)) (q (w 0x14601680070102 0x5e203bc2a70465 0xb4040805f0c16 0x1b941b08076815b) (w 0x11240788031015a 0x155c2aa803b001e 0x1de329802d0102 0x26c2ff860b0cc9))))) (q (q (q (q (w 0x4a4372805505c2 0x3c22485510af6 0x268c03b803b0962 0x9c1ca870f00a2) (w 0x86c38e8ae10102 0x17c03d805313a6 0x2502028c02d000e 0x1ec38780510c12)) (q (w 0x9c003802d00be 0x14c47f803a804f 0x1c016805f00f6 0x9c05a803a80a3) (w 0x20402f807b00a2 0x1ffa013c02d000e 0xdc016805f0fb6 0x9c029871b0726))) (q (q (w 0x10ec2fa4051800e 0x196c4a440558aba 0x1de003871d00a2 0x101204dc60b0399) (w 0x1bbc21740ad876e 0x20ca058c60907ea 0x297406980b58c06 0x50c37286f10dde)) (q (w 0x17c05888290d56 0x1dc01380370102 0x14c0168ae113a6 0x360a058c0070e3a) (w 0x31630483f5039a 0x3144148d570d55 0x274c57080b1006e 0xb4040805f00a6)))) (q (q (q (w 0x1dc003871d004e 0x152028c0510e1e 0x9c38c865b029a 0x14c02887150d1a) (w 0x9e016800700be 0xb404086d700bd 0x101437685f880a3 0x2045288d5f00a2)) (q (w 0x17c01386970e2a 0x146016800700a6 0x115c53c87030629 0x2cf431b40558166) (w 0x155c03bc9a114aa 0x2fac02886090bf6 0x294434b84f300aa 0x1ec029805f004e))) (q (q (w 0x14601680070102 0x146c03b86f90bf5 0x2fac57c80510aae 0x13cc040807b00aa) (w 0x9c34b871514a2 0x1c029802d00be 0x9e49182d4800f 0x1f7a016c69f11e1)) (q (w 0x4c416b405185f2 0x197c66440538266 0x16f41dd898680ab 0x2e9203bc9b51902) (w 0x1da03dc28d06da 0x2c62b080778afe 0x2ce2d780070b65 0x14243b1800307dd)))))) (q (q (q (q (q (w 0x1cd43d284cd137a 0x31e0a980b2818b 0xb92032cb3d00c9 0x175c37040c9937e) (w 0x217c2b0884c8197 0x34e2b28160819f 0xd12078c64919ed 0x205a07dcbdb0dee)) (q (w 0x220c61740fd86ee 0x33c442f411f95aa 0x2084098c87b0253 0x21ec2c1885e8267) (w 0x5661a98158829b 0x15fc4118007102d 0x19c431241618b12 0x2846ed41678882))) (q (q (w 0x2c720b5c93b168a 0x18c27441798982 0x26ac0a9851c80c7 0x18240bec519024e) (w 0x26aa0c1c52707f6 0x217a0cbc51702a6 0x1c9a0cdc5311726 0x1a2c273419d899e)) (q (w 0x1c5c25787188347 0x9cc38441bd8fa2 0x52448f41c38e0a 0x6c58080a313a2) (w 0xe4c0ea803a8393 0x44456b41cd8722 0x62c0008c8b0582 0x1cb4221810883ab)))) (q (q (q (w 0x78a0ebc2b3056a 0x1f401d41dd8626 0x1f62d585ad07f6 0x2aa20efc60703a1) (w 0x3aa46e941e987f2 0x181c5e141eb87f6 0x11c431a41f7838e 0x7e6342864f0daa)) (q (w 0x17e20fec2fb1045 0x55451042018c5e 0x146c1fd85368407 0x7b4300420f8a42) (w 0x35bc10041ed8bf2 0x49c4d5420188ee 0x8466cd803a824f 0x84e28e81970a31))) (q (q (w 0x1c1a10dc5d115f9 0x2aea10ec67b06fe 0x390c48087191b5e 0x1224223421f9202) (w 0x89e67985bd01ca 0xea116c3871865 0x1c5438b8a2b02aa 0x18f423b845a8463)) (q (w 0x1a6453d42338c6e 0x1ca41e0873e846f 0x171c2e681b88487 0x199c18286b4848b) (w 0x51c0a282ea848f 0x30401f806c828b 0x3456f406d817e 0x71c303817e801b))))) (q (q (q (q (w 0x12ac0a9803a828f 0x93625780b282ff 0x1b5203ac075001d 0x288c01d42518546) (w 0x374212acd4b1a76 0x95e1b6836f06a2 0xaea12dc69318a5 0x1e243c880330b32)) (q (w 0x84a12ec493042a 0xfec5c2826b895e 0x268a137c5270c12 0x2cc0de8aab0956) (w 0x2fcc34b8a0b02aa 0x1a7434f803a837b 0x1f84393884c84eb 0x9fe2d58d5c84f7))) (q (q (w 0x5e2143c4010bf1 0xdc5274179878e 0x20c64a40378016 0x23f2144c6e5000e) (w 0x1c1eb426f84de 0xc8404f89368517 0xa6e5c4887a8527 0xa7629580a118fd)) (q (w 0xa2c6ed82930535 0x17c00380830cb6 0x47c41a428b8512 0x20c0038eb48527) (w 0xa7e0038289053a 0x1c21480db0525 0x182c14f803b0dca 0x241c003808300be)))) (q (q (q (w 0x17c305828b00ba 0x3c30a80368517 0x17ec2fc81c107ea 0x182c13780071282) (w 0x26c041829a806f 0xda041c05f000e 0xa2c041865b00ba 0xde371805f0512)) (q (w 0x17fa02ec1611029 0x58c2e140839bb6 0x161426e8b7682c3 0x1d24392802904c6) (w 0x98e3cb879d0ea2 0xa266f885171479 0x100c580815504b1 0xa2212cc52b1102))) (q (q (w 0x2c0444082590faa 0x228212cc31b0a56 0x15142a181050752 0xa2e39086fe8513) (w 0x3342149c0851a19 0x1a644a0429b96e6 0x1334476429f8076 0xa7e1cc829e8547)) (q (w 0xa9e43d8ceb0e0d 0x1f8215fc5931b59 0xc0443d42c582ca 0x217c2bf885885b3) (w 0x165404989bc85d3 0xd4059802c85e7 0x1194273402d8072 0x31ba17bc4cf0ace))))))) (q (q (q (q (q (q (w 0x196c74d42f98ac2 0x14a428f42fd99d6 0x372c41f430187ee 0x2407f43058fee) (w 0x2e00580fe8013 0x3a01ec03d001d 0x1cc007407180e2 0x1be037800e80e7)) (q (w 0x3a054c0a9001d 0x3a400740f581ea 0x3e077800e81d3 0x2ab2077c6970c69) (w 0x1a5c4a040ff8d0a 0x59e2e78166860f 0x91a18ac14f0919 0x1c0447042478b8e))) (q (q (w 0xc7e26088728633 0x90a074c0e91ce5 0x1cac2f085df0316 0xc5c29481c88647) (w 0x163c62c85be8393 0x145c6508704864b 0x5542d843278afa 0x17c28e8b010956)) (q (w 0x96429580a303c6 0x1c1a197c6e30636 0xcde336833186f2 0x192c1ab819317b1) (w 0x126c1348748867b 0xd063d48aca867f 0x6f21a3c0850a21 0x9ac44741bd8bd6)))) (q (q (q (w 0x33ea135c8fd07f6 0x19e461843498b32 0x1145cb435b921e 0x16fc2348978808b) (w 0x52c005435d8b7a 0x52c00443619c4a 0x1314368436186c2 0x350c43b43638c0a)) (q (w 0xbfe3fb830b05fe 0x49a1b3c59d19cd 0xdae28e85190142 0x17fa065c2b30195) (w 0x14621bfc607038e 0xdec38543998c66 0x17c413885ec8757 0x1654045850a8767))) (q (q (w 0x390438c408b89aa 0xefe3348c168773 0xf0643988c310dd 0x1c5438b838d1579) (w 0x158c25a85bc871b 0x2e463243d38b02 0x24846e540b98afe 0x19ac2cb40bd817a)) (q (w 0xf5e306890687ab 0x165a07dcb6f01f5 0xf661a48749184a 0x18f21f0c60d1295) (w 0x379c18088bd094e 0x28c0f18cc70456 0xfc6675886687d7 0x219c439865d10dd))))) (q (q (q (q (w 0x1016373884c87e7 0x1a4203ec07d141d 0x100c28d871b02a2 0x352438a44098bf2) (w 0x7346ea440b8e2e 0xe4c6aa871a8827 0x102c6a689410de2 0xd405985f2882f)) (q (w 0x7346ac44198072 0x10766f38342839b 0x2fe0b28309017d 0x3f2053c0a701d1) (w 0x3a63828707057e 0x332431586630429 0x1d043c4872d0752 0x63207ec5c90e8a))) (q (q (w 0x1734563418d8972 0xbe62c282f8857f 0x107e1f78af10795 0x108625c85810b79) (w 0x17a211c3171909 0x31142df44258136 0x242424c83ec884f 0x18020d5cb9f0356)) (q (w 0x183469744299bba 0x10ae18881c71baa 0xb8e171842305d5 0x385a007c00f0061) (w 0x2af46f5442386d2 0x17ac3778408885b 0x2132204c697157a 0x1c42c82e9170e)))) (q (q (q (w 0x17e41ee84090dc6 0x102607b860b0d2e 0xc62145c52b0515 0x2045c443199cbe) (w 0x1a1414580e981d2 0x10be371887b0cb6 0x217c4108bf510b1 0x20841778a2e8863)) (q (w 0x350c21880811066 0xa2e43d828b0dc6 0xbbe371831910f5 0x7c455681f91add) (w 0x52473980d700de 0xa74050851b029e 0xbbc1438b350a56 0x17ec0d381c10516))) (q (q (w 0x3dc3058321085e 0x1be1ee809b0812 0x1b8c09980810169 0x28604d84090dca) (w 0x3a443d406f80de 0x196c04d84090dc6 0x2d6305806f0bf2 0x2d4109852b0141)) (q (w 0x182c03785f90d32 0x3ac227803080df 0x286115822301ea 0x1c240e182d1176d) (w 0x2d64de80910546 0xdaa074c2b31c39 0x3ae30683fb0a52 0x2d8207bcddb1b91)))))) (q (q (q (q (q (w 0x41e1998339020e 0x188a099c7a507dd 0x1b8451f83390476 0xcc02580470f12) (w 0xe0c1c2849b165a 0x224454b837d15c6 0x183414f40478562 0xa2e2678ada8427)) (q (w 0x1d0214ec2d30a19 0x152c2a38b050aca 0x15fc003885c853f 0x38f2169c85710f2) (w 0x95c1d142ef85b2 0x1b212bccaf0742 0x1f84162801301a6 0xb7e16f8e728633))) (q (q (w 0x2212006c1c10019 0x1bcc48241c18ef2 0x1a4c12843218716 0x1e8c3a6436b8072) (w 0x2fc04c80c0885f 0x65a04cc1650612 0x283c46886050d1e 0x1b7c14e40c1968a)) (q (w 0x1d343be81b68613 0xe401a80b28863 0x10f608e822c886b 0x8161028253040d) (w 0x2c6c35b826317a9 0x81e32e804d10b6 0x35e0a1814b01ad 0x1e3a0a1c4c5086d)))) (q (q (q (w 0x3bd417342538e8a 0x4647394263862e 0x131c21c40d181a2 0x169409341198c26) (w 0x2912093ca0f07f6 0x2f8c5f043fd87fa 0x1ec3b08098886f 0x4741b040998026)) (q (w 0x1c067819a8873 0x2fa0cdc6e3109a 0x182417840bf8026 0xe2c55b44418336) (w 0x1a5c3468e26888f 0x66c52f86e50816 0x255c406440b8882 0x216420587e10dca))) (q (q (w 0x1b8c0c180cf109a 0x2162205c19b000e 0x9bc067884d12ae 0x11040cd80070dc6) (w 0x9be37287e1101a 0x8cc061c27d0185 0x17ec2fc83f907ea 0x1a5c20b80070d2e)) (q (w 0x102c38e84411c4e 0x2162119c19b0dca 0x1e14154826b180e 0x8cc0e684091042) (w 0x9bc372852f101a 0x11040cd800710be 0x3234419419b85e2 0x7360cd887b0102))))) (q (q (q (q (w 0x225a119c03f0ec5 0x33c443d426b8ea6 0x1b8c02f813084df 0x350a098c8210336) (w 0x20409442f19a9e 0x21ec41086e305e2 0xdc09442f18336 0x4c417887f700de)) (q (w 0xde0cd887b1042 0x1b940408be71065 0x1b8c01b84250fee 0x1be0678a26806f) (w 0x1bc42f4129909a 0x20fc371884d006e 0x1be0df81ac806f 0x4c61e485671369))) (q (q (w 0x2082178c0f50689 0x1c9c48d87e1065e 0x217c267887b1a86 0x66c0a680cf109a) (w 0x319a197c6e300be 0x20845a089030636 0x133c43d827b1236 0x66c0a680cf10be)) (q (w 0x2134197885900be 0x23ac16c405f8dc6 0x2d04481808506d2 0xcbc42c805f101a) (w 0x17e371819b10f6 0x73442f80cf0339 0x1b8c372880d109a 0x246c5a780c4829b)))) (q (q (q (w 0x103465581c306ce 0x17c12c862c818b 0x5343f0819b10f6 0x204062885e833b) (w 0x67442c8b3b1066 0x1b9440685e7109a 0x66c43d86e300be 0x397a040c037029a)) (q (w 0x17c01b86e30306 0x15f45c28e2c818b 0xde02f80370336 0xdc040809b0c59) (w 0x66c02f887b018a 0x10408280e4806f 0x46008803a80bf 0x28ac13f8abd0771))) (q (q (w 0x221404b8bc68103 0x26e3af85810b0a 0x2b2062c03f05ad 0x25dc46540ad92ca) (w 0x158c4fa410599b2 0xaa45e3414d897e 0x66e34f8abc8307 0xbec1bb8cbb1235)) (q (w 0xc2c0d782da833b 0x6d41b982d4839b 0x93c67182ea836b 0x59c221820684b3) (w 0xef42ef404d809a 0x24241d98430840f 0xb84697427b8b8e 0x13ac755806884ff))))))))) (q (q (q (q (q (q (q (q (w 0x337c51a86b485af 0x3a437042e1969e 0x96218dc3c30bb6 0x1a4c12680c7029e) (w 0x10e41a140c78716 0x6e667681b884b3 0xcbe67682b305a9 0x22121dcc72317e5)) (q (w 0x37400743f986ea 0x88c050803b0896 0xaa41c1400f8452 0x37621c834a8143) (w 0x4740044223883a 0x314c1148abc8013 0x100c041440997ae 0x226044809c8107))) (q (q (w 0x1cb2085c10b0585 0x1a2c1e5440b855e 0xcb61968aee882f 0x1d045f8875905ad) (w 0x28c2d5830085af 0x2cb2180c1dd1a5a 0x23bc15880470002 0x10762698b2c808f)) (q (w 0x1072212c4e91792 0x9c416d441d8dbe 0x9c63a38749171a 0x30ea021c0430189) (w 0x1d5402180690222 0x3d4653406984e2 0xbac51e80cd05be 0x14842008de903c6)))) (q (q (q (w 0x25ba062c0a31602 0x3360db8175000a 0x1a0a025c04b1659 0x1ea439e40f59662) (w 0x3c2138c5bd02c2 0x2ffc4e182c10222 0x198c6d242db8322 0xde45ab803285bf)) (q (w 0x30f40b187c506f6 0x30321bdc7c70c9a 0x1a0431244018606 0x1d041e98645087e) (w 0x1cf21e9c5c90f92 0x37452b44398ece 0x118411340dd8302 0x80409542278752))) (q (q (w 0x3c2095c2291816 0x158c2a343a997f6 0x58c1e8429f853e 0x10fe003885e87a3) (w 0x1b2220c68d06fd 0x8340bd8019055a 0x1d5c39d85d30362 0x1ecc3da87490e4a)) (q (w 0x2eac26189730f62 0x1104433895507d2 0x32042e1808707ba 0x1584045850b146e) (w 0xba44e085650ac6 0x1c42f84d5058a 0x1ab43f0830d10b2 0x1b601b887703b6))))) (q (q (q (q (w 0x3b2043c2c50535 0xc82045c229070e 0x8a40cf81d30626 0x24145eb84090236) (w 0xee2076ca731986 0xdc74d411b806e 0x18dc0078634833f 0x196c6a382ea8363)) (q (w 0xd0c004834a841b 0x19e03388668013 0xbac0d38d270d42 0x2efa14dc65b0716) (w 0x1c42f884d019e 0x110670480088773 0x1204117802b06c1 0x8be25086d48057))) (q (q (w 0x219a1b0c7f90da9 0x71c629820d841a 0x1752221c38b05d6 0x2ca224cbe514da) (w 0x93c55e80c7045e 0x11240f781f50886 0xb9418882eb037e 0xac12c40b38716)) (q (w 0xa04111402b8902 0xe2c0038c6b1b16 0x1402063c0350072 0x101c61b85790836) (w 0x10d400389df0a4a 0x2104374800b00e6 0xd2c164811d0652 0xa1413e8c530686)))) (q (q (q (w 0xe401a820900fe 0xe2c17282eb000e 0xa6c0cf400b806e 0x12040e980b3062a) (w 0x2e005838b05d6 0x53c629865b00cd 0x2c0c0834b0012 0xe2c17581a7000e)) (q (w 0x2af4126819e8013 0xdc391400b849e 0x73c51e800a806b 0x2e004838b05d6) (w 0x2c629865b17dd 0xe2c17581c71c56 0x103c2f1400b8012 0x306c41f81e11902))) (q (q (w 0x1e1440688590fee 0xec0f483b90dce 0x314c2be824f157a 0x120406d800b0d1a) (w 0x2451e81c7039e 0x1c42f82eb034e 0x2b1442c40098716 0x1c42f857d157a)) (q (w 0x2ac03683288017 0x314c349803b013e 0xac06e8d210016 0x24042838b000e) (w 0x37dc2f14067806e 0x2ec1dd873d00b2 0x15942b185010aee 0x1f8416288af0abe)))))) (q (q (q (q (q (w 0x28c28a83a501f6 0x15f421a83030152 0x1a541118c53044a 0x1e1440680670072) (w 0x1c42f887710de 0x1ba400480850716 0x96c01d4067806e 0x2414190814b157a)) (q (w 0x37469083130592 0x1ce1c580070056 0x15f421a80a3115d 0x33c039869518a6) (w 0x2400380670dce 0xdc063872300cf 0x67c32d862680e7 0x1104105886f0f0a))) (q (q (w 0x19c71580730056 0x26004838b000e 0x1154252809d0a41 0x19e01b88768057) (w 0x8a401d8abd0055 0x2132015c8b31a2e 0x217c0678543099e 0x14440f4073800e)) (q (w 0x2082028c0371b62 0x2af203fc867021e 0x2766298409087a 0x27e55e871114c1) (w 0x2ce09589330075 0x55425388c50421 0x31ac38a82310e2e 0x2ee34386070d8a)))) (q (q (q (w 0x217c063cc8110b1 0x106405d85f907ba 0x1b205dc687000e 0xbac17281d3062e) (w 0x1b206ec38b02fe 0xeec07684330036 0x219c68385c71db2 0x1b14328864f14de)) (q (w 0xb406e8c6b0d8e 0x18fc3438c53088e 0x2ec003885f018e 0xb44082873c805b) (w 0xad43928c650d16 0x232c37083e902e6 0x135417d85c7053a 0xba441088671a0e))) (q (q (w 0x217c05d802d10b2 0x29bc081863f000e 0x3942a3402d80ce 0x3bec230896b0136) (w 0x1e343a082990ac6 0x137458287290ed6 0x64c370821b036a 0x17841548bff0316)) (q (w 0x2ee17d8d070b8e 0x22b426e87250edd 0x101206ec6e10436 0x25dc06e82b517e2) (w 0x27c38d8369065e 0x341c05d880d1986 0x1c42f85c70bc2 0x27e17d85030656))))) (q (q (q (q (w 0x208404f80b310cd 0x193c31f80070d5a 0x27445980670206 0x204362868714de) (w 0x279c3a4402d805a 0x158c2e189730e7a 0x171c18689c11196 0x21dc43382c50fc2)) (q (w 0x40c003885f06de 0x9842be863f14de 0x1a1c1b4871b157a 0x2060168833006e) (w 0x171477d85811755 0x1b9c06781291382 0x1f841868e81020a 0x20443b8867058a))) (q (q (w 0x40c003885f0d5a 0x20601b802d14de 0x2cf431e8d6f0a41 0x1c0ee8d1f0e22) (w 0xbaa04ec0a304aa 0x2af43888d6f00ca 0x1c3748b03127a 0x27401b80a304aa)) (q (w 0x2134267807e80cb 0xd3c124409d9066 0x136c15886e7101a 0x27403f84e109ba) (w 0x217c03288331042 0x20405b8103000e 0x29bc328864f0d0e 0x135403f4065805a)))) (q (q (q (w 0xb32040c83310b2 0x1e43fb8a590246 0x20340428c910626 0x31945c58e990d16) (w 0x1b840c282ab0572 0x341c26a85c71196 0x20cc42c82e910ce 0x19453780810206)) (q (w 0x1c42f863f005a 0x2765c58c9080f3 0x232c37085630572 0x171c68389c10fee) (w 0x219c3f0806d09aa 0x1e4419885905d2 0x1c42f80650102 0xb453781030c7e))) (q (q (w 0x2f0c59e88be80cb 0x1940de86c50402 0xb60038651005a 0x20fc3fb85c10251) (w 0x30d4003885f1066 0x315c38d40659272 0xba40394079957a 0x74403c81210dce)) (q (w 0xbc6b78b0f0c0e 0x19459e827d0302 0x10ec3438637000e 0x17e2032c02d01de) (w 0x1c452c4073815a 0x7bc37381190a66 0xd840bf814903e2 0x1c6c0fc884108e2))))))) (q (q (q (q (q (q (w 0x390c1da8d6f05e2 0x1814554830707ea 0x3bc00381e91272 0x19460586871a2e) (w 0x392040c037005a 0x159409b8b550872 0x152c63d800b15ee 0x1fdc26a830b0a86)) (q (w 0x217c42c82e9107e 0x69c195843b000e 0x1cc30381d118a6 0x2ed464d8c0b1a2e) (w 0x19401680ef0102 0x326a005c0670d0e 0x2cd40598c5303be 0x302c00588b3157a))) (q (q (w 0x1a1c00380651a2e 0x734410400b805a 0x2a403388670fee 0x21401d84b108aa) (w 0x1c6c1b48ef10406 0x19601b861b157a 0x1c6c039c2030729 0xb141cf4081957a)) (q (w 0x16c5f8409f8fae 0x133c27384e900b7 0x27c42687e106a2 0x3bc4051883300ce) (w 0x112c06780310206 0x8840408d2d1bf6 0x5b468b86370c6a 0x217c365861b00ca)))) (q (q (q (w 0x1c54005802d000e 0x1a1c55e871b06d2 0x2eac2e24065806e 0x1fdc1628efb017e) (w 0x20cc1a8835310ce 0x28c033809f0fc2 0xdaa040c369010a 0x3a2c067409f893a)) (q (w 0x121c2908081015b 0x2c00386ad1a5a 0x1c6c03986870e36 0x27a039c687157a) (w 0xb4343863503e6 0x1c6c03280731c86 0xdaa032c687157a 0x186c31c86d50496))) (q (q (w 0x1a1c1fb84a5093e 0x1ce01b800b005a 0x206343802d0c69 0x35bc017847104a1) (w 0x19401680070102 0x3bc430d402f8d0e 0x1cc01d8151005e 0x1a1c55e871b00ca)) (q (w 0x38ea017c0370016 0x2b2032c02f005a 0x2cec4194073800e 0x4840ee88ae8103) (w 0x1c6c2be8e7100e6 0x195403286870016 0xbe343802f00ca 0x1a1c629808b1579))))) (q (q (q (q (w 0x5945dc4065805e 0x1e343aa83351a22 0x62c58287250f0e 0x365c4b084cf09ba) (w 0xc0c16186e10436 0x2034155834f0b8e 0x1c42f883310ce 0x1ec4213407383b6)) (q (w 0xadc0e48725058a 0x20fc1e183c90572 0x133c4db84e70dc2 0x20cc433884d0b8e) (w 0x1cc37380cf0117 0x1ce003885f0c3e 0xac437084cf0809 0x171c04fc8331042))) (q (q (w 0x1cc003885f10ce 0x2c01780670d5a 0xccc0da8b1e815b 0x32740c586e1160a) (w 0xf6c406834f0b8e 0x13c41988671042 0x1ab403980ad144a 0x2c003885f0c3e)) (q (w 0x1ce01b8067005e 0x34440b181650491 0x32740c58b050f1a 0x2b626e84cf0552) (w 0xa6414f896b01c9 0x1ca43b5878d0136 0x11b42f1818b160a 0x1f1c2b18efb08c6)))) (q (q (q (w 0x6d405683590176 0x1b8410d8d9709ba 0x208440685c70552 0x1ab401b804f10ce) (w 0x2c003885f0c3e 0x19c01781db0a06 0x13e03980650656 0xc40b480750259)) (q (w 0x6c419d844b0056 0x22cc68b86370c6a 0x1c2ba85ab0e36 0x1cc027802f0472) (w 0xee2017c687005a 0x1c6c615857d01b6 0x1964598e430076 0x19401782cb07f9))) (q (q (w 0x1b9c343802d00e6 0x33643e3402f809e 0x12464b8c8f027a 0x171c18583e90dc2) (w 0x15942b18c8118ca 0x13e2c884d50fee 0x2082032cb550a89 0xba403687e11376)) (q (w 0x1b6003885f09aa 0x50a039ced9018d 0x46204dc45b1ade 0x18d4309809b08e6) (w 0x1a1c039801b0a5a 0x2c0178867005a 0x216204dc00710be 0xbc04d80b380da)))))) (q (q (q (q (q (w 0x187c02788588137 0x89a06dc00710be 0x150c2a285e302c6 0x306c2df85c709aa) (w 0xf406d885905d2 0x187c090832b1a2e 0x26c43b800710be 0x1a1c35688670dce)) (q (w 0xdc017800b005a 0xba426a8542807b 0x26e003885f10b2 0x13c03686130431) (w 0x217c356886700e6 0x19c04d800710b2 0xb2c31a843b076e 0xb4343861f007a))) (q (q (w 0x325a016c00b005e 0x2c845aa830b07d2 0xbe464085910262 0x219c42683b90fee) (w 0x1c42f885905d2 0x6c03b403d80ce 0x2134039806d0c26 0x33c42f885910ce)) (q (w 0xbc016803d000e 0x70c3a440078016 0xdc30e400b99fa 0xbe01b86e8805b) (w 0xca201ec0370e3d 0xdc6b6404f806e 0x1ce01b80d480db 0x83a03bc03705f9)))) (q (q (q (w 0xdc169409b806e 0x33e05482ea806f 0x19a06ac24110e5 0x290206dc80d0606) (w 0x71c1f08205054a 0x19e433d876081bb 0x3961f38ba716b6 0x217a076c55d10bd)) (q (w 0x183406e40fb8aaa 0x28c49b40dd8036 0x3e115800e8207 0x7a2081c3170205) (w 0x1a3c1b1410f8d1e 0x47630684128233 0x250a091c3a7083d 0xc0c19e412b861e))) (q (q (w 0x4de1828066825b 0x4a2093c12715e9 0xbd405041298a72 0x1600281aa8143) (w 0x217a0a1c6df03ad 0x116442f414988a2 0x5562d0885e8297 0x217a0b4c45710bd)) (q (w 0x3e442f416d8b4a 0x3ce079885e81f3 0x217a0bfc57310bd 0x155c42f41819e1a) (w 0x40629c81008357 0x9fa0d8c5390b61 0x133c04641b585ba 0x73636e8308811b))))) (q (q (q (q (w 0x50a0e7c2ad03a9 0xa0c0ee41438562 0x71c04141d19a3e 0x2bdc1e840838c0e) (w 0x1d2a0e9c4c10b86 0x17142c285810aca 0x10445ca8b9b122a 0xa4466d8aed082a)) (q (w 0x32ba0eac4c10d72 0x75e2e28cff0aca 0xf440b28b950029 0x16143a6873903ae) (w 0xa440ea83e503a6 0x130457686b50d72 0x173c6258e00802b 0x75e078898e83ab))) (q (q (w 0x313c39a41df8e92 0xfb43d087a50e52 0x192c357827083c3 0x1d243cc84171a0e) (w 0x7a63348667077e 0x74c0b0815d03bd 0x75a0b0c4c1122a 0xbe444341d3821a)) (q (w 0x19404a41d78786 0x13541f787a50eca 0xd40de40658916 0xd46354095800e) (w 0x25634b8007012a 0x341209bc1370fc1 0xc6441f41bd8afa 0x1d042b08aa90eb2)))) (q (q (q (w 0x1f845bb89c1037a 0x6f642c84d50afa 0x1b9c15c82d71099 0x1b845bb82bf016e) (w 0x191426a82ff037a 0x21643fb87850c8e 0x1c6c2be886f1066 0x2421f8e2b0d1a)) (q (w 0x6f64068dd5012a 0x2f3438d8d690021 0x1802008c1bd1a56 0xe44696840300f2) (w 0x1c945bb873c80f3 0x15fc1ef82b9056e 0x19140638c0709aa 0x1e1442c883f0c8e))) (q (q (w 0x38ac087886f1066 0x44696870f00f2 0x4604a8009087e 0x20fc03cc6e70251) (w 0x10fc7158119018f 0x38aa087cd2d0c7e 0x2034008810f11ce 0x2ac1064011812a)) (q (w 0x2af4696803b0e36 0x1fdc6b881d6812b 0x22c27382bf0572 0x1ab424385610dc2) (w 0x24419886f143e 0x21342678867000e 0x2c94457408b887e 0x2540ee85610d2a)))))))) (q (q (q (q (q (q (w 0x10fc426808b1a5a 0x22e40680110dce 0x22c715803504a9 0x2efc15b8ad88117) (w 0x13544da83c30dc2 0x20cc43786470c8a 0x158421f857f0012 0x287c21f86e7109a)) (q (w 0x53c080409590b2 0x43e2b680628203 0x4660b681550075 0x53e06280a31c66) (w 0x22e44b783ad1329 0x6f644287790b92 0x22120ebc675181d 0x19dc0efccfd11de))) (q (q (w 0x23b400541ef8e0e 0x146c04780888017 0x4c21340899602 0x208400488328027) (w 0x33045a7842e811f 0x135465581c306ce 0x4060808e7283e3 0x18d40f981490061)) (q (w 0x7ce0a586348063 0x3cc0f98aaf0301 0x189c33a844483e7 0x5a407d41f58c56) (w 0x7e61e7888881f7 0x2212100c37307f1 0x50467242058b0a 0x171c33388d88413)))) (q (q (q (w 0xdc17d805c8417 0xde380811f0e12 0x7fc0a88279072d 0x6640df8d1505ce) (w 0x5461cc851a80bb 0x6a432282530531 0x9941e98b05065e 0x12dc2c085c2837f)) (q (w 0x37618b80dc83ff 0x7ce0f980f90d11 0x32ca01cc0390361 0x15dc1d08c3d037e) (w 0x6fe2e482a90dc2 0x422106c5631df5 0x170a001c003075a 0x59410680d31756))) (q (q (w 0x52e0a581f88213 0x6c4054801d1515 0x2cdc05589a312b2 0x764688a0f07f6) (w 0x7e60b18565125d 0x3c2107c6491315 0x57448b421986b2 0x14241f481e90412)) (q (w 0x7a60c585e282bb 0x132104c5651805 0x1cfc102404d8316 0x25e42e285c30aca) (w 0x1160b180448443 0x1304107820b0441 0x562e380150cd2 0x2704397875b16a5))))) (q (q (q (q (w 0x150406f853f02e2 0xb0c4e6833309ba 0xaac10d86e112c2 0xab4205420b869e) (w 0xaac1aa810a841f 0x18e2b480628217 0x2eec36e8b830e55 0x3c43c48b2912a2)) (q (w 0x13ac01988850e92 0xcdc2668d031d56 0xb210dc3c711de 0x1b84013824503b6) (w 0x133c588422385aa 0x32bc07886b6844b 0x2d626680b4844f 0x4ce39a80030265))) (q (q (w 0x10c467682191899 0x6da10cc74905b6 0x8fc1cf417782ee 0xcdc09942298742) (w 0x2e1c1518d030e12 0x4ce267859313ca 0x8ae1a483831b4d 0xaac1a78bbd12c1)) (q (w 0x8c658585c4845f 0x11c04280b70135 0x1f0c290404795c6 0x26e68f80a3034e) (w 0xcc4bc878f0451 0x8fe0c785e08473 0x1242e181650ec5 0x59667e86e104d6)))) (q (q (q (w 0x2efa09cc1390929 0x8fa02fc4e900be 0x232a11fc5c90c8e 0x462120c64712e6) (w 0x1782122c09b03a2 0x1d22124c64712e6 0xe8c1cf87b104ce 0x92e0b18111084e)) (q (w 0x68a02fc4cf00bd 0x310c07441a38ad6 0x61c46640e98dbe 0x163c11c4005800a) (w 0xd4c1cf42398b1a 0x3bec567424d82c6 0x171c597873d0682 0x8aa127c7490eaa))) (q (q (w 0x8ae1bb86e10b8e 0x160c26783250271 0x43c02d41398ac2 0x94618d874c80b7) (w 0x31944d980b900c9 0x196428857f1902 0xecc11381f903c1 0xae43948885077e)) (q (w 0x1942e388a90dc2 0x13a411289b705f2 0xafc21084e70786 0x16041024065899e) (w 0x816535868283c3 0x14f43d481cf053d 0xa4a0e7c53b0a7e 0x25c0c14259834e)))))) (q (q (q (q (q (w 0x16fa04bc75f110a 0x1ca404b858500a6 0xae015863680a7 0x11a04bc60d024d) (w 0x2a5c448837d0afa 0x3e401d40478a06 0x290a07dc0fb0356 0x60e0c88b170d16)) (q (w 0x3ea0d5c55f0355 0x81435b40fb8232 0x13041e5420585c2 0x1c943a087970412) (w 0x53456d84dd160a 0x73c029414d95fe 0x2bfc56d84d509ba 0x62c2bb85c90552))) (q (q (w 0x14e0c68641133e 0x3844a681e1053d 0x38626d84dd0e52 0x6360798a6f03e5) (w 0x1e7439283cb03d1 0x28ea014c0290e7a 0x4f62ce8709027a 0x29a471680b510b1)) (q (w 0x9cc33e40b590f6 0x31a4655836707c6 0x45416341cf89aa 0xcc41ec41138226) (w 0xd243e3873d184a 0x1804665806c822b 0xda40d381ad0d0a 0x336463d81a510de)))) (q (q (q (w 0x1fdc31f82350c8e 0x1dac020872c834b 0x17342e5813b0a92 0x118c2f18ccf0db6) (w 0x106012846d08de 0x4ee66c81a505b1 0x4540b1811311f5 0x20419580410276)) (q (w 0x10640688731836 0x20fc2c98c0510b1 0x11ac23083c50a86 0x100c53881b0822b) (w 0x73c42c80c513be 0x1e6c02c8a430fc2 0x208439e87410e4a 0x454040822b0802))) (q (q (w 0x270c5ec834d0222 0x1e142e485cd0b96 0x29cc2f286db0dba 0x138443987f71836) (w 0x10440685e7005e 0xc0f8404190f6 0xbac1ee83468007 0xda416c81c706fe)) (q (w 0x164c6558c690cb6 0x280c067405989aa 0xda432d81c7050e 0x33c44728a4b1042) (w 0x21cc02c88590c0e 0x19f2020c87b0082 0x1814093405991da 0x1de410a81f48103))))) (q (w 0xef41e288850ee2 0x177c2bb81d70316 0x33e3c2886f0bc2 0x1840d38add1409) (w 0x13c3f08137017a 0x13e41f8c1b0fee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1416236170932673177553657668755956714502045742),(2,98531254769271510093078563),(3,17114734827),(4,140203437547703),(5,1751970080344432722),(6,8560329699376321863843),(7,1058457525413044379),(8,1148544910854299700),(9,831929559717267960025476964361),(10,508963388849201196),(14,628945479566604403169826365531),(19,71939646596686239668559922),(20,1987884138056710846524297591357458),(21,631421359829732677548913418393),(22,131957033337000),(23,1736884),(24,72846562344939210748952666),(25,222656339492894),(26,2105584),(27,963872587053523001),(28,1144036912643948635),(30,2105598),(32,76775312752005467303796792),(33,279253966913708051),(34,1243039682212929557),(35,571993285734641450166413352990),(37,151099661797484500113005693224586206969879),(38,1260139123480003810055887431170170320006250533),(39,272256303278404073175660087959803025260574),(40,12215058489),(41,279806791001856388031479980056),(42,69826572542026),(44,2576143351784164732487460591091742),(45,25692699243611524155252757),(46,628929761796811337279447785608),(47,85232738685098413414367262),(49,409874300838060057),(50,569517099772002850972004474934),(51,120),(52,18444782921879008325203194885762646037),(54,58639912838315223733813410),(55,8670811988390464225443),(56,873797844385079445),(57,140203504943294),(58,873797844385112213),(59,131954146926695),(60,12147449929),(61,32438747471897),(62,77077802691061421352493225),(63,126456051679291),(64,9372031483962671669449),(65,72846303995931193209331870),(67,12396896626255139029064),(68,8191327264457543139481),(69,1148536114761277492),(70,109957270380564),(71,140203436490806),(74,77077655112604680279466093),(75,9371986439170170626217),(76,212949263504058269380731191321),(77,8191322743264387473511),(78,232759024326443979986197250066),(79,837769598396547163),(80,572023676820955183),(82,62129319567398),(83,7932973739093930516628),(84,968380584794800279),(86,164715276627579997066807230162698649305128),(87,9408897951063156179119),(88,8560194548499231727701),(89,1148550410493304984),(90,139652338720823),(92,414381199335825429),(93,20106845333548643247949542830964645916),(95,40134926082070),(96,1085494518219448521),(97,100067035119783),(98,8523395679381139939481),(99,13423255643),(100,7010591510952688672853),(101,58829375463459),(102,449221575695813872622077860534568731607079),(103,4746398316668787238116398807236638),(104,534848735850987817417493872776),(105,51683153649689),(106,131956831412318),(107,7969822189595540005000),(108,117661972021318),(109,1474617),(110,8855477597407708258457),(112,2170443157765967389389111328784412),(113,252567273843949718159371812891),(114,314467903286721405686401712152),(115,12214804537),(116,1787979635305668659),(117,1040449724912836761),(118,122059347935322),(119,1148547663124029642),(120,213312839983132),(121,102814874558554),(122,2555858464789129534728651158093854),(123,8892375605648637223070),(124,102815008776282),(125,8670960624771561537626),(126,18777536205641271628728032954174111762),(127,1085496718316355740),(128,552179897286449376451544383579),(129,1040449723704877209),(130,56629010038829),(131,85232590976020240381853719),(132,277329702108178014587924611097),(133,265743167897477149),(134,34088618950685),(135,46734747344921),(137,418865555228098589),(140,122609976328282),(141,1148549862147285182),(142,9408879919618994905257),(143,139650460467263),(144,12483723432),(145,30830707804499984368853061),(146,102266796572775),(148,14227824713),(149,4464440851152645595156),(150,66528037216301),(151,62129319632943),(152,50033618231373),(153,38387564146800535206953018),(155,900812294651691044),(156,572018732441493589),(157,5152328796248825816743804634857517),(158,572013783363952671),(161,8052381560231234649366497159700526),(162,100616455331999),(163,1085494516138827945),(164,129206375243866),(165,8671010163268890681434),(166,2292177231887207589297929769467929),(167,69823399038483275766243418),(168,1153061707239325911),(170,122609976598618),(172,216059135631419),(173,414361954124242952),(174,18777597042973212283931973125321326648),(175,382836756598431752),(176,4169387549056345645102),(178,172882053575686626932721643401248332169239),(179,486447590541058127),(180,129206509461594),(181,1085494518219350169),(182,122609976205402),(187,10846928737761728200743),(188,508953492036329497),(190,1044962121640239302),(191,121510330343514),(192,873801142919979098),(193,97926976308889433707814953),(196,481939040359612461),(198,1085496715363180634),(203,8560329704325131124887),(205,1148549312391405783),(206,572023679371149367),(207,140203840618686),(208,47834259185695),(209,51682751430733),(213,122056126210138),(218,1044962119962255511),(220,10847171960179152715815),(221,727939572774482331711354249224),(222,2576138398814971036839143815856158),(223,20937612828438033358380670545979416608),(224,181974409265182),(225,8523595823),(226,855784546662342809),(228,968384433085554841),(230,463918595073040435),(232,968374537346736281),(233,14315182348092840542256),(234,481941789004464175),(235,8523702351),(236,62129789820973),(238,968378385771700377),(239,215512802377774),(240,215510655131694),(241,968378385838825625),(242,79791760677940109869613080),(243,8781695141204769185957),(245,9408879927317589729449),(246,1071983718196125861),(247,215512802746430),(251,1085496718316200105),(252,6107619357),(253,544969643732148272),(254,1144014369366941753),(255,50033081262112),(256,215509514051639),(257,118210789105823),(258,1405100773084005653182652234078193827925327902),(259,59380205166659),(261,2454426607311985175950534063358005),(262,56630956367897),(263,218257487732787),(264,69823694150352510267965598),(265,1058472919515340958),(268,164715442923043954983924258824457369739294),(269,314470926043992306626712813627),(270,69825901060143),(271,1153061707843297467),(272,3357667752271382167596),(273,400211945166682654925679585151531044192302),(274,6107603021),(275,117269973962218533369921564),(276,91882494640638294527115296),(278,1058448729051619482),(279,90069438150771360548692014),(280,1769961388169855008),(281,23576045938027306682605589),(283,1058472920455176358),(284,2576143346947354469223491378184232),(287,7181017129),(288,481941788735938592),(289,14499451614501533876242),(290,7932924209942986809434),(291,62129655570511),(292,481939039956869152),(293,2271857680153073309327107851264021),(294,34088820342813),(295,2089315995835902156735989317615644),(296,210474592535819600743568285726),(297,167680623869980),(298,1153061708111732919),(299,2292112855075860642838212300226588),(300,752184154657316917),(302,2576101250941131395784070798860322),(303,1783485383003439132),(305,7158160952250988773529),(311,17046396983),(314,140203773485214),(315,127558852419759),(317,31132717862433863353253918),(323,1071984270166909123),(324,15620295157486170393755917804812541970),(325,58829979689010),(327,572019280452116521),(337,69824827531343),(339,139654083698750),(349,1486240109874995269),(351,5503410211),(354,1245217),(363,1724207861448344020639297109688338),(364,17047142463),(367,62129655603247),(368,508966137359908943),(369,7896062248093545185435),(375,17047142494),(377,409875400551227423),(379,50033483980877),(380,6107602975),(384,9408807862024956977305),(397,14647097645578318176293),(399,16106790985),(401,14499627259835474739218),(403,8523400182979357761663),(406,4169247919873898913817),(411,8523751471),(415,1751961284318208030),(420,8523571231),(429,69825901379663),(430,4021813597016424824876),(434,13758865594),(435,69824827506719),(445,2576143351179701705578857365938220),(447,8892402627246200119465),(448,8523309087),(450,571987942693027871),(454,1153061708313059515),(468,508966687920586770),(469,69823015354399),(471,1468225710895726663),(480,131957099847722),(490,69826572410959),(491,1071983718397567145),(493,12483739711),(501,4766935774263393062232304699900057),(504,139654084739183),(505,131957100691567),(512,66524010659885),(514,1482836),(526,18444782939216516547439762178830483480),(528,62128581730383),(529,860218318844764198),(530,151100658779345903607340021569321378709524),(532,1058472919313989790),(533,1040442027123581097),(534,9408879927867479539865),(539,264950301456979710167518265362),(543,2089050),(574,9445818464106941358256),(576,8633932013241286017178),(606,62127574949958),(616,1085480771773603998),(643,3800421123141765840937),(664,13422469189),(699,7181082669),(732,427886498982330416),(757,1153061708111864023),(763,140203236450487),(797,103366643802266),(810,1071985916682657967),(830,33854018603831621241389086),(833,38085258972482823352860702),(837,6308864069),(885,1058448727709048926),(914,213859441066002),(916,216058464321554),(920,222655534088210),(921,220457182003228),(922,224855362748446),(924,3252489),(926,213310356422684),(927,216059135492124),(928,217708402933788),(929,220457316237342),(932,213860246470686),(933,2878034374362090684444),(934,217708537167902),(935,62129655570479),(939,3219733),(958,3252519),(961,3219821),(962,1917027),(970,59380540481577),(973,3252549),(979,56628808704041),(980,6577430605),(982,16108044324),(993,13355507750),(997,1080994768224878794),(1020,855786745417285800),(1087,100066833408057),(1090,215509513912350),(1092,1040442578087477443),(1096,69826370822199),(1104,2804202360970796040210),(1109,7382818854),(1125,7248601124),(1128,1040449725718405270),(1131,6912770084),(1134,69826572509246),(1135,1040432131384615062),(1136,139652338696262),(1138,8523571262),(1142,69824827506767),(1143,8523472958),(1146,8523472928),(1148,113262516822174),(1153,8523538494),(1156,6912786470),(1158,69826572509254),(1161,252231819259576340),(1162,62128715800608),(1165,8523595831),(1166,8523538487),(1171,499933647257067552),(1172,69824827318327),(1173,91817744195637),(1174,130857387212871),(1177,1085495069049020623),(1178,16040058942),(1192,59380205264969),(1196,1071983718397690025),(1197,62129588314185),(1198,842274297670394025),(1200,66524413337636),(1206,69826169856055),(1208,62129789829193),(1210,279253966779727917),(1211,34088618926117),(1212,351322555464122401),(1216,7181344845),(1222,69826169856038),(1224,32439351566358),(1225,69826169856087),(1226,69826169856070),(1227,1071984270166909135),(1228,8523571259),(1238,12818833502),(1239,69826572542046),(1243,50583239802953),(1249,544964695325745172),(1252,463922444504834121),(1255,60480052191267),(1259,495452590436704297),(1262,59380540547113),(1263,968391031162069145),(1273,69825095966745),(1275,62128581582873),(1279,8523726907),(1281,1071984270166532259),(1283,109408990961737),(1286,544969643463712790),(1287,1040453574143418569),(1289,62129655382057),(1290,544968544220520489),(1291,7583957037),(1304,140203504656559),(1312,1040435979876753577),(1316,1058450378654703779),(1317,8523726939),(1318,69826169856091),(1321,1148547113099444319),(1330,59379802611780),(1332,8523276319),(1335,132507057873052),(1337,98967321673826),(1338,127558851551271),(1354,1080947478352150569),(1355,69825297080375),(1356,7248633924),(1361,8523595835),(1382,5704925261),(1384,58830784667689),(1385,53881573171253),(1389,7181320242),(1393,571989592027619350),(1396,6107602964),(1399,62126433837081),(1401,544997681480040489),(1403,51683154042953),(1405,31132717844412317951049746),(1407,58829979541554),(1408,999917878961954969),(1409,999917329071923353),(1410,218259165700130),(1411,6107603017),(1413,216060276678700),(1414,572019282264154167),(1417,69826169520175),(1419,59378191736873),(1421,7584202829),(1429,8523579471),(1432,499930348118155300),(1433,46734747705364),(1436,128658296160306),(1439,216059739791394),(1440,139652339761174),(1441,1071983719337238694),(1442,1085498367583903945),(1446,12080971835),(1449,10182981076687983411221),(1450,51682885197843),(1459,698236568872411421204048740375),(1460,486439892214521897),(1461,314470321617822842530077851676),(1468,62128715800605),(1469,968391030155190343),(1475,51682885673030),(1477,51682885541955),(1480,51682885574723),(1481,50583642480708),(1483,10182981049200192692242),(1488,999917328266616985),(1493,33852911673072115048087580),(1494,69826572542014),(1495,69826572148783),(1497,62129588052009),(1498,117661368910023),(1505,1085496718383702182),(1511,5503361059),(1516,486421748863377444),(1520,31133049908326391303356434),(1521,58830784749615),(1527,131952670523500),(1530,69825095983159),(1531,59379332751380),(1532,508937546970218532),(1533,26106159122),(1540,571987942693027878),(1541,1062978720179380399),(1544,8523751503),(1549,12080971813),(1552,2804179850670448672796),(1554,1751970081485447198),(1566,34088618991645),(1572,53881774465043),(1580,8523096095),(1584,12483289151),(1586,6107619350),(1592,4899495972),(1600,6107619398),(1601,30789882716180),(1603,968378385838825631),(1605,30789882634260),(1607,32644797501184030200266770),(1608,2804202359321729925138),(1612,69825163092048),(1613,1148547113099509926),(1614,544968543952085028),(1619,8523364145387386757278),(1631,132506654728361),(1633,112162871140533),(1644,59927544922157),(1648,8523669551),(1652,1071983719337238697),(1653,139654083764327),(1662,1040415),(1664,59927142178848),(1665,8523538463),(1667,7248601156),(1672,91882494631631095138156576),(1675,1071986469458370723),(1676,56826302738948395008434244),(1678,8523669583),(1679,968374537346662553),(1681,571989592027619366),(1701,1153061708111732943),(1717,7896107292886314451095),(1720,58830784684073),(1723,1080990368768450622),(1727,62129319616557),(1734,118779765979503235483009042),(1739,463901551501918253),(1747,38387527320874626991898654),(1752,100065759666233),(1753,53880835039268),(1762,140203773452446),(1765,4464440851153048338457),(1770,1040435979809628329),(1773,132507192058014),(1774,131407411994782),(1776,1071983719337189542),(1783,62129655324713),(1790,9408897951063156121801),(1800,16108044356),(1801,4132561623149070090268),(1808,1058450378587398298),(1813,16108044397),(1814,17047404639),(1823,17047478334),(1825,140201558532283),(1836,128658296529007),(1839,14363033683),(1848,126456320934056),(1864,102266796236863),(1867,139654083764331),(1877,46734747664413),(1917,56631023476761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x181436982770ff1 0x1b6c005879680c3 0x18431f8a730306 0x1fdc01784e1081a) (w 0x1c1432d890306d2 0x2dac089835c8017 0x70c3828cfd03ae 0xdec2378b2a80c3)) (q (w 0x179c09d80610cfa 0x1c1467e8c1b0fee 0x38b4005883f0386 0xf45a6883310b2) (w 0x172402c400b901a 0x70c0058a730db6 0x179c42c8e2d0e0a 0x15f4580400b99fa))) (q (q (w 0x1fdc02780610a4a 0x3ea027ccfd1836 0x1a14605803102fe 0x77c61e8d8c8063) (w 0xb6448980a10086 0x21bc322804f1042 0x20441f8c710062 0xbc406863f0276)) (q (w 0x2d344198c1b0fee 0x3cc31d80fa8087 0xd340188a6f02fe 0x10c5398bd90f0a) (w 0x203460d88330016 0x21cc0208b4d005e 0x1e2c4ba82988017 0x7ec1d58269067e)))) (q (q (q (w 0xaac1a789ff1546 0x21a018c83318c2 0x309452087b1062e 0x240c38283690cea) (w 0xbbc0fb886f19fa 0x103406088591c5a 0xc5c6b584808087 0x2904175800d06fe)) (q (w 0x71c0fb865b05c6 0x240c177870506d2 0x3630388591c5a 0x5b41c4814502ad) (w 0x1b4a027c0f90156 0x13c6ed808309a2 0x8e202cc607038e 0x208416c891b0142))) (q (q (w 0x76c31f864500b2 0x1861bc8b1280b3 0x21bc2bb8059019e 0x33f40ed80310656) (w 0x2f0c495882080b3 0x20fc006805903ee 0xbc018803d0086 0x181c0ed8041101a)) (q (w 0x2e43d88730016 0x3632d83d705b1 0x160c26a80031901 0xe4108400391ca) (w 0x283c468801d02a6 0x179c206800310b2 0xc60b0883e803b 0x2d3409086eb003a))))) (q (q (q (q (w 0x24a4001401d8b06 0xf5c674882110b2 0x7401885e7081a 0x196c74b866d10de) (w 0xbc52583d50b06 0x8ba001c00b0d5a 0x70200ec83318c2 0x9b424982bb0282)) (q (w 0xf0402a89af175a 0xc6356886f1c22 0xda403681a717f1 0x162448186eb05de) (w 0x52c0908c1b0fee 0x2c0018031005e 0x1a6c14186548073 0x283c4688119064e))) (q (q (w 0xc4017803910b2 0xe600581210006 0x1ee40788b690add 0x245462c87430e92) (w 0x30442c48b791932 0x4dc53a8a948083 0x1d2a021c83f0fee 0x33f44bc83a306b2)) (q (w 0xf7425e8297025a 0x2164021852502fa 0xb418f828f0082 0x1fdc60d8039107e) (w 0x1ab4017880d09c2 0xe60058c110006 0x38b4481800d0e09 0x1aea006c09710b2)))) (q (q (q (w 0x31643a480f10736 0x240c5bc89150386 0x1952020cc110b12 0x8dc6ee803b070e) (w 0x6e2027c1c7009e 0x30240e987070d62 0x13c41082d90552 0x1d243bf8789003a)) (q (w 0x216419b8cfd0066 0x3441f831f0082 0x187c608803903b6 0x1ab440685e70062) (w 0x21ec01780030016 0x2c140d48dca8007 0x2bfc3708b530796 0x2441082a91226))) (q (q (w 0x1d043ad879b0242 0x10fc01784e10e66 0x21bc53986470c8a 0x1e1460d87f70bc6) (w 0x2e4068873000e 0x3272006c3551429 0x20cc004882106b2 0x1fdc60d800b001a)) (q (w 0xc4398007101a 0x21642fb88208017 0xd3c57f84d5015a 0x76c21f82ab15a6) (w 0x21cc003886f0c8e 0x6fc0ff8200801b 0x322c2f180450796 0x1d6c3cd8b050316)))))) (q (q (q (q (q (w 0xd6439987410e7e 0xaa457f86e1015a 0x3441980091042 0x76c21f87010bce) (w 0x1c43786470c8a 0x3442006c4e110e6 0xf141a787410216 0x21643c6807d107e)) (q (w 0x10fc56984d5160a 0x760ed88730d1a 0x1f43a083c5107d 0x2c14056885906b2) (w 0xaa457f86e109aa 0x7441980091042 0x177c2f085770316 0x1c437868d087e))) (q (q (w 0x3600681db10e6 0x1b8456982a9011d 0x1e14006800a803b 0x20340178873000e) (w 0x108c410400b8006 0x326c0d381c70236 0x2fec6d98724801b 0x152c2b28b5501e2)) (q (w 0x15fc6408bcf0a86 0xb201cc85909aa 0x17dc06185fb1686 0x3bc31b843b0072) (w 0x306c356843f0c7e 0x1fdc5d9886f0d2e 0x10340164039901a 0x1a2c1ee81230bf2)))) (q (q (q (w 0x21642bf8c8105c2 0x2d0a020c6ad0bce 0x402022c8d104b2 0x72c518819701a2) (w 0x14942168403015e 0x10c2fd82870bf2 0x20840228021005a 0x270c02b80410bee)) (q (w 0x29cc58b86db0dba 0x2ecc43786970072 0xbc27087f71836 0x1ab4001880d087e) (w 0x14c41040218016 0x53442c87e10206 0x15dc0c586df09aa 0x21bc70885e1003a))) (q (q (w 0x1ab421f8e2b0f0a 0x10601a85ea8073 0x216464083dd0019 0xe402086ad087e) (w 0x203401784e10042 0xe00586ad0006 0x2e109838f0235 0x384a006cb050f19)) (q (w 0xb0446585e30222 0xab40c58c8b0802 0x94c11440218b8e 0x23841b38be08073) (w 0x2f3c157887b10b2 0x2632021c5c70dc2 0x21bc72c8a4d019a 0x1d343be87350f5e))))) (q (q (q (q (w 0x3b2022c86706b6 0xec2027c11902d2 0x90c4ef846307ba 0xabc10788210646) (w 0x14e39f86e10552 0x1664108b7b04f5 0xddc383804b1419 0x1b7c5a989c300b2)) (q (w 0x1d5c3a684e100a6 0x33842e3835b110a 0x322a025c7e10a06 0x3bec025800100d6) (w 0x1d5c270873f0f52 0x171c1ad8cfd110a 0x2e5c680400199c2 0x365c6418bd9055e))) (q (q (w 0x138400083570326 0xd6c67e88850eae 0x2652000cce10b8e 0xb04326820f074e) (w 0x34440c889dd11ae 0x8c012835902c6 0x1e2c44287830e9a 0x171c1ad8cfd0e92)) (q (w 0x84394402599c2 0x10c4c984d709b2 0x2214012800110b2 0x171c1ad86ad19fa) (w 0xbc43d880d19c2 0x1f82000c00310ce 0xd64581817715de 0x38b416c83770432)))) (q (q (q (w 0x1c1c2f782270afa 0x33ac43987051636 0x33f43a4874d0efa 0xbc2e3835b19c2) (w 0x219c000880d10f6 0x97c0b340018006 0x7540c580e1160a 0x5ea010c34f12c2)) (q (w 0x62c0d989cf0c42 0x2ec3228741160a 0x8441980091042 0x1b7c43785770d5a) (w 0x171c003801d09aa 0x3414c4021887e 0xb041d181910316 0x841ac816303aa))) (q (q (w 0x21bc00e85770dbe 0x1ab42e3880d087e 0x132006c001000e 0x21bc3a785e112e2) (w 0x171c71583f31c22 0x82a00ec8731afe 0x66c1c6883307b6 0x138412a852302a2)) (q (w 0x2c6c0144021887e 0xfa4370815d055e 0x7e464084d50afe 0x5441f802110b2) (w 0x21cc6bf801d006a 0xbc27085c7001a 0x4406843f0006 0x6033800310ce))))))) (q (q (q (q (q (q (w 0xe34721819b00e5 0xffc21440039a96 0x17a40b2400d8076 0x2e1c4e487050346) (w 0x38b472f8b41123a 0x321a00ecd1d10b2 0x36c00040218712 0x20fc09e80e48003)) (q (w 0x96716885910ce 0x462001c0350005 0xa6062814f070e 0x2017c2bd0001) (w 0x2c2c12740438dce 0x2214630824d020a 0x213410e83811a3a 0x10c433883310f6))) (q (q (w 0x293409c404b805e 0x2162026c84d10f6 0x133c058807f0392 0x184c373801b109a) (w 0x10fc06380538002 0x166000804b1066 0x133c57482bf00b5 0x22c6838043109a)) (q (w 0x1ae0178833087e 0xf6c5f1824d0071 0x90403588331042 0x1ab421f80b3041a) (w 0x12c003886f10ce 0x16416287e103b6 0x16618080008073 0x2e2c34580491921)))) (q (q (q (w 0x7e468388cb1672 0x25426a857f18ca 0x219c003843f10b2 0x20fa024c0010fee) (w 0x10c02c806b8252 0x12c21f8e710092 0x92c08b406d8072 0x16142da80df06a6)) (q (w 0x1ce10681091756 0x4fc01f80d3191d 0x2fc09582070132 0x22c0b3822100e6) (w 0x124568820d0a06 0x35c42e786ad087e 0x219c3d3800710de 0xb14092802f0fee))) (q (q (w 0x219c01c806d0fc2 0x19201cc04b1066 0x158403f82cf00b2 0x10fc021884d099e) (w 0x285c00a403f9066 0x10fc01f883f063e 0x219c01c88730096 0x171417b8256802b)) (q (w 0x158417c810f0842 0xb14021884d099e 0x5441988730fc2 0x5601c804b087e) (w 0xfa45f08afb0149 0x1260aa8ba08073 0x237a025c42b0001 0x29a02cca41036a))))) (q (q (q (q (w 0x280c143803b00ea 0x1a143038cbf1266 0x3242032c00114de 0x38b4384406d89ba) (w 0x196c5a28e2c80e7 0x20cc00a89ff1546 0xc4c68c407590f6 0x6143f0834d0b6e)) (q (w 0x2cc403d839d0742 0x7dc6d387f7051a 0x27fc35685e70c3e 0x1ee0008cfd1546) (w 0x7bc4c081890e7d 0x208403d886f0f0a 0x38b467e824d008e 0x14c4426887b1546))) (q (q (w 0x318403a8043109a 0x11e00a883310f6 0xf24509846714c9 0x22143a4815901e2) (w 0x23bc1d0810d026a 0x3184551829715e6 0x12c3fb8043109a 0x21ec4198baf002a)) (q (w 0x2162025c04710e6 0x196c0d38b431252 0x12c41088911a46 0x12e43d8833002a) (w 0x378400f805d0151 0xc440e388df0206 0x281c2fc401f8002 0x196c42c801f005a)))) (q (q (q (w 0x213463089ff0436 0x20cc018861f0086 0x21cc025883f10f6 0x20cc4cc8015008e) (w 0x8c5b3401f90f6 0x41c0ba82170476 0x5d419c40238562 0x8c1118541160a)) (q (w 0x1d343b6877f0f12 0x23bc32d87430066 0x22446918ae3070a 0x3a441588b0d152e) (w 0x545d7801f1042 0x21cc025887b1066 0x1a2c04e401f808e 0x178415c857f03f2))) (q (q (w 0x21bc3c28a990dc2 0x4743fb8011000e 0x421f885909aa 0xcb400b4023805e) (w 0x1ce42e481bb0dc2 0xcc3a686830efe 0x123c14b836f06da 0x15140718542805b)) (q (w 0x13542bf8c810b76 0xa5c509802d0742 0xafc011887317de 0x1fdc2fb885909aa) (w 0x1c042f3840d023a 0x400882cf087e 0x25442024023805e 0x20fc00880070f0a)))))) (q (q (q (q (q (w 0xb601780010046 0x2146e2892d0a19 0x71c6ea88df0726 0x11e000843f09aa) (w 0x21cc0238def0fed 0x20fc2fb8859005a 0x4601780110046 0x10fc0038785013d)) (q (w 0x5400f80110002 0xa2c43740239066 0x18340f58dfd109a 0x1194036402d887e) (w 0xd4c35d8adb15fe 0x21bc71587ad1c22 0x1041ed8af3052e 0xac421f802d0fee))) (q (q (w 0x5400f80111042 0xb601188731066 0xf741b48a5301b1 0x18344ac8043004e) (w 0xea410240278d2e 0xa5c049809106a6 0x1fdc1ed899115e6 0x1b843c285c9004e)) (q (w 0x179c016885909aa 0x2084158843f0e02 0x20cc00a801f0022 0x10fa008c02310e6) (w 0x20fc00f800100f2 0x1f0c10140118022 0x347c0ee81a7072e 0xc343f0886703a2)))) (q (q (q (w 0x318403980010022 0xc2c3fb401590f6 0x8e0738010803f 0x181c02c4015802a) (w 0x540a3801e804f 0xda016c01105da 0x4443f805101d6 0x11e4cb84c88083)) (q (w 0x1b4415080650cad 0x11e30380470db2 0xd9423e81e70599 0xa1c5018071008e) (w 0xbb449a80010c0e 0x4443f80510022 0x5401e80370082 0x4401681fd023e))) (q (q (w 0x404d8866802b 0xdc4384857d1aee 0xb600a883310f6 0x21cc3838e970435) (w 0x213441f885910f6 0x37541b480431066 0x54016810301ba 0x1f8200ac0230002)) (q (w 0x4400a8023861a 0x20ca00ac011003e 0x5408e843f00a6 0xfc439402d8002) (w 0x400a811d005a 0x10fc021806a805b 0x44073802d002a 0x4200ac011003e))))) (q (q (q (q (w 0x1ba008c0150046 0x9a00ac0010332 0x72011c001063a 0x9e716870906f2) (w 0x1ab401181c910ce 0x4373884d10f6 0x10940c681aa805b 0x3ac2be80691cb2)) (q (w 0x29a4481870711de 0xb6441080b51236 0x1b9c426802d01ce 0xbc43d8011016e) (w 0x91443340378002 0xb3c011803d804a 0x401b887b016e 0x15b4610819c8047))) (q (q (w 0x2fdc212846f19b2 0x23bc0348043109a 0xb6441089030e0e 0x20fc67e802301ce) (w 0x2dc008832b006e 0x2392011c02f10f6 0x21ec011802d05b2 0x29040ee8024805b)) (q (w 0x23941b482d906ee 0x8c18e80b7005a 0x712011c00110f6 0x430280f70712) (w 0x1341228026804b 0x1ab4008802510ce 0x4021884d10f6 0x219c0828c20804b)))) (q (q (q (w 0x5ac2b6819d0ad6 0x1c1c05a8069084a 0xb64410890311de 0x441958cfd004a) (w 0x8c00f887b016e 0x960178043109a 0xb3c43d80b70079 0x70c11940278002)) (q (w 0x38b45a08b3311da 0x9c0148e5f10b2 0x20fc05b8011059e 0x9e43d8cfd109a) (w 0x1c1c034841d1665 0xb64410890311de 0x2dc0948cfd004e 0xbc426883f10f6))) (q (q (w 0x7c0218025005b 0x78402f40238046 0xf0c07487290ed6 0x139c37080cb05f2) (w 0x213426785611892 0x441958be30086 0x219c0b580c6804b 0x2084437843f004a)) (q (w 0x1c3c280110012 0x2282012c0010046 0x181441f8b9115ee 0x15fc3fb85f9047e) (w 0xdc30385f8806f 0xf7421b88670d1a 0xad464081a103f2 0x216426a86e10196)))))))) (q (q (q (q (q (q (w 0x21bc4108785004a 0x8c0038009087e 0xc7400040238022 0xde1898000804b) (w 0x201ec3110001 0xb34000403f86be 0x11e01781948083 0x3082025ccc30001)) (q (w 0x347c000404d805e 0x14e6ea800080a3 0x202cc1c50001 0xbc16b400183ba) (w 0xe2c71f8520805f 0x28c0108ca706d2 0xdc008805103c6 0x17e1c4805880bb))) (q (q (w 0x9d472180d71c41 0x6c0448d170d3a 0x9d40cf401b804a 0x166004838b00b2) (w 0xa9a032c9ad00a5 0xa40f1886706d2 0x10fc01b80230022 0x219c0bb88aa80d3)) (q (w 0x176406e86e107e2 0x1df40788eab0a62 0x340c19b874d0e92 0x1a442c8e5f0546) (w 0x2134167887303b6 0x10fc43d80230086 0xa41f5802680d3 0x9e21f80370022)))) (q (q (q (w 0x3aac1e385dd03c9 0x1d343a4873901e2 0x216472f82a31a06 0x1fdc14b8337004e) (w 0x10fc43d8069003e 0x10c4268873016e 0x20fa013c0231c56 0x1ae0e48069960e)) (q (w 0x21642c9806501a9 0x16443d884d00d6 0x2162032c0110046 0x26dc1b481330002) (w 0x1d240788569021a 0xf5414b83370692 0x21ec032801f0fee 0x21340138059099e))) (q (q (w 0x21cc008832b0086 0x12441f40018046 0x841f888f912e2 0x44014805103c6) (w 0x10fc01b802310e6 0x232c0b781b6804f 0x8c1f888671156 0x98a014c001059e)) (q (w 0x71c02f895d001a 0x440ed80150052 0x37bc00b400d806e 0x2fbc14b8ceb0376) (w 0x1df4006801f0fee 0xcdc681874d0e72 0x10c72f88ed0062 0x10fc43d802710b2))))) (q (q (q (q (w 0xb3c0118873016e 0x17443340018002 0x21cc0f1836911ba 0x8c02c887b006e) (w 0xda4064400d8022 0x164c021884d0e12 0x16443d800d10b2 0xdc01180110002)) (q (w 0x33a4021802c8003 0x237443387070cb6 0x21cc21f887b05b2 0x38b4011800101ce) (w 0x208421f887b1236 0x9bc410400d8002 0x14a42be801a802b 0x3aac27485310512))) (q (q (w 0x1b84159802f0ad2 0x192441080b71892 0x213426788730c96 0x3400a80110086) (w 0x18fc0118e2b0002 0x1a5c01580ee802f 0x18fc00b85c710ce 0x3400a80111c56)) (q (w 0x73200bc0010046 0x10c42682f317c2 0x4bc37082b3056a 0x441088730b8e) (w 0x3442c84d50046 0xcec0f680408037 0x23431b8bb500ae 0x1a5c077884d0236)))) (q (q (q (w 0x6c43380430016 0x18fc7158015002e 0x9401180010022 0x400a4017801a) (w 0x25dc023401f801a 0x1cc439487750402 0x1b8462483c30566 0x171c12388cb1a0e)) (q (w 0x219c01a821e804b 0x2134267801f004a 0x208443980110086 0x76c011800101ce) (w 0x94200fc017001a 0x21bc3d68e1105be 0x2c034402590e6 0x213417982e1004a))) (q (q (w 0x2fd4433887b0086 0x7c42c801b09aa 0x21cc008800d002e 0x2e01180011042) (w 0xcac579810d0099 0x8c43982970022 0x171c03b89d6801b 0xda416c811b10ce)) (q (w 0x38ac324864b001a 0x4073882110e6 0x5e00587f70046 0x21ec16c85b91235) (w 0x3200dc821087e 0x7e3ca8d0708ca 0x6c00a80350719 0x21cc14b80e70022)))))) (q (q (q (q (q (w 0x247443d40158046 0xad401c401b9042 0x141c484818706ea 0x20840d788cb003e) (w 0x196c247801510b2 0x5c4398a1317de 0x8c073800b0fee 0x50c370401f8002)) (q (w 0x1a0c3a6857d0b92 0xda41b983750e36 0x9e21f87010cb6 0x3430f818f01e9) (w 0x213409882f3004a 0x135400f80270086 0x216400d8701087e 0x284c32d848f002a))) (q (q (w 0x2c3fb801717de 0x2084073802310e6 0x1c00140018002 0x8b4027803a8007) (w 0xb62005c03d0042 0x972006c36900a6 0xb64114401582e2 0x1e52005c1db0016)) (q (w 0x43c566873d1a02 0x2c3fb8005167e 0x2214281878b0f4a 0x338400e87490e6a) (w 0x4e418680110b8e 0xb1447a8cfd0c3e 0x10c42680010fc2 0x249c6d3400b90f6)))) (q (q (q (w 0x52407f40178e0e 0xda41a2804b007e 0x6340058867002e 0x21ec162813919fa) (w 0x213400087e1061a 0x1ab4008861f0086 0x43c4fb83ae8017 0x243458d82270ada)) (q (w 0x21ec43380d507e2 0x1acc118401790e6 0x221438383a1052a 0x6e19b8c1119fa) (w 0x377444483cd0f95 0x292407c8181001e 0xd3441f83450686 0x343fb8aef02f2))) (q (q (w 0x1e9400b801b06d2 0x33f460887490e6a 0x4418682c513e6 0x1f840058873066e) (w 0x21ec021884d0002 0x1e9400282148017 0x1cd402281bd0f12 0x33844c9896d0066)) (q (w 0x4419588671cb2 0x21ec0eb8cfd13e6 0x10c42682c50492 0x1e1400087e1061a) (w 0x8e2002c00b10de 0x3438387090cee 0x1f84186887b03b6 0x4c0af400d8002))))) (q (q (q (q (w 0x22143d8873d1616 0x92400687f70e92 0xb140028cfd03ae 0x1844c08785061a) (w 0x43f0800b10de 0x1ab443d8043109a 0x26bc0ec8014800b 0x3a5c70883c100aa)) (q (w 0x18400288730f5a 0xcac43d800b10de 0x16c5c940058022 0xb1457485610492) (w 0x208443780cb0f0a 0x246d8843f099e 0x21340088005000e 0x1e00087e10086))) (q (q (w 0x2ba42b080b910b1 0x1421f80110006 0x43f08043109a 0x2e26780628007) (w 0x198c3a6856102b5 0x1cdc00c86b70cc2 0x3f43928c91047a 0x5cc1e1831b056a)) (q (w 0x38444ad8adb1042 0x21bc0048e2b0f5a 0x44195800b0006 0x8940038873099e) (w 0x10c42680010fc2 0x1f841868005087e 0x670002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h114 h122 h123 h125 h126 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨(R Z472 u66 66),(R u71 Z1152 71),(R u70 Z1950 70),Z2831⟩,⟨(R Z630 u69 69),(R u32 Z1387 32),(R Z2165 u105 105),Z3211⟩,⟨(R u65 Z830 65),Z1550,(R u48 Z2384 48),Z3506⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4075 u62 62) u126 126),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1037,Z1833,Z2704⟩,⟨Z507,Z1202,(R u71 Z1993 71),Z2849⟩,⟨(R u70 Z670 70),Z1421,(R (R Z2222 u105 105) u123 123),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R (R Z895 u66 66) u114 114),(R (R (R u32 Z1612 32) u64 64) u160 160),Z2419,Z3644⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1073 6),Z1866,(R u50 Z2754 50)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1291 u58 58) u154 154),(R u48 Z2028 48),Z2893⟩,⟨(R u7 Z706 7),Z1468,Z2289,Z3375⟩,⟨Z928,(R u50 Z1699 50),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨Z433,Z4153,Z433,Z433⟩,Z1110,(R u6 Z1912 6),Z2809⟩,⟨Z596,Z1365,Z2117,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u48 Z752 48),(R (R Z1529 u96 96) u126 126),(R u48 Z2330 48),Z3425⟩,⟨(R (R Z975 u52 52) u148 148),Z1749,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R Z4030 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R Z1797 u67 67),Z2681⟩,⟨Z480,Z1158,(R u7 Z1962 7),Z2835⟩,⟨(R u6 Z642 6),(R u32 Z1392 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z852 50),Z1572,(R u48 Z2388 48),Z3524⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4080,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1045,Z1839,(R (R Z2724 u61 61) u181 181)⟩,⟨Z516,(R u57 Z1220 57),(R u71 Z2000 71),Z2857⟩,⟨(R u70 Z677 70),(R Z1427 u96 96),Z2258,Z3319⟩,⟨Z900,(R u1 Z1647 1),Z2424,Z3665⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4119,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1079 u150 150),Z1880,(R u50 Z2765 50)⟩,⟨Z560,(R u122 Z1308 122),(R (R Z2059 u72 72) u112 112),Z2900⟩,⟨(R u71 Z721 71),(R (R Z1479 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),Z3382⟩,⟨Z935,(R u50 Z1710 50),(R u57 (R u50 Z2493 50) 57),Z3821⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4157,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2813⟩,⟨Z607,(R Z1373 u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1534,Z2336,Z3443⟩,⟨Z979,Z1760,Z2606,Z4034⟩⟩⟩,⟨⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1019,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2691⟩,⟨Z490,(R u32 Z1172 32),(R u7 Z1971 7),Z2839⟩,⟨(R u6 Z650 6),Z1403,(R (R Z2196 u59 59) u171 171),Z3247⟩,⟨(R u50 Z860 50),Z1578,Z2393,Z3555⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4087,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1055 u69 69),Z1847,Z2736⟩,⟨(R Z524 u67 67),(R u57 Z1229 57),Z2005,Z2863⟩,⟨(R u7 Z691 7),(R Z1449 u157 157),(R Z2270 u112 112),Z3325⟩,⟨Z911,(R Z1661 u161 161),(R Z2432 u112 112),Z3689⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4126,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),Z1886,Z2783⟩,⟨Z575,Z1334,(R u57 Z2072 57),Z2906⟩,⟨(R u71 Z729 71),(R u32 Z1483 32),Z2311,Z3388⟩,⟨(R Z945 u67 67),Z1724,(R u57 Z2502 57),Z3854⟩⟩,⟨⟨⟨Z450,Z4161,Z450,Z450⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2818⟩,⟨Z613,Z1377,(R u122 Z2155 122),(R u122 Z3091 122)⟩,⟨(R u1 Z798 1),(R u32 Z1538 32),Z2360,Z3489⟩,⟨Z983,Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4071,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1031,Z1828,(R Z2695 u114 114)⟩,⟨(R Z500 u3 3),(R Z1186 u8 8),(R u7 Z1977 7),Z2844⟩,⟨(R u70 Z661 70),Z1410,(R (R Z2217 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z873,(R Z1585 u96 96),Z2398,Z3633⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4107,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),Z1851,(R Z2750 u125 125)⟩,⟨Z528,(R u57 Z1235 57),(R u48 Z2019 48),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z700 7),(R (R Z1454 u61 61) u157 157),Z2276,Z3353⟩,⟨(R Z921 u3 3),(R (R Z1687 u105 105) u113 113),(R u48 Z2444 48),Z3746⟩⟩,⟨⟨⟨Z424,(R (R Z4130 u62 62) u126 126),Z424,Z424⟩,(R u70 Z1100 70),Z1895,(R (R Z2805 u114 114) u126 126)⟩,⟨Z579,(R (R Z1346 u59 59) u155 155),(R u57 Z2080 57),Z2910⟩,⟨Z739,(R u32 Z1493 32),(R Z2326 u125 125),Z3415⟩,⟨(R Z950 u67 67),(R (R Z1744 u66 66) u114 114),(R u50 Z2547 50),Z4017⟩⟩,⟨⟨⟨Z459,Z4166,Z459,Z459⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2823⟩,⟨Z622,(R u32 Z1381 32),(R u122 Z2160 122),Z3095⟩,⟨(R u1 Z811 1),(R u32 Z1543 32),(R (R Z2379 u112 112) u126 126),Z3498⟩,⟨Z989,Z1778,(R (R Z2641 u113 113) u123 123),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4053,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1789,Z2678⟩,⟨(R Z473 u66 66),(R u71 Z1153 71),(R u70 Z1951 70),Z2832⟩,⟨Z633,(R u32 Z1388 32),Z2170,Z3231⟩,⟨(R (R Z840 u89 89) u113 113),Z1552,(R u48 Z2385 48),Z3517⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4076,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1039,Z1834,Z2713⟩,⟨Z510,(R (R Z1210 u72 72) u96 96),(R u71 Z1994 71),Z2850⟩,⟨(R u70 Z673 70),(R Z1423 u96 96),Z2251,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R (R Z896 u66 66) u114 114),(R (R (R u32 Z1613 32) u64 64) u160 160),Z2420,Z3645⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4113,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1074 6),Z1869,Z2757⟩,⟨Z556,(R (R Z1292 u58 58) u154 154),(R Z2034 u8 8),Z2894⟩,⟨(R u71 Z714 71),(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3376⟩,⟨Z929,(R u50 Z1701 50),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨Z434,Z4154,Z434,Z434⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2810⟩,⟨Z599,(R (R Z1370 u89 89) u123 123),Z2126,(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1530 u96 96) u126 126),(R u48 Z2331 48),Z3427⟩,⟨(R (R Z976 u52 52) u148 148),Z1751,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R Z1798 u67 67),Z2682⟩,⟨Z481,Z1163,(R u7 Z1965 7),Z2836⟩,⟨(R u6 Z644 6),(R u32 Z1393 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u50 Z854 50),Z1573,(R u48 Z2389 48),Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4084,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1841,(R (R Z2725 u61 61) u181 181)⟩,⟨Z519,(R u57 Z1223 57),(R u71 Z2002 71),Z2858⟩,⟨(R u70 Z679 70),Z1428,Z2259,Z3320⟩,⟨Z902,(R u1 Z1649 1),Z2425,Z3666⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4120,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1086 70),Z1881,(R u50 Z2766 50)⟩,⟨Z563,(R u122 Z1314 122),(R (R Z2061 u72 72) u112 112),Z2902⟩,⟨(R u71 Z723 71),(R (R Z1480 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3384⟩,⟨Z937,(R Z1715 u2 2),(R u57 (R u50 Z2496 50) 57),Z3823⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4158,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2814⟩,⟨Z609,(R (R Z1374 u89 89) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u32 Z1535 32),(R u48 Z2340 48),Z3445⟩,⟨Z980,Z1763,Z2613,Z4036⟩⟩⟩,⟨⟨⟨⟨Z161,Z4066,Z161,Z161⟩,Z1022,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2692⟩,⟨Z493,(R u32 Z1174 32),(R u7 Z1973 7),Z2840⟩,⟨(R u6 Z651 6),Z1404,Z2201,Z3257⟩,⟨(R u50 Z863 50),Z1579,Z2394,Z3602⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4088 u62 62) u126 126),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1056 u69 69),Z1848,Z2742⟩,⟨(R Z525 u67 67),(R u57 Z1231 57),Z2011,Z2869⟩,⟨(R u7 Z694 7),(R (R Z1450 u61 61) u157 157),(R Z2272 u112 112),Z3327⟩,⟨Z913,(R u65 Z1670 65),(R Z2433 u112 112),Z3690⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4127,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),Z1889,(R (R Z2800 u114 114) u126 126)⟩,⟨Z576,Z1336,(R u57 Z2074 57),Z2907⟩,⟨(R u71 Z730 71),(R u32 Z1484 32),Z2317,Z3390⟩,⟨(R Z947 u67 67),Z1730,(R u57 Z2503 57),Z3866⟩⟩,⟨⟨⟨Z451,(R (R Z4163 u62 62) u126 126),Z451,Z451⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2819⟩,⟨Z616,Z1378,Z2156,(R u122 Z3092 122)⟩,⟨(R u1 Z800 1),(R u32 Z1539 32),Z2362,Z3491⟩,⟨Z984,Z1774,Z2626,Z4043⟩⟩⟩,⟨⟨⟨⟨Z187,Z4072,Z187,Z187⟩,Z1032,Z1829,(R Z2697 u114 114)⟩,⟨Z503,Z1190,(R u7 Z1978 7),Z2845⟩,⟨(R u70 Z664 70),Z1411,(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z876,(R u32 Z1595 32),Z2399,Z3635⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4108,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1065 6),Z1852,(R (R Z2751 u113 113) u125 125)⟩,⟨(R (R Z550 u44 44) u140 140),Z1237,(R u48 Z2022 48),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z701 7),Z1456,Z2277,Z3359⟩,⟨(R Z924 u3 3),Z1693,(R u48 Z2450 48),Z3756⟩⟩,⟨⟨⟨Z425,Z4131,Z425,Z425⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2806⟩,⟨Z580,(R (R Z1347 u59 59) u155 155),(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨(R u48 Z746 48),(R Z1506 u62 62),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨Z951,(R (R Z1745 u66 66) u114 114),(R u50 Z2551 50),Z4018⟩⟩,⟨⟨⟨Z460,(R (R Z4167 u62 62) u126 126),Z460,Z460⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2824⟩,⟨Z625,(R u32 Z1382 32),Z2161,Z3096⟩,⟨(R Z814 u145 145),(R u32 Z1544 32),(R (R Z2381 u112 112) u126 126),Z3500⟩,⟨Z992,Z1780,(R (R Z2642 u113 113) u123 123),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4057,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,(R Z1794 u67 67),Z2679⟩,⟨Z474,(R u71 Z1155 71),Z1952,Z2833⟩,⟨(R u6 Z638 6),Z1390,Z2181,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z845,Z1553,(R u48 Z2386 48),Z3519⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4078,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1041,Z1837,(R (R Z2721 u61 61) u181 181)⟩,⟨Z512,(R (R Z1213 u72 72) u96 96),(R u71 Z1997 71),Z2855⟩,⟨(R u70 Z674 70),(R Z1424 u96 96),Z2253,Z3317⟩,⟨(R (R Z897 u66 66) u114 114),Z1640,Z2421,Z3651⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4117,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),(R Z1874 u5 5),(R u50 Z2759 50)⟩,⟨Z557,(R (R Z1293 u58 58) u154 154),Z2043,Z2896⟩,⟨(R u71 Z717 71),(R (R Z1477 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),Z3378⟩,⟨Z931,(R u50 Z1705 50),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨Z437,Z4155,Z437,Z437⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2811⟩,⟨(R Z601 u5 5),(R (R Z1371 u89 89) u123 123),Z2135,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1531 u96 96) u126 126),(R u48 Z2333 48),Z3430⟩,⟨(R (R Z977 u52 52) u148 148),Z1752,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4061 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1005,Z1799,Z2683⟩,⟨Z484,(R u32 Z1168 32),(R u7 Z1967 7),Z2837⟩,⟨(R u6 Z647 6),(R u32 Z1394 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3245⟩,⟨Z856,Z1575,(R u48 Z2390 48),Z3547⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4085,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1843,(R (R Z2726 u61 61) u181 181)⟩,⟨(R Z521 u67 67),(R u57 Z1225 57),(R u71 Z2003 71),Z2859⟩,⟨Z682,Z1429,Z2264,Z3321⟩,⟨Z905,(R u1 Z1653 1),Z2427,Z3668⟩⟩,⟨⟨⟨(R Z391 u137 137),(R (R Z4121 u62 62) u126 126),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1089 70),Z1883,(R Z2777 u62 62)⟩,⟨Z569,(R Z1316 u89 89),(R u57 Z2067 57),Z2903⟩,⟨(R u71 Z726 71),Z1481,Z2304,Z3385⟩,⟨Z939,Z1720,(R u57 (R u50 Z2497 50) 57),Z3824⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4159,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2815⟩,⟨Z610,Z1375,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 Z3089 122)⟩,⟨Z792,(R u32 Z1536 32),(R u48 Z2342 48),Z3446⟩,⟨Z981,(R Z1768 u3 3),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4067,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1025 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2693⟩,⟨(R Z495 u3 3),(R u32 Z1178 32),(R u7 Z1974 7),Z2841⟩,⟨(R u6 Z653 6),Z1405,Z2203,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z866 u2 2),(R Z1581 u96 96),Z2395,Z3613⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4089,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1849,(R (R Z2747 u113 113) u125 125)⟩,⟨(R Z526 u67 67),(R u57 Z1232 57),(R u48 Z2013 48),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z695 7),(R (R Z1451 u61 61) u157 157),(R Z2274 u112 112),Z3328⟩,⟨Z916,(R u65 Z1673 65),(R u48 Z2437 48),Z3696⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4128,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1097 70),Z1890,(R (R Z2801 u114 114) u126 126)⟩,⟨Z577,(R (R Z1344 u59 59) u155 155),(R u57 Z2076 57),Z2908⟩,⟨(R u71 Z732 71),Z1487,(R (R Z2323 u105 105) u125 125),Z3412⟩,⟨(R Z948 u67 67),(R (R Z1742 u66 66) u114 114),(R u57 Z2505 57),Z3868⟩⟩,⟨⟨⟨Z453,Z4164,Z453,Z453⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2820⟩,⟨Z618,Z1379,(R u122 Z2157 122),(R u122 Z3093 122)⟩,⟨(R u1 Z804 1),(R u32 Z1540 32),(R (R Z2376 u112 112) u126 126),Z3495⟩,⟨Z986,Z1775,Z2630,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4073,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1034,Z1830,(R Z2699 u114 114)⟩,⟨Z504,Z1193,(R u71 Z1988 71),Z2846⟩,⟨(R u70 Z667 70),Z1415,(R (R Z2220 u105 105) u123 123),Z3295⟩,⟨Z882,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2401,Z3641⟩⟩,⟨⟨⟨Z368,Z4109,Z368,Z368⟩,(R u6 Z1069 6),Z1858,(R (R Z2752 u113 113) u125 125)⟩,⟨(R (R Z551 u44 44) u140 140),Z1269,Z2023,Z2887⟩,⟨(R u7 Z703 7),Z1457,Z2281,Z3372⟩,⟨Z925,(R u50 Z1696 50),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨Z428,Z4137,Z428,Z428⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2807⟩,⟨Z586,Z1354,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1512,(R (R Z2328 u105 105) u125 125),Z3422⟩,⟨Z954,Z1746,(R u50 Z2560 50),Z4026⟩⟩,⟨⟨Z463,(R u71 Z1148 71),(R u70 Z1947 70),Z2829⟩,⟨(R Z627 u69 69),Z1384,(R u122 Z2162 122),Z3097⟩,⟨(R u65 Z821 65),Z1547,Z2382,Z3501⟩,⟨Z993,Z1783,(R (R Z2644 u113 113) u123 123),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4058,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1002,(R Z1795 u67 67),Z2680⟩,⟨Z478,(R u71 Z1156 71),Z1958,Z2834⟩,⟨(R u6 Z641 6),Z1391,Z2185,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u50 Z849 50),Z1571,(R u48 Z2387 48),Z3521⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4079,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1043,Z1838,(R (R Z2722 u61 61) u181 181)⟩,⟨Z513,(R (R Z1214 u72 72) u96 96),(R u71 Z1999 71),Z2856⟩,⟨(R u70 Z676 70),(R Z1426 u96 96),Z2257,Z3318⟩,⟨Z898,(R u1 Z1644 1),Z2422,Z3663⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4118,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R Z1875 u5 5),(R u50 Z2760 50)⟩,⟨Z559,(R (R Z1295 u58 58) u154 154),Z2049,Z2899⟩,⟨(R u71 Z720 71),(R Z1478 u125 125),(R (R Z2300 u61 61) u173 173),Z3380⟩,⟨Z933,(R u50 Z1707 50),(R u57 (R u50 Z2490 50) 57),Z3817⟩⟩,⟨⟨⟨Z440,(R (R Z4156 u62 62) u126 126),Z440,Z440⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2812⟩,⟨(R Z602 u5 5),(R (R Z1372 u89 89) u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1533 u96 96) u126 126),Z2334,Z3441⟩,⟨Z978,Z1754,Z2594,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4062,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1013,Z1803,Z2690⟩,⟨Z487,Z1170,(R u7 Z1968 7),Z2838⟩,⟨(R u6 Z648 6),Z1395,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3246⟩,⟨(R u50 Z858 50),Z1576,(R u48 Z2392 48),Z3550⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4086,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1846,Z2729⟩,⟨(R Z522 u67 67),(R u57 Z1226 57),(R u71 Z2004 71),Z2862⟩,⟨Z686,Z1433,Z2269,Z3323⟩,⟨Z907,(R u1 Z1655 1),(R Z2430 u112 112),Z3670⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4122,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),Z1884,Z2782⟩,⟨Z574,Z1322,(R u57 Z2070 57),Z2905⟩,⟨(R u71 Z727 71),(R u32 Z1482 32),Z2306,Z3386⟩,⟨Z942,Z1721,(R u57 Z2499 57),Z3825⟩⟩,⟨⟨⟨Z448,(R (R Z4160 u62 62) u126 126),Z448,Z448⟩,(R u7 Z1127 7),(R u6 Z1925 6),Z2817⟩,⟨Z612,(R u32 Z1376 32),Z2154,(R u122 Z3090 122)⟩,⟨(R u1 Z795 1),(R u32 Z1537 32),(R Z2354 u62 62),Z3488⟩,⟨Z982,(R Z1769 u3 3),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4068,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1027 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2694 u114 114)⟩,⟨(R Z496 u3 3),(R u32 Z1181 32),(R u7 Z1976 7),Z2843⟩,⟨(R Z656 u142 142),Z1409,Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨Z872,(R Z1584 u96 96),Z2396,Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4102,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),Z1850,(R (R Z2748 u113 113) u125 125)⟩,⟨Z527,(R u57 Z1234 57),(R u48 Z2016 48),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z697 7),(R (R Z1453 u61 61) u157 157),(R Z2275 u112 112),Z3351⟩,⟨(R Z919 u3 3),(R u65 Z1679 65),(R u48 Z2439 48),Z3701⟩⟩,⟨⟨⟨Z421,Z4129,Z421,Z421⟩,(R u70 Z1099 70),Z1892,(R (R Z2804 u114 114) u126 126)⟩,⟨Z578,(R (R Z1345 u59 59) u155 155),(R u57 Z2078 57),Z2909⟩,⟨Z735,(R u32 Z1492 32),(R (R Z2325 u105 105) u125 125),Z3413⟩,⟨(R Z949 u67 67),(R (R Z1743 u66 66) u114 114),(R u57 Z2506 57),Z4015⟩⟩,⟨⟨⟨Z454,(R (R Z4165 u62 62) u126 126),Z454,Z454⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2821⟩,⟨Z619,(R u32 Z1380 32),(R u122 Z2159 122),(R u122 Z3094 122)⟩,⟨(R u1 Z806 1),(R u32 Z1541 32),(R (R Z2378 u112 112) u126 126),Z3496⟩,⟨Z987,Z1777,Z2639,(R (R Z4046 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4074,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1035,Z1832,Z2700⟩,⟨Z506,Z1196,(R u71 Z1991 71),Z2847⟩,⟨(R u70 Z668 70),Z1416,(R Z2221 u123 123),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨(R (R Z894 u66 66) u114 114),(R (R (R u32 Z1610 32) u64 64) u160 160),Z2408,Z3642⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4111 u62 62) u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1071 6),Z1860,Z2753⟩,⟨(R (R Z552 u44 44) u140 140),Z1286,(R u48 Z2025 48),Z2890⟩,⟨(R u7 Z704 7),Z1462,Z2283,Z3373⟩,⟨Z926,Z1698,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨Z431,(R (R Z4138 u62 62) u126 126),Z431,Z431⟩,Z1105,Z1905,Z2808⟩,⟨Z590,Z1356,Z2086,(R u57 Z2928 57)⟩,⟨(R u32 Z751 32),Z1513,Z2329,Z3424⟩,⟨(R (R Z973 u52 52) u148 148),Z1748,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4029⟩⟩,⟨⟨(R Z468 u66 66),(R u71 Z1150 71),(R u70 Z1949 70),Z2830⟩,⟨(R Z628 u69 69),(R u32 Z1386 32),(R u122 Z2163 122),(R Z3103 u123 123)⟩,⟨(R u65 Z824 65),Z1549,(R u48 Z2383 48),Z3505⟩,⟨Z998,Z1784,(R Z2645 u123 123),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
