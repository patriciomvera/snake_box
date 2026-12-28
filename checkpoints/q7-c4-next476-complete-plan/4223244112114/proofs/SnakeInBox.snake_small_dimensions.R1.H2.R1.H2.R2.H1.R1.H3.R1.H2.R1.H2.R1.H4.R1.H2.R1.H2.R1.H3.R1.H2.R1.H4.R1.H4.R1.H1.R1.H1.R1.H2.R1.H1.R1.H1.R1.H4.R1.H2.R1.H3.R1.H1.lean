import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2419089 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446953) (lf 1744981) (lf 1572928)) (node (lf 1252017190694215698) (lf 34638576050203) (lf 53332622835744) (lf 1252017190694215698)) (node (lf 12819112095) (lf 105015844126878) (lf 132507192090799) (lf 12819112095)) (node (lf 252227970163589156) (lf 58829979623499) (lf 3227925) (lf 252227970163589156))) (node (node (lf 368669) (lf 3557187619) (lf 14564368537) (lf 1966192)) (node (lf 119307817394327) (lf 33539064504365) (lf 16108036264) (lf 119307817394327)) (node (lf 53330676293657) (lf 9445602263833815416992) (lf 141303419314353) (lf 53330676293657)) (node (lf 102816082665643) (lf 7315497029) (lf 3244337) (lf 102816082665643))) (node (node (lf 1812111379) (lf 101167217803412) (lf 15101288605) (lf 1812111379)) (node (lf 120409073885339) (lf 106115557187765) (lf 8389501035) (lf 120409073885339)) (node (lf 93469629776035) (lf 5704884293) (lf 140754468831420) (lf 93469629776035)) (node (lf 4094009381) (lf 6375989319) (lf 3178833) (lf 4094009381))) (node (node (lf 46732801155093) (lf 35737953542185) (lf 1135030265628426396) (lf 46732801155093)) (node (lf 1286299) (lf 7084401006900703232156) (lf 139104396091597) (lf 1286299)) (node (lf 1368103) (lf 13893165251) (lf 3350935) (lf 1368103)) (node (lf 7449485359) (lf 62128917192777) (lf 105563317338136) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 46734747664404) (lf 1638472)) (node (lf 86871620378770) (lf 105016045559963) (lf 17248821457) (lf 86871620378770)) (node (lf 14966579355) (lf 292768064666533920) (lf 131407344681134) (lf 14966579355)) (node (lf 128104447402149) (lf 12175328513094859710530) (lf 3162395) (lf 128104447402149))) (node (node (lf 1417373) (lf 417811) (lf 123709622395033) (lf 1417373)) (node (lf 119309428007061) (lf 68723570860061) (lf 60480388161578) (lf 119309428007061)) (node (lf 106113677893785) (lf 5570601027) (lf 9445818464107209818288) (lf 106113677893785)) (node (lf 129205167038635) (lf 15906480331) (lf 3309885) (lf 129205167038635))) (node (node (lf 5570224147) (lf 34088618967062) (lf 16980336845) (lf 5570224147)) (node (lf 120409073868947) (lf 103916399665325) (lf 7584194637) (lf 120409073868947)) (node (lf 3557072931) (lf 117111747289283) (lf 141303419248833) (lf 3557072931)) (node (lf 11611234469) (lf 14966989007) (lf 3318163) (lf 11611234469))) (node (node (lf 10182981059645553156114) (lf 3825639465) (lf 1576312652513787934) (lf 10182981059645553156114)) (node (lf 1548445) (lf 35738356244511) (lf 1080994218401956012) (lf 1548445)) (node (lf 335911) (lf 43985364631560) (lf 3178765) (lf 335911)) (node (lf 7449600047) (lf 132505178595529) (lf 105564391079976) (lf 7449600047)))) (node (node (node (lf 1122313) (lf 132504104607919) (lf 14564368533) (lf 131956025983066)) (node (lf 18143619751945) (lf 855787295844155546) (lf 884804) (lf 18143619751945)) (node (lf 1318945) (lf 141300197744801) (lf 62129789829200) (lf 1318945)) (node (lf 8560118005452542083208) (lf 129207314800843) (lf 3178789) (lf 8560118005452542083208))) (node (node (lf 647199) (lf 29140480991253) (lf 50033282596890) (lf 647199)) (node (lf 7969822186296669536392) (lf 68723839311917) (lf 130857723322570) (lf 7969822186296669536392)) (node (lf 1335331) (lf 13624729795) (lf 671794) (lf 1335331)) (node (lf 837765199746654370) (lf 1679557) (lf 3227973) (lf 837765199746654370))) (node (node (lf 10403111059) (lf 4362543157) (lf 15101239453) (lf 10403111059)) (node (lf 981886983818403986) (lf 139100906021021) (lf 8389501005) (lf 981886983818403986)) (node (lf 3557138469) (lf 116561924366530) (lf 3162371) (lf 3557138469)) (node (lf 12684992677) (lf 14966972615) (lf 3342701) (lf 12684992677))) (node (node (lf 99516339658901) (lf 3825541145) (lf 15101321423) (lf 99516339658901)) (node (lf 6375612447) (lf 4228341791) (lf 62129856929871) (lf 6375612447)) (node (lf 96218610196643) (lf 128107132035269) (lf 3293453) (lf 96218610196643)) (node (lf 16040452267) (lf 132506252353737) (lf 102266661453876) (lf 16040452267)))) (node (node (node (lf 145140367032329) (lf 132504104607913) (lf 1827015) (lf 131957099724906)) (node (lf 252219172996677640) (lf 35738222026805) (lf 901158) (lf 252219172996677640)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 141303419363561) (lf 53330676293663)) (node (lf 58827831861283) (lf 1053962173398221003) (lf 3195179) (lf 58827831861283))) (node (node (lf 1695919) (lf 252230719546621972) (lf 122060489179290) (lf 1695919)) (node (lf 50031738724379) (lf 95507501207548606221221916) (lf 130857655943338) (lf 50031738724379)) (node (lf 225203073663139875) (lf 5167947843) (lf 1024060) (lf 225203073663139875)) (node (lf 3020251173) (lf 6376005711) (lf 3227975) (lf 3020251173))) (node (node (lf 46730922074131) (lf 4362543129) (lf 16980287645) (lf 46730922074131)) (node (lf 4093878293) (lf 139101174472877) (lf 132507057873101) (lf 4093878293)) (node (lf 99517413499043) (lf 5302198343) (lf 3227907) (lf 99517413499043)) (node (lf 1433647) (lf 53331750412361) (lf 3252619) (lf 1433647))) (node (node (lf 954848893111279762) (lf 106115288604825) (lf 1008928926708908190) (lf 954848893111279762)) (node (lf 6375596055) (lf 105565935583406) (lf 7449960527) (lf 6375596055)) (node (lf 1384489) (lf 8560226109437932765320) (lf 3244303) (lf 1384489)) (node (lf 8781505959783715651750) (lf 5704933443) (lf 138550545711156) (lf 8781505959783715651750))))) (node (node (node (node (lf 548883) (lf 11215908654132681343016) (lf 46734814781461) (lf 123158724870216)) (node (lf 87421443301523) (lf 279256166205636650) (lf 53332622835744) (lf 87421443301523)) (node (lf 14966595743) (lf 1581121) (lf 131957436268750) (lf 14966595743)) (node (lf 252224121671548936) (lf 58829979639883) (lf 3277077) (lf 252224121671548936))) (node (node (lf 630813) (lf 3557187603) (lf 15101272265) (lf 2064508)) (node (lf 101715094462601) (lf 33539064504349) (lf 15638003880) (lf 101715094462601)) (node (lf 10625612834976808796184) (lf 1597507) (lf 132506789224625) (lf 10625612834976808796184)) (node (lf 129204361732267) (lf 14027432139) (lf 3309873) (lf 129204361732267))) (node (node (lf 3422724115) (lf 103366241058964) (lf 14698586317) (lf 3422724115)) (node (lf 102815008776339) (lf 106115557187757) (lf 7315742797) (lf 102815008776339)) (node (lf 1351717) (lf 11953868503918762827842) (lf 141304224686305) (lf 1351717)) (node (lf 7315234853) (lf 7449731143) (lf 3211601) (lf 7315234853))) (node (node (lf 46732801187861) (lf 35737953542169) (lf 1826911) (lf 46732801187861)) (node (lf 1319069) (lf 9298023808194401632412) (lf 139104396091565) (lf 1319069)) (node (lf 25841275035683) (lf 1646665) (lf 3178761) (lf 25841275035683)) (node (lf 4228243499) (lf 12396644407632502292552) (lf 123155503644696) (lf 4228243499)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 46734747664404) (lf 131955623329876)) (node (lf 1253401) (lf 105015911211163) (lf 15101206689) (lf 1253401)) (node (lf 12819095703) (lf 292768064398032928) (lf 1974385) (lf 12819095703)) (node (lf 128104984289445) (lf 129206375243971) (lf 3244315) (lf 128104984289445))) (node (node (lf 1679517) (lf 3959840787) (lf 1794139) (lf 1679517)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 59380809154602) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 5570617411) (lf 9445818464106941382832) (lf 123708011454617)) (node (lf 129204361715875) (lf 14027432133) (lf 3309887) (lf 129204361715875))) (node (node (lf 3025491222364862709779) (lf 30789681332246) (lf 16980336797) (lf 3025491222364862709779)) (node (lf 837756402579759250) (lf 103916399665309) (lf 7584194605) (lf 837756402579759250)) (node (lf 29140078370853) (lf 117111747322053) (lf 141304157569248) (lf 29140078370853)) (node (lf 12684992683) (lf 16040730831) (lf 3178861) (lf 12684992683))) (node (node (lf 99516071190675) (lf 3825639449) (lf 1576312102422429726) (lf 99516071190675)) (node (lf 1302559) (lf 4362592303) (lf 1135037413930401964) (lf 1302559)) (node (lf 3154436131) (lf 43985364615176) (lf 3195149) (lf 3154436131)) (node (lf 12819243183) (lf 132506252353743) (lf 128654135607336) (lf 12819243183)))) (node (node (node (lf 40134926082057) (lf 106114751766697) (lf 14295802005) (lf 138553095848026)) (node (lf 252219172996694036) (lf 103366643761306) (lf 884772) (lf 252219172996694036)) (node (lf 53328528793629) (lf 106115557105825) (lf 62129789829168) (lf 53328528793629)) (node (lf 8560118009301034123400) (lf 129207314768067) (lf 3195173) (lf 8560118009301034123400))) (node (node (lf 148439304618014) (lf 33538661720085) (lf 14967070923) (lf 148439304618014)) (node (lf 7969822190145161576584) (lf 68723839311901) (lf 130857723322538) (lf 7969822190145161576584)) (node (lf 2617548835) (lf 111063963566275) (lf 2072701) (lf 2617548835)) (node (lf 1053937981860438178) (lf 1941709) (lf 3342661) (lf 1053937981860438178))) (node (node (lf 84672462880915) (lf 3825639465) (lf 16980385997) (lf 84672462880915)) (node (lf 1286173) (lf 106115557138605) (lf 8389500973) (lf 1286173)) (node (lf 10773132750418941878306) (lf 116561924391109) (lf 3187075) (lf 10773132750418941878306)) (node (lf 15906218149) (lf 16040845519) (lf 3285391) (lf 15906218149))) (node (node (lf 117108525703317) (lf 106115288703145) (lf 15101321375) (lf 117108525703317)) (node (lf 2080595991) (lf 11732417495893935505438) (lf 62129856929839) (lf 2080595991)) (node (lf 11275657378) (lf 128107668906181) (lf 3326221) (lf 11275657378)) (node (lf 12819226791) (lf 1008921229322191048) (lf 105565196386356) (lf 12819226791)))) (node (node (node (lf 110512261243017) (lf 1080961229026328744) (lf 1630359) (lf 138554169589866)) (node (lf 88520954929301) (lf 35738222026797) (lf 573478) (lf 88520954929301)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 132507192074417) (lf 35736342732825)) (node (lf 10994520702001000833058) (lf 5167996997) (lf 3309867) (lf 10994520702001000833058))) (node (node (lf 13825851550) (lf 270246767524872212) (lf 15101288661) (lf 13825851550)) (node (lf 50031738707987) (lf 95509714830349899919622172) (lf 1941613) (lf 50031738707987)) (node (lf 11208532131) (lf 5704818755) (lf 8389492796) (lf 11208532131)) (node (lf 3288703013) (lf 7449747535) (lf 3342663) (lf 3288703013))) (node (node (lf 46732801122323) (lf 532537) (lf 1008926177527169180) (lf 46732801122323)) (node (lf 270233571774644244) (lf 139101174472861) (lf 132507057873069) (lf 270233571774644244)) (node (lf 99517413531813) (lf 1468216364308684866) (lf 3260675) (lf 99517413531813)) (node (lf 3288719403) (lf 62128917192783) (lf 3187075) (lf 3288719403))) (node (node (lf 1237015) (lf 105565532881064) (lf 1843297) (lf 1237015)) (node (lf 6375858207) (lf 105565935583390) (lf 7449960495) (lf 6375858207)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 3260687) (lf 26940786663461)) (node (lf 62125695688745) (lf 5704933395) (lf 1474612) (lf 62125695688745))))) (node (node (node (node (lf 548899) (lf 11216124826914795126824) (lf 5704925252) (lf 131954818023496)) (node (lf 10268893331) (lf 279256166205636634) (lf 6510215200) (lf 10268893331)) (node (lf 10671579287) (lf 35738221944865) (lf 131957436268718) (lf 10671579287)) (node (lf 252227970163572744) (lf 58829979607107) (lf 3326229) (lf 252227970163572744))) (node (node (lf 630829) (lf 483379) (lf 14564270233) (lf 630829)) (node (lf 88520954912905) (lf 68723570860085) (lf 1925227) (lf 88520954912905)) (node (lf 106113677910169) (lf 4765294659) (lf 9445818464107210014928) (lf 106113677910169)) (node (lf 102815948431523) (lf 13758980293) (lf 3244349) (lf 102815948431523))) (node (node (lf 5570207763) (lf 846777897163456660) (lf 16980336853) (lf 5570207763)) (node (lf 120407194820755) (lf 106115557187741) (lf 7315742765) (lf 120407194820755)) (node (lf 29139809902627) (lf 112713432342723) (lf 141304224686273) (lf 29139809902627)) (node (lf 7315365933) (lf 7449862223) (lf 3342673) (lf 7315365933))) (node (node (lf 10182836931263069331474) (lf 4362543157) (lf 53332690034767) (lf 10182836931263069331474)) (node (lf 12684861589) (lf 1564735) (lf 1135039063399416012) (lf 12684861589)) (node (lf 2751782947) (lf 44535120453641) (lf 3211529) (lf 2751782947)) (node (lf 4228243495) (lf 12396716465226540220488) (lf 1245208) (lf 4228243495)))) (node (node (node (lf 1597603) (lf 106114751783081) (lf 5704810516) (lf 138552693194836)) (node (lf 18143619768341) (lf 104466222637226) (lf 9445746397715736690848) (lf 18143619768341)) (node (lf 14966579351) (lf 292766964886405152) (lf 62129856946257) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 3277083) (lf 6789194545579406164104))) (node (node (lf 1679533) (lf 1482805) (lf 51683154083914) (lf 1679533)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 60480320782378) (lf 7969714099905612644488)) (node (lf 1008894837821505688) (lf 13356277955) (lf 9445818463007429755056) (lf 1008894837821505688)) (node (lf 129205167055019) (lf 1712333) (lf 3350935) (lf 129205167055019))) (node (node (lf 10134659219) (lf 34088618868758) (lf 15101239501) (lf 10134659219)) (node (lf 981871590655615122) (lf 139100906021045) (lf 68727060930637) (lf 981871590655615122)) (node (lf 3020234789) (lf 112163609419970) (lf 141304157438144) (lf 3020234789)) (node (lf 15906218155) (lf 13893198023) (lf 3195245) (lf 15906218155))) (node (node (lf 117108257235091) (lf 4362543145) (lf 15101321435) (lf 117108257235091)) (node (lf 2214846487) (lf 4362592287) (lf 1957999) (lf 2214846487)) (node (lf 319523) (lf 128106595147973) (lf 3244301) (lf 319523)) (node (lf 11745452199) (lf 123709085556937) (lf 138549740404776) (lf 11745452199)))) (node (node (node (lf 145138219417609) (lf 132503030833321) (lf 118761551593620) (lf 1785946)) (node (lf 252215324504653832) (lf 104466155389082) (lf 557092) (lf 252215324504653832)) (node (lf 35736342749209) (lf 141300197728417) (lf 62129789599792) (lf 35736342749209)) (node (lf 8560118009301034107016) (lf 981897982156300482) (lf 3227941) (lf 8560118009301034107016))) (node (node (lf 1433759) (lf 270246767524986916) (lf 14967070875) (lf 1433759)) (node (lf 7969822190145161560200) (lf 68723570810925) (lf 1071986469458493610) (lf 7969822190145161560200)) (node (lf 2885984291) (lf 1613893) (lf 1024108) (lf 2885984291)) (node (lf 1417261) (lf 1695823) (lf 3162439) (lf 1417261))) (node (node (lf 1220629) (lf 466997) (lf 16980385949) (lf 1220629)) (node (lf 1946378261) (lf 106115557138589) (lf 110016824881924623630434348) (lf 1946378261)) (node (lf 95119098552483) (lf 1630279) (lf 3195139) (lf 95119098552483)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 3309935) (lf 15906349229))) (node (node (lf 117110136316053) (lf 106115288703129) (lf 14967070927) (lf 117110136316053)) (node (lf 4228112411) (lf 106115691405487) (lf 7584211023) (lf 4228112411)) (node (lf 11678318759) (lf 8560262142083443769540) (lf 3162383) (lf 11678318759)) (node (lf 16040452263) (lf 1080987069898670284) (lf 128654940913716) (lf 16040452263)))) (node (node (node (lf 11275534473) (lf 434227) (lf 122060287819926) (lf 1917034)) (node (lf 84122774184073) (lf 35738222026781) (lf 132506789159081) (lf 84122774184073)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 141303419347177) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 5436448837) (lf 3178801) (lf 10994736874783114616866))) (node (node (lf 1204243) (lf 103366442524836) (lf 15101288653) (lf 1204243)) (node (lf 10404224882845128286226) (lf 95509714816837451367415836) (lf 7584194667) (lf 10404224882845128286226)) (node (lf 11476967587) (lf 5167980613) (lf 17249050861) (lf 11476967587)) (node (lf 4094042157) (lf 5302214727) (lf 3162443) (lf 4094042157))) (node (node (lf 29139004497941) (lf 466985) (lf 1135030266031079580) (lf 29139004497941)) (node (lf 10537361557) (lf 139100905971885) (lf 139104127639757) (lf 10537361557)) (node (lf 94569275629730) (lf 13490512067) (lf 3293443) (lf 94569275629730)) (node (lf 3288719399) (lf 53331750395977) (lf 3219847) (lf 3288719399))) (node (node (lf 1677910035) (lf 105565532782744) (lf 6510329936) (lf 1677910035)) (node (lf 10805829787) (lf 864796144299262110) (lf 13503521126143666798638) (lf 10805829787)) (node (lf 26940786663433) (lf 8560262142083443769480) (lf 3293455) (lf 26940786663433)) (node (lf 62126769446959) (lf 6107586627) (lf 131953878499386) (lf 62126769446959))))) (node (node (node (node (lf 141841429446674) (lf 97318524526761) (lf 5704925204) (lf 138551887888456)) (node (lf 10671562903) (lf 270248416591036442) (lf 17248821465) (lf 10671562903)) (node (lf 12819095707) (lf 292768064666533936) (lf 131957436039342) (lf 12819095707)) (node (lf 97318121824421) (lf 12175256455500821782594) (lf 3211543) (lf 97318121824421))) (node (node (lf 147339658756124) (lf 417827) (lf 119311307448473) (lf 147339658756124)) (node (lf 101715094446217) (lf 68723570860077) (lf 60480388161610) (lf 101715094446217)) (node (lf 123708011454623) (lf 5033730115) (lf 9445818464107210014896) (lf 123708011454623)) (node (lf 129204227498147) (lf 1679563) (lf 3277117) (lf 129204227498147))) (node (node (lf 1812127763) (lf 34088618967078) (lf 14698586269) (lf 1812127763)) (node (lf 120409073901723) (lf 139101174472891) (lf 8389533805) (lf 120409073901723)) (node (lf 2751766563) (lf 117111478853827) (lf 141304224555201) (lf 2751766563)) (node (lf 11879686315) (lf 14027448523) (lf 3277151) (lf 11879686315))) (node (node (lf 10182981046451145187346) (lf 31339638497305) (lf 53332690034719) (lf 10182981046451145187346)) (node (lf 1286293) (lf 4362592315) (lf 1135039063399415980) (lf 1286293)) (node (lf 3154452519) (lf 40136872591368) (lf 3227913) (lf 3154452519)) (node (lf 7449468967) (lf 114912858317001) (lf 102265856147496) (lf 7449468967)))) (node (node (node (lf 13020446866) (lf 132503030849705) (lf 14564368581) (lf 1736788)) (node (lf 18143619768329) (lf 104466222637210) (lf 7315431461) (lf 18143619768329)) (node (lf 14966841503) (lf 141300197744825) (lf 62129856946225) (lf 14966841503)) (node (lf 8560118009301034123428) (lf 129206509461699) (lf 3277089) (lf 8560118009301034123428))) (node (node (lf 13691617436) (lf 33538661834773) (lf 51683154083866) (lf 13691617436)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 131407411765419) (lf 7969822190145161576596)) (node (lf 1008911880453079196) (lf 13624713411) (lf 679987) (lf 1008911880453079196)) (node (lf 129205167022243) (lf 15906513101) (lf 3178821) (lf 129205167022243))) (node (node (lf 10403094675) (lf 1515577) (lf 16980386005) (lf 10403094675)) (node (lf 981886983952629915) (lf 139100906021037) (lf 68727060930605) (lf 981886983952629915)) (node (lf 3557105701) (lf 116561655931074) (lf 141303352131776) (lf 3557105701)) (node (lf 11879686309) (lf 16040714443) (lf 3309933) (lf 11879686309))) (node (node (lf 117110136283283) (lf 4362543129) (lf 123710025195727) (lf 117110136283283)) (node (lf 4228128799) (lf 4228341807) (lf 7584211051) (lf 4228128799)) (node (lf 385063) (lf 110514274869385) (lf 3260685) (lf 385063)) (node (lf 12819226795) (lf 132505178579145) (lf 1376296) (lf 12819226795)))) (node (node (node (lf 145140366901257) (lf 132504104607917) (lf 1777815) (lf 1835104)) (node (lf 252219172996694024) (lf 1548349) (lf 901190) (lf 252219172996694024)) (node (lf 53328528793625) (lf 7121298999747529801888) (lf 62129655382064) (lf 53328528793625)) (node (lf 1400875) (lf 1053955576194228418) (lf 3162411) (lf 1400875))) (node (node (lf 1695903) (lf 270246767524986900) (lf 14698504347) (lf 1695903)) (node (lf 1269787) (lf 68723570810909) (lf 129758144315562) (lf 1269787)) (node (lf 3422871587) (lf 4899512387) (lf 8389492796) (lf 3422871587)) (node (lf 3288703019) (lf 5436465223) (lf 3211591) (lf 3288703019))) (node (node (lf 29138736029715) (lf 4362543145) (lf 16980287693) (lf 29138736029715)) (node (lf 4093911069) (lf 139101174472885) (lf 139104396091627) (lf 4093911069)) (node (lf 99517145063587) (lf 4899528771) (lf 3219847) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 1712209) (lf 3342703) (lf 8707709976289488486564))) (node (node (lf 117110136348821) (lf 101716973658265) (lf 14967070879) (lf 117110136348821)) (node (lf 6375596059) (lf 106115691405471) (lf 7584210991) (lf 6375596059)) (node (lf 11678310562) (lf 7969930299079227113608) (lf 3211535) (lf 11678310562)) (node (lf 16040583343) (lf 6107603027) (lf 131953475846196) (lf 16040583343)))) (node (node (node (lf 13423018121) (lf 3959857203) (lf 14564368585) (lf 138554572243056)) (node (lf 101715094462613) (lf 68723839311931) (lf 16108036296) (lf 101715094462613)) (node (lf 53330676293661) (lf 9445602264933327044768) (lf 141303419314385) (lf 53330676293661)) (node (lf 10994736881380318609451) (lf 7315529805) (lf 3211569) (lf 10994736881380318609451))) (node (node (lf 1543675923) (lf 103366442524820) (lf 16980386011) (lf 1543675923)) (node (lf 10404368998033204142098) (lf 95509714830349899516968988) (lf 62129722712109) (lf 10404368998033204142098)) (node (lf 11476983971) (lf 5704851525) (lf 17249050813) (lf 11476983971)) (node (lf 7315267629) (lf 6375989323) (lf 3342667) (lf 7315267629))) (node (node (lf 46731190542357) (lf 466969) (lf 1135026967093543068) (lf 46731190542357)) (node (lf 12684861595) (lf 139100905971869) (lf 139104127639725) (lf 12684861595)) (node (lf 98967322140834) (lf 13893181639) (lf 3326211) (lf 98967322140834)) (node (lf 4228259887) (lf 62128917192781) (lf 92369177608216) (lf 4228259887))) (node (node (lf 2080579607) (lf 1531963) (lf 6510329888) (lf 2080579607)) (node (lf 10805829783) (lf 105565935485086) (lf 132507192090831) (lf 10805829783)) (node (lf 26940786647049) (lf 8560262142083443753096) (lf 3326223) (lf 26940786647049)) (node (lf 62126769446957) (lf 6107586579) (lf 1523770) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ce12a825b0be5 0x902312c0750829 0xcbc258462782ae 0x18ae2bb80328c53) (w 0xcc2aa85dd0aed 0x5b40b7862d800e 0x18c615785368c5f 0x137626f84dd005d)) (q (w 0x9c2a885db0ad1 0x18c31ac0070c67 0x18e61c984b68c6f 0x12622a8c551000d) (w 0x155c2b5463b89de 0x15dc2b5c0270aaf 0x7541d4802e8aef 0xba1d4c4b30972))) (q (q (w 0x54431944b98892 0x5a41234633800e 0x18fe02a84068c7b 0x90a320c1a10521) (w 0x12f425446438286 0x76e0ed819a8c8b 0x8d2323c33f0929 0x16e2324c21f054a)) (q (w 0xf1424b45b98bb2 0x19361ac84968c97 0xc82327c2d9005d 0xe4421c46518432) (w 0xa7c29c465388ea 0x195e166828e8cab 0x162232cc10f05fd 0x138c01745898bb6)))) (q (q (q (w 0x19760f9803a8cb7 0x14b232dc4e10cb5 0x87411c44e189c2 0x198626385348cbf) (w 0x15fa331c0c90871 0x8f22b0c0330ac2 0x9cc328457f8582 0x6460b881908ca3)) (q (w 0x8fa332c0e30cb5 0x10a4246466785ae 0x9e409580b28853 0x12e622584b88cd3) (w 0x3fe07f810b0639 0x19ae2a082d90971 0x19ae33584e30971 0x13aa336c3b106a1))) (q (q (w 0x13ae1d9802f08aa 0x196a327c2db0c9d 0x19c62a0866f88b2 0x151433884570c9d) (w 0xcbc1d283508ce3 0x16f62ed85bc8ce7 0x8da33ac33f0921 0xabc29c467780c2)) (q (w 0x19ee26085348cf3 0x88c2a8c5530aa1 0x19f603084068aa7 0x8d22b4c569004d) (w 0x19fe132821f0532 0x1442340c05d046d 0x6ec186468387c2 0x15dc01946858382))))) (q (q (q (q (w 0x15562ee85548aef 0x14da343c4bd0921 0xd0424846898982 0x18d2346c4c30d17) (w 0x126a347c3f907f6 0x8ac298469182d2 0x1a4e17382488457 0x90a34ac33d0921)) (q (w 0xf8428b469780ea 0x1a6e11282488d33 0x125a34ec4c10925 0xcfc202469f89da) (w 0x1a8e090847e8d43 0x1252352c14f0471 0xa5c29c46a7829e 0x1aae0b684988d53))) (q (q (w 0x11f2356c14f0469 0x5a424c46af87c2 0x1ace25d84908d63 0x105235ac14f0925) (w 0x1d413e46b7866a 0x1bc121427b84f6 0x1ade02a86b68d73 0x8d234fc3550d3d)) (q (w 0x13bc24b46bb843a 0x1afe15285388d7b 0xca360c1430929 0x12f424945798af2) (w 0x1b161fb86a08d87 0xf84363c1210909 0x1b2e13c83168d93 0x922366c0610819)))) (q (q (q (w 0x11fa367c21d04aa 0x87c11a46d181ae 0xe5e19783968da7 0x91a2bac5db0ae9) (w 0xfca36ac22505ce 0xb417046d7875e 0x115401742e18056 0x115c017445388a6)) (q (w 0x1b4429c46d988b2 0xbec01a82f88da3 0xac01484e885f3 0xbee2ed85b48057) (w 0xb427344e98b3a 0x15d42b144e589ca 0x37c1d444e78066 0xcca06fc295051a))) (q (q (w 0xf5c1bb43a9871e 0x1b6e330860c8b6b 0x2aa36ec1c90519 0x6b414646df8036) (w 0x16c62ec85b08dc3 0x80c01385570b3d 0x15562aa80068aaf 0x14aa371c32b092d)) (q (w 0x15c21d7c527075e 0x14e22b8c0270b92 0x79c12342b7856e 0x7340d941e983d2) (w 0x15d62ba80328dcb 0x1502373c1a90519 0x136c01746e989ba 0x19942a046eb89b2)))))) (q (q (q (q (q (w 0x1bb6084828e8ccb 0x2d2377c1a103f1 0x6a425b40b58036 0x149c1e5852c8de3) (w 0x1bd609483208de7 0xdda37bc4d70a81 0xe4425b46f987ce 0x2ce00d80b28df7)) (q (w 0x76a1cbc3a5072d 0x151433541db836e 0x15662ac80068cd7 0x1a2adc55b000d) (w 0x157c003455d8aba 0x157e2b78026800f 0x9a2b6c56d004d 0x15ec01940278ae6))) (q (q (w 0xce2be80328adf 0x164a2b9c5db0b2d 0x17742cc457b8bba 0x164e2ee85cc8afb) (w 0x16022b3c5d90acd 0x17642ca45818bb2 0x15662ec85588b2b 0x157a2adc5d30ab5)) (q (w 0x174c2b7455f8ba6 0x15762e4855c8adf 0x1612019c5c90065 0x16b400345858b5a) (w 0x9e2d68026800f 0x18f22cbc14d0925 0x95e11282e704ae 0x98610f82610d59)))) (q (q (q (w 0x90411f81d102b9 0x71e0e384b28b33 0x12c22d6c0e70829 0x17ba2e4c5190a3a) (w 0x130430c45cd8d22 0x130424845d3898e 0x188427784a68bb3 0x130430e45db8c3a)) (q (w 0x12c22eec4910983 0x1bac25946198dd6 0x4c0c24691835e 0x9742ef46ad84e2) (w 0xb5411f45df84be 0xf6c2bb407780ee 0x6bc06f46fd87be 0xf241e8837c81bf))) (q (q (w 0xf460d184b48793 0x98237fc225048d 0xd0420242618532 0x1c0e10f85308e03) (w 0x1502382c4c50b2d 0x116422b84dd0c9e 0x1c2630e86010e0f 0x1c22385c5810ad9)) (q (w 0x156c2c1470d84c2 0x80434c470f80ce 0xa840a582348e23 0x1c4e10083068297) (w 0x18b238ac3dd08f9 0x14c2316c16702ca 0x58c2ba471787fa 0xd0c09c83d9022e))))) (q (q (q (q (w 0x66423e847f00ce 0x15a42ac85810b62 0x125426183ff0ada 0xa8438b84930a62) (w 0x8e411a87090546 0x53c200826904c2 0x8e20b1c21f0bde 0x188a0ccc4950d6e)) (q (w 0x60a0b1c5fb02c6 0x4c356857503ba 0xa8c2f286090ad2 0x108420f84c3098a) (w 0x9a40cc8493046a 0x1c3410f85ef029e 0x17ec0b1846508ce 0x58e2f786230c2a))) (q (q (w 0x1742150c14f0331 0x15622e8c4d5004e 0x58c30b46b787fe 0xfe41fd855082c7) (w 0x1c361fb867c8e13 0x1c6611c84030929 0x9a40a5c21f0295 0x18541fb87028e37)) (q (w 0x58e2fd81630c1e 0x1442369c14f0da5 0x183a38ec4c907be 0x4c1b5471f888a) (w 0x58c38f86228e43 0x1c8e031823682c7 0xc22392c21f0546 0x1ca614c87278232)))) (q (q (q (w 0x101a395c1a70965 0x1c0a396c3fb00b6 0x1c0e10f814f0e32 0x1cbe0f081e70301) (w 0x1802398c2690e05 0x1cc42f7473385ce 0xfec2aa416382c6 0x19f633e873187f2)) (q (w 0x26239ac4bb0925 0x58c2fd473780be 0x1ce60a4873082c7 0x58a39dc2690da5) (w 0x52c2b541638d7e 0x1c2e38580668297 0x14da39ec3a307e5 0x58c2fd473f89a6))) (q (q (w 0x1d06269859682c7 0x1a0610f82a30d01 0x163a0a2c1450471 0x10ba091c1230ade) (w 0xdb41a640b98172 0x1a040a5458f865a 0x107c0cc414b84ce 0xcf40a5862a8333)) (q (w 0xf84356872103f6 0x185423281990c12 0x185c10f814f088a 0x52e2f782690c42) (w 0x24437e81fb0309 0x8e423f847d022e 0x185c10f8681029e 0x17bc13486210e36))))))) (q (q (q (q (q (q (w 0x182421382a08123 0x87c04885e50d5e 0x17bc13486210c2e 0x7ec39785148123) (w 0xf84242814b0246 0x66423284670c12 0x1b4c15184450c2a 0x18841818091029e)) (q (w 0x185c10f81630a9e 0x24631185ef04d2 0x1b4a0a5c11f08fd 0x2442a286010532) (w 0x17bc134862302c6 0x58e1fb84048123 0x6661ef83a10a21 0x7ee23e80f10909))) (q (q (w 0x9a404887030c1d 0xa9439d40918bde 0xd32048c5ef0122 0x1262133c32f074a) (w 0x2442fd42a382ca 0xa9c26785368123 0x1b4438a856887bf 0x1a061548538899f)) (q (w 0x1a042b484cd0a69 0xb6422943df87be 0x12f428844cd8dd2 0x133622a84cc8d5b) (w 0x6e609a81b90339 0x10ba369c2170a51 0x794125470387ee 0x3ec315471b8492)))) (q (q (q (w 0x2223a1c3c10e77 0x15ac3a14089820a 0x1d1e11085308e8b 0x18ca15ac2b50e7d) (w 0xe6c1a146338292 0xa4c0f786e48e7f 0x72c14a4749851e 0x734149474b851e)) (q (w 0x1d3e03084088e9b 0x1d4616e82df005d 0x124a3a9c075047d 0xac429d475582a2) (w 0xcec31a453b89a6 0x16440a947578682 0x42414847598e12 0x123c206475b821e))) (q (q (w 0x6b4259475d8472 0x54415582348ebf 0x1d8e1f084848ec3 0x19da3b2c3f7080d) (w 0xba4394467784d6 0x157c2d382b885d3 0x1ca6112824a8573 0x14d23b3c327070d)) (q (w 0x157c2d3476989a2 0x1dae02080bc8b4f 0xbfa391c2ad0e45 0x108420a476d83ee) (w 0xab408f83088edf 0xc343b182048ee3 0xc1a3b1c021055a 0xf8428a47738376))))) (q (q (q (q (w 0x1dde19d84048eeb 0xf923bcc2cd0485 0x14c23bdc4850772 0xc1a3bec22907f6) (w 0x4cc11a477f83ba 0x7943bf4137826e 0x1dfe111853083cb 0x1e061c884ff0961)) (q (w 0x154400a835706cd 0x1e0e19b849486cf 0x8e23c2c2b30a71 0x18d23c3c1490442) (w 0x1e2e0a68789828e 0x1262266c5470999 0x15aa397c1670e5e 0x18b43158181037e))) (q (q (w 0x124c2cb87888c5b 0x1e24397862c8f13 0xcec319462d8f16 0xee439d46338682) (w 0x1e2612a86ba8e77 0x1502071c0e30259 0x7240d8412d89c6 0x104c20883768363)) (q (w 0xe523c6c0e708b6 0x109c05643a5874a 0x19f42b280188f1f 0x18409087870132) (w 0x1e460ff85768cfb 0x91a3c9c373069d 0x14c23cac21d04a2 0x89c2ac4797843a)))) (q (q (q (w 0x134434a47998efa 0x196c16785408d2b 0x1ada3cdc45508a6 0x3a401746b787fa) (w 0x72c017479d8766 0x1e7e147829501d2 0xba3d0c1d5005d 0x8f4165c2c90596)) (q (w 0x8f407287a08f47 0x6bc25b40e58482 0x129e25e84a68f43 0x149a3d2c2cd0519) (w 0x8840a247a78432 0x1ea62e183e4828b 0xa4a3d5c58100c9 0x6fc18347ad8192))) (q (q (w 0xee41e285108f5f 0x1e460fe87908f63 0x8da126c25b0499 0x132c2b447b3843a) (w 0x1ede0de82048f6b 0xc323dcc39f0909 0x1d4a3ddc1bf038a 0x4cc24947bd84ea)) (q (w 0x164417d835a8f7f 0x77c102459182a6 0x1a6a102c309061a 0x154122469b85ce) (w 0xcfc3e0c143081a 0x169c15e47c38c8e 0x169e09e815c857b 0x1f1603a82770481)))))) (q (q (q (q (q (w 0x1aea3e3c0550819 0x89429846bb84a2 0x22602880888f93 0x1cfa0d8c13d0361) (w 0xe4282473f864e 0x13143aa45038a06 0x1f2e00d81928a0b 0xd420cac01b0329)) (q (w 0x1f361bd837d0756 0x10e407083b108c1 0xe8c1fa47cf8ce6 0x52431b47d1878e) (w 0x144065463787f2 0x1f4e014846080a3 0x1a4a2f3c14f0bcd 0x8942f8469384a2))) (q (q (w 0x1f5e10b83208fab 0x10c421680f70ed5 0x1236095848c81ef 0x1423b5c49d0f95) (w 0xcc41ca4051820a 0x1d443744105879a 0xba1e6c4490896 0x1bb23e5c44d08a2)) (q (w 0x137425946ed821e 0x1c413a823e8fb3 0x74407482e28fb7 0xb8e0e9824283a3) (w 0xba3eec7510a82 0x12d23efc4470886 0x71411a47e189ae 0xae23f1c1510926)))) (q (q (q (w 0x140401d47e5838a 0x69414647e789fe 0x3340178107059e 0x1dce0e087728fd3) (w 0x1e6a3d7c1c50f5d 0x9ec121479b8a86 0xb3c36c427b847a 0xb44167802e8fd7)) (q (w 0xb14161802e85a3 0xa4c08380cc858b 0x6ae0d5803a8fdb 0x1d423f7c1570479) (w 0x1fce2a087f188ae 0x178612f825b0bc1 0xba373c2cf0dcd 0x75a3fac2d505a6))) (q (q (w 0x8fa28ec5210a3a 0xd7c20e452180e2 0x73e0e7821a8fef 0x60e13880130305) (w 0x25613880130129 0x1cda10dc5950ad9 0x7ac294411b8236 0x1cde14c85fe8b2b)) (q (w 0x8123fcc20d0319 0x1d43b747fb8b46 0x1ffe0ad82448ffb 0x1d41d886d90ea2) (w 0xfc421448018ffa 0x200e1d887f48853 0x148601787f50a41 0x4b2402c3a30665))))) (q (q (q (q (w 0x18dc202412d85ba 0x18de323872d081a 0x202619f88078d1a 0x59c405c4fb0931) (w 0x2036139824482cf 0x203e17782f10c55 0x186a246c5490919 0x1e2408c61f0d0e)) (q (w 0x204e11e824304ee 0x17e240ac21303ad 0x17ea2f6c5ed0d4e 0x17e62f784c10d6a) (w 0x188a353c6a70bdd 0x1a9c2fd45f98bf2 0x205e202860e8d4f 0x17aa2eec5dd0c45))) (q (q (w 0x12542ec85f5029e 0x206e27786b09033 0x204640885d30921 0x187240ec5490a51) (w 0x2086311881f8cf6 0x12ca411c63d0bdd 0x1882412c1f703de 0x187a413c61d0d0e)) (q (w 0x174e2e9861b097a 0x75a30fc3350bb9 0xcb41a7482982b2 0xeac1a9434f86da) (w 0x1514294436d86e2 0x57e0af81d69057 0xfce1b883ab07e5 0x17ea416c277047d)))) (q (q (q (w 0x179c2f8482f84aa 0x17c623a803a8bcf 0x1ae2418c7f50485 0x7dc25846b98fea) (w 0x20d616582429067 0x32e07081070195 0x193c41bc6c103ad 0x12e40f581ef05f2)) (q (w 0x209c10b882a85f3 0xbe401d82fd07a6 0x187c21c810f0972 0xdb4336800b0196) (w 0x32e1d883350ce6 0xdc08383970871 0x1074028843885f3 0xbf63fa823e80a3))) (q (q (w 0x187a1cbc1f70b29 0x142065c0cb088a 0xd4c1338447081e 0x209418045958762) (w 0x16541b9841d0216 0x165606583b10b1e 0x43c21988330601 0xea065c0cb0b2a)) (q (w 0x12da2cac1a70df6 0xf4c01d46fb8396 0x39c07482429057 0x20ee220802e9073) (w 0x18f241ec0910bfd 0x103c3c9483f84ba 0x12c41e985068f27 0xe4428343d38866)))))))) (q (q (q (q (q (q (q (w 0x20940d484b3096e 0x42c087841c9083 0x1e4c2a6839705fe 0x163c33684450876) (w 0x210e1d8834d06e2 0xa4c21a80890839 0xb0c41a87bd0392 0x16540af48458fbe)) (q (w 0x21142f688190352 0xbd417b82c3042e 0xec419a858f1086 0x1f7c20987930196) (w 0xe5a0afc66d088a 0x12821f9c03907e6 0x43c17c415f82be 0x165624e834c85f3))) (q (q (w 0x11143ef88411021 0x57c2ca80cb066a 0xea0afc66d0762 0x1774412862909fe) (w 0x21060af8335021e 0x146c421c3d50075 0x1b0428e81d7072e 0x31c1458289005e)) (q (w 0x21043e784390882 0xcbc196836d066a 0xa261d880cb02be 0xbfc0f781eb106d) (w 0xcd417c866b059e 0x1bc414480cb0972 0xcbc06582890972 0xfcc17f428982be)))) (q (q (q (w 0x10ec22282f90a9a 0xa2c41b43f38512 0xb0c17a85f10872 0x128c10a83f30fbe) (w 0xcbc065833505f2 0x57c14483470fbe 0x32c14487df0de2 0x2042144c15f065e)) (q (w 0x146e14483f3866a 0xb3c21f854f0a81 0x11d41ea451d8972 0x140c28e82f50076) (w 0xcbc06582f90a36 0xdb4144815f065a 0x10e4087882a85f3 0x12dc41286290516))) (q (q (w 0x1114408428b865e 0xa2c19a828905f2 0x75a065c0cb02be 0xf520afc1ef03d6) (w 0x10ec336428988de 0xbe6222866c8517 0x1554237c3c3101d 0x173424c8247028e)) (q (w 0x974298849507f2 0x17bc307822502d2 0xbe430f451b8bfe 0x1f5610e87d48a3b) (w 0x179e04885e70929 0x1f9c0e3c1c70a51 0x15340e3482b8a9a 0x20de0d384b6838f))))) (q (q (q (q (w 0x31421c810d00a5 0x502062c837001e 0x9f2086c15902ea 0x3c02985990106) (w 0x10dc25785e7021a 0x20ac01a81c7018a 0xa2c1a6859506e2 0xec433684130fbe)) (q (w 0x12ca041c51d066a 0x72441840c58356 0x19b43ef84130966 0x9d4071410d8762) (w 0x43428c831d0632 0x85c145851d0196 0xec43fa866d0fbe 0x1ae40e484b2821b))) (q (q (w 0x5062f3872b001e 0xc7407f81030839 0x1fd408681410a32 0x163c2ca82170bce) (w 0x1e4c33687df0516 0x32c19a80830762 0x1284041c2f90a3a 0x40e0ad823c81ff)) (q (w 0x17da086c08307e5 0x12420a0c5fd0d7e 0x4ba0a0c141098e 0x4be3c780b104f2) (w 0x90c14b85390c45 0x504311417582b6 0xcd420987df02ea 0x3fe04180ff0f9e)))) (q (q (q (w 0x1f7c21981a3096d 0x3fc23a803b0cda 0xd41e94141821a 0x43404180ff0282) (w 0x12c40f884b68107 0x20e145808281ff 0x3a086c27d0b31 0xbe4041404d809a)) (q (w 0x50610d81528107 0xa1c14281e30339 0x14540df851082eb 0x3d607a80be833b) (w 0x8f20d5c7330bfd 0x95c30041bf84e6 0x141a0e3c5ff0bde 0x8f20f1c4b101fe))) (q (q (w 0x1ef2054c2430152 0x1b7441a41f18582 0x104c3ef821b8596 0x20c065866d0762) (w 0x6260c481f884fb 0x17d42f5814f0f11 0x17b20fcc5ed0bb2 0x9742f442879032)) (q (w 0x6240eb42f984b6 0x11dc01d41898342 0x10cc07f837188ea 0x1114257c61f07a7) (w 0x147616786408a2b 0x183c20283fb0a35 0xec41a9849d066a 0x12e41b8851d0a2a)))))) (q (q (q (q (q (w 0x12be0658435095e 0x12bc28ac335104d 0xb1414843d387a6 0x12dc21b874a8523) (w 0x12be3ef81a90fbe 0xa7e29c829f0bfd 0x694146829703f1 0x32421b800f0de2)) (q (w 0x20c13e85950f3e 0x11143ef80cb066a 0x68442141f98762 0x14437885dc8343) (w 0xcd42c781f9065e 0x111c20783d30762 0x20420fcc4450fbe 0x127c1a38083095e))) (q (q (w 0x1114065833503f2 0x148c10588428107 0x82e1f5828883f3 0x7e410586ef0075) (w 0x2a20fcc439018e 0x86c14340a98ea2 0x7e428c84290136 0x224006849d02e6)) (q (w 0xcd420e88110872 0xd4c1b9858f0196 0x1f3c220802f0de2 0x20c339835107a6) (w 0xdcc2c780510762 0x1f3c220867306a6 0x2261d8808307a6 0x150428c81a10519)))) (q (q (q (w 0xb3c1b6858f0196 0x22421c80c70972 0x20c33983b107a6 0xec103818882e7) (w 0x5cc250850307aa 0x32c16786f1018e 0x10e425c836d0b1e 0x19cc1d883d30112)) (q (w 0xdcc2c780510106 0xf4c044844b06a6 0x14604186730762 0x20e01d80c70871) (w 0x4e2044c02d0fa5 0x20ea065c22102ca 0x20943704173887a 0x686280875e8313))) (q (q (w 0x11820fcc2750a41 0x5cc0748207874e 0x1d2c14784390fbe 0xd74199420b8192) (w 0xa9410f828284fb 0xa262138624850f 0xd4623684230839 0x32a1a9c35d001d)) (q (w 0x15b42cd8559033e 0xcec15b872d0ae2 0xab411d40cb8e5e 0x154c11c419f80c6) (w 0x173c2b88063028a 0x51613484d50b96 0x8ee1a084d10921 0x140b2835b0935))))) (q (q (q (q (w 0xf4e3d7859686e7 0x18aa1eac1c90b4d 0x103e2b582bd0e4e 0x108e19a86b300a1) (w 0x1a3a214c1a9005d 0x123c206840501b2 0x1b9c25c4461828e 0x12141ce8490895f)) (q (w 0xdda281c1210f72 0xedc24b45198a3e 0x14760d388288a37 0x18ac1f281190901) (w 0x11dc0d6803a8903 0x3241058653052a 0xedc2e184808417 0xa560a5847d0ad6))) (q (q (w 0x8540d4815b03ad 0x68404143b78592 0x1e82041c3930f02 0x541b5451f871a) (w 0x5540d381d68a43 0xccc34f861882ab 0x140406245238726 0x204a062c7810076)) (q (w 0x136c1db455382b6 0x1014031868e876f 0xcfc31b458f881a 0x165e22385228b2b) (w 0x14da2ccc4bb0c61 0x14de26984930382 0x169e29887390929 0x14861ee85650a41)))) (q (q (q (w 0x173e139815b0319 0x14c22ecc00900f1 0x14041e845e78e32 0x7bc14743d18dd6) (w 0x1cac3d6800e83df 0xa4a2f4c1a90106 0x13fc280803b018e 0x1bac27fc5e90352)) (q (w 0x1eb2220c44102e6 0x31401d800f035a 0x10e407382068bd3 0x42c0d7800f00a6) (w 0x81e063828f0526 0x1f7c2f5c1a90525 0x198a103c0c7040e 0x3142f4800f0722))) (q (q (w 0x81e2208083040e 0x19e424986430bf5 0x81c25d86eb01ce 0x208432a85ff0c46) (w 0xe1a103c6230c02 0x66c25484ab09f2 0x12a6331800e870f 0x10dc0648837001d)) (q (w 0x188c35482068bdb 0x17b62f685ea840f 0x17d626b80830972 0xbec38483730bdd) (w 0xf9430485c1093a 0x1034242833f0772 0x52c06c811f080e 0xa522fbc50b057a))))))) (q (q (q (q (q (q (w 0xa5627c84970782 0x15d42e180fb0901 0x3ee2b4856b081e 0xc2402a82e50435) (w 0xa5407d811f01b6 0x12742f7826d02ce 0x6d413f850b06c6 0x154c25140fb845a)) (q (w 0x17dc05b80c901f6 0x183c0da868d045a 0x127441140b784fe 0x1034297833f0c12) (w 0x1e8c02a824f080e 0xa4c17281c9106a 0x183c29980b7051e 0xbec1b98550816f))) (q (q (w 0xcec14a819f0ad2 0x17bc353814f02ce 0x1cb44048609093a 0x2dc2fd85f301f7) (w 0x183c0da86170d1a 0x112425c844b087e 0x1874300850b088a 0x141428580fa816f)) (q (w 0x3ee30e868d0bf6 0x67e10385f5016d 0x86e24e82570bdd 0x1d6412d81330dfd) (w 0xcfc32384050356 0x86c251860902f2 0x6d42ff8601045a 0x14842c7421b8c1e)))) (q (q (q (w 0x18cc0a486090b4e 0x19fc392849d0cee 0xa6410f872d04c2 0x18042fd85f3107a) (w 0x98630b860f0bfe 0x111425c81b50436 0x81c21f819f0437 0x67c16784b8833f)) (q (w 0x6d41304295840e 0x112425c843f0ea2 0x81c0cf8295088a 0x188c220881e833f) (w 0xe9c28f84a8840f 0x1bac04180d3005e 0x14e413f82b901a6 0x8ec11683030107))) (q (q (w 0x17bc3a0867b0c3a 0x134c0414261833e 0x98424e86090cea 0x8ec116819f0606) (w 0x1822041c67b0c3a 0x22404142618f86 0x67c1608623040e 0x1bac2f640838c1e)) (q (w 0x108c33d861d0b2e 0x20c103c4470fbe 0x20e311819f0582 0x17bc353814f0195) (w 0xad42ca8609093a 0x32e33d823b0bf6 0x20c13f8623105e 0xb0c26d84fe8107))))) (q (q (q (q (w 0x20c30787df103e 0x1542041c623033e 0xd6a115c7090456 0x594151849b0786) (w 0x125419d822b02cb 0x128c2f7836308c2 0xa9c2b482fb0a6a 0xa5630786810476)) (q (w 0xa5424e827304c1 0x188c0cf8539052e 0x98630780830bfe 0x984151c6bf0bf5) (w 0x98604185ff0c46 0x107c20a42c38876 0x3a207c06f06e7 0x12ec291840f0a3a))) (q (q (w 0x108c33d85350c3a 0x111c3ef821705a6 0x103e04884a30c46 0x98404185ff033e) (w 0xb4c08142c38586 0x67c169c2730fbe 0x17fc15182c304c2 0x67c33586230106)) (q (w 0xf941dd851a8107 0x52c23e856b0b86 0x67e231860f0476 0x179414486790bf5) (w 0x11b430b819f0d46 0x142c30084230e82 0x17bc311808308c6 0x17c20cfc4a306c6)))) (q (q (q (w 0xb04376828f05ea 0x148c062800e84c3 0x98406080c90dd6 0x32a062c2c10dda) (w 0x187406285fb04d2 0x20c30784230cf6 0xb0410340c584fe 0x11d423b85e88197)) (q (w 0x12ec16280510b2e 0x17ec2fc86b50886 0x20c0cf80c50196 0x14e2028c5ef0c46) (w 0x11b420785ff052a 0x20c02885ff033e 0x11b404140518c46 0x16041fd8064818b))) (q (q (w 0x14ec2b68817081a 0x52c19f86790d46 0x32e30b86230c1e 0x20820cfc6a30bc9) (w 0x180406587df076e 0x127430486230d2a 0x1cf425a40cb88c6 0x14040d685990a52)) (q (w 0x11d423b803b041e 0x17ec15786890c3a 0x188c300854d0196 0x20c028849d018a) (w 0x32e3118601053e 0x154119880d0bf5 0x14e42068143052e 0x3a0d6c33f0c8e)))))) (q (q (q (q (q (w 0x165c280820b01be 0x15cc2de8386840f 0x124c19b84cf0292 0x130430e85dd056a) (w 0xec0ec82f5040e 0x118c215847508ee 0x182431186170d2a 0x183c16985fb04fe)) (q (w 0x81e3118609035a 0x1140ba80f5050d 0x192411b81490372 0x764417821f054a) (w 0x10ac23a84770076 0x133c2c485730bf6 0x87c15a86890a62 0x1b4416985fb054a))) (q (q (w 0x6b430782070bfe 0x31430b84230196 0x188c028849d0c12 0x1bc2022c08308c6) (w 0x12e421980b709c6 0x1460228083059a 0x2de2f7826d01f5 0x12bc0a282e507a5)) (q (w 0xe8419d80b7094a 0x17ec353814f0d6a 0x183c299850b00a2 0x10fc30b85ef04da) (w 0x11205bc601008a 0x10fc05b80c58436 0x19ac0228445008a 0x14406240b7808a)))) (q (q (q (w 0xd9a028c08308da 0x1c24204805b00c2 0x159c02885fb0292 0x1c540e185690ada) (w 0x185c32386750296 0x118c307833f08da 0x127430481790106 0x1142228601016e)) (q (w 0x1fe2022c0450cd6 0x200c3de405182e2 0x40c01740838ffa 0x3161188494816f) (w 0x188c065c6610c41 0xba07dc04501eb 0x10fc07d414582b6 0xb5c08184b882e3))) (q (q (w 0x6b602284a104e6 0x101a0dcc44b09b9 0x4fc0bb41c38a5e 0xb442a0413f83da) (w 0x6a43d641d98892 0xfd41e584b083db 0x18cc24842078fa2 0x14bc391420b8926)) (q (w 0x524264858e841f 0x19fc10dc6330416 0x1cb40da85ff0e4a 0xf342fd84b903b2) (w 0x18ca118c71f0c42 0x6e4118423380b6 0x8c630083cd0be6 0x7fc1ed81330b21))))) (q (q (q (q (w 0x144435e863b0676 0x183c36188270a26 0x13bc25e822d088a 0xdda130c6210c3a) (w 0x19f42f2801b084a 0xd5438f836302f2 0x144419a83d70d7a 0x9842fd85f30d0e)) (q (w 0x8c430e84bd09de 0x12840bc86010a9e 0x188407d849f06c6 0x5c60b88617008a) (w 0x6b60b881ad01f5 0x6a40f68639001d 0x87c2f3860e83db 0x123c2c7421f8bf6))) (q (q (w 0x82c264821f0292 0x17ec307872d0e4a 0x14340fd862a843f 0x20bc10f41fb89ee) (w 0x84c0aa81ed0bfe 0x112425c864f036a 0x3ec02284a10c42 0x3ec22281ad02e2)) (q (w 0x12640ee851282ab 0x6e40aa41ad89ee 0x1cb40a9415581f6 0x16742cf85510af6) (w 0xcec0dd82030266 0x6b441385130c76 0x187427784bd0d86 0xc0c0aa871f0c42)))) (q (q (q (w 0x3ec250817902e2 0x2140074045808a 0x54e109831681f7 0x8f20aac27305f9) (w 0x18c11941718fea 0x87e090809883db 0x8c6307833f0c11 0x1502119c4ef0c39)) (q (w 0x112425c875103a6 0x14bc31f823e84c3 0x13c06e807884db 0xdf4196828a80f3) (w 0x12da143c48906fe 0x2fa0d8c0ff0362 0x12f434142898b12 0xa560b784988517))) (q (q (w 0x13d431542a389f6 0x13dc0f28498854b 0x13dc0b58498855f 0xb0e08c847e82d7) (w 0x15420cac2790329 0x15ac2b4862b02d6 0x7560ea879c85a7 0x1d9a17ec32f0749)) (q (w 0x84c2e7432d8736 0xe1e01483d086cf 0x1f721d2c21d0d25 0x121c14343bb805a) (w 0x3463f480d0850f 0x1d8a097c427025d 0x98c33e43cb823e 0x150c096845284c7))))))))) (q (q (q (q (q (q (q (q (w 0xf4e1fb843087a3 0x1f6a207c2771001 0x2406842d585aa 0x4be00d812e81a3) (w 0x101a211c4cb0ea9 0x108c2b5843180c6 0xfbc270443b8e02 0x1186396820a8883)) (q (w 0x1aec11b81490e1d 0x13bc145425184a2 0x14ac36b85268517 0x121e26386208903) (w 0x11fa244c1ed0469 0x4842f244a9823a 0x133e1148558895f 0x18720dcc1b903b1))) (q (q (w 0x185c31086090516 0xdec1d583f48517 0x191c303437d86fa 0x7be0f782928757) (w 0x17ba270c5350c45 0xa4a277c6010e26 0xeb41fa44fb834a 0xb240e4829287eb)) (q (w 0x49436544ff906a 0x143603a82448a03 0x7742b483590ae9 0x1dd424c871d092e) (w 0x18120cec3e1033a 0x741bc43598cc2 0xe7423e43798942 0x147608b86fc8a37)))) (q (q (q (w 0xb8a059c2790165 0x6c3c742e383aa 0x38e071831c8a3f 0x1dcc3c587bf0eb1) (w 0xb9c3be8531048e 0x15aa290c25b044a 0x1543bc429b8536 0xcfc32384090286)) (q (w 0x13c627886ac8a47 0x7fe0ff84bf0a25 0x6ca25fc2770479 0x4ec0bb41b38392) (w 0x13dc14a413b832a 0x12262448404832b 0x1d32294c4450c45 0x14ae21a84b903aa))) (q (q (w 0x183c2fd81ed0f65 0x7622a1c5f30926 0x17ea0ecc54f0a56 0x1a1c2a186010e6e) (w 0x1482295c61d097a 0xd0419d86c30296 0x180430b88270bfe 0x187425e84630c1e)) (q (w 0x11b40ec852b045a 0x76631086230a52 0x6ec10184e906b5 0x6b441385130676) (w 0x125c36186ad07b6 0x8cc35884bd06c6 0x187430b828b0c1e 0x10fc31084450606))))) (q (q (q (q (w 0x9220ecc62303b2 0x1072077c0ef01da 0xfdc30a428b813a 0x88c02b823888db) (w 0x105c05a44e984d6 0x9e4055c01b0156 0xebc20d837c882f 0x2840bb803903ea)) (q (w 0x109405840a18036 0x6c09583150142 0x61c0ab823f02aa 0x28620b82790482) (w 0x2840c983130155 0x28613c801b047e 0x5563fa87ff005d 0x8340c9865d062d))) (q (q (w 0x64a0c3c039006a 0xba0c3c18702ee 0x61a120c7f502a6 0xd143fa802f0426) (w 0xd7c3e64187809a 0x340ab81910076 0x61c1ae837a8323 0x1c404d8191009a)) (q (w 0x109413c801b00ea 0x204a050c0870142 0xdda0c3c15705ae 0xdda0c8c3ed0cda) (w 0x8ac1ef4313875a 0xfdc1fc86130c22 0xc6c16084090bfe 0x4c430781910a96)))) (q (q (q (w 0x1c41208345009a 0x9e400d80b500aa 0xcd4022849d084a 0x13604180a1069e) (w 0xba098c627001d 0x341a2817706ce 0x142098c0390262 0x5541a2800f02ae)) (q (w 0x26c09481310076 0x21413c801b009a 0xf9c0b8404d810e 0x14401d835f06ee) (w 0x902098c00f02ae 0x5c613c80710136 0x5c405a812902a9 0xddc402842504f2))) (q (q (w 0x6c026813106ba 0x21c042842504f2 0xe8c1e38398809b 0x2d20aac36d0666) (w 0x9e403881298252 0xd9c0af817682e3 0xd143fa802f02b6 0x341ae815506ee)) (q (w 0x20c05080450036 0x4c20afc42502e2 0x6c272815f07e6 0x21c042849d04f2) (w 0x4c602684250142 0xbc00783450df1 0xb0414981a9035e 0x57e01d830106be)))))) (q (q (q (q (q (w 0x3c1a2838b04f9 0x6341b38157005e 0x6c0af820d03e6 0x10940b880cd04f2) (w 0x21c04280a1008a 0x136026813102bf 0xdda098c3b308b5 0xc5c1a2815f02aa)) (q (w 0x26c0ad818b005e 0x3c1ae8667047a 0x5c402682d7030e 0x2840228083010a) (w 0x13613c801b084a 0xea042c06b001d 0x185a028c15700a2 0x6c334846308fe))) (q (q (w 0x28602680b30222 0x556050804d0fed 0x55402883530839 0x2cc03581250142) (w 0x13413c801b0162 0x6c09d8192809b 0x1094026405184f2 0x1ae0ea87f2809b)) (q (w 0x1efc0dd817b0281 0x1ed2050c4930a26 0x1ccc37f40b38992 0x55619f86068277) (w 0x1db20afc4c10c45 0x5c6149828d020e 0xe220c3c29d0535 0xf4c381818b877e)))) (q (q (q (w 0x14c2001c0030082 0x8bc29840418086 0x157c2c1804100ca 0x10140e280d90742) (w 0x6461fb85390a6a 0xec419786fb005d 0x183a074c1d501d2 0x7ce02a8075080e)) (q (w 0x90c41c841308b5 0x17c203420d8762 0x8be2a286f68457 0x90601481a90fb1) (w 0x14c213ec3c10c95 0xb742a0429b87ee 0xc561e4837c8603 0xd1616687ed0f49))) (q (q (w 0x5d201cc03905fd 0x5d62be85550176 0x1e1c11a80d90e15 0xdfa000c1490002) (w 0xc7211ac4a107ea 0x179218ec2c505ee 0x1fd405b434f8f8a 0x179203bc27300ee)) (q (w 0xbdc01d40b784be 0xbde17b828c84bf 0xdd21a9c1d302b9 0x6bc149436d868e) (w 0x5d60ba862a86fb 0x1882162c2c5051d 0xe8e30b86010d92 0xbfa015c02b0a81))))) (q (q (q (q (w 0x41e149828d020e 0x28621184cb0141 0xebe25983cf096d 0x1a201cc0370071) (w 0xfe04b8099007e 0x1502015c2df0055 0xf3c17e40698262 0x11f204bc6f10482)) (q (w 0x1f5a098c47f0a3a 0xc8216cc45305b2 0xd1216fc12b0a92 0x1de4149804f01ba) (w 0x11b4307404f859a 0x14e029800e81bb 0xde01b80350a11 0x185c2f787110c11))) (q (q (w 0xffc05c42fd8c02 0x154401381db08ce 0x16bc2d985730aea 0x76e22c86e88173) (w 0x94c15043bf8fd6 0x7ac0e74253843a 0x1bc0e48344839f 0x39e07386d9088a)) (q (w 0x73e19081cf0635 0xa861af84250839 0x332004c0090199 0xf4007400b8016) (w 0x326064800e807b 0x3a036c06d001d 0x1bc00740c38186 0x1be01280a0801f)))) (q (q (q (w 0x1d92050c52f0bcd 0x138c27540cd8322 0xfc424e852d09ae 0xc41c441918432) (w 0x10bc2168003017a 0x7842ba400387ee 0x2843a340bd878a 0x1ac0ed40a18292)) (q (w 0xdac030801480d7 0x158c2b4839f081a 0x53c0a881490e12 0x5619f84950cea) (w 0x1f2a18dc2270a61 0x1bcc2844321842e 0x11cc01d43458a4e 0x1b4c3e5435f88e2))) (q (q (w 0xf1624787208713 0x79e24d81e7092d 0xa921b6c35d06d9 0x7842ab42a589ee) (w 0x6ee28885170376 0xf1e16b81cf0479 0xab4249872d0c65 0xa8411a43c9897a)) (q (w 0x2a413b80a7013e 0x734149843500f2 0xc041dd826101ca 0x10fc25c84490a9e) (w 0x142c18182970bfe 0x27e2008231066a 0x27e04f83c90bf5 0xe52053c3a30c11))))))) (q (q (q (q (q (q (w 0x2a625984b7079e 0x2b2072c1890a0d 0x3405440ad86de 0x35c06c8098846b) (w 0x156419380f684c3 0xa862af856d0b1a 0xc0625584f30335 0x166c2ac8327094e)) (q (w 0xc021b7c5710ada 0xf2a0ccc1990736 0x47c1a1830d03fa 0x6641b782ad0e46) (w 0x1c2cd85a30b66 0x5240a886b50aba 0x14c419484bd0926 0x18520ccc2650d0e))) (q (q (w 0x6641ff83fb0e3e 0x1c7a0ccc27f0a62 0x66204fc27f013e 0x9dc2774199843a) (w 0xb943438079013e 0x1e94149824f088a 0xb8c0e687a3009e 0x15041d9802f03a6)) (q (w 0x6642fd82cd0056 0x153c25286010c42 0x1d5c202402b8c2e 0x108c244852f0442) (w 0x15040a18734813f 0x27c2fd82cd0ef2 0x374307840700aa 0xc2c41684ae813f)))) (q (q (q (w 0x195c0de835305ca 0x14cc2fd82bd0ef2 0xa820ccc29704fe 0xdf40cc84230142) (w 0xa5c2a0806901c2 0x1c042038055013e 0x185c202861504fe 0x6e41df80dd0c1e)) (q (w 0x17940388068813f 0x17cc13782cd047e 0x17ea0ccc601049e 0x34c03186e9059a) (w 0x27a0dec3bf0c1e 0x6f40cc86010082 0x3743078621080e 0xac30e81b9077e))) (q (q (w 0x108c10d402b8a9e 0x17fc392867f0c42 0xa6411b805b0c02 0x1792020c5ff0c02) (w 0x107c04fc421014e 0x8dc19a8055082a 0x180414c86210d0e 0x1f54020860f0bfe)) (q (w 0x187401585fb0be6 0x1054074834c8333 0xa6411b8055013e 0x18040cc81db05c2) (w 0x1f54020860f0bfe 0x153c01585fb0be6 0x8d407d851e813f 0x1a8c0e581110bca))))) (q (q (q (q (w 0x3a436c81d508fe 0x3a602a841f082a 0x119438b82af02e9 0x1294174861501d2) (w 0xa6411b814902a2 0x111430086170cfe 0x6640ed82e1013e 0x17cc3ea80410c1e)) (q (w 0x153c31085fb107a 0x1f22020c02b0bfe 0xcb42ed409f8806 0x187431084bd0856) (w 0x5d61ed84f081d3 0xcec00385bf01d1 0x4cc31d400787f6 0x70c2988175000e))) (q (q (w 0x12f42498827013e 0xf34222861d0c1e 0x17fc2a786210c2e 0x1852003c0410056) (w 0xb0a04fc0070536 0x89404f40e988ce 0x2e2015c02b0bfe 0x144c193873f0f7e)) (q (w 0x6b438e864503fe 0x12f411985db0932 0x185c0ba861d0c42 0x1874310861506c6) (w 0xac307806b104e 0x1c02086010a9e 0x50c053834e800f 0x187425e86c305fa)))) (q (q (q (w 0x18842a7804100d6 0xf3430a402b800e 0x183c118882702c6 0x153c02080070056) (w 0xd74189400781ea 0x16b400e800f005e 0x7620f87fd082a 0x15fc2ff880f0505)) (q (w 0x17bc0dd827307b6 0xfec384878b026a 0x16a415f87990a62 0x15a42b685710ad6) (w 0x50c29983030c2e 0x183c19d85fb0926 0x6fc2f7402b8922 0x124c0a1802b029a))) (q (q (w 0x17ec00382d70c42 0x6d436c402b81ea 0x1e2c03e80948083 0x16c41a183e10376) (w 0x1d402085e50ada 0x1004181824500aa 0x1a62020c14305ae 0x16c4125834302f6)) (q (w 0x1e2c2b6822900fa 0x9d42f785e5029a 0x1004020824f04e6 0x8f413985cc8083) (w 0xac0208325012b 0x1c30b85fb05ae 0x124c0a1849101ea 0x6b437e402b8c42)))))) (q (q (q (q (q (w 0x1061358099022e 0x6c0c681610935 0x84c36c409f84f2 0x15402085e5013e) (w 0x10041a1832506e6 0x18242b685b1066a 0x1141bf404187c2 0x9ac04c40a7884a)) (q (w 0x18cc384877e8173 0x159c00c80410c1e 0x6ec2b4856d07c2 0x53c0a481510bde) (w 0x1c18186170056 0x1244249814301ea 0x1f4125402b8c42 0x9c40bd85590452))) (q (q (w 0xcc2d18203028e 0x3c40f081230af2 0x146c24285170f62 0x9419c839d0e3a) (w 0x1c18186170056 0xae31084930922 0x1d40f987310c1d 0x17ec16b8275048a)) (q (w 0x168c10186b5028e 0x1ec42f280330c56 0x121423e811d0226 0x8424981430606) (w 0x1884288851703c2 0x10622286148067 0x27c00d83550f19 0x640d684e6813f)))) (q (q (q (w 0x12a413584670132 0x84c04f85e5023a 0x105436c845700aa 0x183c020842b083e) (w 0x17bc30483350c2e 0x2e608e80b8813f 0x2e42f2801b014d 0x155406e85650032)) (q (w 0xcec0f684070e5a 0x5242f7809f0802 0xcd40a18617029e 0x9d411e40198c12) (w 0x2561aa8094813f 0x25411e827306f1 0x1c07a82d7013e 0xf6c30480190bf6))) (q (q (w 0xac01983d707c2 0x124c2488143066a 0x188407a80070c2e 0xf6c232847c8033) (w 0x1d443e382428057 0x25612e85ee8067 0x117a04fc4f90d61 0x188a053c02d0052)) (q (w 0xe5a05cc60f019a 0x4ac16f831f03aa 0x1c1a06ec2110a92 0x9cc2bf40f18a8e) (w 0x122c3f3881c8227 0x1dec23f4117824e 0x4ce327822e8247 0x4d610c82790ed5))))) (q (q (q (q (w 0x41a0a6c49d0f4d 0x89c2674161806a 0x151c16c83c682eb 0x5ee095804d04ea) (w 0xfc424680dd06bd 0x63602a866681bb 0x1a62a282d500d1 0x66621284a106e9)) (q (w 0x6640d6c3550b99 0x6661d683b1009a 0x9d4333807108b6 0x6b420e41b98106) (w 0x20c03481b88377 0x20cc18b406985ae 0x137425c84330412 0x14cc13a81d906e2))) (q (q (w 0xdea0dcc66b05ae 0x1074022809d0a2a 0x564042835d0c72 0x19ac1e384b90a7a) (w 0x109411e804d07aa 0x1c40dc82d704ea 0xc520dcc2750cce 0x1140dd84250832)) (q (w 0x6e433380a50136 0x13413a80690cd6 0x29607a8069884a 0x17341aa83b106e9) (w 0xfbc0228425009a 0x1340d640a5814a 0x20c04481f8835b 0x1852044c0a500d2)))) (q (q (q (w 0x1a4041808b0172 0x21c05740698112 0x89414d4089824a 0x66405381f8814b) (w 0x20e041806902f6 0x20c053c42501b9 0x73a041c27500d2 0x8fc11e809d050e)) (q (w 0x10f43fa81ad06a2 0x4ac0268083008a 0x11613a8069014e 0x13634e83ab0c19) (w 0x1942034c1190101 0xa242b440838cca 0x44a04ec11f0232 0x9dc3ff40a782ae))) (q (q (w 0x3763ad84788173 0x78a089c64f1029 0x7ac240412586c2 0x496198812482af) (w 0x1a92094c2790251 0x69c11a417b84d2 0x66622b86d9088a 0x111416880d109f5)) (q (w 0x4a2068c4570db2 0x3c4048412980e6 0x1b41ae878c8123 0x2c41a380fa834f) (w 0x66410381a70ede 0x6c09484dd08ae 0x1114078809104f2 0x4a607d80528123)))))))) (q (q (q (q (q (q (q (w 0x6c424f813f031d 0x33c094832f096e 0x84c13c876f0112 0x4a61b083a88113) (w 0x140408781250839 0x26c20e4087810e 0x209407f8153020a 0x4a4043803b08f2)) (q (w 0x84c044841300da 0x1b6422b81990a7e 0x1114078870708b2 0x2442ff408784f2) (w 0xa2c1bb40898842 0x4a43b7820701ba 0x246210834706ba 0xa34188830f015d))) (q (q (w 0x6a4048806d01f6 0x1b6422b84450332 0x14f40788089058e 0x392036c7070842) (w 0x1bc412080a9071e 0x21c41e40898352 0x115c222853f0112 0x108429e806d0db2)) (q (w 0x92a036c70701e2 0x1abc38b84670c5e 0x21e30b86090c2a 0xbbc0e0833d0e89) (w 0x8e411b836b06d2 0x18bc046808f048e 0x1c5c23385fb010e 0x47430a86af08ca)))) (q (q (q (w 0x185c30483e1090a 0x2ec1ff804a810f 0x1794043805700fa 0x18542ff85fb00da) (w 0x20bc3ea80f10ce2 0x15e338806c8097 0x643c184c905a5 0x1884089814309d2)) (q (w 0x15ac0fd4087836a 0x1c8400c833d033a 0x119c08e80870bde 0xac24281b50352) (w 0xf8436c84570d5e 0x19c431080f10c2e 0x12ec00c40878c12 0x111430a804b010e))) (q (q (w 0x19c431085fb0bca 0x199a025c05701e2 0x1b9c027830f01ce 0x1c1c22286d90352) (w 0x13b435885ee809f 0x12c22b80770966 0x17bc0b4818280af 0x1432043c6090bca)) (q (w 0xf841e2408984ea 0x179400c85ef010e 0xd9c30b86090c42 0x68c0bb8089003e) (w 0x66436c80570392 0x12c16b80f10ce2 0x1832025c7070a7a 0x20438d40578d8a))))) (q (q (q (q (w 0x161c23284670c56 0x1ebc3b98492810f 0x23613c86f48113 0x932047c21d0e35) (w 0xbac123409182d2 0xcdc248409b82de 0x2be38484048153 0x18aa05dc0d90571)) (q (w 0x13442b540dd85da 0x864139831881cb 0x3fe17a825e81e3 0x14c42c583f90ab1) (w 0xa1402d80f3017e 0xe9436a8237026e 0xb9c14c821d0e46 0x3160628408817f))) (q (q (w 0x3ce08a807f0125 0x342082c15b08a5 0x1fc34d40d188b2 0xb5c117407f84b6) (w 0x151416b8082821f 0x8fc139815c8107 0x171a089c2c10486 0x47623581158ade)) (q (w 0x612092c0751059 0x191c0918017060a 0x4761dc811c802f 0xc1c0db80470139) (w 0x1a6c14182850612 0x15b2023c22505ce 0x15ac3d4409d8f56 0x4fe10a81d6826f)))) (q (q (q (w 0x41a0a9c2650ec1 0x6a409f416f8312 0x47c0334183859e 0xa6410282370242) (w 0x156c2c185ff0c02 0x1adc1fe83ff0b42 0x5240a7853107ee 0x18d2033c50b02a2)) (q (w 0x12d20a8c3850702 0x6ca0c2c3b3074e 0x8c1a1413d827a 0x16bc04382bb0d5e) (w 0x1adc2a885550b4a 0x15411b853107fe 0xcd4249876f0292 0x187441384bd0e2e))) (q (q (w 0x18540da830300da 0x111436c8617000e 0x9fc200821d089e 0x17ec28585e50c46) (w 0x7c422780068047 0x63c4178022831f 0x8e2f286230a16 0x111419a86c10419)) (q (w 0x63e3cd87fd059a 0x14c061812f0d4d 0x63c3cd80fb069a 0x116422b80230c42) (w 0x1794068876f066a 0x21c0a540c38c46 0xffc35b85550ada 0x124426185310002)))))) (q (q (q (q (q (w 0x30c19180970c3a 0x96c3cd86170802 0x17ec10e86710c02 0xcd40118621031e) (w 0x6d422286150ede 0x19bc31185e50db2 0x631180230c42 0x5442b684c30955)) (q (w 0x65c29883ff0d6e 0x1b640c1813f0c3a 0xa5c15684450c2a 0x8dc32d85ef0286) (w 0x1cc0bd82390f0e 0x8740a9800100aa 0x179412d818f0bf6 0x8c31086710c02))) (q (q (w 0xb2c0e840018c46 0xec409287c5081e 0x17c3ab40238ffa 0x1b7a039c405080e) (w 0x4841284087810a 0x1adc2d08205023e 0xfdc10e87890292 0xf0c27e409787fe)) (q (w 0x30e0b686ab0936 0x1852097c36503cd 0x10e430a413f82e6 0x5462a381908293) (w 0x13fa0b9c41f06d9 0x151c16c417b805a 0x58617b81608307 0x8da079c25901e5)))) (q (q (q (w 0x140b2418f8912 0x5961c68614800b 0x18520c8c3930c29 0xe4430a419d88ea) (w 0x69e21e86148347 0x18520d6c43f0c29 0x112430a41b388ee 0x31e0638614836b)) (q (w 0x1852060c0c10c29 0x112c30a41b7886e 0x6ee22386148373 0x18520dec4430c29) (w 0x10ac06740c98192 0x6fe2158394819f 0x2a0e0c42b0731 0x10ac004400b8856))) (q (q (w 0x70e215845a8013 0x1ba0e4c42b08b9 0x13e432640218042 0x72e0f2880a80df) (w 0x16ec2aa816b0ac1 0x7361ad816b8b6e 0x15da0e7c53f04d9 0x33a0e8c11f0232)) (q (w 0x6d432741098212 0x7562a281d38a82 0x6760d9819d0075 0x6ce01a813d02c1) (w 0x4f614981ef0279 0x75e0dc81b5005d 0x1420ecc7650359 0x4d424e821903ea))))) (q (q (q (q (w 0x4d6384840880a3 0x196c2a282db0119 0x6ec375408d8432 0x146028814c83b7) (w 0x1bc407f81b70521 0xcca0dbc3af0352 0x154401e81910c52 0x125c355835506ae)) (q (w 0x7860c884b0807b 0x3040f086910191 0x5960b284b683c3 0x3720f1c7ef001d) (w 0x119c31540dd85d6 0x178420782f883cb 0x2e616e80b883cf 0x1f820d9c1b30015))) (q (q (w 0x1adc2bc41eb8fce 0xa8c037816d0a62 0x187436a822500fe 0x1fe2f286090bfe) (w 0x2c01a86e502c1 0x432006c00d0e92 0x126a01ac24302b6 0x1f41b2810d8c5e)) (q (w 0x48436380930132 0x119430486010bca 0x67c300409388ce 0xc8c04cc6170126) (w 0x113c02080d1001e 0x18020adc05503ce 0x79c020815b00fe 0x90c0ac803480ff)))) (q (q (q (w 0x1fe36c807f006b 0x71c41a81b302f5 0x1d405c87fd069a 0x116436c804100fe) (w 0xd436c407f88ae 0x1040f380988173 0x3c1918055089e 0x1fc36c84df0332)) (q (w 0x6fc0f540998172 0x5ec0b080390016 0x1a5a0adc6e70352 0x56c3fe82670362) (w 0x113c2a7809900ea 0x1ac22b84590082 0x1fe36c807f09be 0x69427d81610011))) (q (q (w 0xfa40e083328013 0x3c24e835d02e6 0x115c06880e704f6 0x91a04cc4130082) (w 0x14c438b83ff0c5e 0x1a8c112846708ca 0x185c30085e50bfe 0x1c0f380990356)) (q (w 0x2e403f844f0082 0xb943d281aa8133 0x49400081c68173 0x26629980990116) (w 0x185c300821f0bc9 0x4428c837a81a3 0x79c2a7835d01a2 0x104c02a844f00fe))))))) (q (q (q (q (q (q (w 0x14f40cc800f0822 0x1b6401a809900d6 0x107407e80ac801f 0x3ec0298109019e) (w 0x56420a815b068e 0x1b6422c84570a9e 0x109c035844f0082 0x1fc04c80750486)) (q (w 0x1194241400f801e 0x1fc4007401187b2 0x78406387e6801f 0x1e543a2849a806b) (w 0x24c04d862f00ba 0x141409080110116 0x1b1c1ee8467043a 0x1c5c30b86090c02))) (q (q (w 0x11fc10e853107fe 0x14e30b86010242 0x2f42ba81dd0931 0x1ae18587710ad2) (w 0x3c2fd85f300a5 0x113c29980010082 0x174054809280a7 0x18ac2c9856b09aa)) (q (w 0x140c23f808b08ce 0x142c10e81530136 0x18040908011000e 0x402986170c12) (w 0x14cc02085fb0be6 0x102008c00f089e 0x1c30b867f00ce 0x17cc3ea85ff00a7)))) (q (q (q (w 0x113c00885fb0c02 0x5843f34011801e 0x15aa02ec1a90482 0x1c5c2988097055a) (w 0x1ac10e825301ba 0x119c23285030a0a 0x1872033c121083e 0x1b64351806700ba)) (q (w 0x115c00082d10082 0x17cc00386170a16 0x113c29985fb0c02 0x14a000c011001e) (w 0x17ec2ff8601089e 0x400787d50be6 0xffc0e6810c8003 0x3e10e87170a62))) (q (q (w 0x1d22008c11508d1 0x6b2029c5d900f2 0x1e4428b405d82c6 0xfdc380406787c6) (w 0x19e059806680d7 0x1d3a03cc3f70359 0x174307407f87ee 0x19a02ec0010462)) (q (w 0x21402940678b82 0x6b41718009001a 0x1a2a004c2cd08a6 0x18ac2ba856b0166) (w 0x340128066801b 0x1edc184400d8aea 0x35420540258616 0x342aa833b085e))))) (q (q (q (q (w 0x13d41fb82a50022 0x9dc07985e4801b 0x4143bc823d00aa 0x3b41854011859a) (w 0x442f782010122 0x89c2fd800d05da 0x11ec298877d043a 0x6b41b1819507ee)) (q (w 0x17400086210c1e 0xb3408284be801b 0x87403985fb0bca 0x841fb85310efa) (w 0x126435886ab0bde 0x43078621001a 0x1e4298400d835a 0x3430785ff044a))) (q (q (w 0x180412d86010002 0x4605285fe801b 0xfdc3cb40218c1e 0xf440d6860f0bf6) (w 0x10c2006c00d0002 0x14142b4405387ee 0x1254029875680bb 0x14c411082230a0a)) (q (w 0x312033c14f07ee 0x150203cc2230eae 0x83c2184085859a 0x24e00680068123) (w 0x17204bc12d03ad 0x16142e2405d8d1a 0x1961c183e500ca 0x124a04cc277039d)))) (q (q (q (w 0x1cc054c4c50d0a 0x28c2da40ad8242 0x10140e78485066a 0xf04382841d03a2) (w 0x10942e685ef06aa 0x182405685e50132 0xa8c11285ff0a46 0x1a34231877d0636)) (q (w 0x25c307861d0a62 0xaf42b887fa812f 0x1214079811c8133 0x1732051c12100be) (w 0x15ac0bc883f0e86 0x1a3415180a30132 0x183c29981210152 0x512051c27f045a))) (q (q (w 0x20b411e8071036a 0x4e2038c2cd04ee 0x2e43988197028e 0xf0441f816901ba) (w 0x179403885cd0bde 0x1804049850b0146 0x3430b80010c1e 0x61c2cf40a38a5e)) (q (w 0x6ac1518047004a 0x142c0bc85ff0c02 0x25c051860f0d1a 0x187430b81210126) (w 0x2b6000800d0c02 0xbec38486470009 0xfec1fc85690f16 0xa0409c8730817b)))))) (q (q (q (q (w 0x36c0be817f0e76 0x17c242830d0612 0x59c05e829d0236 0x48405480ad0bde) (w 0x17fc297860f0d1a 0x180430b80970146 0x1874000800d0126 0x2040c3858680bf)) (q (w 0x17c34d804701f2 0x25c1fd80a30bfe 0x3430b86010126 0x1874000860f0d1a) (w 0x14c2023c60104b6 0x17402fc70900f2 0x17ec05080910a0a 0x180402380798be6))) (q (q (w 0x11e000860f0c3a 0x2a404c809f026d 0x8b40a585330906 0x25e13f860f0d1a) (w 0x125c0cd83bd0959 0x15cc17d84f9000a 0x1c140b385690aea 0x4842f280710bde)) (q (w 0x52c28580970232 0x1613f860f0d1a 0xaf404c81cb03a1 0x19d429184c5017a) (w 0x14cc13f800500de 0x1a34116814b0a16 0x5b434740058c1e 0x1f240d5813b0112)))) (w 0x24c34680050bfe 0x185c023814b0c3a 0x43078601001a 0xb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980287680),(1,449219581772658368276835742474102397698069),(2,9335106449175101521976),(3,16107962560),(4,626469297367304238850570100892),(5,878288799226093659),(6,16980385984),(7,4169374031110235136030),(8,12482994261),(10,382851602958426140),(11,3746884550143772743988573093513599043294756888),(12,16107962476),(14,64382716368401679103885474),(16,14228602971),(17,959372285894271129),(18,752701396206816400304110895136),(19,224855228514332),(21,62128917274703),(25,9334971335137825562692),(26,8892393622245230207066),(27,16040935583),(28,13893107903),(30,963189290358214562078578655305),(31,683368291194011359987143745544),(32,16980287578),(34,110513872085145),(35,1139539361470865498),(37,1139539912636825793),(38,1135023667752558628),(39,9335110964320407085237),(40,77380144848939821116498073),(41,50033483751453),(43,1135023662652153929),(46,1747455484996526108),(47,14351949724454368854044),(50,1248987387092368573009232374246359350437388306),(51,481935193612394537),(52,84023923424319146626834450),(53,6107603021),(54,76473413586243699258851481),(57,3136315811891605872658),(59,959378883769442473),(60,864790091682979905),(63,409874299898732569),(65,1139543209829376169),(66,1153060608666984629),(67,4077244706686494667585091468992662),(68,35738289111085),(70,9335137999112310694041),(71,30789882732566),(72,382841706212925469),(73,16980508864),(74,1376313),(77,35737886408751),(78,22971509232235398490660882),(80,46733002711075),(82,6107603003),(83,869297544567791779),(84,481920898015010848),(85,7416419872882147139732),(87,213860716412962),(89,213312839983132),(90,65289410679062857581273236),(91,1245241),(92,1139516270989099071),(93,22971952030670855738851349),(94,3136320333084090507292),(95,3320796774974133567541),(96,102814874558554),(97,1648379043382673443),(100,873801142919979098),(101,1966205),(102,68725584338968),(110,215509514068031),(111,1071985916682657955),(113,633893007081312119729127932056),(114,1769983380348567580),(116,53332421386271),(119,30789681291295),(120,77380144655278989490167977),(122,2064624),(123,85232627959588627222331413),(127,113262651236539),(129,846777897163530409),(131,864794495098929322),(135,1139543212648046773),(137,7121285485099551572116),(139,72846488553453819128053921),(145,12396716474022498992160),(148,129206509404355),(151,44535120257033),(152,34155733495827230531747865),(153,1139543212648136897),(154,1751946988854984724),(155,33852911673072115048087580),(157,105557076148262),(158,1053945679448416410),(159,15100903514),(160,22971509232241996432949276),(164,122059347935322),(165,53332622712861),(166,77380144857966262361792681),(168,9335137992515777994921),(170,1135017065582338117),(171,5192893617573409747063214486053039),(175,16913350765),(176,103366643761311),(178,1062978718434410586),(181,12064679573849322536978),(183,8707921654269074694314),(184,1076465876675813546),(186,26642759731),(189,842272647731691668),(193,9335137992515241050272),(194,130857655967914),(196,1062978717293699247),(197,12175328522440708546626),(198,1139516820946329621),(199,3136315820689175519282),(200,129206240960602),(202,925743),(206,14966702170),(208,1085497268340482223),(209,129206509461594),(211,15101173850),(213,12886425663),(214,16980385882),(218,16980222042),(219,584378730461742728833928609882),(220,16979828826),(221,14295474266),(222,14295867482),(223,927853687049044059),(225,1008922878455021659),(228,1135030265091162203),(233,1153060608667033690),(234,1139543212715155546),(235,16979951706),(236,139103321104404),(237,1085497818096509018),(241,64382458077957500022628501),(242,14462684255185053270062),(244,61026653847599),(246,382843905034723349),(247,103366643802266),(248,959372836052836505),(261,486435492557193234),(277,46734747344921),(280,14228717637),(285,8389304397),(299,4362559529),(304,274750365541539848),(305,29319587396442198966075417),(317,7859177769894965215396),(318,778319),(330,901167),(335,12483272769),(346,8389042221),(347,8389042205),(354,918840439607877786),(357,112162871140533),(380,12886278201),(397,671779),(398,77378779596215884910428319),(400,1085491219550183601),(418,77380144848957965675659438),(428,131954818129992),(446,1058449279075770522),(451,1085496716369977517),(452,633898146676459634463287673025),(475,8892389092256921264297),(490,11476992165),(532,1058458075168858268),(541,1769976781668499509),(544,77380587593332631518388400),(560,59379332587548),(567,1765472081589821499),(579,16107151469),(608,15704498285),(614,139103993340097),(622,139104127639708),(624,2064492),(641,53331481862169),(642,7181082669),(667,1024045),(669,8389140525),(684,218257487577106),(687,220457182003228),(692,213310356422684),(693,216059135492124),(694,217708402933788),(696,222656205258780),(698,213860246470686),(704,3252501),(732,3252551),(740,1157557611157856458),(742,1376326),(744,37480832969676653955743772),(745,138554573144173),(751,11275534393),(752,12886147129),(755,382836758209249316),(757,1058449279075852442),(761,12886376505),(789,215509513912350),(790,193141618154314442689378222098),(793,3136257270044453732370),(798,34088618967081),(803,5704851492),(807,139101912703165),(812,122608432963758),(813,139104396091548),(815,30789882642452),(824,139104395894977),(828,8389140533),(829,1024107),(832,8389091357),(843,959370086870974617),(848,5704925257),(849,53332622712857),(852,1548413),(853,901155),(856,901161),(858,7248191529),(859,218259165700130),(863,8389091381),(866,6107603017),(870,46733808017433),(871,4161183766),(876,16980287660),(877,138552693104724),(881,7382655043),(885,132507057873052),(895,34088820342822),(896,5704925261),(900,213860716535842),(902,50033483751449),(907,6107455538),(914,382838407678042141),(916,32439351427094),(920,216059739791394),(925,1765463286167887918),(928,8388976681),(937,959370087072440473),(940,25692736060538478311809058),(942,4021773044826891501588),(946,6107602964),(948,1024077),(951,117111142949012),(955,5704925251),(956,1139513522209980564),(958,696339),(962,8389140509),(963,30789882634260),(976,1062978718233223331),(988,59929893904416),(989,490928097269751840),(992,6936804533557734703141),(997,15101239468),(1009,30789882757165),(1010,32946032777861764011687964),(1011,132507192090782),(1022,117111143178393),(1027,3947986077878908788780),(1037,7584178217),(1039,1917053),(1043,16108044356),(1046,846776247090618516),(1047,1474617),(1050,918837140468826260),(1052,12148048029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2419089,get4 s2419089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2419089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14037c25b0c01 0x1414050805e800b 0x142f985fb00ba 0x187430080470296) (w 0x4307800d0c2e 0x12140548136800b 0x17040ef8574808f 0x364091830d0612)) (q (w 0x9dc055405d823e 0x17bc08881210bca 0x182402e862d008e 0x142c232825b00aa) (w 0x11e02186170c02 0x1a8c216806508f9 0x142c11680470296 0x185c30080e907ee))) (q (q (w 0x101c19d80790086 0x1b140358531080a 0x1804049800507ee 0x4307800d0c3a) (w 0x6e40da8428800b 0x135c01a82cd0526 0x14bc3bb81748087 0x161c1318068808f)) (q (w 0x1cc400a85d10f72 0x2443be85310416 0x5b431e82490fc6 0x19612d821d048e) (w 0xe7c06e827d08f9 0x19410587310ba2 0x1f8c3be80a10a62 0x10c2fd821d0122)))) (q (q (q (w 0x96c252850b0a66 0x12541a084d48087 0x1c243ac85cb0926 0x1a62e8849280cb) (w 0xa7418440718282 0x1c040384079823e 0x5b403c80bf00ca 0x17fc044813b04ae)) (q (w 0x185c12d80430356 0x429986010c1e 0x1294049850b001a 0x9dc2f24043800a) (w 0x1eec05c812107aa 0x50c24985d10112 0x1543bc823f00ba 0x101420386a10682))) (q (q (w 0xfdc232846704b6 0x14cc300860f0c2e 0x1294285800d0002 0x24c00282cd0086) (w 0x3840c281c280bb 0x20b41ea829302e2 0x101c2f280550ef2 0x183c30b83f70d46)) (q (w 0x4166805d0c02 0x17fc0218005001a 0xaac1a08068801b 0x16c0c784050c66) (w 0xfdc3b2821d00c6 0x142c300860f0bf6 0x183a02ec82f094a 0x14cc02e800d014a))))) (q (q (q (q (w 0x10c04980050002 0x161ea816e8003 0x196c41c80e10279 0x792006c2cd010a) (w 0x204047404388ca 0x11fa02ec5870c56 0x212031c46701de 0x426685470012)) (q (w 0x183c0d6801108aa 0x124c0f681d88013 0x183c00485fb104e 0x188430e84bd089e) (w 0x1b62004c001099a 0x416b82730206 0xbc0d481b68023 0x40dc81b509ba))) (q (q (w 0x1a6036800080cb 0x3a036c04b0001 0x1b41b180630056 0x2430b821d0c42) (w 0x17ec417870d0c1e 0x1d72007c0410bca 0x3c307801900c2 0x17942fd821d105e)) (q (w 0x10ec02e400f8012 0x16c031802b0116 0x1a430783f70eca 0x2410e882f0c2e) (w 0x14c202dc6210bf6 0x123c09a4015802a 0x121202ec65f0f0e 0x1ec367847f0e76)))) (q (q (q (w 0x15405a80b10222 0x1324059856b00ba 0x109400c87e3032a 0x9e410e86210c2e) (w 0x182400d85ff0e4a 0x1942ff8725002a 0x17ec10e882f0002 0x3c034860f00b6)) (q (w 0x53c2f340158012 0x1a430780150bde 0x17ec10e882f001e 0x187425e8018801f) (w 0x3e3108009001e 0x6343b240118022 0x413980110c1e 0x40c0eb4011801e))) (q (q (w 0x44000827305ae 0x1f40b54011801e 0x1ca438b835b05e2 0x17fc2f282250dfe) (w 0x12c0278363008a 0x5a4358861d09ea 0x3c00085cd1036 0x442f7825d0c42)) (q (w 0x119c09840158082 0x640ca862d0996 0xcec2f2822b00b2 0x1824202802b008a) (w 0x1b141fb876500d6 0x188400786170002 0x183c00885ef04ba 0xca00dc009002a)))))) (q (q (q (q (q (w 0x6d40c08143091e 0x640b486b10a1e 0x97400a860f0036 0x3c00480110bde) (w 0x138c0eb40098c42 0x1fc2f2400f83a6 0x6b42fd860f0462 0x46004800102a2)) (q (w 0x409582790305 0x543388010802b 0x1792008c0010012 0x17ec30782310d9a) (w 0x15142208132802b 0x660008219093a 0xd1401b81f701c5 0x1514220864f029a))) (q (q (w 0x6e0008219093a 0x34c2fd84610c1d 0x6400d84bb0cb6 0x460088009002a) (w 0x56000808d03a9 0x5430486c50c1d 0x5600880090032 0x18742fd8505100d)) (q (w 0x144304860f0462 0x1514008808d002a 0x433880090002 0x20c00040118012) (w 0x3a008c0090022 0x183a007c0010a8a 0x18742fd85ef00ce 0x1f8c2e840158022)))) (q (q (q (w 0x874029806b0d6a 0x14cc2fd85ef0c1e 0x5425280110a16 0x24007882f0012) (w 0x4600080090ce2 0x408785450019 0x34010800e801b 0x22006c0110012)) (q (w 0x6000800d0ce2 0xadc11d805f0ad1 0x188a004c0a1056a 0x954004400d8002) (w 0xd2004c5fb001a 0x183a007c0c10dd6 0x436d40098012 0x84401d40118c16))) (q (q (w 0x6600084e0802b 0xe22009c01304c1 0xc743f3401b87e2 0x136c10b801b022e) (w 0x5200dc7cb089a 0x1f9c292852707d6 0x180200ac4a30a92 0x522010c5fb0cf2)) (q (w 0x7bc07f819d0346 0xb12015c00f051e 0xf2019c00f037a 0xcac1ad86b703b6) (w 0x13f406f84970d56 0x142c07580310fce 0xca018c4a50b72 0xbcc123816d0d6e))))) (q (q (q (q (w 0x1562018c3030062 0x5b402484fd0dc6 0x3fc12386cf076a 0x142c252803105ca) (w 0x14d2018c5310bfe 0x15a435f803102be 0x15c42ea85ab0ada 0x429b82b70ed2)) (q (w 0xce0f482948063 0x342fd821d0062 0x8431140098012 0x407a80010012) (w 0x8626980e48013 0x1832018c0010c0d 0x42a640358002 0xee000861a806f))) (q (q (w 0x55201ec0010ba5 0x402640418002 0x12e00080f48093 0x722026c00100ad) (w 0x6f401740018002 0xc8418e404f8376 0x1460938549089a 0xa004c82f0011)) (q (w 0x8b400440038316 0x240de807680a7 0x1adc2ea80c280ab 0xcc298856d0ae2) (w 0x89428587690cf6 0x14e415382a90096 0xa7c2ff860100aa 0x18f42b5846e80ab)))) (q (q (q (w 0x1da434087410d62 0x17fc2f785cd044a 0x1c2202ac00d00aa 0xcc29885d70186) (w 0x89429b80270ad2 0x19ec28586810ed2 0x154307804b0bfe 0x14e405d87648067)) (q (w 0xcc006404b80a6 0x156066860a8067 0x103202bc0770011 0x16e02985390176) (w 0x2403b83b10ff9 0x103411d809c80bb 0x8c430785370efa 0x1a0402e805f80a6))) (q (q (w 0xcc05b808b008a 0xcc04a80090bfe 0x186022800880bb 0x2202ec05d0019) (w 0x17403740238046 0xb0401540338066 0x176019802b8012 0xee01d87c10091)) (q (w 0x174024c0cd0c1d 0xcc0f8808b103e 0x17401d40638012 0xd401982c1009a) (w 0x18402080090062 0x7c413a8063006a 0x16a01dc0090066 0xcc13f84d1067e))))))) (q (q (q (q (q (q (w 0xc0c29c8535038a 0x7c4022801106b2 0x46004803b0066 0xc402087c10c8d) (w 0xd413a82c1008a 0x2401981f10022 0x42c0c880868023 0x196417f81010292)) (q (w 0x9dc35481ef051e 0x24019800f0022 0xb2c26c81648063 0x3c01881af06fa) (w 0xc640f80090066 0xcc3a981bd0595 0x17a01ac00904ee 0xd430085390566))) (q (q (w 0xc6008808b0062 0xd600483b7027d 0x183a018c0310019 0x14e406682970ea6) (w 0x2401882770116 0x3240bd4031801a 0xd1c017883502b2 0x109c20a81bb037a)) (q (w 0x57201dc00900ea 0x20d401480e106fa 0xd2c40f82cb0002 0xa600480750ffa) (w 0x5c2478147015d 0x842b485650b86 0x6429d85390f0a 0x5e30b87690c1e)))) (q (q (q (w 0xbe400b80290075 0x22c01985ef0c02 0x6601880110a16 0x207c017800f02f5) (w 0x1d400481bb037a 0x5a014c0090066 0x22c2f7860105f2 0xc428580290022)) (q (w 0x5c401c8156802f 0x1a5c1ea828d020e 0xdc0198539052e 0xc400c84a30022) (w 0x22c00b80490012 0x4fc16585ea802f 0xcc40f800f034e 0x6fa00cc009002e))) (q (q (w 0xa4c01c83870016 0x6a4146810702c2 0x1144226881f0592 0x5c00480330f96) (w 0x6402480110032 0x22005c00d0116 0xb04004401784e6 0xa616480088033)) (q (w 0x22017c0750011 0x14c3f240318596 0xe613d8008806f 0x2201dc8350011) (w 0x14c01f4041876e 0x7600e8008807f 0x22022c0a70011 0x3c400440498226))))) (q (q (q (q (w 0x260f18008809b 0xf401880050075 0x1dbc29a83b10976 0x2c019802f0046) (w 0x4400340058022 0xa40b740078016 0x12ec01e813f0352 0x4400580070a6a)) (q (w 0x131c02a40078066 0x14003800b0116 0x13a002c00d0a6a 0x130424380330082) (w 0x1342e48192800f 0x4a41ae80ff003e 0xd241c5833302ee 0x15c02480090342))) (q (q (w 0x6400b8219008a 0x260198041000a 0x48c242812f0085 0x170c09086a3007e) (w 0x2c3e586168017 0xacc010856d0b02 0x179426984d10a72 0x10420080050c02)) (q (w 0x12ec00480330982 0x1782003c4c1000e 0x12ec00380050012 0x14d426384870982) (w 0xcc0158486800f 0x7141d0804a8013 0xcc13f8539080a 0xc0c004800b87ee)))) (q (q (q (w 0x207c29a80070c1e 0x2e00585348013 0xa3c04d82e50049 0x15c414b80470b46) (w 0x1e1429c81210ada 0x180430b853b0476 0xd42f0860f0bca 0x1c0bc8005001e)) (q (w 0x2628580330012 0x1d9402c831b00e5 0x14e429a81c5019a 0x1c004860f07ee) (w 0xa003c81f0196 0x16fc2c680f7064e 0x14d41d080270abe 0x101415982b10eca))) (q (q (w 0xcc13f800b0a72 0x152400d400387ee 0xec43d0801c8013 0x6000802d074e) (w 0x2602880090029 0x2e2f180130c05 0x1794304836504c1 0x35c00584850b9a)) (q (w 0x9fc29a84d1006e 0x142ef85ef0066 0x134401b80d30002 0x14d429c84bb0012) (w 0xcc181827f0056 0xf5401c4001800e 0x12ec14b8189020e 0x1c01985350a72)))))) (q (q (w 0xc30740018002 0x1294000802b0007 0xee409b40098066 0x1e1405e84850d42) (w 0x14ec35181210a06 0x17bc2f286170c02 0x14000850b0c1e 0x17aa002c009000e)) (q (w 0x3c002813f0052 0x425280030066 0x6881f0196 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u51 := (R (R (R Z4157 u63 63) u115 115) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2419089 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1181,Z2117,(R (R Z4101 u63 63) u127 127)⟩,⟨(R (R Z496 u3 3) u43 43),Z1442,(R (R (R Z2459 u46 46) u64 64) u176 176),(R (R Z496 u3 3) u43 43)⟩,⟨(R u71 Z720 71),(R (R Z1586 u91 91) u127 127),Z2836,(R u71 Z720 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z1860,Z3415,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z261 6),(R u57 Z1225 57),(R u107 Z2253 107),(R (R Z4164 u63 63) u127 127)⟩,⟨Z560,Z1486,(R (R (R Z2695 u114 114) u115 115) u124 124),Z560⟩,⟨Z758,Z1639,Z2903,Z758⟩,⟨Z1032,(R u6 Z1924 6),Z3547,Z1032⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1319 u89 89) u122 122),(R u110 Z2359 110),(R u1 Z373 1)⟩,⟨Z616,Z1508,(R u50 Z2758 50),Z616⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1710 50),(R (R Z3206 u122 122) u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),Z3689,(R u6 Z1074 6)⟩⟩,⟨⟨Z437,Z1386,(R u110 Z2381 110),Z437⟩,⟨(R u110 (R u70 Z668 70) 110),Z1528,Z2793,(R u110 (R u70 Z668 70) 110)⟩,⟨Z898,(R u107 Z1783 107),Z3328,Z898⟩,⟨(R u7 Z1120 7),Z2028,Z4019,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z4112 u63 63) u127 127)⟩,⟨(R (R Z521 u67 67) u91 91),Z1457,(R u110 Z2475 110),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z727 71),(R (R Z1610 u64 64) u160 160),(R (R Z2858 u115 115) u127 127),(R u71 Z727 71)⟩,⟨Z981,(R Z1875 u5 5),Z3441,Z981⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u27 Z1232 27) 57),Z2267,(R u70 Z277 70)⟩,⟨Z569,Z1491,(R (R (R Z2722 u49 49) u61 61) u181 181),Z569⟩,⟨Z777,(R u1 Z1649 1),Z2909,Z777⟩,⟨Z1039,(R u70 Z1941 70),Z3603,Z1039⟩⟩,⟨⟨(R u1 Z383 1),(R (R (R u27 Z1345 27) u59 59) u155 155),(R u110 Z2363 110),(R u1 Z383 1)⟩,⟨Z625,Z1512,(R u50 Z2765 50),Z625⟩,⟨(R u50 Z854 50),Z1724,Z3310,(R u50 Z854 50)⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z3756,(R u70 Z1089 70)⟩⟩,⟨⟨(R Z446 u2 2),(R u60 Z1390 60),(R (R Z2407 u43 43) u63 63),(R Z446 u2 2)⟩,⟨(R u110 (R u70 Z679 70) 110),Z1537,(R Z2802 u114 114),(R u110 (R u70 Z679 70) 110)⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R (R Z1824 u44 44) u52 52) u164 164),Z3372,(R u51 (R u27 Z907 27) 51)⟩,⟨(R u7 Z1130 7),Z2043,Z4035,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨Z141,Z1198,(R u110 Z2156 110),Z4136⟩,⟨Z538,(R Z1478 u125 125),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z538⟩,⟨Z739,Z1623,(R (R (R Z2880 u52 52) u64 64) u184 184),Z739⟩,⟨Z1001,Z1892,Z3488,Z1001⟩⟩,⟨⟨(R u7 Z296 7),Z1277,(R (R (R Z2301 u46 46) u61 61) u173 173),(R u7 Z296 7)⟩,⟨Z577,Z1496,(R (R Z2747 u113 113) u125 125),Z577⟩,⟨Z792,(R u65 Z1679 65),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z792⟩,⟨(R Z1051 u69 69),(R u110 (R u70 Z1949 70) 110),Z3635,(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z405 65),(R u27 Z1376 27),(R u110 Z2368 110),(R u65 Z405 65)⟩,⟨(R Z631 u69 69),Z1517,(R u50 Z2770 50),(R Z631 u69 69)⟩,⟨(R u50 Z863 50),(R (R Z1744 u66 66) u114 114),Z3317,(R u50 Z863 50)⟩,⟨(R u70 Z1100 70),(R u71 Z2002 71),Z3817,(R u70 Z1100 70)⟩⟩,⟨⟨Z459,(R u60 Z1395 60),(R u107 Z2413 107),Z459⟩,⟨(R u7 Z695 7),(R u27 Z1546 27),Z2809,(R u7 Z695 7)⟩,⟨Z925,Z1837,Z3378,Z925⟩,⟨(R u71 Z1152 71),Z2054,Z4049,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1207,(R u123 (R u107 Z2213 107) 123),Z4158⟩,⟨(R (R Z553 u44 44) u140 140),Z1482,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R (R Z553 u44 44) u140 140)⟩,⟨Z749,Z1635,Z2890,Z749⟩,⟨Z1022,(R Z1902 u69 69),Z3519,Z1022⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1293 u58 58) u154 154),(R (R Z2328 u105 105) u125 125),(R u71 Z313 71)⟩,⟨Z590,Z1502,(R (R Z2752 u113 113) u125 125),Z590⟩,⟨(R (R Z814 u49 49) u145 145),(R u50 Z1699 50),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R (R Z814 u49 49) u145 145)⟩,⟨(R u6 Z1063 6),(R u7 Z1967 7),Z3645,(R u6 Z1063 6)⟩⟩,⟨⟨Z425,(R u27 Z1381 27),(R u110 Z2374 110),Z425⟩,⟨(R u6 Z650 6),Z1522,Z2782,(R u6 Z650 6)⟩,⟨Z876,(R u51 Z1752 51),Z3321,Z876⟩,⟨Z1110,Z2016,Z3854,Z1110⟩⟩,⟨⟨(R Z469 u66 66),Z1418,(R Z2432 u127 127),(R Z469 u66 66)⟩,⟨(R u7 Z704 7),(R (R Z1582 u91 91) u127 127),(R u51 Z2818 51),(R u7 Z704 7)⟩,⟨Z951,Z1848,Z3385,Z951⟩,⟨Z1158,(R u57 Z2072 57),Z4061,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1184 u8 8),Z2126,Z4105⟩,⟨Z501,(R (R Z1450 u61 61) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z501⟩,⟨(R u71 Z721 71),Z1587,(R (R Z2853 u115 115) u127 127),(R u71 Z721 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z1866,Z3417,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z262 6),(R u57 Z1226 57),(R u107 Z2254 107),(R (R Z4167 u63 63) u127 127)⟩,⟨Z561,Z1487,(R (R (R Z2697 u114 114) u115 115) u124 124),Z561⟩,⟨(R Z760 u8 8),Z1640,Z2904,(R Z760 u8 8)⟩,⟨Z1034,(R u70 Z1935 70),Z3550,Z1034⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1320 u89 89) u122 122),(R u110 Z2360 110),(R u1 Z376 1)⟩,⟨Z618,Z1509,(R u50 Z2759 50),Z618⟩,⟨Z845,(R Z1715 u2 2),Z3304,Z845⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),Z3690,(R u6 Z1076 6)⟩⟩,⟨⟨Z440,Z1387,Z2382,Z440⟩,⟨(R u110 (R u70 Z674 70) 110),Z1531,Z2794,(R u110 (R u70 Z674 70) 110)⟩,⟨Z899,Z1799,Z3351,Z899⟩,⟨(R u7 Z1124 7),(R Z2033 u8 8),Z4024,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R (R (R Z2142 u46 46) u58 58) u170 170),Z4119⟩,⟨Z527,Z1468,(R u110 Z2476 110),Z527⟩,⟨(R u71 Z729 71),(R (R Z1612 u64 64) u160 160),Z2859,(R u71 Z729 71)⟩,⟨Z990,Z1884,Z3445,Z990⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1235 57),Z2276,(R u70 Z278 70)⟩,⟨Z574,Z1492,(R (R (R Z2725 u49 49) u61 61) u181 181),Z574⟩,⟨Z784,(R u1 Z1655 1),Z2910,Z784⟩,⟨Z1043,(R u70 Z1944 70),Z3611,Z1043⟩⟩,⟨⟨(R Z391 u137 137),(R (R (R u27 Z1346 27) u59 59) u155 155),(R u110 Z2365 110),(R Z391 u137 137)⟩,⟨(R Z627 u69 69),Z1513,(R u50 Z2766 50),(R Z627 u69 69)⟩,⟨Z856,Z1730,(R (R Z3311 u124 124) u127 127),Z856⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z3810,(R u70 Z1091 70)⟩⟩,⟨⟨Z450,(R u60 Z1391 60),(R (R Z2408 u43 43) u63 63),Z450⟩,⟨Z686,(R u27 Z1539 27),(R Z2804 u114 114),Z686⟩,⟨(R u51 Z911 51),(R (R (R Z1825 u44 44) u52 52) u164 164),Z3373,(R u51 Z911 51)⟩,⟨(R u71 Z1144 71),Z2045,Z4043,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z161,Z1200,(R u110 Z2161 110),Z4138⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1479 u89 89) u125 125),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R (R Z550 u44 44) u140 140)⟩,⟨Z743,Z1627,(R (R (R Z2881 u52 52) u64 64) u184 184),Z743⟩,⟨Z1002,Z1895,Z3489,Z1002⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1286,(R u110 Z2304 110),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z578,Z1497,(R (R Z2748 u113 113) u125 125),Z578⟩,⟨(R u1 Z795 1),(R (R Z1687 u105 105) u113 113),Z3158,(R u1 Z795 1)⟩,⟨(R Z1053 u69 69),(R u110 (R u70 Z1951 70) 110),Z3641,(R Z1053 u69 69)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u27 Z1377 27),(R u110 Z2369 110),(R (R Z417 u89 89) u105 105)⟩,⟨Z633,Z1518,(R u50 Z2771 50),Z633⟩,⟨(R Z866 u2 2),(R (R Z1745 u66 66) u114 114),Z3318,(R Z866 u2 2)⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),Z3823,(R u70 Z1102 70)⟩⟩,⟨⟨Z460,Z1412,(R u107 Z2415 107),Z460⟩,⟨(R u7 Z697 7),(R Z1558 u63 63),Z2810,(R u7 Z697 7)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1839,Z3380,(R (R (R Z948 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1153 71),(R Z2059 u72 72),Z4050,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨Z187,(R Z1212 u72 72),(R u123 (R u107 Z2216 107) 123),Z4160⟩,⟨Z554,Z1483,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z554⟩,⟨Z751,Z1636,Z2892,Z751⟩,⟨(R Z1025 u5 5),(R u6 Z1912 6),Z3524,(R Z1025 u5 5)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1295 u58 58) u154 154),(R u110 Z2356 110),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z599,Z1505,Z2753,Z599⟩,⟨(R u65 Z821 65),(R u50 Z1701 50),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u65 Z821 65)⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),Z3651,(R u6 Z1069 6)⟩⟩,⟨⟨Z431,(R u60 (R u27 Z1382 27) 60),(R u110 Z2377 110),Z431⟩,⟨(R (R Z656 u46 46) u142 142),Z1523,Z2783,(R (R Z656 u46 46) u142 142)⟩,⟨Z882,(R (R Z1768 u3 3) u43 43),Z3323,Z882⟩,⟨(R u7 Z1113 7),Z2019,Z3866,(R u7 Z1113 7)⟩⟩,⟨⟨Z474,(R (R Z1423 u91 91) u124 124),Z2435,Z474⟩,⟨(R u7 Z706 7),(R (R Z1583 u91 91) u127 127),(R u51 Z2819 51),(R u7 Z706 7)⟩,⟨Z952,Z1849,Z3386,Z952⟩,⟨Z1170,(R u57 Z2074 57),(R (R Z4062 u63 63) u127 127),Z1170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1186 u8 8),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z4109⟩,⟨(R u107 Z504 107),(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R u107 Z504 107)⟩,⟨(R u71 Z723 71),Z1601,(R (R Z2854 u115 115) u127 127),(R u71 Z723 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z1869,Z3420,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z263 6),(R u57 (R u27 Z1229 27) 57),(R u107 Z2258 107),(R u6 Z263 6)⟩,⟨Z564,Z1488,Z2700,Z564⟩,⟨Z771,(R u1 Z1644 1),Z2906,Z771⟩,⟨Z1035,(R u70 Z1938 70),Z3601,Z1035⟩⟩,⟨⟨(R u1 Z377 1),(R Z1321 u122 122),(R u110 Z2361 110),(R u1 Z377 1)⟩,⟨Z619,Z1510,(R u50 Z2760 50),Z619⟩,⟨Z847,Z1720,Z3305,Z847⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),Z3696,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z442 u2 2),(R u60 Z1388 60),Z2384,(R Z442 u2 2)⟩,⟨(R u70 Z676 70),Z1534,(R Z2800 u114 114),(R u70 Z676 70)⟩,⟨(R u51 Z902 51),Z1806,Z3352,(R u51 Z902 51)⟩,⟨(R u7 Z1127 7),(R Z2034 u8 8),(R (R Z4031 u63 63) u127 127),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1194,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z4121⟩,⟨Z528,(R (R Z1476 u89 89) u125 125),Z2486,Z528⟩,⟨(R u71 Z730 71),(R (R Z1613 u64 64) u160 160),Z2862,(R u71 Z730 71)⟩,⟨Z998,Z1886,Z3446,Z998⟩⟩,⟨⟨(R u70 Z279 70),Z1269,(R (R (R Z2297 u46 46) u61 61) u173 173),(R u70 Z279 70)⟩,⟨Z575,Z1493,(R (R (R Z2726 u49 49) u61 61) u181 181),Z575⟩,⟨(R Z787 u72 72),(R u65 Z1670 65),Z2911,(R Z787 u72 72)⟩,⟨Z1045,(R u110 (R u70 Z1946 70) 110),Z3613,Z1045⟩⟩,⟨⟨(R u65 Z396 65),(R (R (R u27 Z1347 27) u59 59) u155 155),(R u110 Z2366 110),(R u65 Z396 65)⟩,⟨(R Z628 u69 69),Z1514,Z2767,(R Z628 u69 69)⟩,⟨(R u50 Z858 50),(R (R Z1742 u66 66) u114 114),(R (R Z3313 u124 124) u127 127),(R u50 Z858 50)⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z3811,(R u70 Z1093 70)⟩⟩,⟨⟨Z451,(R u60 Z1393 60),(R u107 Z2409 107),Z451⟩,⟨(R u7 Z691 7),(R u27 Z1540 27),Z2806,(R u7 Z691 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z1828,Z3375,(R u51 (R u27 Z913 27) 51)⟩,⟨(R u71 Z1148 71),Z2048,Z4046,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1202,(R (R Z2167 u105 105) u122 122),(R (R Z4139 u63 63) u127 127)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1480 u89 89) u125 125),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R (R Z551 u44 44) u140 140)⟩,⟨Z745,Z1629,(R (R (R Z2884 u52 52) u64 64) u184 184),Z745⟩,⟨Z1003,(R Z1900 u69 69),Z3491,Z1003⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1291 u58 58) u154 154),(R u110 Z2306 110),(R u71 Z311 71)⟩,⟨Z579,Z1499,(R Z2750 u125 125),Z579⟩,⟨(R u1 Z798 1),Z1693,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u1 Z798 1)⟩,⟨Z1057,Z1958,Z3642,Z1057⟩⟩,⟨⟨Z421,(R u60 (R u27 Z1379 27) 60),(R u110 Z2371 110),Z421⟩,⟨(R u6 Z638 6),Z1519,Z2777,(R u6 Z638 6)⟩,⟨Z872,Z1746,Z3319,Z872⟩,⟨(R u70 Z1103 70),Z2005,Z3824,(R u70 Z1103 70)⟩⟩,⟨⟨Z463,Z1413,(R u107 Z2419 107),Z463⟩,⟨(R u7 Z700 7),Z1562,(R u51 Z2812 51),(R u7 Z700 7)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1846,Z3382,(R (R (R Z949 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1155 71),(R Z2061 u72 72),Z4058,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 (R u27 Z1220 27) 57),(R u107 (R Z2218 u105 105) 107),(R (R Z4161 u63 63) u127 127)⟩,⟨Z555,Z1484,Z2692,Z555⟩,⟨Z752,Z1637,Z2896,Z752⟩,⟨(R Z1027 u5 5),(R u6 Z1918 6),Z3545,(R Z1027 u5 5)⟩⟩,⟨⟨Z368,(R (R Z1317 u89 89) u122 122),(R u110 Z2357 110),Z368⟩,⟨(R Z601 u5 5),Z1506,(R u50 Z2754 50),(R Z601 u5 5)⟩,⟨(R u65 Z824 65),(R u50 Z1705 50),(R u110 Z3198 110),(R u65 Z824 65)⟩,⟨(R u6 Z1071 6),(R u7 Z1971 7),Z3661,(R u6 Z1071 6)⟩⟩,⟨⟨Z433,(R u60 (R u27 Z1384 27) 60),(R u110 Z2379 110),Z433⟩,⟨(R u70 Z664 70),Z1525,Z2787,(R u70 Z664 70)⟩,⟨(R (R Z894 u66 66) u114 114),(R u107 Z1774 107),Z3325,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1116 7),Z2022,Z3868,(R u7 Z1116 7)⟩⟩,⟨⟨(R u27 Z477 27),(R (R Z1426 u91 91) u124 124),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R u27 Z477 27)⟩,⟨(R u71 Z714 71),(R Z1584 u127 127),(R Z2830 u63 63),(R u71 Z714 71)⟩,⟨Z957,Z1850,Z3388,Z957⟩,⟨Z1172,(R u57 Z2081 57),Z4086,Z1172⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1190,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z4111⟩,⟨(R u107 Z507 107),(R (R Z1453 u61 61) u157 157),(R u110 Z2473 110),(R u107 Z507 107)⟩,⟨(R u71 Z726 71),(R (R Z1609 u64 64) u160 160),(R (R Z2857 u115 115) u127 127),(R u71 Z726 71)⟩,⟨Z978,(R Z1874 u5 5),Z3424,Z978⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 (R u27 Z1231 27) 57),Z2264,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z567,Z1490,(R (R (R Z2721 u49 49) u61 61) u181 181),Z567⟩,⟨Z775,(R u1 Z1647 1),Z2907,Z775⟩,⟨Z1037,(R u110 (R u70 Z1940 70) 110),Z3602,Z1037⟩⟩,⟨⟨(R u1 Z379 1),(R (R (R u27 Z1344 27) u59 59) u155 155),(R u110 Z2362 110),(R u1 Z379 1)⟩,⟨Z622,Z1511,(R u50 Z2764 50),Z622⟩,⟨(R u50 Z849 50),Z1721,Z3306,(R u50 Z849 50)⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z3754,(R u70 Z1086 70)⟩⟩,⟨⟨(R Z443 u2 2),Z1389,Z2386,(R Z443 u2 2)⟩,⟨(R u110 (R u70 Z677 70) 110),(R u27 Z1535 27),(R Z2801 u114 114),(R u110 (R u70 Z677 70) 110)⟩,⟨(R u51 Z905 51),(R (R (R Z1823 u44 44) u52 52) u164 164),Z3353,(R u51 Z905 51)⟩,⟨(R u7 Z1129 7),Z2038,Z4034,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1196,(R u110 Z2154 110),(R (R Z4122 u63 63) u127 127)⟩,⟨Z532,(R (R Z1477 u89 89) u125 125),(R u50 Z2560 50),Z532⟩,⟨(R u71 Z732 71),Z1620,Z2863,(R u71 Z732 71)⟩,⟨Z999,Z1890,Z3472,Z999⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1275,(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z576,Z1494,Z2742,Z576⟩,⟨(R Z789 u72 72),(R u65 Z1673 65),(R u57 Z2928 57),(R Z789 u72 72)⟩,⟨Z1048,(R u70 Z1947 70),Z3632,Z1048⟩⟩,⟨⟨(R u65 Z399 65),Z1375,(R u110 Z2367 110),(R u65 Z399 65)⟩,⟨(R Z630 u69 69),Z1516,Z2768,(R Z630 u69 69)⟩,⟨(R u50 Z860 50),(R (R Z1743 u66 66) u114 114),(R (R Z3315 u124 124) u127 127),(R u50 Z860 50)⟩,⟨(R u70 Z1095 70),(R u71 Z2000 71),Z3816,(R u70 Z1095 70)⟩⟩,⟨⟨Z457,(R u60 Z1394 60),Z2410,Z457⟩,⟨(R u7 Z694 7),(R u27 Z1545 27),(R u51 Z2807 51),(R u7 Z694 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z1829,Z3376,(R u51 (R u27 Z916 27) 51)⟩,⟨(R u71 Z1150 71),Z2049,(R (R Z4047 u63 63) u127 127),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1204,(R u123 (R u107 Z2206 107) 123),(R (R Z4146 u63 63) u127 127)⟩,⟨(R (R Z552 u44 44) u140 140),Z1481,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R (R Z552 u44 44) u140 140)⟩,⟨Z746,Z1634,(R (R (R Z2885 u52 52) u64 64) u184 184),Z746⟩,⟨Z1004,(R Z1901 u69 69),Z3517,Z1004⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1292 u58 58) u154 154),(R u110 Z2311 110),(R u71 Z312 71)⟩,⟨Z580,Z1500,(R (R Z2751 u113 113) u125 125),Z580⟩,⟨(R u1 Z806 1),(R u50 Z1696 50),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z806 1)⟩,⟨(R u6 Z1060 6),(R u7 Z1965 7),Z3644,(R u6 Z1060 6)⟩⟩,⟨⟨Z424,(R u27 Z1380 27),(R u110 Z2372 110),Z424⟩,⟨(R u6 Z647 6),Z1520,Z2781,(R u6 Z647 6)⟩,⟨Z873,(R u51 Z1749 51),Z3320,Z873⟩,⟨Z1105,Z2011,Z3825,Z1105⟩⟩,⟨⟨Z466,Z1415,(R u107 Z2421 107),Z466⟩,⟨(R u7 Z701 7),Z1563,(R u51 Z2813 51),(R u7 Z701 7)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1847,Z3384,(R (R (R Z950 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1156 71),(R u57 Z2070 57),Z4059,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1223 57),(R u107 Z2251 107),Z4163⟩,⟨Z556,Z1485,(R (R (R Z2694 u114 114) u115 115) u124 124),Z556⟩,⟨Z755,Z1638,Z2902,Z755⟩,⟨(R Z1028 u5 5),(R u6 Z1921 6),Z3546,(R Z1028 u5 5)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1318 u89 89) u122 122),(R u110 Z2358 110),(R u1 Z370 1)⟩,⟨(R Z602 u5 5),Z1507,Z2757,(R Z602 u5 5)⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R u110 Z3200 110),(R u65 Z830 65)⟩,⟨(R u6 Z1073 6),(R u7 Z1973 7),Z3670,(R u6 Z1073 6)⟩⟩,⟨⟨Z434,(R u60 (R u27 Z1385 27) 60),(R u110 Z2380 110),Z434⟩,⟨(R u70 Z667 70),Z1526,Z2788,(R u70 Z667 70)⟩,⟨(R (R Z895 u66 66) u114 114),(R u107 Z1777 107),Z3327,(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1118 7),Z2025,Z4015,(R u7 Z1118 7)⟩⟩,⟨⟨(R u27 Z480 27),Z1428,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R u27 Z480 27)⟩,⟨(R u71 Z717 71),(R (R Z1585 u91 91) u127 127),Z2835,(R u71 Z717 71)⟩,⟨Z963,Z1851,Z3390,Z963⟩,⟨Z1178,(R u57 Z2083 57),(R (R Z4089 u63 63) u127 127),Z1178⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
