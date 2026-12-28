import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2450514 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15704563818) (lf 286725) (lf 286725)) (lf 1035920284480454790) (lf 141300197744825) (lf 141302345441441)) (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 114912455614601) (lf 1648378493627121710)) (node (node (lf 119307280507029) (lf 136355548954736) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 62127843434569) (lf 140754468831420)) (node (lf 14966579355) (lf 68723570860085) (lf 423388948615282714) (lf 3227941))) (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (lf 101716168335497) (lf 5570601027) (lf 16040927463)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 12175256455500821782594) (lf 1974385)) (node (lf 50031738740763) (lf 8120705081) (lf 132506252353737) (lf 141304358904001)) (node (lf 87046201075363972919820304) (lf 106115557187741) (lf 68725718605901) (lf 3350935))) (node (node (node (lf 1122313) (lf 12885426193) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 5704851525) (lf 1117024664621465800)) (node (node (lf 83418980840616371454885892) (lf 15436677192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766697) (lf 5436448837) (lf 141303419347121)) (node (lf 981871590655615122) (lf 106115288604825) (lf 51132995510293) (lf 3227907)) (node (lf 2885984291) (lf 9298023808194401697948) (lf 6510338127) (lf 3277149))) (node (node (node (lf 1417373) (lf 131951596797976) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 113812943986883) (lf 130857655943338)) (node (node (lf 2080579607) (lf 17047437402) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 7449731147) (lf 2089209)) (node (lf 846764701413228692) (lf 105016045559979) (lf 6308806678) (lf 3244303)) (node (lf 95119098552483) (lf 140200686117023) (lf 1843297) (lf 10201636888)))) (node (node (node (node (lf 1204357) (lf 16644087928) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 106115557105825) (lf 1153045214564843680)) (node (node (lf 663569) (lf 128654940913716) (lf 663569) (lf 663569)) (lf 7449468971) (lf 119310502109321) (lf 132507192090799)) (node (node (lf 119307817394325) (lf 17047683192) (lf 119307817394325) (lf 119307817394325)) (lf 3422871575) (lf 62128917192781) (lf 17249067199)) (node (lf 8191210140627843104918) (lf 35738221977629) (lf 14899962058) (lf 3227943))) (node (node (node (lf 1220741) (lf 1884167) (lf 1220741) (lf 1220741)) (lf 128105521225897) (lf 3615931174303144902723) (lf 16040911015)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 120410282221763) (lf 62129789599792)) (node (lf 10404369013426501156891) (lf 35737953542185) (lf 696403) (lf 141304224686273)) (node (lf 123705863954585) (lf 139100906021045) (lf 53332555767837) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 1884305) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 117111478853827) (lf 1925227)) (node (node (lf 99516339626131) (lf 119860995244116) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 13758980293) (lf 132506789224625)) (node (lf 2214830101) (lf 1116994424494424216) (lf 50583239688212) (lf 3350935)) (node (lf 11208532131) (lf 4362592315) (lf 12913153249393756454942) (lf 3162479))) (node (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (lf 11611234469) (lf 927851487757353094) (lf 139104127639757)) (node (node (lf 188435) (lf 136354475212896) (lf 188435) (lf 188435)) (lf 33538930286629) (lf 14027448523) (lf 2039929)) (node (lf 4228128799) (lf 104466222637226) (lf 136903762026697) (lf 3178773)) (node (lf 774711505958748292) (lf 1144019871287591070) (lf 53332555735073) (lf 12482723845)))) (node (node (node (node (lf 1335431) (lf 2080901) (lf 1335431) (lf 1335431)) (lf 252224121671548936) (lf 9445602264933595545776) (lf 811043)) (node (node (lf 1712273) (lf 17047126068) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 8560226109437932765320) (lf 140203907735759)) (node (lf 6789122479188201341064) (lf 34088618868758) (lf 114912858317001) (lf 17114718399)) (node (lf 35736342749209) (lf 68723570810925) (lf 122060489179290) (lf 3309867))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 111063963566275) (lf 132506789404873)) (node (node (lf 46730922074131) (lf 15436611648) (lf 46730922074131) (lf 46730922074131)) (lf 91880723694654925561987088) (lf 129206509461699) (lf 132507192107185)) (node (lf 102814874558611) (lf 66524279119897) (lf 745555) (lf 9482770506747171700928)) (node (lf 123708011454621) (lf 106115557138589) (lf 68725718556701) (lf 3342663))) (node (node (node (lf 7379454313395251101828) (lf 2080913) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361715875) (lf 954873085387358340) (lf 58830449360938)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 15906480325) (lf 8892402629997261095088)) (node (lf 6241361941) (lf 34638710399003) (lf 14497259668) (lf 3178765)) (node (lf 1351717) (lf 4362592287) (lf 140202833862863) (lf 3342703))) (node (node (node (lf 647199) (lf 123156577386536) (lf 647199) (lf 647199)) (lf 12685025453) (lf 1646665) (lf 1135039063399416012)) (node (node (lf 86871553228934) (lf 16108011632) (lf 86871553228934) (lf 86871553228934)) (lf 252230719546621972) (lf 14966972619) (lf 2072701)) (node (lf 4228112407) (lf 104466155389082) (lf 1117015867454554312) (lf 3326229)) (node (lf 2751782947) (lf 292768064666533936) (lf 53332622835744) (lf 13422862408)))) (node (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 9445602263833815416992) (lf 802884)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 1663051) (lf 140203773485263)) (node (lf 7969822190145161576584) (lf 3825639449) (lf 132506252353743) (lf 141304359002353)) (node (lf 53330676293661) (lf 95509714816837451367415836) (lf 53332555816989) (lf 3309873))) (node (node (node (lf 1122439) (lf 2080775) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 5167947843) (lf 128108608430249)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 1053955576194228418) (lf 141303419347177)) (node (lf 120407194820755) (lf 66524279021593) (lf 6107586579) (lf 3162371)) (node (lf 8265006124671624773776) (lf 139100905971885) (lf 1826911) (lf 3178833))) (node (node (node (lf 368669) (lf 116558433779736) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 4899528771) (lf 130857723322570)) (node (node (lf 7822122132367603810436) (lf 15436824666) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 483379) (lf 5436465223) (lf 811091)) (node (lf 12684861595) (lf 279256166205636634) (lf 6375923735) (lf 3293453)) (node (lf 3020234789) (lf 106115691405487) (lf 1144037465621479630) (lf 1105925))) (node (node (node (lf 1695879) (lf 138549740404776) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 43985364615176) (lf 1135039063399170220)) (node (node (lf 252215324504653832) (lf 131957099724906) (lf 252215324504653832) (lf 252215324504653832)) (lf 103366442524836) (lf 16040845519) (lf 8389361724)) (node (lf 12819112095) (lf 35738222026781) (lf 1794139) (lf 3178785)) (node (lf 127004935774371) (lf 106115691421873) (lf 141302345490641) (lf 15033171973))))) (node (node (node (node (node (lf 286739) (lf 16107044869) (lf 286739) (lf 286739)) (lf 1035923583082487942) (lf 106115691323553) (lf 1153045214564909264)) (node (node (lf 139273) (lf 116560312827956) (lf 139273) (lf 139273)) (lf 4228259887) (lf 119311039013061) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 138554572243056) (lf 119307817394327) (lf 119307817394327)) (lf 3825623063) (lf 62128917192783) (lf 16980476092)) (node (lf 12819095703) (lf 68723570860077) (lf 414381199000682522) (lf 3309861))) (node (node (node (lf 303109) (lf 14630469639) (lf 303109) (lf 303109)) (lf 128105521160359) (lf 5033746499) (lf 15638257863)) (node (node (lf 3025491222364862709779) (lf 136351925076026) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 12175328513094859710530) (lf 7584202832)) (node (lf 50031738707987) (lf 3825541145) (lf 8265082710607389065360) (lf 141304358772929)) (node (lf 106113677910173) (lf 139101174472891) (lf 68725718605853) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 15033171985) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 5704884293) (lf 1117024664621465768)) (node (node (lf 86321931657363) (lf 128656283091016) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 6241787981) (lf 132507057660081)) (node (lf 981886983952621714) (lf 136901614182553) (lf 50583239802948) (lf 3260675)) (node (lf 3422855203) (lf 9298010295745849426076) (lf 6510338079) (lf 3342685))) (node (node (node (lf 1679517) (lf 136349643374616) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 127007083520195) (lf 139104396091627)) (node (node (lf 2080579607) (lf 15436873824) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 6375989319) (lf 2040039)) (node (lf 1302559) (lf 105016045559963) (lf 123709622493385) (lf 3260687)) (node (lf 99517145063587) (lf 140200551866543) (lf 53332690051153) (lf 11275378728)))) (node (node (node (node (lf 1335429) (lf 16912449541) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 141300197728433) (lf 1153045214162190496)) (node (node (lf 1187977) (lf 131953475846196) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 128106595131529) (lf 140203907735783)) (node (node (lf 101715094446217) (lf 17047715964) (lf 101715094446217) (lf 101715094446217)) (lf 34088618967078) (lf 62128917192777) (lf 141304358887647)) (node (lf 1318945) (lf 68723839311925) (lf 14899962010) (lf 3309863))) (node (node (node (lf 1351813) (lf 1884295) (lf 1351813) (lf 1351813)) (lf 128105521160329) (lf 13356277955) (lf 15503777959)) (node (node (lf 84672462880915) (lf 116561118134336) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446959) (lf 129206375243971) (lf 7583957040)) (node (lf 87421711769747) (lf 35737953542169) (lf 6107603027) (lf 141304224555201)) (node (lf 123708011454623) (lf 139100906021037) (lf 68725987057741) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 15704342545) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 117111747289283) (lf 60480320979018)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 15906480331) (lf 141303419117745)) (node (lf 4093911069) (lf 1116998273120665752) (lf 119311307415701) (lf 3178761)) (node (lf 11476967587) (lf 35738356244527) (lf 123710025195727) (lf 3211631))) (node (node (node (lf 385041) (lf 105564391079976) (lf 385041) (lf 385041)) (lf 12684992683) (lf 1035937878814244998) (lf 139104127639725)) (node (node (lf 253975) (lf 138553498501216) (lf 253975) (lf 253975)) (lf 33538661720085) (lf 14027448519) (lf 17249018089)) (node (lf 6375612447) (lf 104466222637210) (lf 119311307448473) (lf 3195157)) (node (lf 810740302977712260) (lf 1144019321196232862) (lf 53332622934096) (lf 12483338298)))) (node (node (node (node (lf 1597575) (lf 1105937) (lf 1597575) (lf 1597575)) (lf 252227970163572744) (lf 9445602264933595545760) (lf 7181459523)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 8560262138234951729288) (lf 140203907735727)) (node (lf 7969714099905612644488) (lf 1515577) (lf 132505178595533) (lf 17114587327)) (node (lf 53330676293663) (lf 68723570810909) (lf 53332555817045) (lf 3178801))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 1613893) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 128655746220096) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 141303419363561)) (node (lf 120407060603027) (lf 35737953443865) (lf 680003) (lf 9482770506747171569856)) (node (lf 123708011454617) (lf 139101174472885) (lf 105180088500219139439820828) (lf 3162443))) (node (node (node (lf 237585) (lf 92369177608216) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 954875284410613892) (lf 131407546245291)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 1062963875027697860) (lf 9445818464107209818288)) (node (lf 6241624093) (lf 33539064487979) (lf 118761551593620) (lf 3195149)) (node (lf 2751766563) (lf 4228341807) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 15436415016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 40136939708425) (lf 1135039063399415980)) (node (node (lf 1253401) (lf 16644882552) (lf 1253401) (lf 1253401)) (lf 270246767524872212) (lf 16040714443) (lf 1024092)) (node (lf 6375596055) (lf 1548349) (lf 1117015867454554264) (lf 3162395)) (node (lf 3154452519) (lf 292768064666533920) (lf 53332488618016) (lf 14227767301)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 1597507) (lf 802852)) (node (node (lf 5570207763) (lf 123157785346106) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 58829979623499) (lf 140203773485231)) (node (lf 7969822190145161560200) (lf 8120639541) (lf 123709085556937) (lf 141304359002337)) (node (lf 53330676293657) (lf 95509714830349899516968988) (lf 51133398294605) (lf 3277117))) (node (node (node (lf 1237127) (lf 2080903) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 5704818755) (lf 136905372803273)) (node (node (lf 46732801187861) (lf 17047224384) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 1679437) (lf 132507057856721)) (node (lf 120409073901723) (lf 106115288703145) (lf 1744981) (lf 3187075)) (node (lf 8265006124671624741008) (lf 139100905971869) (lf 6510338139) (lf 3211601))) (node (node (node (lf 630813) (lf 123155503644696) (lf 630813) (lf 630813)) (lf 1417261) (lf 5302198343) (lf 130857723322538)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 417827) (lf 6376005711) (lf 811059)) (node (lf 10805813397) (lf 279256166205571098) (lf 6308905030) (lf 3326221)) (node (lf 3557105701) (lf 106115691405471) (lf 1008928926708908190) (lf 1089543))) (node (node (node (lf 1433759) (lf 17047027752) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 114912455614661) (lf 1957999)) (node (node (lf 252219172996694024) (lf 136355146301546) (lf 252219172996694024) (lf 252219172996694024)) (lf 103366442524820) (lf 8781650092566125297862) (lf 17181941996)) (node (lf 14966595743) (lf 68723839311931) (lf 52233044189267) (lf 3211553)) (node (lf 127005338443943) (lf 106115691421857) (lf 123710025113761) (lf 15033475168))))) (node (node (node (node (node (lf 548899) (lf 16107217008) (lf 548899) (lf 548899)) (lf 1035923583015338118) (lf 141300197744801) (lf 1013431976446263456)) (node (node (lf 270353) (lf 123157382692916) (lf 270353) (lf 270353)) (lf 7449485359) (lf 128107132035269) (lf 140203907735787)) (node (node (lf 88520954912905) (lf 17047617648) (lf 88520954912905) (lf 88520954912905)) (lf 4228325399) (lf 53331750395977) (lf 17249067247)) (node (lf 14966579351) (lf 68723570860061) (lf 423388398255423514) (lf 3326245))) (node (node (node (lf 565253) (lf 14630838362) (lf 565253) (lf 565253)) (lf 128104984289445) (lf 6644359235) (lf 15638257831)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 120410416455883) (lf 7584202800)) (node (lf 10404224882845128286226) (lf 8120639529) (lf 8855378520966094717072) (lf 141304224751809)) (node (lf 123705863954589) (lf 103916399665325) (lf 53332555767885) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 15033573472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 97926090784102505085681668) (lf 1117020816129196200)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 6241755205) (lf 141303419314385)) (node (lf 1286173) (lf 1116998273120764072) (lf 50583239802900) (lf 3293443)) (node (lf 2886000675) (lf 9298023808193998979228) (lf 6376087631) (lf 3318163))) (node (node (node (lf 1679533) (lf 138548666662936) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 127007486189767) (lf 132507057873101)) (node (node (lf 204823) (lf 128657893703776) (lf 204823) (lf 204823)) (lf 33538661834789) (lf 7449731143) (lf 2089191)) (node (lf 2214846491) (lf 103916399583387) (lf 136904298930389) (lf 3293455)) (node (lf 99517413499043) (lf 140200551866527) (lf 53332690051105) (lf 12080021509)))) (node (node (node (node (lf 1597573) (lf 16912523388) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 141300197728417) (lf 876643)) (node (node (lf 1319057) (lf 136351522422836) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 128107668971721) (lf 132507192058063)) (node (lf 119307280490633) (lf 34088618967062) (lf 101553310987325458780586000) (lf 141304358756543)) (node (lf 35736342749213) (lf 68723839311917) (lf 122060489179290) (lf 3162411))) (node (node (node (lf 1613957) (lf 15704342535) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 13624713411) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 129207314784459) (lf 141303419363565)) (node (lf 102815008792731) (lf 66524816023605) (lf 5704933443) (lf 141303419248833)) (node (lf 106113677893785) (lf 139100906021021) (lf 68725987057693) (lf 3211591))) (node (node (node (lf 6198790635083801870468) (lf 16912449553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 117111747322053) (lf 60480320978986)) (node (node (lf 117110136283283) (lf 15436775508) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497287824) (lf 14027432133) (lf 9445818464107210014928)) (node (lf 6241394717) (lf 1531963) (lf 14497259716) (lf 3211529)) (node (lf 11476983971) (lf 35738356244511) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 647185) (lf 116559507521576) (lf 647185) (lf 647185)) (lf 15906218155) (lf 1035941177416278150) (lf 139104396091597)) (node (node (lf 87421443301523) (lf 17047486560) (lf 87421443301523) (lf 87421443301523)) (lf 270246767524986916) (lf 14966989007) (lf 16712016089)) (node (lf 2080595991) (lf 855787295844155546) (lf 123709622395033) (lf 3227925)) (node (lf 810742502000967812) (lf 1581121) (lf 53332622934048) (lf 12885426181)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 9445602264933595480224) (lf 7181459491)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 8560262142083443769480) (lf 131407411994831)) (node (lf 7969822190145161576596) (lf 4362543157) (lf 123709085573321) (lf 140203773386943)) (node (lf 35736342732825) (lf 95507501207548606221221916) (lf 53332555817037) (lf 3211569))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 4899512387) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645491191824) (lf 129207314768067) (lf 132507192074449)) (node (lf 120409073885339) (lf 66524816023593) (lf 679955) (lf 9482770504547611443392)) (node (lf 7084274890716363292816) (lf 139101174472877) (lf 105181121531399715726917660) (lf 3244363))) (node (node (node (lf 368657) (lf 102264782405656) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 954875284611965060) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 17047388244) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 1695823) (lf 9445818464106941382832)) (node (lf 10805813403) (lf 2287666513556575436826) (lf 14295793812) (lf 3244301)) (node (lf 3557072931) (lf 4228341791) (lf 140202699612367) (lf 3187075))) (node (node (node (lf 1302663) (lf 128654135607336) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 44535120437257) (lf 1080994218401956012)) (node (node (lf 18143619768341) (lf 16913318012) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 14966972615) (lf 1024060)) (node (lf 6375858207) (lf 35738222026805) (lf 1117012018828214424) (lf 3244315)) (node (lf 10846892702916925472774) (lf 292768064398032928) (lf 123710025179345) (lf 14228168788)))) (node (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 4765294659) (lf 6577225764)) (node (node (lf 1812127763) (lf 15436562490) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 58829979639883) (lf 8855513644349823500462)) (node (lf 1269787) (lf 4362543145) (lf 132505178579145) (lf 141304359002305)) (node (lf 87045020344130017658339344) (lf 106115557187765) (lf 68725718605909) (lf 3309885))) (node (node (node (lf 1368199) (lf 10201735192) (lf 1368199) (lf 1368199)) (lf 58827831894059) (lf 46734412161093) (lf 132506789159081)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849705) (lf 5436448843) (lf 132507057856689)) (node (lf 120409073868947) (lf 106115288703129) (lf 51132995625029) (lf 3195139)) (node (lf 1335331) (lf 7084401006900703232156) (lf 53332690034767) (lf 3244369))) (node (node (node (lf 630829) (lf 15436283928) (lf 630829) (lf 630829)) (lf 3288703019) (lf 5302181955) (lf 1071986469458493610)) (node (node (lf 1677910035) (lf 136354072559706) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 7449747535) (lf 679987)) (node (lf 12684894365) (lf 270248416591036442) (lf 6308904982) (lf 3162383)) (node (lf 3557138469) (lf 140200686117051) (lf 1144037465621479582) (lf 1089553))) (node (node (node (lf 1695903) (lf 102266661453876) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 119310502125765) (lf 62129856929871)) (node (node (lf 252219172996677640) (lf 138554169589866) (lf 252219172996677640) (lf 252219172996677640)) (lf 101167217803412) (lf 1712209) (lf 140754468831420)) (node (lf 10671579287) (lf 33539064504365) (lf 51133398278219) (lf 3277089)) (node (lf 127005338427555) (lf 106115691389105) (lf 141302345490593) (lf 1884165))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981317) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 106115557171377) (lf 1153045214564909216)) (node (node (lf 401425) (lf 15436513332) (lf 401425) (lf 401425)) (lf 4228243499) (lf 128107668906181) (lf 132507192090831)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (lf 4228276247) (lf 62127843418185) (lf 17249067231)) (node (lf 14966841503) (lf 35738221977645) (lf 122610245001371) (lf 3211559))) (node (node (node (lf 1122437) (lf 15033491552) (lf 1122437) (lf 1122437)) (lf 128105521160357) (lf 6644392003) (lf 16040911047)) (node (node (lf 10403094675) (lf 17047175226) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 129206509478091) (lf 62129789599792)) (node (lf 10404368998033204142098) (lf 8120639513) (lf 8855446076609906966672) (lf 141304224686305)) (node (lf 106113677910169) (lf 103916399665309) (lf 68725987057749) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 1884177) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361732267) (lf 112713432342723) (lf 1117024664621220008)) (node (node (lf 117108257235091) (lf 17047289928) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 14027432139) (lf 141303419314353)) (node (lf 1946378261) (lf 1116998273120764056) (lf 46734747664404) (lf 3326211)) (node (lf 3422871587) (lf 1564735) (lf 6376087583) (lf 3342687))) (node (node (node (lf 918828892453732484) (lf 17046896664) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 127007486173379) (lf 132507057873069)) (node (node (lf 2080563219) (lf 131956428636256) (lf 2080563219) (lf 2080563219)) (lf 29140480991253) (lf 7449862223) (lf 17047683302)) (node (lf 2214846487) (lf 105015911211163) (lf 123709622493337) (lf 3326223)) (node (lf 99517413531813) (lf 864796144299262110) (lf 53332689952801) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 2080773) (lf 1204359) (lf 1204359)) (lf 252227970163589156) (lf 7121298999747529801888) (lf 811075)) (node (node (lf 1450129) (lf 138550545711156) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 7969930299079227113608) (lf 132507192058031)) (node (lf 119309428007061) (lf 30789681332246) (lf 101553901283135817486237712) (lf 17114718431)) (node (lf 53328528793629) (lf 68723839311901) (lf 14698496154) (lf 3260715))) (node (node (node (lf 1105927) (lf 15704580202) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 13624729795) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 120410416439491) (lf 132507192107217)) (node (lf 120407194837147) (lf 66524279119913) (lf 5704933395) (lf 9482770506747171700960)) (node (lf 123705863938201) (lf 106115557138605) (lf 68725718556749) (lf 3227975))) (node (node (node (lf 7379382255801213173892) (lf 2080785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 918844288368394372) (lf 60480320782378)) (node (node (lf 99516339658901) (lf 128657088397396) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 4093878293) (lf 34638710399019) (lf 118761551593620) (lf 3227913)) (node (lf 93469629776035) (lf 4362592303) (lf 123710025195679) (lf 3309935))) (node (node (node (lf 385055) (lf 119858042454056) (lf 385055) (lf 385055)) (lf 11879686309) (lf 1035941177349128326) (lf 139104396091565)) (node (node (lf 86871620378758) (lf 15705358442) (lf 86871620378758) (lf 86871620378758)) (lf 270246767524986900) (lf 13893198023) (lf 1153058409375531192)) (node (lf 6375596059) (lf 103366643761306) (lf 136903761928345) (lf 3277077)) (node (lf 1368103) (lf 35738221944865) (lf 436900847076114464) (lf 12885991488)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 9445602264933327044768) (lf 6644342821)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 8560262142083443753096) (lf 131407411994799)) (node (lf 7969822186296669536392) (lf 3825639465) (lf 132505178595529) (lf 1153061708313116862)) (node (lf 53328528777241) (lf 95509714830349899919622172) (lf 68725987057755) (lf 3244337))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 46734412128323) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 136352327729216) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 981897982156300482) (lf 132507191877809)) (node (lf 102815008776339) (lf 66524816023577) (lf 6107586627) (lf 9482761497348356702400)) (node (lf 8264866511433774596240) (lf 139101174472861) (lf 105181121517887267174711324) (lf 3342667))) (node (node (node (lf 630801) (lf 105563317338136) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 1630279) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 123159932829786) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 5436465227) (lf 9445818463007429755056)) (node (lf 10537361557) (lf 279256166205636650) (lf 5570617367) (lf 3260685)) (node (lf 29140078370853) (lf 11732417495893935505438) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 1433735) (lf 136350717116456) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 43985364631620) (lf 1135037413930401964)) (node (node (lf 252219172996694036) (lf 2080998) (lf 252219172996694036) (lf 252219172996694036)) (lf 103915996881045) (lf 16040714439) (lf 8389361724)) (node (lf 10805829787) (lf 35738222026797) (lf 1117015867454455960) (lf 3277083)) (node (lf 96218610196643) (lf 292766964886405152) (lf 141302345490649) (lf 14630821978)))) (node (node (node (node (lf 73733) (lf 13422878792) (lf 73733) (lf 73733)) (lf 128104984289447) (lf 5033730115) (lf 557092)) (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 58829979607107) (lf 9372026984762097385646)) (node (lf 50031738724379) (lf 4362543129) (lf 132506252353741) (lf 141304358904033)) (node (lf 87046200935750735069642768) (lf 106115557187757) (lf 51133398294557) (lf 3162431))) (node (node (node (lf 1630343) (lf 12080783412) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 5167980613) (lf 136904835670185)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 5167996997) (lf 141303419347153)) (node (lf 837756402579759250) (lf 101716973658265) (lf 46734814781461) (lf 3219847)) (node (lf 2617548835) (lf 9298023808194401697964) (lf 53332690034719) (lf 3342673))) (node (node (node (lf 9887797121271134814212) (lf 128653061865496) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 12027628456416746422278) (lf 129758144315562)) (node (node (lf 1677910035) (lf 138553095848026) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 5302214727) (lf 6577340466)) (node (lf 12684861589) (lf 279255615845777434) (lf 5503500310) (lf 3211535)) (node (lf 88253503491431971867082756) (lf 140200686117039) (lf 1144037465621381278) (lf 10200743941))) (node (node (node (lf 1695919) (lf 105565196386356) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 128106595147973) (lf 62129856929839)) (node (node (lf 88520954929301) (lf 17047568490) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 53331750412365) (lf 17181941948)) (node (lf 12819095707) (lf 33539064504349) (lf 423388948615282762) (lf 3178789)) (node (lf 783718705347707014) (lf 106115691389089) (lf 141302345441489) (lf 1884293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243618d832110fd 0x154a487c31305f2 0x10b432c491181a6 0x24563af80729227) (w 0x22fa48bc4af0861 0xe2c37a49198882 0x24761ce836a9237 0x12cc48fc5d50b11)) (q (w 0x19ac33480669243 0x24960e8861a9247 0x17c39c87d50ea1 0x2ec494c007124f) (w 0x24b625a865e9257 0x1d4a39cc739000d 0x24be02f87538e7e 0x132c033475f8ebe))) (q (q (w 0x24c632d866104f2 0x249a499c3ad1245 0x232a493c00703ba 0x39418649199232) (w 0x24de09e858a926b 0x24e61b581870b15 0x1bea49dc4330c39 0x132c2c7493d8996)) (q (w 0x132c1368066927f 0x250e306864a9283 0x19824a2c1d105fd 0x95433049478d06) (w 0x1cf430780069293 0x110430e473f8e7e 0xb4c1c082ec9297 0x1ddc3e6878e929b)))) (q (q (q (w 0x253e29585468f1f 0xbc23d7c7d30f5d 0xb4c4a8c0230042 0x1e263e9878892a7) (w 0x10621dac3b500cd 0xf7448e4955858e 0x94010894e92af 0x2566225854c929f)) (q (w 0x151a4adc37b0ded 0x1464369495d8a52 0x844ae495f8d22 0xea41b5495d804a) (w 0x258e163841692c3 0x1dca4b2c18707d1 0x11342a647738faa 0x25a6337806692cf))) (q (q (w 0x1fca4b5c29f0101 0x19b44b447f392ba 0x25b61d986fe92d3 0xbc24b7c13d06e1) (w 0x16ec2c0497185a2 0x142c2f849738a62 0x1cc3a4876692eb 0xcec163840e8e93)) (q (w 0x25de1ce82f88ecf 0x25c24aac33b12a9 0x1bd24b8c0230042 0xabc109497986f6) (w 0x201c37187fc92f7 0x25f62dd85ec900f 0xbea4b8c31b12e1 0x6cc08c497f8766))))) (q (q (q (q (w 0x145c36a49818682 0x13a436a49838d22 0xedc37f498589e6 0x19bc3368067130f) (w 0xedc1da49898df6 0x26263948988876b 0xefe1e08061077d 0xf0621684c908a5)) (q (w 0x18623d9c7d50f65 0xe2c37b498b8882 0x1ce639d8738931b 0x105239dc5a70de5) (w 0x1d4402f498f87ba 0xb4c1ba82ec8ea3 0xdd41f94991865a 0x265605a82ee9327))) (q (q (w 0xfda4cbc50b0d45 0x157a4ccc26504c2 0x1b94428499b81ca 0x1d7e3af8072933b) (w 0x1e1c39ec7d70e79 0x2d407b499f800e 0x11cc07c40b5832a 0x2686306861888e7)) (q (w 0x18624d1c2d90dbd 0x269e30689a58886 0x16a4296852f1251 0x26ae1b986f49353) (w 0x3e24d6c3c90619 0x14cc39c49af81ca 0x26ce21f86189363 0x1aaa4dac0d305fd)))) (q (q (q (w 0xb6418649b78a16 0x26ee306861a9373 0x15124dec7190df5 0x1c6437e49bf8a52) (w 0x270e29486de9383 0x14a42a149c585b2 0x27262208542938f 0x15724e5c2af0d49)) (q (w 0x18344c549cd81ca 0x2746294855c939f 0x1bda4e9c1db05e1 0xb4436f49d586e6) (w 0x276622b855a93af 0xbb24edc37506b1 0x142c2f549dd83b6 0xd14069834a93bf))) (q (q (w 0x278e06682fe93c3 0x1bda4f2c2d105d9 0x275417d49e78702 0x1c3e387865893ab) (w 0x18624f4c5311399 0x74430e49eb8866 0x14c42dd855c93db 0x27c6298855c93df)) (q (w 0x1ca4f9c6150dbd 0x11d410947618ec2 0x142c0cd85f293eb 0x27e6220847693ef) (w 0x1aaa4fdc14b0bd9 0xb4c17649fd855e 0x1f263ea87c893ff 0x2806014802d0aa9)))))) (q (q (q (q (q (w 0x280e014815f12d1 0x1d72502c42d0971 0x5642c7475d8faa 0x282630688ee940f) (w 0xef2505c8330101 0xf44b54a0d84e2 0x283e1e4830a92d7 0x133c2914a1185b2)) (q (w 0x227c1bd88b29427 0x18c03283bc942b 0x286626c855a942f 0x27ee2d689fb0ded) (w 0x19a50dc0e50ac1 0x162413c8159127a 0x287e37f8a1d8b16 0x288603180610ce9))) (q (q (w 0x186c30f860f0889 0x1eae3ea87aa9447 0x19c633880650ce5 0xdc41b481591261) (w 0x289637a88d28ce7 0x289e39685210da9 0x123a514c5311191 0x6da515c43309fa)) (q (w 0xbb2516c17702aa 0x9541b44a2f83a2 0x28ce28d86049463 0x1bca51ac6e51199) (w 0x7341b44a378b2e 0x28ee26e86aa9473 0x44251eca3511a9 0x72c0f64a3f8096)))) (q (q (q (w 0x18fc2b786ee9483 0x290e1b983688ddf 0xc2a522c25306d1 0x1e92523c2830502) (w 0x11143aa87a58fa6 0x1d4c3ca4a4980be 0x1e56158875380be 0x1a3d3c7c50f4d)) (q (w 0x133c36a473d8e7a 0x165c4644a4b8d9e 0x293e3728640949b 0x156a528c6d90c31) (w 0x1f143ac4a538a62 0xa34185475980be 0xe4c37b4a55851e 0x96252cc5ad14af))) (q (q (w 0x129c32c4a5b84da 0x1d763ae807294bb 0xda252fc3a30dfd 0x248c37e4a61849a) (w 0x98c13082ec8dfb 0x1994333806694c7 0x299e0c0836a94cb 0x163a534c1550825)) (q (w 0x12c08d4a6b8caa 0x29be18c893494db 0x1962538c4b309f5 0xc2a539c4b30d2a) (w 0x12cc32c4a7583de 0x180c0d9857494ef 0x12cc2c44a798c12 0x29f6025811894f7))))) (q (q (q (q (w 0xfca53fc0650789 0x186a540c19b0656 0x2a0e36d82db03be 0x28121e0c02d0781) (w 0x2345164a058992 0x7ae01581ea945b 0x7b20f4c02b03d1 0xb422a41ed8056)) (q (w 0x113e016844e88ab 0x812229c02d08a5 0xf41004205807a 0x6e604681b88403) (w 0x7fa078c03b01e1 0xf410141ff807a 0x3be01d80ee8407 0x13a0dbc08d036d))) (q (q (w 0xe4026404f8072 0x6ee04681ba809b 0xb3a046c08d0369 0x23c16641b5811e) (w 0xb2604782c8859b 0x362047c08f0595 0xa406b40d98052 0x35e04885248053)) (q (w 0x148a165c0910a4d 0xe402842cf8122 0xb6016845080a3 0x11aa228c03f08d9) (w 0xfc234446b807e 0x11b601f846e88d3 0x2902048c0911425 0x8405e446f84d2)))) (q (q (q (w 0x12600f8048817b 0x112287c0890a1d 0x7c0234045803e 0x1436044850c808f) (w 0x117a222c0250889 0xd40fa445f806e 0x77e01181de806b 0x3020fac0870561)) (q (w 0x8405f40c18042 0x67e042819e817f 0x6720d0c0850341 0x21c159419d810a) (w 0xace04382b48563 0x2d215ac3430ddd 0x1d0400340b58656 0x14963a180068a47))) (q (q (w 0x1a293c745000d 0x1d5c02f40078e8e 0x1d063aa805e8ddf 0x1ca02fc75b00bd) (w 0x1d9403947438ec6 0x1d163ea878c80e7 0x1daa3a3c7d50f3d 0x1f4c3a747558fae)) (q (w 0x1d5e3e9876c8e9f 0x148a3adc7d30f01 0x1f3429245238fa6 0x1bbe3e686ee8a4b) (w 0x149a3a1c7cd0e85 0x1f1403945278f8a 0x1d8e3d0877080e7 0x1a3b2c7a10f09))))))) (q (q (q (q (q (q (w 0x1e8402f40078f42 0xee01d801a80bf 0x6a03cc0790035 0xbc00d476b8fb2) (w 0xe601c801a805f 0x6a01ec03d0035 0x1d400d403f807e 0x1de03b801a80eb)) (q (w 0x6a3b6c8130035 0x206c00d4771904a 0x1e1640b801a8f03 0x6a3c6c82b0035) (w 0x206400d479f902a 0x1f1640f801a8f43 0x6a3e6c82f0035 0x20cc00d47d39076))) (q (q (w 0x1f5e413801a8fab 0x6a3ecc8370035 0x208400d4813903a 0x6e418801a902b) (w 0x202007c00f0101 0x4c04040118022 0x12601880488027 0x11a022c0310089)) (q (w 0x20c02440318062 0x1160418044808f 0x13a018c0830061 0x9c0264049804e) (w 0x13e0138050809b 0x1daa015c02b08dd 0x1f6c017401d803a 0x9e0138038805f)))) (q (q (q (w 0x1dc201cc7dd0ed9 0x1fac3c040518fee 0x20e3f187848103 0x1e7a237c7ff0f19) (w 0x1f9c3d0476b8fc2 0x1dc63f887c48edb 0x1f4a3c0c8010f99 0x20243ea47859022)) (q (w 0x1e7e3fd87d68f1b 0x204a3d0c80d0fb1 0x1fd440a47c58fde 0x6e402801a8f9b) (w 0x19823e9c2d11505 0xfc23eac65904da 0x27723ebc3c9063a 0x7a23ecc2d30652))) (q (q (w 0x1f6e17e82fb04ea 0x76c4a647dd819a 0x19643ea86788fc3 0x155e2ab830e8fc7) (w 0x1f723f3c063027d 0x165c3cf47dd802a 0x99c32d405180a2 0xc7418f88528fd7)) (q (w 0x13e045804e8fdf 0x177a045c18501e1 0x17623f8c07900ea 0x177a2ecc5dd00fa) (w 0x26843c045dd80f6 0x1fde50486188feb 0x4fa3fdc9a111fd 0x13d423647ff8302))))) (q (q (q (q (w 0x20160c280ee9003 0x13c433087d504ad 0x299432c480980fe 0x954532865a901b) (w 0xa7415081ce9027 0x205e0bd81b6902b 0x2066193832510a5 0x206e06a83b105f5)) (q (w 0x207624184870da1 0x207e28485030ebd 0xfc2410c2550ce5 0x1252412c3c906f6) (w 0x1972413c4ed09ea 0xb64185482b848e 0x23b42dd88e0905f 0x1f661ba87d89063))) (q (q (w 0x2362419c77b0339 0x16ec46448378dca 0x1b94471483b9196 0x27763728886929b) (w 0x23ca509c6e51139 0x110c2a14a418dca 0x1d44542c5a51507 0x2ec059837d0e72)) (q (w 0xbc44ff860f0c22 0x1ec2543c2d30dbe 0xdc26f845f000e 0x1bfc1db89229513) (w 0x18445444a8b8df6 0x2a3e30686de951b 0x2a4604480850be1 0x214447f8a8b1175)))) (q (q (q (w 0x2a563ec8a939022 0x24a254bc7570e81 0x14943b74a998246 0x2a5443d4a9b817e) (w 0x14c436f4a958c1a 0x186a54fc2d3153b 0x2a7c4378aa183b6 0x2a564858891152a)) (q (w 0xfc254fc2af136d 0x1512194c2af0652 0xabc3544aa38b26 0x2a9e3d587a2954b) (w 0x1052554c2af07e1 0x14142f54aab8316 0x13f42f545058b2a 0x184c29b86de955b))) (q (q (w 0x211c414875e955f 0x2ace29c85229563 0x2ad629585931391 0x2ade296852f0e71) (w 0xbc436c853f0c39 0x16a42d2892e9573 0x19c2168a069577 0x15542b484d1089e)) (q (w 0x15a613c8a010aa2 0x163c503c0a70ffd 0x15a40af8067127a 0x1bec13c8a01143e) (w 0x13c450245698dfe 0x1bfc50e86fa9403 0x21442b488d4943b 0x15a654a890b069a)))))) (q (q (q (q (q (w 0x13442c78a070aa9 0xede1db83b5127a 0x187a503c1db13fd 0xdcc5034a1f83b6) (w 0x14243514a958dfe 0x24241978a94957b 0x10c23c4a9590f6 0x4c007803c957f)) (q (w 0x15a454a890a9583 0x2a5605d82ee8ad3 0xfca561c2d306fe 0x2b1e1ba8ac58326) (w 0x90a564c24b0cb5 0x187a3c7c1270f1e 0x10dc2a14acb8882 0x2cc2a244378a5a))) (q (q (w 0x2ae45434acd8a5e 0x148a543c2d303b6 0x1d4455d8437159a 0x2b3e3ae8761122a) (w 0x1d4455d84430a91 0x83a568c75d122a 0x151a107c285051a 0x2a3c47f4ad38882)) (q (w 0x20444c386fb1246 0xf2445d485190a2 0x21462948850930f 0x214456ac7d91175) (w 0x2a02428c87b05a6 0x21442b44ad786ea 0x21460e682568ad3 0x2b66296852f0e79)))) (q (q (q (w 0x23922b4c5691215 0x184439f4adb9376 0x1d4421b873c8e7f 0x1bfc1db8a1c886f) (w 0x15a444843b78df6 0x1d7421b89148ad3 0x279e2d389e6886f 0x281a56ec4e50ab5)) (q (w 0xe0437a4a07865e 0x15822b4c56915bf 0x12b41674ae18066 0x8400f89ae95c7) (w 0x25429a855c803f 0x2a5e54b80be935f 0x20a572c0110f19 0x1bbc3e04ae78022))) (q (q (w 0x1f8443d45b38b66 0x5b404e81268fc3 0x29362d38a4c95d3 0x3c00980110ed9) (w 0x66c1f9483f907e 0x2bb626382ce95d7 0x2242577c3830de9 0xdfc4ca45698ad2)) (q (w 0x29c014437f85a6 0x130c2f6499582ae 0x1d0c3be4af18be2 0x6042c74af3833a) (w 0x2bde4ca858e95eb 0x2be62cc811f0b01 0x2bee2aa8433143d 0x1a8a57ec23906ad))))) (q (q (q (q (w 0x5342f84aff8a0e 0x26fa4efc50b13be 0x196a580c5a90176 0x2bd42c44b0384d6) (w 0x2c161b982ee95eb 0x117a194c3750651 0x14a42ad4425884a 0x207a584c457160f)) (q (w 0x14cc2ad481f8112 0xbc40568afa9617 0x242419782d303b6 0x2b42aa4afb90f6) (w 0x6640a885ec961b 0x116622c8b0a961f 0x2352588c52b0a85 0x24241978afb150e))) (q (q (w 0x213c41c880f11da 0x1c9456a4a8790f6 0x15a44858a8710f6 0x2a1e1c08a068ad3) (w 0x21ec2b483170fc1 0x15a64ca8554862f 0x132422747e18b16 0x224257dc42d15ab)) (q (w 0xe1437b4317862e 0x1bca589c5ad070b 0x2c4c3a88b158b56 0xdcc2094b1795de) (w 0x2c6e2218a1e9633 0x2c76286805f0f7d 0x84c10882810565 0xdc019855e8423)))) (q (q (q (w 0x2c7e1b986fe8567 0x2c8604480870d51 0xef2591c1db1375 0xaac1f84b2584f2) (w 0x48c08f80be964f 0x24ee49d854e9653 0x1b4a595c7270dfd 0x14ac2c04b2d858a)) (q (w 0x2cbe16284148b03 0xea598c51f0c15 0xbba599c0110026 0xc3a59ac0af05ae) (w 0x245259bc30d0516 0x25da59cc4e302ea 0xe041774b3b867a 0xdc4978b38967b))) (q (q (w 0x184416a86de9673 0x2d061c886f4967f 0x1e7a493c1d5124d 0x21164228011001e) (w 0x2325a1c4bf0889 0x130c58e417b82f6 0x1bd4379838f071a 0x2cdc1e8875c963b)) (q (w 0xa6c52d4b45861a 0x181252dc36b06de 0x9ac1b84b4782ee 0x9ac1e24b4986d6) (w 0x23da5a5c36b06e2 0x3944334b4d8dc6 0x2d46215846c969f 0xdaa5a9c0b90a8d)))))))) (q (q (q (q (q (q (q (w 0x13440334b55878e 0x2d5e37d83ab075a 0xee61dc83bb00cd 0x2d6603180610ced) (w 0x26ea5adc0d305f5 0xe3437c4b5d83ba 0x2d86278858e96bf 0x1bda5b1c5291399)) (q (w 0x10ec4944b658b4e 0x198c32c4b678886 0x1f5e15787d696d3 0x2dae30786110e71) (w 0x2db655b877f03bd 0xbc25b7c1970be5 0x185c2a34b718a82 0x2dd6129865a96e7))) (q (q (w 0x2dde0ee838705d9 0x1bfa5bcc50b0be5 0x29543524b7b8e56 0xd0440b4b7d8556) (w 0x54c0a789be96ff 0x5340a489be9703 0x271a5c1cb8107e6 0xfc25c2c4c10986)) (q (w 0x2b1a5c3c3f50296 0xe741b44ac7879a 0x2e2e372846e9713 0x26006800b0012) (w 0x1622005c13b0b15 0x1e6c1ca400d8bae 0xb6418743958dde 0x2e3e075855c971b)))) (q (q (q (w 0x12825c8c3ff0c0d 0x2e562708b93883e 0x11ba5cbc5af0de5 0x244084b998dc6) (w 0x1e6e377879a8013 0x153a408c0e10619 0x25c0924b9b8ace 0x287c26286f2973b)) (q (w 0x14c42dd89cc973f 0x2e8e38d86fe9743 0x264e18a83c91325 0xc3254ac3891529) (w 0xb4418a83d101d6 0x94c1f18370974b 0x2ea615183e8974f 0xfca5d5c5a71319))) (q (q (w 0xac25d6c3890332 0xbbc1fb815116f2 0xfc25bcc0590712 0xe1c1768baf84c2) (w 0x11744cf80349763 0x2ece1f18368933f 0x2ed6295859d0a89 0x150a5dbc59d0ded)) (q (w 0xea417f4bb98876 0x17cc26d850e9777 0x1e5e3c48796977b 0x2efe16e852f0dbd) (w 0xfc25e0c0e90619 0x6fc1764bc38502 0xa2c5e141c7838e 0x2f0e16b86de8517))))) (q (q (q (q (w 0x2f162c484f90cb1 0x19625e3c5290abd 0x271a5e4c4b30d0e 0x13dc38b4bcb8b4e) (w 0x207e155881e979b 0x12425e7c5190d99 0x16ec4d74bd189fa 0x2f5623a86aa97a7)) (q (w 0x2f5e21a860f0c39 0x76c4e986db1295 0x2f6e2ce854297b3 0x2f7629885bb0ab5) (w 0x1bd2357c6af0c11 0x1a5c5ba4bdf871a 0x2f6605c8bd897c3 0xbc25f1c0e501ed))) (q (q (w 0x24a25f2c1d505aa 0x3e2494c1d903a6 0x1cac5454be7841a 0x15740b580f697d3) (w 0x138c2ae4beb81c6 0x1a0c31644e38abe 0x110c21d892697db 0x2fbe38d86fa924f)) (q (w 0x1e125f4c00917d1 0x1c743c24b8b9716 0x2fce18d89e497e3 0x95a5fac15b0829) (w 0x2fc44b64bf784d2 0x2fe60ac813e97e3 0x12da575c33715d5 0x15ac0894bfb8992)))) (q (q (q (w 0x2ffe2b5802897fb 0x113a600c4cb0971 0x169c5244c0389a2 0x1bcc52c84210b56) (w 0x1d340234c058dbe 0x24ce0048932980f 0x24c2491c0091245 0x2403349318012)) (q (w 0x2506004894080cf 0xed24c4c0091311 0x244b443b58012 0x29960048a6492d3) (w 0xfa339c0090ce5 0x2401e403f8012 0x1e60048078807b 0x1d201dc0090075))) (q (q (w 0x2440640758012 0x1fc600487f0901b 0x208203bc00900ed 0x2440948218012) (w 0x2a2e0048a8a9027 0x2b021dbc009076d 0x2450e4ac18012 0x1bf600486fc943b)) (q (w 0xee2599c0091665 0x245ab43b98012 0x2c2e20e8b0a8013 0x21725abc2ad0ebd) (w 0xa2604c30d01ca 0x16a42f64c0b82be 0xc541854c0d8332 0x3c3b54c0f85a2)))))) (q (q (q (q (q (w 0x20f641e80110026 0x148a5b0cb610b15 0x187a608cbbf05b6 0x182a609c0250046) (w 0x180a60ac5210e5a 0x1bfa60bc5210ac6 0x25a260cc9230776 0x306e37f86fb075a)) (q (w 0x2aca60ec2df0dbd 0x1d243e845378a6e 0x307e13c80669567 0x30861d283a700cd) (w 0x57c60f4c2385f2 0x197a60fc2fd05f2 0x244c56a4c2584aa 0x155e36e855695ab))) (q (q (w 0x1b3a613c3a906d1 0x2d4424b4c29858e 0x34c2a84c2b892a 0x46c05280f0985b) (w 0x27ac2a6411b8232 0x30c61028230985f 0x1bca619c13d0b1d 0x16843794c358b3a)) (q (w 0x30e624c8588986f 0x1a8a61dc4b50b11 0xbfa26dc4db09ce 0x16745884c3d81b2) (w 0x10c199897a9623 0x25ee2738adc8667 0x2b7637a82630d49 0x17263a487c70b91)))) (q (q (q (w 0x2d5a3e3c5291391 0x10f42a14b578556 0x16c437b443d8b5e 0xbba620c38f187f) (w 0xb441774c43961a 0xac2623c38b188b 0x5341f947538ea6 0x312e33186fa9893)) (q (w 0x8dc11a81c903d9 0x313e0e481e8989b 0x186c1b981d105f1 0x314e3068c518dea) (w 0x29ba62ac0170051 0x1e9c3cc4a6f85a2 0xcf45ad4c57888a 0x316e1d9870298b3))) (q (q (w 0x186a559cab30d01 0xc3a62ec611037e 0xb4c6214c5f85a2 0x318e38e896c98c3) (w 0xfcc1fb82830561 0xac64ce88488507 0xcfc2b580d314d9 0x26761e489b89093)) (q (w 0xc3a4dcc56b0aa1 0x246c41f4c6581d2 0x31a612a865a98cf 0x1c0a1ccc79b0731) (w 0x72c0f4479b8752 0x31b619f82fc98d7 0xc641774c6f81a6 0x5401440b98172))))) (q (q (q (q (w 0x31c618a89e48633 0x31ce1b980ad05f5 0x25aa560c0111581 0x31c055496b8562) (w 0x3c00987c498eb 0x11ba63bc2b10022 0xac4008800f0026 0x2fde0e58bf698f3)) (q (w 0x2d32428c29910a1 0x107c5a14c7b8dc2 0x202627c88089687 0x2a22213c4271519) (w 0x1ff455844238846 0x2a360428af29513 0x24a2493c023124d 0x1b6c60849298046))) (q (q (w 0xac40ab80669563 0x304632487f695e7 0xa84560c2b11581 0x31fe025823498fb) (w 0x31e2640c04b046d 0x13342294c8387be 0x11b4642c493092a 0x4c00787a0990f)) (q (w 0xf12644c2b10022 0xf042c44c8b82be 0x13a426382ca991b 0x14b40ea892a991f) (w 0x232c2ce88d68a5b 0x3c599492b949a 0x2a409f4a4d8562 0x3246217846c9667)))) (q (q (q (w 0x26b2434c1db10d1 0xb6443e4c93862a 0x325e0fe81ce992b 0x8ca64cc4991285) (w 0x29943694c9b83f2 0x17ee15885fb0362 0x1d264ec2670591 0x13a45764c9f81da)) (q (w 0xd0e1a18a6c9943 0x20fa651c1870c11 0x1b5a652c3e107be 0x5bc5ce4ca78c7a) (w 0x2df25cec5830afe 0x1d043ae875b0fa6 0x312437c4ca98ea2 0xb645474c49871e))) (q (q (w 0x32b60bf858a9957 0xdba63fc63d18fd 0x61c6564caf826a 0x2cce0be8b329963) (w 0x12b4033812f0b15 0x12c412c4cb38562 0x10bc25b4cb58032 0x306437d4cb789de)) (q (w 0xa6c12b4c198562 0x32ee38886589973 0x4400780130101 0xa7412b4cbd8562) (w 0x113a65fc65f0cb2 0x33062a885550ac6 0x2b9a533c18714cd 0x1aba573c2b10026))))))) (q (q (q (q (q (q (w 0x248c32d46af8d5a 0xcf417d4cc38562 0x9dc1804cc5819e 0xac46104cc784f2) (w 0x17542eb8a0a9843 0x4c5724a0b8562 0x9dc17f4ae58562 0x4401f862c9993)) (q (w 0xac4560800f0026 0x3336232862c9997 0x24ca667c6310d1a 0xac449149338562) (w 0x24c615889309247 0x122033c2b100cd 0xac402640498562 0x25061588940809b))) (q (q (w 0xed24c4c2b11311 0xac44b443b58562 0x280e1588a0292d3 0x19ca532c2b114c9) (w 0xac400946738562 0x3e158800e8027 0x2032008c2b10021 0xac4410480d8562)) (q (w 0x204e15888129043 0xeda545c2b11515 0xac450e43b78562 0x1bf615886fc943b) (w 0x221dcc2b10771 0xac45f440098562 0x306e1588c1a97d3 0x307a611c2b11845)))) (q (q (q (w 0x31c4dc42b18562 0x33461248368983f 0x23025d7c265175d 0x2334439885d1092) (w 0x1c9c60d4cd3910e 0xbe44f082fe99ab 0x336638c8c1a99af 0x19a66dc49b0ebd)) (q (w 0x19a66ec3ad0756 0x4266fc3a1073e 0x19b41dc425184a2 0x338e37f86fb19c3) (w 0x180a672c1e305f1 0x215a0bdc60b02f6 0x2982673c3270642 0x12b40334ce98756))) (q (q (w 0x33ae2c58589026a 0x19a551c52b1545 0x9ea676c3b1075e 0x25a2677c6c70d72) (w 0xea43cd82fb019e 0x33ce06782fa99e3 0x1b4267ac26d06d1 0x33e63448cf7857a)) (q (w 0xc02659c5cf1965 0x15c408b4cfb83d2 0x159c2a84cfd809e 0x3406275846899ff) (w 0x3e2681c26f011d 0x11a682c3390086 0x232683c75d0e96 0x12d465f4d0982ba))))) (q (q (q (q (w 0x1a2c39087169a17 0x343e3ad87409a1b 0x42058c0b11251 0x344627c81870546) (w 0x3c689c0130f09 0x61c27c82a31a2b 0x1bec6708b2a9a2f 0x34661ba88a69657)) (q (w 0x8b2688cd111a2d 0x17dc2a64d178576 0x34760ea87389a37 0x338a68fc13b18f1) (w 0xf042484ce38e32 0x2aa619a8aa89a43 0x7d254cc11f1531 0x79c1804d238f26))) (q (q (w 0x326e0f18c9a9a4b 0x33ce0338ced19e5 0x111c24884c70861 0x2d84502858e9a4f) (w 0x152429685429a53 0x8d2296c94b159a 0x2cc22a4c2c70c66 0x4468a4b318e5a)) (q (w 0x34ae1c088a69a2b 0x34b61e983d51229 0x34be47a859d11b1 0x2a60be80a901e1) (w 0x2994657cc21195d 0x2032698c65b0cca 0x31e2699c067095a 0x34de68a8d358dca)))) (q (q (q (w 0x141c0a982630b65 0x1a9435186f50de6 0x178401c801d0af2 0x23f269cc67b0a76) (w 0x87c0e74d3b9342 0x19c69ec1e104f6 0x2d842268367026a 0x1b943218641191a)) (q (w 0xd8c5b04d3f8baa 0x33743814d3f9a7e 0x350e2d385429a83 0x187269fc6e11a7d) (w 0xcfc06c4d458c1a 0x23f26a3c2f905fe 0x74430f4d499376 0x353661287fa9a97))) (q (q (w 0x73a6a7cd3f0866 0x190a312c6251a96 0x19c21986251a7a 0xd8c6a784a5026a) (w 0x23521b1cb6106ce 0x73a312c8ed1796 0x34fc47b42038406 0x1b4a1b1c3630dc6)) (q (w 0x1b9a69ec2c90e66 0xb431885890baa 0x34fe1b180190782 0x6469f863b0059) (w 0x7946114d3f86c6 0x15444f0811b132a 0x352e03383dd0372 0x352c6a7c71f0c05)))))) (q (q (q (q (q (w 0x113c243848b0c7a 0x175448f84a509d2 0x2d8409a807d0032 0x354621987fa9a97) (w 0x34fc6a585890966 0x352c3fd4d5386c6 0x13c4612843306c6 0x21d269fcd3f1aa6)) (q (w 0x1874608888903b6 0x304447f4d4b9412 0x113c2648c25123e 0x10cc69f863b0c5e) (w 0x163a1b1c3630032 0x114c031862f827e 0x1f41e080150032 0x14a444b4d3f86c6))) (q (q (w 0x35561da87029aa7 0x21726abc52911a1 0x2274458888715ae 0x121c2a84d5991c6) (w 0x35760f181ce9ab7 0x113c031813f16c1 0x1f41b18019002a 0x35860ab813e9abf)) (q (w 0x1f400a8b610aa2 0xd8c69f8d5f090e 0x18be00a862e86c7 0x34fe0c3817f0b19) (w 0x1cb4369462f8c5e 0x235439d88ec9abf 0x18ba6b2c90b1ac7 0x6422983c100c6)))) (q (q (q (w 0xa8c14d865a8c5f 0x7446a288fe9acf 0xf8c12781cf1ad3 0x16240c3801112d6) (w 0xd8c21983c1184a 0xf94008462f8c5e 0x93c0e74d6b87c6 0x34a26b7c29f1adb)) (q (w 0x542278063027e 0x34a26b8c07b0032 0x35c424385511ac2 0x359c03d862f002a) (w 0x18be1b18cb10022 0x35bc1f184331ad1 0x18bc1b18cb10022 0xd8c65880111ace))) (q (q (w 0x18be0538d6086c7 0x35a62c487131aa1 0xb4c4e14d6f8782 0x3c3f384529ae3) (w 0x22da3f3c58f0026 0x1fd26b9c90d062a 0x356c2274d75801e 0x18bc2c484c9085a)) (q (w 0x35be6b78d2902fe 0x35ba6bbc33f05f5 0x10ac2344d6f8e26 0x17d42fb86d29af3) (w 0x34a431785509af7 0x35be6b78d509afb 0x21f26bfc31b1121 0x10b403c486990d2))))) (q (q (q (q (w 0x1b4c3204d81940a 0x36046b44d838e66 0x35bc1b18d29027a 0x254e4a987e89ad3) (w 0x1f7a4edc2d313b5 0x324055401f803e 0x35be67682fe8fbf 0x2e426c2cadf1121)) (q (w 0x13c46194b918802 0x36042c44d87801e 0xa8c32c4d89926e 0x1f9e1e087e69b17) (w 0x362c3f388090b11 0xbba3f3c3c11a7e 0x2026453889105a6 0x356a6c5cd671ad1))) (q (q (w 0x16242c58afb0c5e 0x2b5656a86589b1b 0x1f9c65887131b19 0x32fa6c7c3631ad2) (w 0x2bec2c7813f00c2 0x364e22487849b23 0x1f9c6588d8f1b22 0x2b526c7c3631ad2)) (q (w 0x2d8427c862f1ab6 0x32c46c68d8f001e 0x362c1b18d690fce 0xa8c48980768fcf) (w 0x18ec31a869e9227 0x1c5427c8d1295ab 0x30cc2c489130cb2 0x35a41b183c11a7e)))) (q (q (q (w 0x1c4432d49138fce 0x35a43f38ceb049a 0xd8c61d89370f0a 0x34d25b0c7e71ad2) (w 0x32c45b08d8b0baa 0x163c1b3865e9a27 0x35a41b18d9315f6 0x1f9c5b08d8b1b0e)) (q (w 0xd8e68989131962 0x234a3f3cc2105fd 0x1b945044913938e 0x4c0088d7496c3) (w 0x344e03f83ea9963 0x21fa69fcced05f5 0x1da43fc38106f6 0x39442a4d69839e))) (q (q (w 0x344e03e8d129aeb 0x1f326c5c317114d 0x16424f3cc8913ce 0x1a1432d4d8f86ce) (w 0x1b943214d91849a 0x175434c8a709b27 0x365631e844e94e3 0x365e1f185d50025)) (q (w 0x1bd231dc63b089d 0x23d444e8d9990fe 0xaf438386d29b37 0x162409f800f0d26) (w 0x13342c7891f001a 0x2bec227864500c6 0x2d94472400d8dca 0x28566088a15119e))))))))) (q (q (q (q (q (q (q (q (w 0x16246c6807d1409 0x28526cecc8d16cb 0x175c6be88f50866 0x353a50ac6e51b3a) (w 0x3c09f4d4f8b9a 0x17542eb8cb09afb 0x368615f86d29b3f 0x1c846ce8d9f0d26)) (q (w 0x12146a78433142a 0x28564de800d090e 0x180a6cfcafb0b11 0x35426d1c487090a) (w 0x6043174a15942a 0x369e69485511b4b 0xbfa64ac2d11929 0x2b2403a4da98c5e))) (q (q (w 0x363457980a71b57 0xa4464e4dad8b16 0x15446d687070da6 0x196432d84ad0782) (w 0x12142438a150d0a 0x95a64ec00d0c7a 0x175c15f865b0022 0x1c8438b8b2d0da6)) (q (w 0x24840068485193a 0x3650a868506c6 0x2b9441f887f140d 0x32760078ae7197a) (w 0x1ffc6d7c015197d 0x1942c48db18b1e 0x36ce22983c100c6 0x2bec32286830cb1)))) (q (q (q (w 0x16246d2858e9b6b 0x95c06580769b6f 0x32746444db980ce 0x36d431886e69b77) (w 0x19a006c00d142a 0x36ae09781391b56 0x1942648db11b3d 0x346ca863d00c6)) (q (w 0x1fac369400d942a 0x36560c280aa942b 0x30526dec2510cb5 0x175c3174dbf8356) (w 0x2d965b28d290aa2 0x28126c9c00d1b25 0x364c6a84dc189e6 0xb431c87f69b27))) (q (q (w 0x121c5274dc38866 0xbfa527cdc316ca 0x22125b2c2fb044e 0x79c17c488595be) (w 0x364c5278d509b87 0x350c4724a4f801a 0x18644d086d9119e 0x16242e68d439a76)) (q (w 0x32fa6c9c4330782 0x19432f8af504a2 0x371653984530782 0x11342a886211b59) (w 0x191c32184871b8a 0x187a6e3ca4f001a 0x19a6e4c31710d2 0x35431087f11592))))) (q (q (q (q (w 0x1b946e48551019a 0x371422684331b8e 0x343238643090e 0x6046be4dc7949e) (w 0x19642c780630d2e 0x29cc57d844f1b3e 0x1bd447a4dc98c72 0x9ec6e6c3731b97)) (q (w 0x1d40f081cf043e 0x36b457980a70cae 0x323422685511b1a 0x37240068641090e) (w 0x293c2c585891b8e 0x323656f8886843f 0x4e403a4dcf913a 0x1a6c123865a9ba3))) (q (q (w 0x45c1a081b89ba7 0x7840e74bfd97fa 0x18c0328db09bab 0x1da6d8c4530782) (w 0x31e434d8dd79b7a 0x374c63c4dd98196 0x11342a88dd900ce 0x29c410f85d71b62)) (q (w 0x1904243847f090a 0x345278dc71b92 0x293c6e38dc90dce 0x18140bb8d8c843f) (w 0x162c24384850782 0x11fe2e68d9f0b12 0x36c62c48d8d0781 0x196c1238db90aa1)))) (q (q (q (w 0x34546dcc6971b7a 0x37243238487089a 0x36c42e5800d1b8a 0x36c6527821f08fe) (w 0x371e32c829d0cbd 0x87c23f8db111ed 0x121c2428b469b63 0x36c42e78d9f0b16)) (q (w 0xcec17e421f843e 0x37662d388e29b63 0x10cc6edc6e50ff5 0x377e38386fa9bbb) (w 0x177a6f0c34b0fb5 0x37146c68de38dca 0xea6e2ca4f14e6 0x1c1c39a40a5814a))) (q (q (w 0x113437d8d8d1aaa 0x346e286411b66 0x219a6aaca4f043e 0x4fa6d9c8d516c6) (w 0x18c032858f1b5e 0x36be52784530782 0x20fc5728a0715cd 0x37246dc800f197a)) (q (w 0x12b41dc85cb06e6 0x1bec2fb85511b6e 0x1c0c5278d551b1a 0x20226dcc21f1b5e) (w 0x330c63e822d0626 0x9d41358db90c86 0x19c1dc848b04e2 0x36dc0af84ad15f6)))))) (q (q (q (q (q (w 0x17dc2e58551015a 0x1c0c37d8d8d06e6 0x293c6aa847f1b5e 0x36b223fc21f001a) (w 0x281425685d70e0a 0x121c2a886fb00fa 0x11fc57a83c115f6 0x2d1c2c5448b843e)) (q (w 0x1bec24587350b9e 0x1c0c1da8487090a 0x2bd450284ad15f6 0x87c006847f00fa) (w 0x151c0a88542801b 0x11fe1e488b4843f 0x1c5a245cd0f03bd 0x20265028dc10baa))) (q (q (w 0x104420a83411459 0x1c3e3878588949f 0x95a421ca911085 0x2a46030813300ee) (w 0x2fd25a3c0c91add 0x5645344bf582be 0x1f964a887e494d3 0x1c5a4a8c97918ed)) (q (w 0x374c0334d0f8d0a 0x19a6aac00f0266 0xa1c1214dad825e 0x2172143c35d06b2) (w 0xd1c116435d939a 0x17545024daf8092 0x1a7a6dcc58b0b1e 0x31f632d8c7d1ad2)))) (q (q (q (w 0x35a625985cb0b11 0x22ea1e1c2710785 0x31f26e2c891065a 0xadc13d4c7d84a2) (w 0x2f126f2c2471b93 0x3442a84bc58966 0x37a629488d49bcf 0x22ea0bec17d0b19)) (q (w 0x229c4858deb92f2 0x5f60c2817c9bdb 0x229444d85a7112d 0x37c64c388a69bdf) (w 0xbe26f9c0ad05fd 0x37de6768df58676 0x101e17e840705fd 0x23f44728bcb119d))) (q (q (w 0x37ee2b38c2c9bf3 0x21fc43e898d1125 0x376447a487f8dee 0x22c26fec8cd1bb3) (w 0x1f644434dff8792 0x32700c8731162 0x1f43174e038dc2 0x38166db8d29140a)) (q (w 0x5ea701ce0311ed 0x36dc2a84e078dd6 0x177603f85dc9c13 0x3600686e31c05) (w 0x34ca375c6eb0df5 0x2cec61e4e038d0a 0x35b40084c3d873a 0x382e2e685889adb))))) (q (q (q (q (w 0x163609d85cf0b19 0x1e02706cc2508dd 0x38343fb4e0f9822 0x341e087f79866) (w 0xa4c3694e118866 0x384e0088d6d102a 0xf0470ac6210cb1 0x93c31082a49c2f)) (q (w 0x1fd470cc01103fa 0x6d43988da30b96 0x6d631c86310866 0xda461981cb1879) (w 0x1dc12c4731873a 0x6d41ce83690e62 0x30cc2c68e171b26 0x343cd83630782))) (q (q (w 0x3844229806500c6 0x1cec3cf41b5805a 0x350a229c7cd0f42 0x10cc0da8453184a) (w 0x341e08c330f36 0x114e2d388ce836b 0xb40da86350fed 0xb600683c10866)) (q (w 0x6d62e585f71c25 0x18d617f810f05f1 0x19c1b4824908dd 0x1904398c44d1842) (w 0x30f606680d50fef 0x364e06680d50e61 0xbd41164e118aa2 0x93c0fb82bd06d2)))) (q (q (q (w 0x11bc709c1e30022 0x1246cf8af50b96 0x30f47088afb0c8a 0x30f62a880cd185a) (w 0xda412682490fe9 0x10cc2268c2100ce 0x38462a880cd01aa 0x385e0f181f91ad9)) (q (w 0x34e44d086590f01 0x385c3b887a10036 0x191c6cf8af50b96 0x3342198e1115f6) (w 0xb43cd8c3d0aa2 0x5ea69cc363001a 0x386400886c7057e 0x394682417b8b96))) (q (q (w 0x1dc43b580831c23 0x2bd4266817b0f1a 0x18cc57d844f1b3e 0xd8c61e8d390c62) (w 0x3540568c2d001a 0x5ee0168551019a 0xda4124824d1c1d 0x360a3b5cc2100ce)) (q (w 0x37343b382f90452 0x78c709891f09f2 0x191457a84cd0fee 0x163c516844d0092) (w 0x5ec3b584c90b12 0x30b42a880d5019a 0xb421983630f36 0x380c3f84229801a))))))) (q (q (q (q (q (q (w 0x16241148c110f02 0x1fdc3b580650992 0x35400683630866 0x5ec0168551019a) (w 0x4ec03c8cb08453 0xdac124824d048a 0x1134610806706d2 0x30946ed44f98866)) (q (w 0x1dac03c8de28ed7 0x367c57d8af50866 0x3411480cd09f2 0x154406a817b06c6) (w 0x384443a417b805a 0x1b9a114c8c310be 0x5ec2438afb1c16 0x191c70b878489f3))) (q (q (w 0x1bd46a288fc8ed7 0x93c0e8836906e6 0x6d62e58011036a 0x1f6c17f839d0695) (w 0x18cc6da81b503d2 0x172c27c85cd0ed6 0x1e6c1b184331bf6 0x19457d8af51866)) (q (w 0x152c6cf844f099a 0xb40bd8487001a 0x19146368576836b 0x13e67068a0913da) (w 0x1dae57a8a731bc5 0x191a3b8c39d18b1 0x78c636478d9a7a 0x177c03f87710f1a)))) (q (q (q (w 0x1e6c37285770c42 0x26ac1b4478d95ea 0x1dc3d082590fb7 0x6d427c876b0f1a) (w 0x367c6198065099a 0x121c2a58afb089e 0xb41b1843302f6 0x381a0bdc00d0f36)) (q (w 0x441278369073a 0x2bd426685cb08de 0x1cc457d844f1b3e 0x3541b18dfb001a) (w 0x5ec2b28551019a 0x6d60bd86e3005a 0x364c57d86e11a99 0x3401683630aa2))) (q (q (w 0x1b843f8817b0866 0x5ec1b18d931b3e 0x154406681b5001a 0x1bb40bd86e3005a) (w 0x9541b8402d82f6 0x19c1cf8cd082f7 0x113e3968a78836b 0x13e63b68a1f0105)) (q (w 0x73a10cc2190549 0x7f400845658492 0x30cc3c241fd9ada 0x13e649b84f88ddb) (w 0x19c2a8815f06d5 0x13241e08587049a 0x13e431086ed0cb6 0xd8c2198647090e))))) (q (q (q (q (w 0x3774372800d005a 0x18e457d8e1489f3 0x1c0a27ccddd09f2 0x18cc6da46218756) (w 0x4ec1b846478c62 0x13e412a80110e63 0x37745398be10c8e 0x19a27cc00d06c6)) (q (w 0x16242c584c9026a 0x1dae619846e8c8f 0x13e43c6ca0913d5 0x1a4c3908da08fef) (w 0x29e60fb82a493db 0x11bc41088150021 0xd8c1b4893704ea 0x4ec2c484b309f2))) (q (q (w 0x34675824d0b16 0x2e9c6c34c3d8fee 0x197a668c5d7027a 0x361a69cc58f06ca) (w 0x19c0af846f1b2a 0x5ec1b8824d04a6 0xdaa69ecd390b0e 0x161c0bd4d4d8b0e)) (q (w 0x353461e4d83984a 0x360c3b58363001a 0xd8c00687f7187a 0x132469e476b89f2) (w 0xd8c61e876b1a72 0x13e63fb84f9001a 0x13e46a68c331731 0x1dae1b1800d1462)))) (q (q (q (w 0x33aa3fbcad515f5 0x341b1876b14c2 0x15440af8b4a8ed7 0xf0457d8cdf090e) (w 0x3401684c90b0e 0x1dac0068d3906c6 0x196a016c4f90dd6 0xd8e25980770fee)) (q (w 0x341b181fd18f9 0x1b84264863b0966 0x33ac09d836504ea 0xb449b85890b16) (w 0x3627c800d0ed6 0x3427c86e11aa1 0x2f146e38012801b 0x9141b4402d95ea))) (q (q (w 0x10b40168d5086c7 0x75430e44f9801a 0xc84192886a8c77 0xe7c1228dc88dd7) (w 0x1fde372878c8ed7 0x34216802d09f2 0x220c0ed886c801b 0x1ce417089c289f3)) (q (w 0x216a5ccc75115ab 0x1b243044c3d939a 0x36a263ec27b19de 0xafc20a4d3997f2) (w 0x233c5ec885e9a7b 0x2f6646188751112 0x4a229c45311c9 0x234a6a6c5cb0b9e)))))) (q (q (q (q (q (w 0x244a6c1c8a5138a 0x2dfc20849138de6 0x7dc6ea4b7f882a 0x365613882a49b27) (w 0x1c5a597cb2f00cd 0x4ec2c84da18d26 0x9d41e24da98026 0x36d65968066878b)) (q (w 0xdac1b7829b04b1 0x376e25780129b93 0x15da257c4af00f1 0x37762a6855501a6) (w 0x2dd2522cd671489 0x3c5724b758d12 0x33ce19e8cf295cb 0x378e304848d0c0d))) (q (q (w 0x28e61cf8a390ac9 0x2ffe2aa8bff0a99 0x162409a84a900cd 0x30e43254e078b16) (w 0x382e34886d29873 0xa92257c4af123d 0x24da48fc693057e 0x169c45f4e0d9b0e)) (q (w 0xd2245ec8c5117a 0xd262088415035a 0x217245fc39f19e9 0x5ac07d4cf59bf6) (w 0x3542aa4e0f82e6 0x384e02188669c23 0x162a488c56b1221 0x3342aa4e158b9e)))) (q (q (q (w 0x386625480769c2f 0x162270dc51f00cd 0x246c4584c999932 0x387e47a8e1d910e) (w 0x2652710c7a90889 0x388e2a685550ad6 0x38960bb81550119 0x1bda595c7271655)) (q (w 0x31aa713c5b11702 0x2b1448a4e2984d2 0x1532562c92f0732 0xe4c61f4e2b8ac6) (w 0x38b625684d2987f 0x38b2717c7271895 0x9340334e318cca 0x19c0d88de29c67))) (q (q (w 0x38d43338b2c9c6b 0x17ca71ac5210e5a 0x347184e378296 0x4d47194e318cca) (w 0x38e61b58e3386d2 0x38cc48e4e3b9842 0x29946da4e3399da 0xe162d883849b6b)) (q (w 0x134a71ec3b90e05 0x198c71fc4ad0a3a 0x390e0078ae69c83 0x3582722c24d0cb5) (w 0x30ec70b85551b56 0x21c1fa4d618b16 0x11342694e47810a 0x392633284ad0a3a))))) (q (q (q (q (w 0x84a725ccdf1c71 0x3546ad4e4d8062 0x64c2f74d5b9c22 0x1112287c9150a1e) (w 0x12b466f45ef9616 0x39466128a311c9f 0x24bc26c87bb0a1d 0xee437f450f8bd6)) (q (w 0x9340f3827a8f77 0x19a729c3a50586 0x169c3cf4caf995e 0xcec63b479f8f9a) (w 0x9c01e895b045a 0x3956040807500f2 0x255272bc0a705fd 0x234a72cc72d0356))) (q (q (w 0x1f5272dc8c50f8e 0x11423c4e5d896a 0x784125827a808b 0x397e396895483c3) (w 0x351a730c6891b79 0x646854e6383c6 0x2f2473080109a17 0x238c2d388cc9cc3)) (q (w 0x18240aa858a9ccb 0x23d473286f29ccf 0x39a657d85549ccb 0x351a735c0790971) (w 0xe946e14e6d83ce 0x394e3338e529cdf 0x2992296c4410a59 0x38c2738c6bb1cce)))) (q (q (q (w 0x33b42084e318a3e 0x39ce163833b0e5a 0x1b6421e4e759c62 0x13744fc4e779366) (w 0xb0c6bd4e7989ca 0x35453280671ac2 0x1bd26b0c54d0aaa 0xfc273dc61b04ca)) (q (w 0x2f273ec375065a 0x33743804e7f8336 0x1163a680449d03 0x75429689a90dbd) (w 0x79c116452d85a6 0x5406c474d8676 0x2ae655c86de9353 0x232741c0131089))) (q (q (w 0x378c30181770ada 0x34a42aa4e858a42 0x1bec4b48a0302b2 0x19a501c6ff1896) (w 0x39644b581b10e9a 0xb1c7188e751cbe 0xafc34485fa9cb3 0x39d614d836a8bf7)) (q (w 0x306e3cd86b91835 0x3a1e37f86b90e05 0x30b2744c92505f1 0xebc6e14e8b8ad6) (w 0x10640d689689d1b 0x310a747c7290e02 0x2bb432e4e918716 0x774296465d8da6)))))))) (q (q (q (q (q (q (q (w 0x3764379452d9296 0x9540e74e93919a 0x16d63e185b49d2b 0x7dc68b47c380be) (w 0x3a5e6e180669a2f 0x77a74cc2e70c39 0xe343a081c30eb6 0x3a6e37a8c410dbe)) (q (w 0x301637a82e51809 0x248a3eac7d519d5 0x3a763818d77019e 0xcfc06781af14d9) (w 0x12a42364e9f8ada 0x29ac6574ea1894a 0x248c3814a6b826a 0x3a9636e85449d47))) (q (q (w 0x2b32753c56b0a99 0x110c493805f0b6a 0x16d630d861903ba 0x1552754c9330dfd) (w 0x13442658eab9b6e 0x1bfc37d83a90772 0x3abe52f83b69d5b 0x26e2758c0b3124d)) (q (w 0x35442a64eb381a2 0x36ac1b383e69d6b 0x196c25a8eb78b16 0x3ae638b8cbb1ace) (w 0x3aee38f86850b9a 0x191417c822b1cb1 0xf746768e3517ee 0x2f246b3865b1d76)))) (q (q (q (w 0x1c7c71887171ce2 0x8ae37386850b9a 0x35ac009800f0f99 0x1c6460c4e3587ca) (w 0x380c1268d309cb3 0x11ba738c6e70d0a 0x196412a8e0d096a 0x38ec6578ba707ca)) (q (w 0x39c40318061026a 0x3ada738c6e70d0a 0x256c3e24eb78e26 0x175c2c540818102) (w 0x2024adce57001e 0x256c040c7a10f3e 0x374c1358269096a 0x39645e4865b0cb2))) (q (q (w 0x19c5648e710456 0x1a1400686451c7e 0x1e7c72a4e578dce 0x9ac25a895b0f42) (w 0x2f2432d86591ba6 0x1a1456481e70586 0x395c72ace031cb2 0x395e738822b0dce)) (q (w 0x2ac06d89d11199 0x3af62c585b91d77 0x39842eb8dab0b15 0x2a4475e80809d7f) (w 0x196c75f80810192 0x395c03180611a16 0x1b9c72c86851ce2 0x12b43874e578456))))) (q (q (q (q (w 0x2112719c3dd1c66 0x4c007879f0be6 0x62c0d383df1912 0x39c619e84190822) (w 0x9a44ad80d91add 0x33b4342865b1ba6 0x145c5648e7100ce 0x36d403384fd0d92)) (q (w 0x1c841158e590d0a 0x191471f8ced0dce 0x1da364ce57001a 0x7a432d8257168e) (w 0x38cc0308d0b0d0a 0x343228e3f0d92 0x1c5a364c6e71cae 0x2d1e1f0895b8bae))) (q (q (w 0xb3a6dace331ca9 0x1b4c6da80631242 0x3984364863d058e 0x1a1472b8721168e) (w 0xd2a364c22b0dce 0x31ac15882ff019e 0x199c53283a7195e 0x1bcc47a4db58cca)) (q (w 0x39564bc88b09c67 0x395e47a8e331bde 0x175c38982a50021 0x36d472b4e718b16) (w 0x1b9c72c822b0d92 0x3af63898cea9b6b 0x33c6bb4ebf9c76 0x36dc25a80809d83)))) (q (q (q (w 0x39c25b2cb650192 0x36dc0ab82230caa 0x29c40f182ff0562 0xdcc5b2801908d6) (w 0x18f475f88f50dea 0x299435d86bd1b6a 0x1a1436486650cce 0x8ae3738e590456)) (q (w 0x162a235c3dd1c75 0x35bc0ab8bf50e26 0x247e1ef891e94e3 0x31ac33084b30022) (w 0x2d1c5388c4f03d2 0x56c17d4a718d0a 0xec4538833b12aa 0x299433386650456))) (q (q (w 0x1b9c36486b90d7a 0x196c1348cd68457 0x1b9c11586851606 0x29c66ad80668d93) (w 0xf7c65e82d91811 0x106420a8313078e 0xb1459681b70a2e 0x1c845a38ced08d6)) (q (w 0x244453880610d92 0x1a143228e491c56 0x11ae006822b0dce 0x19c7298d611bb9) (w 0x19470146c98d0a 0x3437386c914e3 0x342358e110c7a 0x3b042bb446b8456)))))) (q (q (q (q (q (w 0x163c2c481590b9a 0x356c2a88afb0c8a 0x11ac53280d51c22 0x1b9a115c6e70456) (w 0x148450a446b9b22 0x3272364c6850e3e 0x23d461d858b1b56 0x91c34287071792)) (q (w 0x2b240f5806519de 0x1b9c23583bf0d0a 0x3adc4ad8c9c942b 0x196c6e988f5096a) (w 0x1a14032870f1792 0x1b9c2358a1512b7 0x330c13589c0942b 0x1b9c50a80610d0a))) (q (q (w 0x21143cf8aac9383 0x334438386d31912 0xb242dc85d70b9a 0x2dd42c584b504aa) (w 0x1a143878bc90cb6 0x27043738e03026a 0x390474042c98456 0x3437382c90e32)) (q (w 0x21fc47a42c98c8a 0x21fc7008dee90ff 0x1c7c2908e66942b 0x38fc0338a150b9a) (w 0xb24322800d0dce 0x1b9c4de822b1382 0x12b41d08e388593 0xf7423586591c06)))) (q (q (q (w 0x279a1d0c6e70d0a 0x32f441f8845001e 0x145c3878dd3096a 0x2d1c7308b2d0d92) (w 0x3aea235c6850e42 0xafc03b85b917ea 0x32e412b8a910e2e 0x1a145a38e610cb6)) (q (w 0x11ac3908e031a16 0x191416483a11312 0x2632164c22b0dce 0x3c6448c770f3e) (w 0x26343e2446b907e 0x4c644879f0eda 0x33ac2ea85d719a2 0x1c24410865b04a6))) (q (q (w 0x1b26342871f1b22 0x11aa387cd911d79 0x175c2e68b750026 0x1c3c41087170baa) (w 0x8ac37386850d92 0x1962235c6e7137a 0x1c5c2ea85cd15c6 0x1c8416383dd0da6)) (q (w 0x18f4373868508d6 0x3984040446b8592 0x12d42c58dab1aaa 0x1a145e48659095a) (w 0xb625a802c8d93 0x1c6438f87070d91 0x3ada364c46b0dce 0x38c475c470f896a))))) (q (q (q (q (w 0x1b9c34286c90b9a 0x359c256870e8edb 0x1a1438b8cbb0cb6 0x91c0318e028e1f) (w 0xaf4369865d059e 0x39840168081001e 0x1db438785d50bae 0x1b2423582c90c7a)) (q (w 0x1b9c4de86e70d0a 0x32241c08afc8103 0xf7c652865b197a 0x257c38b8c95078e) (w 0x1a143908b470b9a 0x32ec5e48ae28cbb 0x29c2364c6850e2e 0x1754167476d80c6))) (q (q (w 0x312c32e46c98d92 0xb1c369876d0d92 0x18f423580810e42 0x8ac37386850592) (w 0xb267228cea8103 0xb4237446b8d0a 0x11ac2eb8e6119a2 0x18bc2aa446b8dce)) (q (w 0x162c3e2cdab0cbb 0x3437386851876 0x21160408e4908d6 0x6ea4afc24719dd) (w 0x32c2a781610ad6 0x257c03389c18266 0xb46dd8e4900ee 0x17542eb8e6103d6)))) (q (q (q (w 0x204006863d108a 0x8ac23583bf0e3e 0x1f120f5c6e70e32 0x1a1461d858b1c5a) (w 0x1b14040800d0dce 0x91c10c47c588d6 0x155210cc6c712be 0x1dc10c80670196)) (q (w 0x39840168e2d18f2 0x1f142ea85d70e1a 0x11ac1df81eb0c8a 0x1b9c34287190d8a) (w 0x7ae040800d0456 0x31e210cc6e70e1e 0x191416786d3057a 0x256c4e08e0288d7))) (q (q (w 0x39841df802d00ee 0x34235863d1b76 0x17342ea876d0d0a 0x2040f582190bae) (w 0x11ba10cc6e70456 0xb242eb8cd11cc2 0x7ac5018219005a 0x7ae04086e70d0a)) (q (w 0x1b4a10cc65d0b15 0x1a1432286c9058e 0x2b9a164c6e70e42 0x3c65e883f150e) (w 0x27b4246854c877f 0x11ac1df8c8888d7 0x8642e682c90c7a 0x34115876d1242))))))) (q (q (q (q (q (q (w 0x1c845a380811312 0xe84373868503d6 0x363410c408183d6 0x21f448d889283d7) (w 0x8ac6cd42c99b32 0x31da1d0c0810cc6 0x208403b43bf98ce 0xefc644446b87c6)) (q (w 0x334425a846b077f 0x33ac490858f0bae 0x1a1433386630456 0x29941d081350dce) (w 0x2b7c64443a18102 0xf7c4908cbd194a 0x20fa246cb470e2e 0x105a32eccbd15be))) (q (q (w 0x15dc32281ad0682 0x2fd42aa8551090e 0x197632e8c888d8b 0x88c2c786550549) (w 0x104420a834902aa 0x175432e83df1b9a 0xd263738b47091a 0x392a246c1b10c11)) (q (w 0x19941d0834907ba 0x1ae435e866314ca 0x1b9c342822b0102 0xdd41968c608103) (w 0x22e4452888f0457 0x36646f742c98592 0x18f446243498de6 0x1f644d3852d10f2)))) (q (q (q (w 0x223c47588fd11a6 0x20d442688b9114a 0x282416483491016 0x1ae4006871f0102) (w 0x2f8a1a4c6e70e32 0x239442f83a18336 0x2064629852d9166 0x15dc31e834b11ea)) (q (w 0x15542a680ad01a6 0x1ae4006871f0102 0xd261a486e70e32 0x25e4455873b115d) (w 0xd246c186f31bde 0x1b9c38c871f1412 0x395444e43498102 0x3a12363c8f50d7b))) (q (q (w 0x17346f1858b02aa 0x1b4e6ed84b88d93 0x1c3664a89c31199 0x3a1a387c69318f1) (w 0x282438689bd19c2 0xd243638a030102 0xe8443243498dce 0x37e2386c8b911d6)) (q (w 0x1db646788c30882 0x387a3e2c6f31cb5 0x23f2405c6e70e32 0xc2436f445388a6) (w 0x304422088cc8613 0x1db4422c7c5117a 0x1c7c040880b1bba 0x1b9c38c86b9001a))))) (q (q (q (q (w 0x1d6472388408d73 0x9041b48791078e 0x194411c81c10512 0xd3464c85890932) (w 0x26ec132815306e6 0x131437586f30dea 0x1db660886f3004a 0x1b9c38c88f50c7a)) (q (w 0x20450486b911de 0x5c25c46b98692 0x19345ca86509017 0xda43a882390f66) (w 0x13141b9815304ca 0x304437a89bb004a 0x1c1c35c48418de6 0xb4462146b98dce))) (q (q (w 0xd2466c8e1e909b 0x20447748bd8dce 0x256e056870c91fb 0x256a4afc9eb1bb9) (w 0xd2c40c855518a6 0x257c31e89eb1222 0x280c45e80811412 0x31f24adc8fd0d72)) (q (w 0x3084033836703ce 0x1aec35a84c70e2e 0x4d4322808d0c12 0x305c6fd85890276) (w 0x1b9c4ad85cd0b16 0x1aee45e86b90692 0x23bc1a48cd91089 0x211604086e70d76)))) (q (q (q (w 0x282466c876d11e9 0x18f437383490102 0x1e7a3b6c8fd108a 0xf8c6cb8d6b1c1a) (w 0x17542bc86f31082 0x16e442188f50bae 0x20450488fd0eda 0xd2445e8c1b0d76)) (q (w 0x14f474d476d8dce 0x9940a983950b66 0x30446098845898a 0x211c47a86f51376) (w 0x15e4103863d0f8a 0xb8c1a680811412 0xd2445e8c1b0d76 0xd2647e876d0bc2))) (q (q (w 0x1ae41a486c90c89 0x8621a4c6e70eda 0x326433d86b9968e 0xf7c3628b7e8d77) (w 0x1aec2ea85d70cba 0xb1c47e86f506e6 0x280c0408a0913d6 0x23d437383490e42)) (q (w 0x1b9c1a487211406 0x1b2642088f48cbb 0x211c6ee865d07ba 0x28242bc863d13d6) (w 0xd243908a030102 0x155232ec8fd0dce 0x104420a8817020e 0x1c841ef82bf0d8a)))))) (q (q (q (q (q (w 0x175c63c86c58dce 0x1bd435d83730baa 0x20450489eb11fa 0x23d437383490e42) (w 0x1b9c1a487211406 0x326433d87168edb 0xe40ed83948f8b 0x361c009801115ce)) (q (w 0x1f142ea85d70d8a 0x13140a9837304ca 0x304437986f51826 0xd3439083ed1376) (w 0x27ac47a86e707ba 0x1c8450180811412 0x1b9c3b6865d11fa 0x1c8435d465d8692))) (q (q (w 0x1a4438746bb8dce 0x1b161ee813b0e2e 0x305c2c48afb0d76 0x1c8432e85cd0b16) (w 0x197647e86e70692 0x360a35dc2df1731 0x204387ca091d26 0x1db61a489890cba)) (q (w 0x1b223e2c7210f89 0x23bc3e285b91086 0xf740408a090af2 0x26241a486e70eda) (w 0x271444f476d8692 0xf7c36948bd919e 0x14645a387170b12 0x1c8422786b50a3e)))) (q (q (q (w 0x270c27c46b58b9a 0x378c1ff82f9192a 0x26ec37a81d106e6 0x17343e288f50b9a) (w 0x22f435a863d0e42 0x1db432e80811412 0x23ba27cc6e70692 0x262427c83dd0f8a)) (q (w 0xd24040876d0b9a 0x26f2040c8f30dce 0x12cc3ea43498cc6 0x19762198b0c89f3) (w 0x162c2aa817f0c5d 0x20fc1c08cbc8d6b 0x5dc0aa8d7c8703 0x1db62c586090da7))) (q (q (w 0x15da3e2c93700e9 0x1f562a6855501a2 0x23f634983df0e2d 0x162c2b1862f0a9d) (w 0x3403e821892b7 0x26f60408a7b0ce2 0x1c3e4de8a7b0e1d 0x1c3c4dec7230d8d)) (q (w 0xf8463c470f8dce 0x103a4e0c73707be 0x375416082790446 0x1d40338dab0496) (w 0x5dc09c812f095a 0x7ac61d858b15ea 0xb0420749e78e0a 0x1cdc4e089e6942b))))) (q (q (q (q (w 0x1b9c04086430e1e 0x27060768c748e1f 0x5dc30284851c55 0x1c3c2b1858b03d6) (w 0xbe2242c0810c82 0x265419d840f044a 0x15542a681770ad6 0xf8437a83730b16)) (q (w 0x190432186e703d6 0x1cdc2428671001a 0x3471588f50102 0x20432084850ce2) (w 0x1c3e6ab89a2890b 0x3a324f3c33b05f5 0x3a4a538caf30676 0xcec69f4485890a))) (q (q (w 0x121624288f4955b 0x2b8e19d81e30601 0x4624a8c9511979 0x1af2573c1790306) (w 0x1b9c2428afd8e46 0x12cc3f1448591ea 0x2c3603e81ea9607 0x121438b8cad03d5)) (q (w 0x88c20b4b2d8dce 0x1d403382c11baa 0x4bc0bb84ad0cae 0x30ec2c585890272) (w 0x1c4424286430d7a 0x1b9c0408b2d03d6 0x1a7403d81ea8447 0x2045868b2d0446)))) (q (q (q (w 0x256a111c8f51d26 0x162c6d18de302ee 0x1b7c56f8d5292b7 0x18bc17d8c95110e) (w 0xdcc6f1858b07fe 0x2484504895b0dea 0x88c03e807f07ce 0x121438b80810c82)) (q (w 0x2d1c64143e78dce 0x121438b83e70d7a 0x13cc2c443e78dce 0x282461c88bc961b) (w 0x31e40d58de2917b 0x256c35e88bd0d36 0x88c1f38b0d0cf6 0x1b9c0408641090a))) (q (q (w 0x355403b422391ea 0x32cc2c443e79b7a 0x22f634c8a76890b 0x256e03e807b0d39) (w 0x4453bc1f71ab9 0x195409781331716 0x16242568e3d1246 0x2cb62c58c3b1242)) (q (w 0x227235dc43b0d75 0x276c4584b659bfe 0x2d942c5811d110e 0x1b9c1118b2d113a) (w 0x2dd62628618965b 0x2cb4545c71d1515 0x1e3a596c2230dce 0xfc41f9827f02ca)))))))))) (q (q (q (q (q (q (w 0x9fe5b2835882cb 0x190a3c7c71b1439 0x220a596c081165a 0x325413f4b659386) (w 0x270c455427f913a 0x9fc44e8b6506ea 0x1c7408e8e23192a 0x1b9c6ce8a1d0b16)) (q (w 0x2cb450486410446 0xe8442a427f8102 0x334a5b2c89b1126 0x2dfe47188b10742) (w 0x2dfa5cacaeb10c1 0x3a2c0bb80ad19ce 0x81c29d81eb0aaa 0x162c6ce82e308e2))) (q (q (w 0x28244e288cc83d7 0xc844594b99913a 0x318c0f58b989793 0x190411186e704fe) (w 0x7ae0408643165a 0x7aa13fc93510bd 0x7ae37382230f1e 0x162a111c0bb1d61)) (q (w 0x23ca320cc3b1ba2 0xc8c18741eb83d6 0x256c5a3432381ca 0x302628f8cec965b) (w 0xf260dc6b50e2d 0x1b8447b4c398392 0x16220f5c1eb189f 0x11044634c61895a)))) (q (q (q (w 0xa7c1024c6791aa 0x23d456f889c98d7 0x11b42484c75910e 0x29c0ab80d898fb) (w 0xb6418f893481b3 0x2fdc32f4c838792 0x15bc1a14c999b8e 0x26c629a89b08687)) (q (w 0x19d264ec773024d 0x320c45d4ca58996 0x2f42656c8a710ce 0x282436f4bd188ae) (w 0x33460c985ec9977 0x216042808707ed 0x9844cc85e70d55 0x32061a08c80810f))) (q (q (w 0x3442216c42d17f5 0x12fc5c947158e2a 0x2fee03f8cb49727 0x1e3a65ac2e31ae5) (w 0x1c8447e4cd38b9a 0x2a4609a8a9091fb 0x11aa3a6c2c10e99 0xcb45d6446b8d36)) (q (w 0x324e1688c92975b 0x17ea59ec2d31679 0x369c2a645fb8bfa 0x2db60118b6c8bfb) (w 0x35523e9cc130fa5 0x304c51148bd917a 0x2ff62b58bfc9447 0x2c72535ca6b00cd))))) (q (q (q (q (w 0x6645bc40898112 0x2b167238ac4963b 0x33125bccc131951 0x4e445e4ca98762) (w 0x22f60258bfc8273 0x15125fec0231809 0x16a42a24c058176 0x313c4794cc58176)) (q (w 0x33be26782ca99c3 0x31c417781d51535 0x443e64315862a 0x219a3e6c00f0026) (w 0x35c444e4a9b939a 0x2443674c71919a 0x4cc0b040918daa 0x344656f88f49a17))) (q (q (w 0x12864a189a70941 0x34fe0cd81990179 0x354e6068e7f0bd9 0x8dc11982930409) (w 0x33b47188a4a8467 0xafc34485fb0832 0x12d412a80748527 0x355e16889c29aab)) (q (w 0x117a6adc22305d9 0xf8c71a4d5d89c6 0x11ac25a86609ac3 0x36a2235c69b04a6) (w 0xf9463b4d67896a 0x359c3e24d7187c6 0x4ec0bd807b0bae 0x11ac09e8ba68f8b)))) (q (q (q (w 0x1f161f287c488d7 0x17b25d3c2ab0d49 0x75c1094d73832e 0xc63a587510062) (w 0x1a9a0ebcb4904b1 0x3722109c3f50bd2 0x1a9e6108067026a 0x148a49fc93f0cf1)) (q (w 0x1cec47a4d7d85ba 0x23346fe89be9b07 0x360e6c188e29b0f 0x11526c6cea90df5) (w 0x1334165445589a2 0xdba6c8c4950926 0x18433c4d979cea 0x1f46b34d9980c6))) (q (q (w 0x5ec03a4d6780f6 0x5ee6b3813b126e 0x58205cc2d10171 0x381c03b4d678362) (w 0x366e49b824f048a 0x11ba6cec2950da9 0x347c2c54da39c0e 0x369e12986729a3f)) (q (w 0x1822152c2390549 0x14642e586d50806 0x36d6379890a9b53 0x29be4488a6f10cd) (w 0xfa26ddc5cf19d5 0x2f626cecba91b3a 0x230a3f7c8b30fde 0x119c48b4bd99596)))))) (q (q (q (q (w 0x12cc34a8948922f 0x29fe0318a7e9b9b 0x196a5ecc9bb17b1 0x231a6f1c24d0cce) (w 0x37be46a88ff139e 0x19820ebc1d706e1 0x1a5458143718d2e 0xa65fa80289607)) (q (w 0x22726dccdb90aa9 0x19826fcc85d1906 0x4c0134dfd95f6 0x1a6427c4e01801e) (w 0x27f44394e038baa 0x175c0094e2d91e2 0x2d446c84e318baa 0x26dc550888096a3))) (q (q (w 0x2a7c43a4881855e 0xbba461c8e51186 0xadc2074e358716 0x245c00942b7873e) (w 0x22944ed88b8922f 0x2216442889a9c7f 0x862501c7191405 0x162403f807b140a)) (q (w 0x103c10b827a9c83 0xf8c63c4e458582 0x1bfa729c5d70baa 0x31144434e558012) (w 0xdcc72cc8f3121a 0x22c272dca5f0dfe 0xc6c71a8c431632 0x23cc47a888705a2)))) (q (q (q (w 0x15dc084810f1cb6 0x37742aa854d015a 0x28242e6870713d6 0x2c6637086e51ca6) (w 0x22c21dbc71d076d 0x8ae44e88870456 0xedc71acddd11e6 0x2c642e686e50dc2)) (q (w 0x323664688f49ca7 0x17346ee8e5318e9 0x2c6658c86e10dca 0x1bfc7568a211649) (w 0x1e3458c4b258df6 0xb44748478d8dca 0x243447a88871162 0x104c1e184169633))) (w 0x394e4bc88f48787 0x441278d6b06d1 0x49f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060606049755323),(5,122060489056415),(6,129758010237125),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,106663500726277),(15,10201006085),(19,106663500726409),(20,633883637795484599315812491410),(21,12080996517),(22,129758144454851),(23,106663500726279),(24,528130862587728608763308392004059899494404),(26,1324083581899038754),(28,106663500726289),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,14462607681895216250904),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,67707889552622769098694749),(47,15089778950057228369924),(51,13691617436),(57,14942214005766452543494),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1117025214377279707),(65,873790697559441448),(66,35738154893329),(67,34155733500341276325027877),(68,37782474002653769546342404),(69,14966513810),(70,864779649745649816),(71,1080961229026328744),(72,633898146676441619514552549552),(82,106663500767381),(84,1269911),(88,14124589081765086717061592231679492102),(90,292763114783580182),(92,46733271146521),(94,10182836931263069331474),(95,10182981046451145187346),(96,10182981059645553156114),(107,1080978823360118984),(108,116558635663509),(119,10604445847),(120,10604437650),(141,7969822190145497145480),(156,77077728922101723442667667),(178,1182062007975449688065839053446145451065827346),(189,8670969634170040967327),(190,120410080534679),(206,10625612834976808796184),(207,10625756950164884652056),(208,10625756967207516225564),(218,7527140881267734896796),(219,1008894837821505688),(220,1008911880453079196),(221,1008911880453079192),(227,270246767524896803),(235,8633932013241286017178),(239,10773132750418941878306),(240,71335294173751263377039523),(244,94569275629730),(245,1049465171914481850),(246,98967590576290),(250,11215908654132681343016),(254,8523323606392395554974),(255,95668787273890),(256,126455112851618),(257,8486285993711320203427),(258,126455515504802),(263,499930348118155300),(264,752701396169895883961522225160),(265,279807697917622565232794075184),(268,8191340774156578275486),(271,46734747664413),(273,25692219556204164505796614),(276,70729539901773598943952916),(277,69521093823627670379200633),(281,70126183868677649702600840),(295,9408767322481753350302),(296,1058459173606678686),(319,8633760831917707952178),(321,752701396206807393104721936416),(323,737844302162181460226912567322),(325,292766964886396967),(329,42540184507731616755210300618272317615),(338,8781505959783715618859),(344,1067465274222354596),(345,671751),(346,1153058407294771353),(347,58337681401428164442693792),(356,76170185831508130840084601),(357,1080987069898670284),(358,1080969475564880040),(359,1008921229322191048),(388,53881573007383),(394,114345842734905742341830058110073094324228),(395,1144037462735388731),(396,810737553594581141),(401,27490542469145),(404,4169256928722958065705),(409,4169292959168036372505),(417,9187383865151929393300),(420,140204713058539),(430,126454038511698),(433,855787295844196525),(440,1058472919582498986),(447,265743167897444377),(448,62266542709692423493099581),(450,68725181472797),(458,1541621604640814286542195166150660),(460,2515206976177037316018260806860804),(464,436884901741142036),(474,139101912703165),(475,9408979008708415070394),(476,139101912670389),(479,9298086860238049624222),(480,14228742341),(481,5192920838652308857113610638590108),(482,9298023808193998921884),(499,347127563579462398456408937921504815071387),(515,869294245764432020),(529,2767335909264548052996),(530,1468227909583437895),(531,3652793136153727483908),(534,119860593516741),(539,1025949988098067842281918759070915489685356548),(542,562996688169050185),(546,11953868503918762827842),(551,614091105568215146606508966081),(552,126457663258823),(553,9298212978621948969053),(554,130306356609221),(556,6308831299),(559,1468216364308684866),(564,113263121064130),(565,1148547112294113455),(566,126457663250626),(567,126456857641106),(569,22065515956404611486760980),(575,1080969471201894459),(578,8670983146620136554655),(581,1541591888941272553707278082113540),(582,9445746397715199697053),(592,99740438883837766871400514),(599,1148538315395580050),(621,7584079951),(625,5503574038),(636,8781708647058667856059),(642,436900847008981065),(646,12396644407632502292552),(647,83817211293039876411506375148610189863020934958465028),(657,14647012050793696116740),(658,14794586003383372529668),(659,14942159955973048942596),(662,70730425453575527052279828),(667,14647124667723489001476),(676,72846303896839356083912840),(683,45634497740838),(690,842268249215500451),(692,959374484850303128),(704,423388948615307290),(710,1013430326239125663),(729,1947341606001797778061369811271684),(730,20605021848519045403630096907145101316),(740,237713202851774099552966148102),(748,139653010940122),(750,139653010940079),(759,11953913544313351503941),(765,72846451614928575923609761),(766,8634080649623994278074),(784,139104060137645),(786,1144037464882520132),(791,102265185853589),(794,977384485380456601),(797,53880633597987),(800,1058467972920918175),(803,999919527021469868),(814,14294753301),(824,138554573168874),(825,1071985916682657962),(851,70730241040197231972810914),(855,8892407134146174632096),(858,8191340774156578316474),(860,5192928279894140780315287355924666),(861,133404812422097075845278389146272336494596),(862,126456723619965),(866,5192928280801130306445535805399195),(867,138553901711546),(868,623991300045064479697101602832),(873,927843789497966747),(885,105564391546937),(886,9371932388826541416610),(887,14794631044877875544068),(894,1153060608599883932),(902,76170591641841359546417172),(903,1080980466318458939),(906,16040845503),(920,986392784549527711),(924,14351864145614343290884),(925,8389402709),(926,14499438098204019703812),(927,1769969080590188548),(928,14610163604140780027908),(929,14794640053176776130566),(930,3186987),(931,3187007),(932,15089787958356128956422),(934,7121258459103539544200),(935,3252489),(936,14315015698961427202052),(937,2271818057305997054198241195851780),(938,3219733),(939,3252501),(940,14942204997467551956996),(941,3252517),(942,14351918195407746891782),(943,1582216129875072045039775274549252),(944,14610172612439680614406),(945,3350805),(946,3350821),(947,72844901930781155104465056),(949,8707732500335073534116),(950,633893310382808795047899119790),(952,959372836052836505),(953,3186971),(960,1053948976305422442),(962,139650997174418),(964,3252519),(966,9408893442514921103560),(967,1148557008301703387),(970,1541621601013594069809542570573828),(971,2498855),(973,139104060137653),(975,67707668191693884584075357),(976,1135013769598091388),(978,3252549),(979,3318085),(981,3187015),(983,3252551),(985,3187019),(989,140754468569269),(993,2515256503451195987853398637674500),(994,9408897943914652590239),(995,6174711881),(996,3187055),(998,954876382378442836),(1001,160532120567848),(1002,9150593983987880329373),(1003,508942496047783977),(1004,35738087759913),(1005,104466155389053),(1006,959367887847751827),(1007,815237854552834195),(1008,8191340774156578226328),(1009,9298240007917838893258),(1010,98959805005829),(1011,918837140468826260),(1013,1071986469458288813),(1015,579420018833559963578647380074),(1016,9371954918369550155922),(1017,1736709),(1018,1053948976305422404),(1019,17114677445),(1021,17047568452),(1023,1004404981955256466),(1024,126458804101314),(1026,14966522007),(1027,983045),(1028,77380661348776582005170366),(1029,1053955576194228371),(1030,1085498367852232860),(1032,279253966578245657),(1033,8892402629444485013660),(1034,131403384914083),(1035,1008928922883293336),(1036,92369178271801),(1037,959372835851509917),(1038,72846562344929316084162736),(1039,18777313034759424133576833969275584516),(1040,1071985916682657955),(1042,562985691509096496),(1043,8560293671679284551816),(1045,8781713157803979694253),(1047,34088820342822),(1048,139653010899039),(1049,14462535602308395532312),(1051,17114546266),(1053,1008926177526276180),(1054,927837191354384408),(1055,927840490963058740),(1056,569509848947351913690638794768),(1057,15033155601),(1058,11419074408846290047679311115080203149657774358532),(1060,7859218298442515480729),(1062,959374476796428341),(1064,102266125508775),(1076,837768498012176421),(1087,9298194946629509218396),(1088,60452932317558634646609961),(1090,1008908583192993888),(1118,4543787174429467893747834472808596),(1119,1067459227311104173),(1121,70730425489613120634437697),(1150,1148550411030372527),(1158,105565196853305),(1159,864794493554991161),(1160,959377234703327385),(1161,138552692932676),(1162,14462598659850004201478),(1163,8523382158137434161310),(1164,1008922878186094661),(1165,8389140533),(1166,869299194237984922),(1167,9408924951216685138086),(1168,140203504918735),(1169,139104127639708),(1170,1351778),(1171,210470662604424519479910858758),(1172,188186834760201105790816354310),(1173,1008926177526521949),(1174,1062978719374139562),(1175,14499483139698522718212),(1176,1071985916615409820),(1177,1139541013624758459),(1178,34088618967065),(1179,122060489056403),(1180,986391685037809818),(1181,972894627433300004),(1182,140754468577483),(1183,9298240007367009075354),(1184,130305752391836),(1185,7382851658),(1186,103366240927781),(1187,1085496718316355754),(1188,1071985917487964323),(1189,53881774612516),(1190,17114595424),(1191,6107602949),(1192,7600923351763050020989),(1193,102258339913733),(1194,77380144655277889508679840),(1195,1148524020402397338),(1196,118761551667395),(1197,1080995317913796767),(1198,696325),(1199,9150593983987880206434),(1200,1139515171880214682),(1201,77380144655278989221634208),(1202,1144036913785069742),(1203,118761551667401),(1204,139104396091548),(1205,113262516822174),(1206,140754468479157),(1207,986392784549527699),(1208,8120606725),(1209,53332488708122),(1210,508960090515644448),(1211,869297544769216676),(1212,8389140539),(1213,7449755727),(1214,53332488708128),(1215,1139516820946329748),(1216,68010047216050380687458440),(1217,77380661380308926490812592),(1218,9445818460806728736944),(1219,139650862145595),(1220,16980517057),(1221,6577365065),(1222,68725651284021),(1223,77380661164111953778835616),(1224,544971292999589924),(1225,35738087759904),(1226,98966449619093),(1227,62129789739081),(1228,292764765124861984),(1229,5503500313),(1230,35738087784470),(1231,1602486160078183328244079173615620),(1232,876612),(1233,6577340475),(1234,6577365069),(1235,7181344845),(1236,954852741670437013),(1237,1548413),(1238,292766415130607638),(1239,6308405267),(1240,1751945887061426180),(1241,6577299529),(1242,959370086870974617),(1243,62128917127216),(1244,117111478493332),(1245,876580),(1246,9482775010345590988986),(1247,6174711828),(1248,959354142140342419),(1249,6577365042),(1250,6577365051),(1251,6174711876),(1252,50583239802953),(1253,62129789476905),(1254,6308904985),(1255,7181344841),(1256,6308929558),(1257,252230719546662932),(1258,828761847171620956),(1259,6577340469),(1260,13355434066),(1261,292768064599400474),(1262,17114234932),(1263,508960090515644445),(1264,9150544432846100299925),(1265,959370086870974611),(1266,32989107363876),(1267,869298094323605652),(1268,6308978713),(1269,1613922),(1270,9408924974858399916207),(1271,6510305302),(1272,6308978710),(1273,58829375422499),(1274,24483441382610166218039332),(1275,4169401060404647960601),(1276,46734613487686),(1277,68725987065885),(1278,62127776210985),(1279,270248416993779748),(1280,128657827389637),(1281,1148557009375420629),(1282,128656686538949),(1283,544968544220520489),(1284,15705358435),(1285,9408956492909703970936),(1286,7084401006900703273116),(1287,292766415130607654),(1288,35738087784486),(1289,17114284090),(1290,58337681405931763935813792),(1291,923343489412317364),(1292,51682550095951),(1293,6308806681),(1294,140754468716763),(1295,4563836969),(1296,131957302050973),(1297,1459212463857270820),(1298,138552692867132),(1299,72846562326919315621159088),(1300,119860995194963),(1301,7969898772228406386757),(1302,123156108107928),(1303,743126927623495730),(1304,1058450378654703779),(1305,8302034751047589240992),(1306,17114497108),(1307,8389402715),(1308,7121298999197035692195),(1309,62129856700464),(1310,1736788),(1311,60755311598650549368701076),(1312,17114792056),(1313,104466155388989),(1314,1062978717293699247),(1315,30789681422383),(1316,1703910595355922394420617379184644),(1317,9445818464106941358256),(1318,113261375897751),(1319,633893007081312119729128022171),(1320,680004),(1321,6308978758),(1322,61026653847599),(1323,68725651185693),(1324,68725986730013),(1325,8744810636617775857818),(1326,1071986469458534605),(1327,140754468479163),(1328,1058450378654703789),(1329,252230719546728493),(1330,132507057873052),(1331,122608164495519),(1332,9445602264933326889115),(1333,71637525768281903221612716),(1334,65289410679062857581273236),(1335,139650057568318),(1336,7527140876318724546709),(1337,1062978720179642575),(1338,91813382127666),(1339,815247751231381667),(1340,71938096822548198619160739),(1341,129207516225743),(1342,65289410679062857581273238),(1343,1135019818925662388),(1344,3578961118364319522841),(1345,50583239802957),(1346,53332018872397),(1347,563016477834649641),(1348,69516112662215539636289564),(1349,140204713009345),(1350,193137990638882247014594314246),(1351,7181320242),(1352,8080547696631610581147),(1353,1153061159562985536),(1354,3136239257296285614109),(1355,1703910586891928834940339568640004),(1356,15121510078609214046209153087049875460),(1357,139648178045010),(1358,6577414194),(1359,508960089106292777),(1360,6577102889),(1361,53332421550100),(1362,508967236401635369),(1363,2679109),(1364,4464621008333893500969),(1365,9445602264933595480097),(1366,918840439003750548),(1367,58829979541554),(1368,14647097636781016793092),(1369,33551602555355647738773510),(1370,53332421550153),(1371,14351949740946371952644),(1372,3615944675205281366052),(1373,118780540864369113610452996),(1374,62129789739085),(1375,360328106927792153),(1376,113261375971486),(1377,382838407678042141),(1378,92796677174373202453330539077414905488675096538169348),(1379,3578961116714783645727),(1380,1071986469458256035),(1381,5704851492),(1382,50583239565331),(1383,1081701851094536381957766235719026983231864836),(1384,132043682994921191422674445203847115751428),(1385,46734747705364),(1386,963146972382850174830203944964),(1387,3578961118364252413977),(1388,14499523693536048365572),(1389,128657893621796),(1390,68727060938797),(1391,8389091381),(1392,6308806663),(1393,7121289988698977624212),(1394,1117005968963780728),(1395,7969853728537095381128),(1396,1270064574820999191),(1397,4464548950739855573017),(1398,1008921229322182856),(1399,8389091373),(1400,53332622811168),(1401,112161730027669),(1402,14698496159),(1403,986399381149384853),(1404,3579091738697908314141),(1405,13624737989),(1406,9482774998250627219581),(1407,62129789575241),(1408,53332018634781),(1409,76171182131349939314876620),(1410,851211119455780884),(1411,6308929606),(1412,13355434069),(1413,6308798531),(1414,131406539481295),(1415,436900845263757333),(1416,68725584339012),(1417,68725986779165),(1418,8389402701),(1419,14315236404482306867204),(1420,76170813097370030056046713),(1421,46734411997225),(1422,50512631414317250228884103559987396637),(1423,17181941821),(1424,7584202769),(1425,7181082665),(1426,633901773527696444147860242618),(1427,4169256928723025199151),(1428,83419239239165634297397269),(1429,139104395993269),(1430,633902377990606257510164209823),(1431,633898145421887363423929630876),(1432,8892344072205176938656),(1433,102265051635863),(1434,270246767524782099),(1435,30789681405974),(1436,1927017100693637863179502787624964),(1437,869297544567750809),(1438,562982392772861972),(1439,5503361059),(1440,8389042221),(1441,1459212463790161989),(1442,963140927015837297791067095046),(1443,9445881514500852031647),(1444,104466155413658),(1445,76169411041232688092774554),(1446,2081017),(1447,17046896663),(1448,4868352778576129060271875627196552),(1449,382851052867067929),(1450,103366643630143),(1451,18776927656597554358921924727409786884),(1452,138554371817629),(1453,959370087072440473),(1454,7181082669),(1455,68725651284013),(1456,17114677347),(1457,6308929561),(1458,67706930285896635718762516),(1459,1724175665335251888982071854546948),(1460,1139543212849717450),(1461,1751954682080706564),(1462,210474893807931214330339803142),(1463,436899746758762521),(1464,28110661563311823107014692),(1465,445903097857089556),(1466,6577430605),(1467,292764765661839405),(1468,153820591362847167424425154577499483668486),(1469,139103321989308),(1470,508942495779274799),(1471,38219848613984884537907322241790836756),(1472,5704753181),(1473,382841706615603229),(1474,5704917069),(1475,292768064398032925),(1476,869299194237984938),(1477,13020446866),(1478,32439351427094),(1479,6308904991),(1480,8302034751046783852729),(1481,1486237360290619461),(1482,594257162502744410186871980092),(1483,8389304397),(1484,128658297225402),(1485,1013427027301310612),(1486,698225990808482368784529850389),(1487,68724644552745),(1488,6510305305),(1489,140204712927420),(1490,4362510367),(1491,62129789476911),(1492,1144045709878091934),(1493,563003285440045109),(1494,4464548950739855515677),(1495,292768064398008357),(1496,2398355983549021437997),(1497,1148521271623278762),(1498,68725584338964),(1499,68725584339004),(1500,50583239802947),(1501,1139513522209980564),(1502,831929559901820997195992203296),(1503,6577365011),(1504,34088618967059),(1505,53881573122067),(1506,129758144454863),(1507,5704826902),(1508,1053947874042003513),(1509,68725986992196),(1510,9445881505703953752254),(1511,77380144857966264442429647),(1512,8560194581487600410695),(1513,53332421025811),(1514,508946894698184713),(1515,4899495972),(1516,128656282918948),(1517,562999986905301060),(1518,6510305350),(1519,8389140525),(1520,1062978720179380399),(1521,30788473266196),(1522,30789882634260),(1523,16926769440191959347150868),(1524,139103993340097),(1525,369325957850538004),(1526,8892389116999288537254),(1527,140204713017569),(1528,9334926305739763105938),(1529,66524480446500),(1530,9445602264932790018197),(1531,102266259726501),(1532,851282594758877330),(1533,932356736383549611),(1534,2535543866023266505106172600950800),(1535,7859218306689590853778),(1536,1067481768373346498),(1537,130305551278274),(1538,414377900465627165),(1539,215509111209993),(1540,8892344068356080902325),(1541,851279295821291666),(1542,436900846606229533),(1543,35738289086502),(1544,15435915332),(1545,5),(1546,8892344072204908503200),(1547,9445818456959444754633),(1548,140754468823221),(1549,633902377916765231972080976058),(1550,53881573171235),(1551,117111478493331),(1552,112162871140533),(1553,918837140670292132),(1554,1062978718233223331),(1555,1139515171880214698),(1556,77380144857966264442167465),(1557,70126184012814281074090120),(1558,118761551470745),(1559,14497259618),(1560,574473697957081921931403608200),(1561,120410080764051),(1562,8389353557),(1563,8389353549),(1564,106663836426386),(1565,129207516225731),(1566,1008889885857923154),(1567,68725181423645),(1568,68725181521949),(1569,7859195713916340969522),(1570,32989107363860),(1571,562985691307745300),(1572,562985691710423069),(1573,140754468872427),(1574,70124486750212318741995656),(1575,2040038),(1576,101167217483874),(1577,101167217483883),(1578,878300893853974677),(1579,11252892229117799866434),(1580,959372836119945369),(1581,139104060186805),(1582,319523),(1583,30789882658838),(1584,129207516225741),(1585,140204712665269),(1586,30789681332243),(1587,139652205445189),(1588,1071986469458370723),(1589,126456656355490),(1590,815244452293714068),(1591,959366237774971033),(1592,1035944475010809909),(1593,101167216959509),(1594,138553901662388),(1595,927847088032825408),(1596,126457663045790),(1597,249),(1598,574473699137817675431224557704),(1599,72845197051658138817970329),(1600,70125113998057619821199513),(1601,4362559513),(1602,70125667485961969869537416),(1603,574473699432992604957456220296),(1604,1135020367473262716),(1605,9298023808193998979221),(1606,138553901613115),(1607,131956429430987),(1608,126457663283399),(1609,35738087759894),(1610,12483723315),(1611,1040427732599865507),(1612,1062978718233215141),(1613,70126220762172394527023240),(1614,14351972229807048187922),(1615,873787398823288983),(1616,123159329726664),(1617,9445746390017477181599),(1618,1080994218401947820),(1619,77380144848943669944123561),(1620,106115020071065),(1621,7181320251),(1622,139650863153304),(1623,8080592741425252499626),(1624,1053955574180593732),(1625,8670983144969795371167),(1626,136352327213109),(1627,119860459299015),(1628,860289794953273506),(1629,128658296160306),(1630,927843789497942074),(1631,8707921659766498492578),(1632,1013427027838517396),(1633,1139541563380416668),(1634,436895898602479645),(1635,1067454278904684692),(1636,1067456477927940244),(1637,8781695141206715383966),(1638,8781695141206782714022),(1639,1085494517682479270),(1640,436900847075991583),(1641,140204712927451),(1642,139104395993275),(1643,74961259993876903796998308),(1644,140204713058491),(1645,145655974592827369775372087065332959723524),(1646,139101912670395),(1647,112163139592379),(1648,1884280),(1649,140204713058485),(1650,846777897163497635),(1651,105563317805113),(1652,1139539911093215405),(1653,1058467972921122988),(1654,112163139592373),(1655,1080994217730908366),(1656,9335137971623916118169),(1657,918840439003775129),(1658,1035951623649009688),(1659,72846562344937562890952873),(1660,72846488553457668425375913),(1661,56826302738952798155849876),(1662,5030592242923662081461603888447636),(1663,123709353566356),(1664,114912388505794),(1665,1080961229026295973),(1666,4464440851152175808532),(1667,193140408490553001469529890822),(1668,864795043109781656),(1669,8080520668986196787347),(1670,9408924972110560370878),(1671,9445881516151193452734),(1672,138553900621877),(1673,139651869827258),(1674,139651802579102),(1675,58337459986447837324140680),(1676,1144016564296065077),(1677,1157548814259364036),(1678,117570471166451539324747780),(1679,8486502193434019193006),(1680,70125519893996081396629640),(1681,14314961658515886014504),(1682,6936804533563641110676),(1683,8560212598639050645640),(1684,128657558904986),(1685,1144016568322596917),(1686,14462598669197799194630),(1687,1135033564565053525),(1688,72846562340426815028764842),(1689,8892402629446632571036),(1690,140201558392990),(1691,13825851550),(1692,6863004037123065208978),(1693,138554169589828),(1694,77380144655278989490118816),(1695,83419460514522278003908626),(1696,139104060276923),(1697,1135035763991937092),(1698,7181205540),(1699,64080005230591513344573586),(1700,138554169589796),(1701,1053968768722862148),(1702,1013432526403297454),(1703,9408924968811824349392),(1704,17047568581),(1705,5598185239388633745477825892360210),(1706,71032472490597288967921810),(1707,6577365045),(1708,69521499633979594542088254),(1709,1724175670171766936787414979575814),(1710,12027646470815255904278),(1711,72846562344933714600403120),(1712,9408794353975390855252),(1713,139653010849917),(1714,139654889996500),(1715,8301904131262011097236),(1716,129207717552335),(1718,7600900822769125843102),(1719,918840439003709588),(1720,9408767324681045237824),(1721,436900847075696665),(1722,102264782405655),(1723,846776247090618516),(1724,113263121064133),(1725,72846562344933715607232688),(1726,14647012060140618694660),(1727,139650057314361),(1728,1053953926456688786),(1729,138553901973589),(1730,139650057347131),(1731,1135033564968681492),(1732,8634076146023091626146),(1733,1144037463138140328),(1734,140754468823227),(1735,8191340768108928786603),(1736,594281344819634416248291901576),(1737,788225053955530915),(1738,71938096881094993976311974),(1739,103366643802266),(1740,138554573168797),(1741,999919526350282923),(1742,633902075796035822704595034270),(1743,122060489162949),(1744,9445881516150320775343),(1745,69521425968601038861910162),(1746,122608030015637),(1747,1071985916682657967),(1748,5192893617573409751573961408782527),(1749,589330793994154389098380648603),(1750,986400480124199067),(1751,5030532815756409379344068084269208),(1752,869294245227561108),(1753,139652205051998),(1754,17047715932),(1755,120410080755861),(1756,9408893440315494711444),(1757,8670983144968721629343),(1758,8781713157804248031390),(1759,8892344072204908503199),(1760,131407344656581),(1761,846777897163530409),(1762,1144019870548959289),(1763,129758144315567),(1764,8633923006041897058458),(1765,16913317948),(1766,8671010166567828152483),(1767,126456320917629),(1768,986394981894971547),(1769,1148547663123570861),(1770,779216205366214819),(1771,589330793994095836804391616658),(1772,1135033564967706709),(1773,986399931912011934),(1774,9150593983987880329397),(1775,140204713017567),(1776,74960485181075215703277716),(1777,1085498367852109997),(1778,71335294196275858717909156),(1779,118761551274137),(1780,17047388243),(1781,139650862653499),(1782,139654889734330),(1783,139653681938632),(1784,139650863153215),(1785,103366241058837),(1786,869298094323605668),(1787,918840439003750564),(1788,126456320688193),(1789,123709353795737),(1790,1071985917353828522),(1791,126456722612283),(1792,927837191622869129),(1793,1148547112294277307),(1794,1053962722549907605),(1795,999919526887252140),(1796,986407079945781434),(1797,77380661380311125581226160),(1798,986391134409572499),(1799,427872753006354440),(1800,117111143178397),(1801,1143997873135099913),(1802,123709756268698),(1803,117111143178387),(1804,8080597253820570157202),(1805,1085491219281576092),(1806,126456723570813),(1807,138553901711540),(1808,15052921508301967499330),(1809,959377234703319195),(1810,105563922063512),(1811,8389304349),(1812,11476992165),(1813,123709353959620),(1814,1080990365681057857),(1815,139104396075233),(1816,1148540515224412334),(1817,16913317980),(1818,614087780985277179234337947834),(1819,436899746759024669),(1820,8670956115124821655739),(1821,8670956115124821647541),(1822,139104060276917),(1823,76169411023183647047327770),(1824,8634076146024165359791),(1825,927837192025522216),(1826,4787126568747871563520468321624224),(1827,35738289111057),(1828,8892389109851255054537),(1829,8670956115125022998715),(1830,79791760677940109869613080),(1831,8670956114575267176635),(1832,71335294313372198815359139),(1833,138553900671035),(1834,140754468511931),(1835,9298194964223440191674),(1836,9150620994039429169172),(1838,1071985918628880557),(1839,72846082535912671397879968),(1840,8892393622247377756318),(1841,64080005230591513277464722),(1842,138553901973716),(1844,117111613096084),(1845,8633995072433504403602),(1846,64080005230593712703373458),(1847,842274297536159913),(1849,72846082585455016682102953),(1851,68725181620297),(1852,61028600242249),(1853,8389410861),(1854,4464404833902310891568),(1857,1008919577906888800),(1859,139104396058812),(1860,103366442524770),(1861,117111478722713),(1863,76473450290566917829034137),(1866,1058448727910678691),(1867,7527118359970660556956),(1868,441390150434840597),(1870,9335110950575706284185),(1871,8301940156211544694937),(1872,1035948324577435847),(1873,139103993036956),(1874,50583239548948),(1875,117111478845593),(1877,986405429940093114),(1878,1153060607526346933),(1879,1153060607526346945),(1881,117111478526105),(1882,139653681971413),(1888,846776247090651289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2450514,get4 s2450514 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2450514 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c6cb8e310971 0x35ae2ea813502be 0xafc0484db99b72 0x396e63c86930e42) (w 0x399e2eb85d518f1 0x3962738c19316ad 0x366c61383e31486 0x155410c80ad07c6)) (q (w 0x281403d86e50dc2 0x290e03f878d0b12 0x28143728ddd1c3d 0x290c3c6858900fe) (w 0x1c7450e4a438dc2 0x11bc4d5824e9cb3 0x43c08482b71c0e 0x1ec2aa854d132a))) (q (q (w 0x23d42c5893707be 0x1b846ee86e51cb2 0x290c2c4807f140a 0x281403d82190f1a) (w 0xade3c6858900fe 0x25061b289410e05 0xda466e84a518f1 0x4d409d89410e12)) (q (w 0xadc2c585890dca 0x38d2521c78d143a 0x16243728a4315f6 0x2c62521c6e10f1a) (w 0x1e342c48afb1bba 0x290e3728a430dc2 0x11bc00884a50369 0x24dc09a813b1bb6)))) (q (q (q (w 0x377463a41b587ba 0x290c72c81b50dc2 0x1e342c4858b056e 0x1e342c48afb0dca) (w 0xade3728e1e836b 0x223c45283c91c7d 0x43c1e1446f9172 0x15542a6812f132a)) (q (w 0x1c5c34886d30432 0xf0e3908a030b16 0x8da521c31316b5 0x290258cc2c303ce) (w 0x23d20dac6e1036a 0x6d43c78e1f8dca 0x1b9470e4e358f1a 0x159c7124e359c6a))) (q (q (w 0x1c7c2c58d4f0c12 0x376c1f18da09a9f 0x353c28f85190972 0x162c09d85890e3e) (w 0xe3c2d986f29a9f 0x7c42386f5071a 0x19c25d8ce71162 0x4d42f0853b0af2)) (q (w 0x38d46fd88f50b16 0x1b943c681b50f1e 0x79c6f980f69b43 0x141c3558e2d07de) (w 0x1bd407281530b66 0x211c478885d0de6 0x339c458801f04b6 0x14ec2bc8da1074a))))) (q (q (q (q (w 0x38d46fd88f50bc2 0x1e340da878f1a9e 0x1b1c37288c10dca 0x1e340da878f0dca) (w 0xfbe37286e111e6 0x159c1b4839d0051 0x15342aa8d9b052e 0x1c5c40484f30d3a)) (q (w 0x16242c583dd027a 0xffc30442978e46 0x281467684e905f6 0x31d410c84c91012) (w 0x1b9459682970c5e 0x1c8c2c4878f0b16 0xa5e0da878d07de 0x28121ffc7230d89))) (q (q (w 0x162460d87171b52 0xebc1e144f38e46 0x4bc1f08067082a 0x1db410c851f0d6e) (w 0x13cc3488dc10da6 0xa5c04088fd07fe 0x16242c586e50dc2 0x6d41f787230f1a)) (q (w 0x57c734858e836b 0x1bec37f892302b2 0x31e214bc1b50e0e 0x175c2ea83c388d6) (w 0x1b9414b86c707df 0x1c1c36a4297836a 0x13ce36e835887ff 0x11dc22d86810d45)))) (q (q (q (w 0x1f246468ddd0866 0xedc44e88f5162e 0x31e4285827d08d6 0x211c46088e311e2) (w 0x17540da86490ffa 0x1b842e686e50bae 0x20472d469d852e 0x1b942eb85d50d3a)) (q (w 0xa5e14b86e10b9a 0xf9a34ecd9f0431 0x162c10c84ad1806 0x1ec03f8c3b0b12) (w 0xa5c0da869b08d6 0x1886335862087cf 0x1c5c1f284f918f1 0x13e60da82970dca))) (q (q (w 0x1a64362c7c518f1 0x1cdc0da86e509f2 0x33ac31083e70dc2 0x38e21f3c1b5052e) (w 0x1941f383dd073e 0xf9e14b81b519d6 0x4bc49187051b55 0x162434e84ad09f3)) (q (w 0x6d450e858b1876 0x1b9463a46d3852e 0xf9e1f386d30f1b 0xa5c1f38d9f1bb9) (w 0x378c67543e78dc2 0x6d414b86850da7 0x202414b869c9013 0x29946d5480987ce)))))) (q (q (q (q (q (w 0x16242c584ad025e 0xa5c4048b179876 0xf9e0da83e70d0a 0x1b940da89210785) (w 0x1db2404c2970d3a 0x202403d87c5137a 0x12b406b878f0dca 0xf9c49082970b12)) (q (w 0x1b4c34e43e7836a 0x6d41f38685162e 0x1f1457241b5852e 0xf7c34d8716852f) (w 0x5c2248bfe87cf 0x132c711858e8d3b 0x93c03b46d3889a 0x1b4c25c8cdd1866))) (q (q (w 0x175c2ea81b50d3a 0x1db61038cd68d3b 0x1a74404c7071d59 0x377c34ec6711442) (w 0x2d2c09e8bfe9837 0x2ffa646c063089a 0x282409e813513d6 0x353c6dc8b4a9a9f)) (q (w 0x306c1f181b5191a 0x15ac2a74b4b8dca 0x31126a7c0c7191b 0x1bd44474d9f8636) (w 0x15546b58bfe9b43 0x337c12780770892 0x36a60da85d50bae 0xdac1b98d9f1b41)))) (q (q (q (w 0x2ffc2aa813d015a 0x367e0da8063089a 0x337c6d4813d06d5 0x306c1f18b4b1b3e) (w 0x1c34420852c9697 0x2f9a6cfca0919ce 0x21d430d86ab01ca 0xcec36488f910be)) (q (w 0xa4427e840f0626 0xe742c3836909a6 0x28244218d9f123a 0x6dc2aa80ad0dca) (w 0x16e42bc8063089a 0x306c34e83e30bae 0x1a9a34ec1b51d16 0x30841278369048a))) (q (q (w 0x17541f18b4b0d3a 0x18c6b5469d8bae 0x3c0da855517fe 0x1a9e21985d70baa) (w 0x82c4bb833b1c85 0x3e40cd855718ee 0x3945f18a1b139a 0x155441e80ad064e)) (q (w 0x1fd421986a71d16 0x443c089bb03a2 0x1a747188e83001e 0x175c2ea85b9036a) (w 0x18c2268bfe8d3b 0x190c02684908d4f 0x1b1c15d80288c87 0x1b9432187070e26))))) (q (q (q (q (w 0x288425c842f0e06 0x2ffc2b58db702be 0x1a74370854d0aaa 0x17540da86a70596) (w 0x285c38140298fee 0x347444742cb876e 0x21f21dbcd49106a 0x16b43a083830722)) (q (w 0xedc37986f5110a 0x210c22287a30f4a 0x186401286df0842 0x1b94504853b192a) (w 0x12e425d84cb0596 0x16e423885551b6e 0x6d404980170baa 0xa634e80290fee))) (q (q (w 0x2b82165c4630861 0xede3d589b108be 0x1a9e26284c10bd5 0x1b264308c831169) (w 0xa23fac42f1001 0x1c1c20b48099012 0x1fd4321833b0576 0x323c37286c707be)) (q (w 0x15547088db7036e 0xa4745869d0bae 0x202640486e1036a 0x2fe417f8b611249) (w 0x175c4048e051a52 0x3322404c69d0052 0x385a41ace3d0772 0xa601488090fee)))) (q (q (q (w 0x19f44d8845f0ab5 0x1264328864b047e 0x1e8c3d585551b6e 0x10cc58586a7088a) (w 0x74017860d0c32 0x4465e801b0f02 0xa47188e83001e 0x6d4238853b0d3a)) (q (w 0x6e2eb85d50b72 0x1bfc36982790ce9 0x2e4a014cead0df6 0x3084127469d89be) (w 0x20263708a408da7 0xd3c49a401b8036 0x223e1988c42910b 0x31dc1d0c3270741))) (q (q (w 0x2f8a50bce83107a 0x2ffa570c19b063e 0x24dc2c581350fee 0x2dfa5a5c01b036a) (w 0x2b466b8be7840e 0x28b46738ca504ee 0xea43cd85550b12 0x11c429d858b1cb2)) (q (w 0x1b940da891105c6 0x306e370801b1696 0x7dc0f18d9b039d 0x3a843218da30022) (w 0x24443708af3094a 0x323c2aa81b51c2e 0x7de2c5813b0b12 0x37525d9cd9b1765))))))) (q (q (q (q (q (q (w 0x9ec3218cc98436 0x9240f284ef1846 0x2ecc6ed8e6b0972 0x4ec0fb8065074a) (w 0x16242c58e17191e 0x2d2c37281b51222 0x306c33886e10036 0xd8e1f1836283ef)) (q (w 0x243c37280ad17cd 0x28b413b883519ae 0x39643cd8e8b0c8e 0x11c4370853b0b16) (w 0x113461082e30036 0xe965a581b503ee 0x308c1ee8cc90599 0x9240f2836904f6))) (q (q (w 0x30846c486471766 0xe9433881b5089a 0x29045a5801b03ee 0x3a9c3f041f78dc2) (w 0x12a403a813e84f7 0xd0453e42cd80c6 0x1f8613d81b4874b 0xee241ac7f70036)) (q (w 0x81c1018cd7059a 0x19440e8823916fe 0x2d84673852d0c36 0x28b405684990dca) (w 0x15542c48e171c82 0x1b8429d858b1cb2 0xb8c0fb801b08e2 0x243e0da88351222)))) (q (q (q (w 0x29c417c81e30599 0x324432142cd8676 0x23d437a8373059a 0x1f44ad87170e6e) (w 0x86435a8555191e 0x6c2c4858b1c2e 0x7dc0da88351222 0x1fdc37286e1121e)) (q (w 0x6d200dc6e11482 0x15420fbc01b1c56 0x1c8c0aa808d020a 0x13bc3018605092a) (w 0x2814006807d0a2a 0x1e3c2c4867103ee 0x6c2e685630b16 0x1c1c6c6401b836a))) (q (q (w 0x22dc6418862820b 0x8ae11581f79146 0x248c71e42cd9516 0x12b437282cd1c22) (w 0x15542b581051b6e 0x6c0da86e10a9a 0x1b941e1801a859b 0x36f239bc5d70baa)) (q (w 0x2ffc03b8061127e 0x15342b58555132a 0x105413c8dd28fef 0x32c15d881700ce) (w 0x1b8432187f70456 0x15ac16685d70baa 0x12b425a81b50a9a 0x15546db87f5191e))))) (q (q (q (q (w 0x6c34d86e50e6e 0x223a115c7130e0e 0x20fc41e838105a6 0x8ac5058c89197a) (w 0x6d4370854d0ad6 0x1cdc16685d70baa 0x19e425a8dd68457 0x1f8e03180610fc6)) (q (w 0x1fde03b82471b25 0x3224700874d12a1 0x190c3fb8ac10022 0x175400d81b50dc2) (w 0x323c3fa80670bae 0x15546db84b5095a 0x8ac7458e111c2e 0xb3400d81b50dca))) (q (q (w 0x2434446422b8e6e 0x8ac3f042cd996a 0x1ec235813e8c87 0x2b941ee8a168e6f) (w 0x6c370813b1c76 0xac471e86c68feb 0x73c6fb84910442 0x92c0f5846d0406)) (q (w 0x86403a86e503ca 0x19c05687370fea 0x3a2c7088e170aaa 0x162c2568c8f0c86) (w 0x6d44908c3b0b12 0x8ba10cc22b0036 0x1f14007422b868e 0x36f401346439c06)))) (q (q (q (w 0x1bec006870b16a2 0x17542b58eb31246 0x6c22486e50bae 0x37e4458400d836a) (w 0x1c2e38386fe804f 0x2a2c082800d004d 0x3600d82190dca 0x1b9400683ef18e9)) (q (w 0x188409f400d8036 0x394649410580ce 0x217444388b1113a 0x41409a8eb307df) (w 0x1b940da844d0036 0x3472c858b0432 0x6c50e858b09f2 0x864006844d0892))) (q (q (w 0xf0c63a4105836a 0xf0e08286e50036 0x1e3227ccdad0b15 0x6c1e181050f8a) (w 0x3600d800d14f6 0x2a2c60f86e507dd 0x175c007846b036a 0x1e3400d85d5001a)) (q (w 0x342eb800f08d6 0x4e2082c01b0baa 0x6c2c581331246 0x340da8219089a) (w 0x11ac3214105820a 0x4e609c858a8787 0x6c00683c318e9 0x3062006c1050dca)))))) (q (q (q (q (q (w 0x10544f041058e0e 0x3a2c3fb82ff036e 0x1f8c38387130562 0x19e4139827904ee) (w 0x1b8434d80771b7a 0x3408285d70baa 0x6d410c8449089a 0x17543728c790036)) (q (w 0x342c49141058bae 0x38f41dc8c1f0376 0x6ee06681b51516 0xf0e13c827713c5) (w 0x161c09980671056 0x1a6c60f88050156 0x175c08280cd001e 0x864226801b0baa))) (q (q (w 0xd2a082c00d036a 0x35417f82fb03c6 0xee474589231716 0x6d43708e591c7a) (w 0x9dc69c858a87df 0x1a6c03b8dbd0cf2 0xfbc53d807b08d6 0x6c0da8449089a)) (q (w 0x6c53d8d348c43 0x86400681050c42 0x80c6fb86c68c87 0x1d427c824b03ca) (w 0xfbc31086430f8a 0x1134224801b14f6 0x86408286e5001a 0x19040dd43ef836a)))) (q (q (q (w 0xf0c33c41bb802a 0x6c08281bb0272 0x864226800d07de 0x1f8c39b400d836a) (w 0x41669a807b0d36 0x5dc37289bd0c0d 0x24842b181050f8a 0x17340da878f0b16)) (q (w 0x154200dc01b001a 0x162c2b1801b014e 0x3600685cd036a 0x22dc431832b1679) (w 0xb2444688a3120e 0xafc1ef8bf48037 0x55c6cb801b0e42 0x15542b580ad1816))) (q (q (w 0x6d4370854d17fe 0x263a00dc00d1406 0x31dc0c58721058e 0xdcc1c0838b0be2) (w 0x18f424884fd0dea 0x20fc3068aa10106 0x1e040088e01007e 0x38c47418c890022)) (q (w 0x3450181b50036 0x6e2eb85d50b72 0xdcc1e281fd1b95 0x1754501824f026a) (w 0x20e694800d0bae 0x29e3728e1d08dd 0x1dc0068a030106 0x34a408e81b50892))))) (q (q (q (q (w 0x22fc70440838036 0x1b5436784830cee 0x1c8415f83df0102 0x280c37080830dca) (w 0x6c50081b5089a 0x10cc658800d0d26 0x6e2eb85d50036 0x1c34041c8431081)) (q (w 0x218a082cce70a5a 0x41447488b715c2 0x2b41f18b610dca 0x215c1a98884820b) (w 0x183437a89790ca2 0x339c296870d16ca 0x5de24c813983ee 0x15e408281bb9b6e))) (q (q (w 0x1b842dc800d1406 0x155405681b51222 0xbd420a41058036 0x1c8415f83df082e) (w 0x6dc0068555020a 0x38442eb81b51222 0x18c431641058036 0x4401f8e670d16)) (q (w 0x6d40828e311582 0x4162eb85d5001a 0x120c0f189ed0695 0x382469c8b5905f6) (w 0x34a474587ff17f2 0x28040068a030dc2 0x112403b86d31c0a 0x17542eb81b5089a)))) (q (q (q (w 0x10cc65881050036 0x6e2eb85d5020a 0x147426589ed14fd 0x30cc1f1836b0972) (w 0x3450181b5027a 0x2b40dd4105802e 0x353c0068a030aaa 0x41437081b50036)) (q (w 0x175400d85d7001e 0x292c25c8eaa836f 0x1b9439082bf0102 0x5c3708105036e) (w 0x175c00d800f0d26 0x6c70b800d0baa 0x120c24383fe836f 0x41450086931c12))) (q (q (w 0x34a409980670572 0x3c0da81b7089a 0x342ea85d70036 0x6ee3188080820b) (w 0x20720fbc04b0461 0x4cc03382b90786 0x11346948c331c12 0x1a4c0db8a01020a)) (q (w 0x17542eb801b001e 0x1f8400dc1b5001a 0x6de1688934820b 0x86600687210d71) (w 0x15ac24a804b1a95 0x9c440e8550849f 0x340da836904f2 0x9263238d890492)))))))) (q (q (q (q (q (q (q (w 0x222429682e704fd 0x28244868c110c3a 0x218c65a81b684e3 0x9241e38271111a) (w 0x1b9428b824f132a 0x16242c58a0509de 0x10cc370800d0376 0x6de00d81b5020a)) (q (w 0x1a442c8813b077d 0x280c0db8dc10d26 0x6de082801b001a 0x6dc0068a03014d) (w 0x29e00d858b023a 0x260c36682c50ced 0x1c846e08a050a2e 0x113405381b78b12))) (q (q (w 0x340dd8a03020a 0x29e00d86e1036a 0xaf453c8e191841 0x3a0a082cd9b1766) (w 0x20f463b8ae50742 0x147475084908493 0x2ecc0828c21009a 0x3437086e50492)) (q (w 0x6d470b8e8b0b12 0x162c09d8555015a 0x4141f18248820b 0x2b40da8e8b0dc2) (w 0x4162c5813b0aaa 0x370c103831316fd 0x12440338c21009a 0x145c25286e509de)))) (q (q (q (w 0x6ec238853b020a 0x162417186e1001a 0x38442c58e8b145a 0x29c2aa80ad036a) (w 0x3450181390036 0x162424c8e8b0dc2 0x155405681b50036 0x4ec1244105814e)) (q (w 0x1a4c34881770dc2 0x280c2aa80ad020a 0x162c2c486e1001a 0x29c0da8e8b0036) (w 0x12541108564820b 0xbfc17c8cd70a96 0x36243238c2103ca 0x3428b844d0376))) (q (q (w 0x16240828a0509de 0x1b8405381b50036 0xb0c00a8c308273 0x4fe033813f03ce) (w 0x4cc6c081e31a71 0x281403f807d027e 0xbec3ee8bf8827f 0x34370813f0696)) (q (w 0x281403e81b5089a 0x154424486e51c0a 0x3a2c08281391c0a 0x340dd85890b16) (w 0x29c00d86e1036a 0x1a4435b8c7c820b 0x1c5c20a8ddb009a 0xe7409d87671a1a))))) (q (q (q (q (w 0x3439088fd07ba 0x13209cc1b51222 0x3a8436b8491058e 0x2cba09fc51d0996) (w 0x1ad4345813f19da 0x162c51681390432 0x384437081bb0b12 0x1c840da80a71222)) (q (w 0x29e00d800d020a 0x414053844d036d 0x6d437081bb0036 0x104200dc00d1406) (w 0x31e2053c415020e 0x1a1423581059996 0x1b8400681bb0036 0x4e60da85d70baa))) (q (q (w 0x299403382b90d9d 0x5de3728026827f 0x1c1c09f8eb30272 0x6ec00d8e490d0a) (w 0x4e600681b50dc2 0x6c0dbc6850209 0x342eb85d50376 0x4e609c81b50dc2)) (q (w 0x2fd42aa84830aa1 0xafc1ef813f0daa 0x1c840da8e490d0a 0x6d40dd81b7001a) (w 0x175c09c800d0dc2 0x1b1a09cc01b0baa 0x6c37288fd08d6 0x4fe0068a030272)))) (q (q (q (w 0x1a144908b170209 0x6d400681bb0036 0x6e09f81390dc2 0x6c2e6871f182d) (w 0x2682006c1b5001a 0x90433e864f0d3a 0x39c3a287b315a2 0x238c58089270ea2)) (q (w 0xacc58389d10446 0x2d744d0834d0a52 0x26ec0ea8c13134e 0x23bc42188cd0037) (w 0x9f44788105910e 0x221c5048c708273 0xa920dac139027f 0x15e40da41b7854e))) (q (q (w 0x6d6372800d0b72 0x8fc33e84df0c9d 0x15742b089b108be 0x39c42f841bb8f56) (w 0x866285845b136e 0x2ebc4948c5d16d9 0xf245df86df0616 0x1c2a110c32105b2)) (q (w 0xf8c42088f50752 0x1b9450481b50af2 0x6d44d1889c836b 0x233429488431412) (w 0x23bc372800d0b72 0x2c2c2a341b58dca 0x1d543d780bd08be 0xacc58389150ec2)))))) (q (q (q (q (q (w 0x157407480eb139a 0x1b9462742498a52 0x220c3ec886c849f 0x22a138c8ab112e) (w 0x18c67e858f1016 0x46c0dc815502b6 0x342b885d70baa 0x18344e1408b809e)) (q (w 0x32541a2808b0fde 0xada045c00d04e2 0x22a0adc1b519b2 0x175438c8091057a) (w 0x6d437280810d26 0x376443f408b82b6 0x340ad88cd0116 0x3451a408b8dca))) (q (q (w 0x6e63728d8282b7 0x56c04581b519c6 0x26945af850e8117 0x23944598453181a) (w 0xacc42188f50106 0x282413e895d160e 0x15e41f188cd0a52 0x11c437286a10b72)) (q (w 0x340da8cd90116 0x22741698cba8107 0x338c09f408b910e 0x340da86e50106) (w 0x59c07a8a8c827f 0x20c09f8e5684e3 0x20e37086e5001a 0x4fe21d89291375)))) (q (q (q (w 0x2282152c00d1199 0xdcc55542b78e1e 0x23d447186f50be2 0xafc04086d509fa) (w 0x6d44c486930e42 0x1b9404183df0b72 0x16e45834081849e 0x71c4cf8ace8107)) (q (w 0xdc1ba8bb10652 0x140c27286a2836b 0x6d454282190492 0xb6441780e901d6) (w 0xdc13e83210792 0x30344e8895d0a52 0x210c44e88e30b72 0x16e4040846b19c2))) (q (q (w 0x56c458808311e2 0x20e04083490dca 0x34040846b1cad 0x9c2041c6e50106) (w 0xacc2f585ed09b2 0x27ec4df8b0713a2 0x9f447a85a70a52 0x2a2c2dc894d07da)) (q (w 0x56c04086e50106 0x17542eb8d348103 0xabc72640818102 0x9261bb892e8107) (w 0x1cfc49780870c35 0xfc2043c8a1150a 0x391c5ab892f06ee 0x2f40df8990849f))))) (q (q (q (q (w 0x1742d28545086e 0xd52138c7430ede 0xae61bb83f104ba 0xae464182710ea1) (w 0x49c04382d9105e 0x1d0c48a875d0eee 0x25741598b831c8e 0x17042e185290642)) (q (w 0x9c65c1824e810f 0x2872164cc8f1a41 0x2c043af42f58e32 0x221c2e185c116ba) (w 0x4e4195c8ef11c6 0xea425d890d010a 0x15e45d9837319ba 0xfb413e8081001a))) (q (q (w 0x14a4159895d08d6 0x23bc4d3832a810b 0x14a41598139908e 0x1b94042432b92ba) (w 0xea45d9408582b6 0x1b9404288f2868b 0x227416c8cba810b 0x6d42ad43538a52)) (q (w 0x2e945618bc1010e 0x227444383c9141e 0x3254294884711c6 0x6d64ae83ed121a) (w 0x9c64ae82711229 0xa9c025833f0469 0x2a9435488c110e6 0x9c4281845b09ca)))) (q (q (q (w 0x3ac07480870ab6 0x283c186885d03de 0xc841e482d91906 0xacc423889d150a) (w 0x338447181b50a52 0x56c042808103d6 0x23c42bc827d0dca 0x4e400d40858dca)) (q (w 0x257442388ef110e 0x2eca043c5290566 0x21c45a41398746 0x15e423583450272) (w 0xbd4042815b04fa 0x22c209cc0810dca 0xbd404283531516 0x1b940ad81390102))) (q (q (w 0x4e62e18b8e810b 0x2160ad80850371 0x22ba0adc2650c35 0x2120dac89b0792) (w 0x2b45dd40858dc2 0x11044a5854703a2 0x7ae33e86a28373 0xce01b8033178d)) (q (w 0x1a9201bc3c9113d 0x245217ac6a3103e 0xbd4497867f12f6 0x269c72385291706) (w 0xbd64dd8baf1826 0x9c21a2c5291955 0xf242948a5512f6 0x3a4271427185b2))))))) (q (q (q (q (q (q (w 0x1aea1a9c75d0e72 0x26844d389c3175e 0x2574723860d1376 0x6c56243559706) (w 0xbd45d7806f0b86 0x2e0c1a689bb134e 0xa3c043401b9c8e 0xaac195810480df)) (q (w 0x135400d806f0d4a 0x1bc404280811a3e 0xcc2bc88e30fe6 0x2334458800d121a) (w 0x2d5a037c00d0dca 0x257435286a3170a 0x20468f40879642 0x7644394105810a))) (q (q (w 0x4f42a28d471576 0x258448a80ad02ae 0x7441e383cf1776 0x211c09c89bb0036) (w 0x15e447183a90de2 0x1354190895d0a52 0x22c400688cd020a 0x1b9400688cd0066)) (q (w 0xab4352401b80de 0x3400d8b9880df 0x6e37288ef0dca 0x1b9400d8cd911e1) (w 0x23c4671808a820b 0x1b9408282a50a52 0x6e37288f30036 0x1d82045c26904b1)))) (q (q (q (w 0x1284583867f0b86 0x148c3d687b708be 0xb7c21d873d000e 0x32ec4d089cf05c2) (w 0x14a441488470ffa 0x1c7452f410591de 0x238c082889c84b3 0x31e426a8579119a)) (q (w 0x1c743508b2d04b2 0x3404286e50036 0x262450482b6820b 0x1b9400d8259020a) (w 0x3a405e401b801a 0x1dbc558830d126a 0x2d7c21d86ef0e82 0xa92082c529150a))) (q (q (w 0x6e372801b1b06 0x148c1a980e9166d 0x355a147c7410ea2 0x1c2467442a58c1a) (w 0x20400d8d8d19d6 0x1f3439d8c88856f 0x5ec0428e83001a 0x248415b80810036)) (q (w 0x2eac082417b8036 0x4c01c802f003a 0x14a42a2800f0022 0x2f2c19083c71706) (w 0x346b083dd1ae2 0x3a0c3cf83e51912 0x322400780130022 0xf9400682b7010a))))) (q (q (q (q (w 0x363c330401d82f6 0x5ec388801d0966 0xa5a00ec01b0102 0x6c042801d1242) (w 0x1ddc09382b8803b 0xc340748525051e 0x11745ab402f85b2 0x10ec4e384290426)) (q (w 0x2a14138802f0c1e 0x37fc1908b830a52 0x238c458889d11e2 0x2334019895d108e) (w 0x31e40b18641037a 0x15e437285890932 0xd2400e800d010a 0x29ec00d80811516))) (q (q (w 0x7fa00dc0810036 0x1c84687401d839a 0x3400d8e64805f 0x356c2a1401b8dca) (w 0x6e00d88088067 0x6a01cc6f311a5 0x1c6c70f401b8dc2 0x9146ca40818036)) (q (w 0x35b403b8e0706c6 0x6c2e6807b00fe 0xa643ed407787c6 0xf8c30d81d100ee) (w 0x1b942e689371412 0x1b1c38280810036 0x1b9400d871b0e46 0x206669801a80ef)))) (q (q (q (w 0x1f6a042c6e511ea 0x17341f18717053a 0x1de03b80850036 0x41646683451139) (w 0x23bc372800d00ee 0x2a542da40778dca 0x6c2e6800a824f 0x17343728d1e8017)) (q (w 0x27f20bdc01b00ee 0x273c4d088450112 0x1bcc37a860d1376 0xd342bc8e471236) (w 0x135437288cd12ba 0x214006801b0bc2 0xf44544408982f6 0xe3c5ef8089079e))) (q (q (w 0x233437985af0dea 0x2140bd84d50dca 0x1c7c4788321001a 0x1c8c45886e50036) (w 0x1b9447786e50036 0x136c50c86a28113 0x6c3728afc82f7 0x2c32044c0850112)) (q (w 0x232109c01b0b9a 0x182430181e50c6a 0x221c27484a5195e 0x162c2c4813506ce) (w 0x383425782130e2e 0x173448d86f506e6 0x31e41f6800b0036 0x1c5a046c00b0dca)))))) (q (q (q (q (q (w 0x23445883dd161a 0x6c2e6800b18f2 0x1dc04280890dca 0x1b9400681048017) (w 0x290437288ef0016 0x269c09f89a08017 0x11ac37286c480ef 0x236574835e8113)) (q (w 0xd640e2809d02c9 0x283c4d68c4906ae 0x22741bd83c915de 0xb6444e41058642) (w 0x192447a88b1020a 0x1c6c0448579020b 0x2c372801b0e46 0x31e209fc00b1242))) (q (q (w 0x20408283e7168e 0x17342bc86e50112 0x3640c441658036 0xcf4101892d014a) (w 0x9bc1338273080e 0x33b420a84130582 0x6ac1f386e5001a 0x373c00d85cd090a)) (q (w 0xf9c0b2871118f2 0x15e4042810518c2 0x6c2e686e50112 0x36005813f0102) (w 0x20613982790829 0x21633387eb0d9d 0x32044c6e511e1 0x2c00d85cd14f6)))) (q (q (q (w 0x3618f88628017 0x2e370800b1011 0x6e4488cb505e5 0x230c306888110f5) (w 0x4140ed886a820b 0x73c0fc88ed1122 0x245c3f8801b03a2 0x163c61983650bba)) (q (w 0x3374056893d15ea 0x395437f855506e6 0x2c39a80291d5a 0x213200dc00b1216) (w 0x395437f888b06e6 0x240c45a83211d5a 0x2c39a801b1202 0x2c6a88d1a8037))) (q (q (w 0x159c49e8af68053 0x1bfc2a6855519ba 0x242c0148ead1caa 0x1cd200dc01b0016) (w 0x2c2fe8b250bee 0x6e005801b1216 0x2244014c2231889 0x186c42188d51072)) (q (w 0x416484860d121a 0x2f24444802917e5 0x233c416884b11f6 0xdcc3fd8029820a) (w 0x1bfc1d487350dfe 0x41600587350b72 0xa445d8d191121 0x882014c8ff1342))))) (q (q (q (q (w 0x110c21d89bb181a 0x22ec47687fb114e 0x16e446a8839109e 0x23fc484860d0016) (w 0x2c2dc802905c6 0xb440934029820a 0xb2a082c3210c1a 0x31452d87850b0e)) (q (w 0x22445dd83a90f36 0x7440fe8a9b020a 0x319c6f484331376 0x20e442788bb0ff6) (w 0x2c2bc88d5101e 0x178400588ff0b72 0x6c01485cf0b96 0xd52014c00b1212))) (q (q (w 0x37c445d88a70642 0x23fc00588d51072 0x6c01489090016 0x6e005890b0016) (w 0x192a014c04108f1 0x2c47b410589ae 0x1aaa00dc01b024f 0x4fe28589df0f2a)) (q (w 0x15ac3d183b71535 0x19f409f88c7088a 0x213c407853b14aa 0x7d209fcb0b0d4e) (w 0x1a942858a4718ae 0x2c8c0ea813f0d46 0x26ec29d8b5d05a2 0x4fe4d08b0b0d4e)))) (q (q (q (w 0x3e42ab820b10f5 0x2a6c19d80e51436 0x7443b8897710ce 0x219c07281ba82cb) (w 0x59406987a3114e 0x22446ee8471088a 0x203c29d83ed027e 0x1a9c21989bb1072)) (q (w 0x2b44d08b0b11da 0xc9c0698866827f 0x15342aa813f1afe 0x4fe00589a10866) (w 0x6c2dc800b11fe 0x6ee005890482cb 0x2c04493416582ca 0x2cec65588a6838b))) (q (q (w 0x74407481c51122 0x1fec4dd89d11536 0x23fc47688d51bd2 0x2c2dc88431072) (w 0x3aba0b2c01b02ca 0x2e0417741c58e56 0x26ec2da82d10446 0x35fc44887fb0c1a)) (q (w 0x20e442788ff11aa 0x17840058579101e 0x6c0e2872b12da 0x2424005890b02ca) (w 0x59c186401b8016 0x37a409c416582d2 0x3942398a1a82d3 0x231c2b380ad10ce))))))))) (q (q (q (q (q (q (q (q (w 0x10cc715854d0aaa 0x2c45d87fb0642 0x2d5c33f86a48407 0x2f8c0c881950b92) (w 0x159c056843f10ce 0x38ac2a68555118e 0x1fec190843309b6 0x203c41c884f1176)) (q (w 0x80c00585e10af2 0x1cd4482800b11fe 0x71409f42038016 0x23fc00d8a1d0406) (w 0x2a84691413f8016 0x37742e188910eba 0x984476884f1072 0x142c35186ab0cfe))) (q (q (w 0x26ec30688ed118e 0x82e00588ff09b6 0x1aac33f820d1a0d 0x2f8c07c85e70d46) (w 0x219c2e1832701ca 0x136c10584710ad6 0x15342aa80ad027e 0x23b44dd87fb0866)) (q (w 0x2c41c884f11fe 0x287410181c507da 0x242a09fc1bb0036 0x156a09fc13f0016) (w 0x1cc29985c108ba 0xd43c3878b0e7a 0x1bfc35687028377 0xd43cb81f4838b)))) (q (q (q (w 0x6fe0df828104c2 0x80e2f088311399 0x308c06a827700cd 0x10cc5e8420b85f6) (w 0x84e4e38bdd0bd6 0x1b7c3a085370b65 0x1bd45ba82e50726 0x7545ae860d0de6)) (q (w 0x2bc17842219376 0x349a111c33105ae 0x69c51f424588c6 0x10cc6a1426f81da) (w 0x345433d8ccc84e3 0x241415382bb0d4a 0xa0631c8549046a 0x15b42b584330c49))) (q (q (w 0x144423284950922 0x242c14081fb1a2a 0x12c137897f155a 0x2ab2140c3410c72) (w 0xa043c284631a4e 0xd0402586391936 0x28fc20482348503 0xd04025803b1872)) (q (w 0x244c49588f4852f 0x124437384330016 0x212453685110ada 0x102c204800f056a) (w 0xbec4bf804b0576 0x1bca007c34104de 0x2c47a829d9256 0x2124536856d0dce))))) (q (q (q (q (w 0xade1a0897f0686 0x3644236801701e1 0x81403f82a11496 0x2b0428884948573) (w 0x40c15c81fb0c56 0x1b9414041038096 0x134465f8d428503 0x352215cc4330782)) (q (w 0x24c447188cd0e76 0x144415c849109ee 0x1c5a15cc8511582 0xa84373800b0bb6) (w 0x22f414082b900fe 0xfec20682b50206 0x25fc02581b3034e 0xec41d7839d155a))) (q (q (w 0x8540f181d105f6 0x2072081c34105fa 0x1444397849109a2 0x9bc1f58ac1082e) (w 0x18a43158d27052e 0x15b415b86e503f6 0x854081834314da 0xe74556897f0096)) (q (w 0xd0417e81e305f6 0x124434a82708207 0x9be23285110c5a 0x293407682450075) (w 0x78c556897f04de 0x44442482bb05fa 0x8d42048a6d0ada 0xd0417d804b0206)))) (q (q (q (w 0x24ac5e38038848b 0x2c693845711ea 0x36c07686e70076 0x20045e640398ada) (w 0x29340788017001e 0x212453682450072 0x78c1fc840b056a 0xaec4bf8aad05fa)) (q (w 0x40c11a84090222 0x1b9c025834105f6 0x8d420582b5048a 0xd0402582fb0206) (w 0x33b46928066801f 0x124c0d684cd0073 0xd040258a6d092a 0x8d44b5840e8077))) (q (q (w 0x40e03f807b0576 0x91608182050469 0x9be495859311bd 0x3a138c34112fd) (w 0x24ac37b42818202 0x23ac4f788de852f 0x15b406d8297852e 0xdcc47b800b0ad6)) (q (w 0x16ec10942a18766 0x234c47588df0b26 0xd0415082fa8427 0x18e414041018202) (w 0x144424841018202 0x8d2150c4650503 0x19a15ac1fb0576 0x133415bcced142a)))))) (q (q (q (q (q (w 0x118c06784950926 0x60c0d3807514da 0x12c64d810101da 0x3c215cc6390682) (w 0x119401d82e5818a 0x18e415a82b9149a 0xee08083410096 0x33b403382c10489)) (q (w 0x3a122c0a5088e 0xa7410942b985ca 0x146c267817d0e06 0x79c17b842f00ce) (w 0x29412282330926 0xec025807d1856 0x69c53680cf1092 0x84e08083410572))) (q (q (w 0x21241098019190d 0x12c15c807d034e 0xa5a109c03b0202 0xecc6a3423386e6) (w 0xa74475424583c6 0x5f41198e62852f 0x8ce12280db0782 0x9be294826f0a89)) (q (w 0x9bc14ec9ef1191 0x323c0be82b9852e 0x9145198233091e 0xadc0c2863d01b6) (w 0x316c15c42338306 0x146c26784c702fa 0x8cc0528447091e 0x60c15b80ad01b6)))) (q (q (q (w 0x115c5e388cc814b 0x69c53680cf014a 0x36c1a0804b01da 0x296109803b0202) (w 0x17ca0bec00b0dcd 0x237c4958bcb1456 0xa5c5e389ef08ae 0x25fc119c297053a)) (q (w 0x46c0c581b301fe 0x36c1a0804b014a 0x84c31f817d0202 0x19a01dce8b0076) (w 0x6b453640a58e9a 0x4061a080cf01ff 0x18f42888cef0e05 0x46e2238493091e))) (q (q (w 0x260408d8e6d00cd 0x4041228bf10766 0xec08b80c501a6 0x1b9a08dc04b0682) (w 0xecc053871d0e4a 0x118400982bb08c6 0x4041228bf1034e 0xd0408b80c501a6)) (q (w 0x29e01d83a50096 0x744109c9bb11fd 0x101411686fd053b 0xecc05383df12d6) (w 0x69c23080130576 0x4041228bf1074a 0xd0408b80c501a6 0x1b9a053c03b0096))))) (q (q (q (q (w 0x29c08d42b9989e 0x176c00585de814f 0x78c68b80108237 0x12c4c0811a8023) (w 0xb9601d83a5034e 0x9bc2f6892b11a5 0x18fc0be829705eb 0x16e417288270c72)) (q (w 0x45c06980ad1302 0xe940c5804b0682 0x2f72172c0a70076 0xbd413788c90ab2) (w 0x2604119c233052e 0xd0408b80d3015a 0xec1d2818b0096 0xb04640426f814e))) (q (q (w 0x144403382f583ce 0x12c31c8465092a 0x40613781270202 0x16240c580ad0465) (w 0x69c008803f085e 0x34c05382e50202 0xd0408b80c51302 0x4601d83a50096)) (q (w 0x18e415a80131909 0x12c1a0811701a6 0x40401d83a5034e 0x49c11940118022) (w 0x34c0c580a70022 0x45c4c083a5015a 0x4601d83410096 0x31fc24884470079)))) (q (q (q (w 0xd0402582c70a3a 0xd040258b1900ce 0x15ac2b68d86807f 0x6b451f40a78022) (w 0x40601d8341019e 0x111c00984610501 0x1e8402886f28027 0x17b42dd88d880a3)) (q (w 0x164c4be41179256 0xa5c08b88d311be 0x2b451f818b02fa 0x15b401d8341014e) (w 0x29e008856f0ad6 0xecc1a082c71d1d 0xecc2678702822f 0x42408182048467))) (q (q (w 0x8d405383b30022 0x32040f183410096 0x40e053834112fe 0x81638e83e10825) (w 0x9145f880130dce 0x19c13880c50212 0x12c08182c10576 0x442b5856f0682)) (q (w 0x4e05383b30202 0x1c741f58e9d1b91 0xecc1a082250832 0x50431a8225081e) (w 0x42403283b30682 0x1962081c0c5048a 0x84c49182258956 0x81403e869f03a2))))))) (q (q (q (q (q (q (w 0xecc1a0810305f2 0x9145f8810902fa 0x330c1094103818a 0xa6c1ef822d03a2) (w 0xaec207829f0546 0xecc1a081090206 0xada081c34112fe 0x4243a6824518d6)) (q (w 0x40c01c8067018a 0x12c05381170026 0x442b5856f0682 0x18e417a40138202) (w 0x111c24840398026 0x9c40628bf108c6 0x12c31c8c9b0466 0xe403380130682))) (q (q (w 0xb2416540a78202 0x4c31c856b0ada 0x3452081c0110096 0x14603a80510016) (w 0x442b682a10206 0x12c31c8c9b056a 0xe403380130682 0x14203ac0a70202)) (q (w 0x14203cc44700f2 0x1e4150807508c6 0x326c15a80110ada 0x4c1a0804b0c72) (w 0x29c080803900ce 0x44062800e8023 0x1b42007c0130c72 0x1474150868d09a2)))) (q (q (q (w 0xfc2318c388023 0x2b040d38111018a 0xb1c2a48c810022 0x326c01c8067001e) (w 0x4040098639056a 0x3e1a0804b0076 0x152464081f903d9 0x12c00782c70682)) (q (w 0x1cb42b58d648023 0x106457383e10e52 0x9dc13482751c8a 0x320456081a70022) (w 0xd0415a82c70a92 0x37a42a340118096 0x61408d401391aa 0x23ac2c988d28073))) (q (q (w 0xdaa01dc92b11be 0x311c485403f99ba 0xdaa028c8bb1122 0x1f7a03acb491916) (w 0x261c41740798256 0x22e42ce88aa814f 0x40e2948a288203 0x151c08bc4411189)) (q (w 0xc420f6cbb50257 0x37c2102c82f1aea 0x2ea2116c3c706d2 0x8ce1b7836902fe) (w 0x8d66f4800b0205 0x226a122c5291195 0x9be457885b1906 0x80e47085310405))))) (q (q (q (q (w 0xd5a124c3790491 0xb43764271847a 0xa5e19d8e6e8503 0x2b4069854511a9) (w 0xce46798866853f 0xaee05b8544856f 0xb2646a85a71215 0xb9629986130dbd)) (q (w 0xbd6030824d1985 0xbde5d1827917dd 0xcae295844117b5 0x289a1a1c63317d9) (w 0x12521a2c2c70c7a 0x6ea1a9c5210c7a 0x3542a8435581d2 0xd8e1d486fe86bf))) (q (q (w 0x258a1b2c4d10a99 0x10742a343818682 0x22b21c7c73d15b2 0x2a5a1d0c8bb0016) (w 0xc5f282ed029e 0x7240ff400383aa 0x15b402583528393 0x34b4408891483ff)) (q (w 0x1a8c3528501148e 0x354033435385b2 0xede4f788ec874b 0x46c5e284d11605) (w 0xefe57d858915ea 0x8aa133c267011d 0x14842ba422b83ee 0x34da1e0c6090c0e)))) (q (q (q (w 0x32da1e1c68f0d1a 0xf6c20a43c59966 0x1ec12b83e799be 0x2354708889087d7) (w 0x94c45389f915be 0x11a46bc842f128e 0x231c0fd834308ae 0x2b406a805087df)) (q (w 0x10ac4fc88d50aaa 0x22ec190834308ae 0xc2c1b98b5487f3 0x219a1fdc6db0dea) (w 0x266c44883ff98de 0x115c47085311236 0x10cc0e884310b1a 0x262c30c861b11aa))) (q (q (w 0xc841fc81ef07f6 0xfac12b88bb025a 0x231c3338a4b0032 0x242c1f78d37034a) (w 0x146427e85210cc6 0x1b3c32a8a650daa 0x5821fcc6830c66 0x262c46a80cb1356)) (q (w 0x4b445d832107f6 0x7e442883eb007a 0xfae0d2890b03de 0xfe41f58d010685) (w 0x34dc46386671496 0x1484331890b07de 0x14643678a6509fa 0xfae31986830daa)))))) (q (q (q (q (q (w 0x55c448836f1a55 0x167446a855501aa 0x238437a86f306e6 0x1a0c6fe86611966) (w 0x198c485866714ca 0x242c1f78d3707d6 0x299427e85190a42 0x242436786d50cc6)) (q (w 0xa3a1f5c6330d06 0x2d0459f841b0b42 0x12dc29882d1131a 0x308c659889111c2) (w 0x1b342638067028a 0x213c41c880f0cb2 0x242c0b1807d0d06 0x394088886687df))) (q (q (w 0x14462f80ad01b6 0x299c30440519122 0x69402881a5074e 0x229c1f78a650d86) (w 0xc840f7890b104a 0xfbe48482a71176 0x1c0442884c719b9 0x198c32d86590d9a)) (q (w 0x86c10a821d07de 0xb1c16186330d06 0x147c36643ef87d6 0xdcc53343f98cca) (w 0x209445386090dea 0x196433186c31216 0xfbc1a183c5034a 0xb1c45d8321054e)))) (q (q (q (w 0x18cc1fc80671212 0xfbe1f582c30d06 0x6bc6848e2506d5 0x854611889087f7) (w 0x13d41a1891b0436 0x209445383fb0c12 0x146436686631216 0x19c1f78d3707d2)) (q (w 0xaf445d832107f2 0xfac15382c70586 0xfae31986831212 0x330446a859d1319) (w 0x4c461180751122 0xd0c01e821b042a 0x208432c8cb70962 0x18c48588bb0d06))) (q (q (w 0x34dc53988e107d2 0x20944534075857a 0xc84485807507df 0x22ea03ac2a71176) (w 0xfee15383ef87de 0x23521e2c3c50685 0x263462184058b3a 0x238421682d10716)) (q (w 0x8546118cb31122 0xfec32c83c50436 0x1a0c031807500fa 0xb0c45d83211216) (w 0x3345da88d480eb 0x242c02882fd015a 0x1460f788bb0642 0x15b41e2cb4f0abd))))) (q (q (q (q (w 0x115c2348531092e 0x12ac028803c87f7 0x86c10a821d0cb2 0x34cc470806703f2) (w 0x146161868300ea 0xfec2af804b169d 0x1324255853108d2 0x1441a184570cb2)) (q (w 0x2384033863300fa 0xb0c34180751a66 0x14452e8d3680a3 0xb0c341807500ce) (w 0x30d446a4051857a 0x1964264854d00eb 0x1a0c0318d3311c2 0xdac45342158586))) (q (q (w 0xfa443380e5133a 0x6940d7815d02aa 0x144300821500ce 0x1b2c36082c3057a) (w 0x22ec19087271216 0x119c27d40518e5a 0x2a6c0ab8cc10b72 0x1674760836b11aa)) (q (w 0x1bcc32a83731122 0x19cc29886f51236 0x25e46b488a711c2 0xfa4532890b0d06) (w 0x28ba0abc8bb00fe 0x224411582d10716 0x32dc2178a6b08d2 0x7ec1a1825306e2)))) (q (q (q (w 0x25e445381571a6e 0x1cb445d83210cce 0x14434186330da2 0xfac393890b1212) (w 0x58406a88d482af 0x1bcc1b988910b3a 0x242c47086f51236 0x55c09681a51b76)) (q (w 0x29943338979114e 0x242c31986830da2 0x1c9c028872d1176 0x2c420abc90907d6) (w 0x15340d2c8d518ce 0x19a0d7c8e1085a 0x162c5488d37048e 0x6bc58b8c3b1b7a))) (q (q (w 0x1464290865b0cb2 0x55c2fc85ff0d7e 0xfac393890b0d06 0x199428f86d082af) (w 0x24241f5805102ae 0x1962028c6330d06 0x19943688157898e 0xcec01541af8d06)) (q (w 0x196c24085490462 0x6bc1a184eb059e 0xb1c34186330da2 0x7ee72588a68057) (w 0xedc1e382d911c2 0xc9c0728311061e 0x13a4576801110ce 0x1b440d789090cb2)))))))) (q (q (q (q (w 0x7bc16386830c66 0x1892015c0510056 0x35fc147421598ce 0x4e46fb82650b56) (w 0x183c0e886f50de6 0x187c36c86db0c22 0x213c41c880f0c32 0x86c21987d48437)) (q (w 0x5144768909042a 0x2cf41e381fa8437 0x3844056889114de 0x28c445341fb8aaa) (w 0x29bc3c28b3d078e 0x354065815f1122 0x7bc1a1421d815a 0x1544448847d18be))) (q (q (w 0x7ec224821d155a 0x3acc433832701ca 0x7ee31982c7035e 0x23840fd82c90de5) (w 0x299410d890b146e 0x1ccc16381af0056 0x23b431989091216 0xee4760402b80a2)) (q (w 0x71c1aa41fb80c6 0x229c053899d0516 0x2e94381837319ba 0x20e440781fb1122) (w 0xc844768207109e 0x29ba053c0631176 0xeec66e81c79be2 0x29e053870300c6)))) (q (q (q (w 0x1c0c1358d330405 0x2762101c6630cb6 0x238441884910a62 0x19c69984c9098e) (w 0x29d210dc6630cb2 0x229c6f881f705b2 0x86c16182f504d2 0x29c10188670096)) (q (w 0x1a0c32d88ed0c66 0x1ca445d83210cc6 0x7de02889090056 0x62c0c480ed1535) (w 0xf44a0836107ee 0xdcc1a181f910a2 0x1c0c2348d370a62 0x129c47088310bb2))) (q (w 0x196c0338d330956 0x242439488bb0642 0x1b4416182a719f2 0x14432c81f71942) (w 0xac33186830c66 0x7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,13958435557536798704387263746931818500),(3,15089733908562725355524),(4,1153060606049755323),(5,2089179),(6,1116976278525190201),(7,905329640121639065),(8,596757225156414555084433989785),(9,139652204363796),(13,9150666053128334041212),(14,95668988608679),(15,10201006085),(19,126456723619992),(20,75321915809860),(21,636377956280507028614869213353),(22,129758144454851),(23,9408924974309583626430),(24,528130862587728608763308392004059899494404),(25,15287846159383145326750455755580768262),(26,1324083581899038754),(27,1053944574500151359),(28,123160269275287),(29,1135030266031145053),(30,636377956132901547528997380252),(31,1139522868662984858),(34,14462607681895216250904),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,76775940216086230847987881),(47,15089778950057228369924),(51,13691617436),(55,62129789476909),(57,14942214005766452543494),(58,139652204830811),(59,32341901805846840140234758),(60,815238954265788563),(64,9445800424966601416864),(65,653666495553708809799954890776),(66,9445818464107142906029),(67,279807697474833153467206565894),(68,17114726512),(69,1053937981793280162),(70,698225385275557809208145707031),(71,1080961229026328744),(72,633898146676441619514552549552),(82,61662338058802992224895112),(83,628950013222935919615953576057),(84,1269911),(88,14124589081765086717061592231679492102),(90,292763114783580182),(92,46733271146521),(94,10182836931263069331474),(95,10182981046451145187346),(96,10182981059645553156114),(107,1080978823360118984),(108,116558635663509),(119,10604445847),(120,10604437650),(127,534850852614991881575043637396),(128,9298113881829974696000),(129,14631469139),(130,495454789460172879),(139,1135017065582338117),(141,123160269275294),(147,1884379),(149,9298059801250513960980),(156,6510231583),(159,74962256307225113039700089),(171,1071986469458550989),(173,6577168429),(178,30789681291295),(180,139652204601375),(187,140200618967192),(189,62129789616207),(190,16644882651),(206,10625612834976808796184),(207,10625756950164884652056),(208,10625756967207516225564),(210,1144030867007447131),(215,8892389116999288594608),(218,1008911882130292799),(219,8781505959233354866731),(220,76471457988114277001216073),(221,16117822538780864359883541703590723588),(223,288257316871266341),(226,139104396107964),(227,1144019870952095896),(228,95668787273893),(235,8633932013241286017178),(239,10773132750418941878306),(240,71335294173751263377039523),(244,94569275629730),(245,62129588273231),(246,9298059783108572102676),(250,11215908654132681343016),(251,636377956132901547528997642409),(253,1139510222869733529),(254,8523323606392395554974),(255,8892344063958369771673),(256,126455112851618),(258,837753097735831590),(261,71636714043979869497786549),(263,499930348118155300),(264,752701396169895883961522225160),(265,17047568420),(266,1144037464883134589),(268,153823748644447769285148617247410628902916),(271,46734747664413),(272,309517352129172953714269405188),(273,544964694386090003),(274,1071986469458518211),(276,70729539901773598943952916),(278,1144019871086231615),(281,9372022455321128034474),(282,1736787),(290,123159530176595),(292,118779765975004035110010884),(295,4382250252102630294481007007933782284495273988),(296,1058459173606678686),(300,140204712665275),(307,1080961229026320552),(311,1008911882130751584),(312,3947882487940049682479),(317,8191340774156913901748),(319,8633760831917707952178),(320,76775497467198066015035554),(321,752701396206807393104721936416),(323,737844302162181460226912567322),(327,914434009946566418066521127126900178807734276),(329,42540184507731616755210300618272317615),(331,869297544567824553),(334,17047568549),(335,9371761225099645780050),(336,70126220865768382243831944),(338,7181344821),(344,1067465274222354596),(345,671751),(346,70126220802706440843501704),(347,628935202295031984287226732585),(348,2080998),(349,414377900465430553),(356,1144052858045079645),(357,1040442578087477443),(358,136352328220729),(370,7181197362),(378,1139541563380555949),(379,140204712927405),(388,53881573007383),(394,114345842734905742341830058110073094324228),(395,1144037462735388731),(396,810737553594581141),(401,27490542469145),(404,4169256928722958065705),(405,68725584339017),(409,4169292959168036372505),(418,8892402623947866644649),(420,140204713058539),(425,7950984372328486831909679623438342),(430,126454038511698),(431,118761551470749),(433,140754468430005),(434,130306625151181),(440,1058472919582498986),(447,265743167897444377),(448,77380144655278988214927513),(450,68725181472797),(455,973046563171566498791085359108),(458,1541621604640814286542195166150660),(460,2515206976177037316018260806860804),(464,12885639232),(466,959378882964062357),(474,139101912703165),(476,139101912670389),(479,623994324020018705617053614277),(480,633900262407274883261364699288),(481,132507192058014),(482,139648177946694),(499,77378779596215884910428319),(503,9371810782835877806128),(508,77380144857965714686615757),(511,9371905355682227191832),(514,1144030861974020187),(529,2767335909264548052996),(530,1468227909583437895),(531,3652793136153727483908),(534,119860593516741),(542,562996688169050185),(546,11953868503918762827842),(551,614091105568215146606508966081),(552,126457663258823),(554,130306356609221),(556,6308831299),(559,1468216364308684866),(575,1080969471201894459),(581,1541591888941272553707278082113540),(582,9445746397715199697053),(621,7584079951),(625,5503574038),(633,373832857959227418),(642,436900847008981065),(646,12396644407632502292552),(657,14647012050793696116740),(658,14794586003383372529668),(659,14942159955973048942596),(667,14647124667723489001476),(676,72846303896839356083912840),(692,959374484850303128),(704,423388948615307290),(729,1947341606001797778061369811271684),(750,139653010940079),(759,11953913544313351503941),(765,72846451614928575923609761),(791,102265185853589),(794,977384485380456601),(797,53880633597987),(814,14294753301),(824,138554573168874),(851,53332622811205),(855,8892407134146174632096),(862,126456723619965),(868,1080969473886650427),(885,105564391546937),(887,14794631044877875544068),(906,16040845503),(920,986392784549527711),(924,14351864145614343290884),(925,8389402709),(926,14499438098204019703812),(927,1769969080590188548),(928,14610163604140780027908),(931,3187007),(932,15089787958356128956422),(935,3252489),(936,14315015698961427202052),(937,2271818057305997054198241195851780),(939,3252501),(940,14942204997467551956996),(941,3252517),(942,14351918195407746891782),(944,14610172612439680614406),(945,3350805),(946,3350821),(947,72844901930781155104465056),(949,8707732500335073534116),(950,74961259993876903796965417),(952,959372836052836505),(953,3186971),(964,3252519),(970,1541621601013594069809542570573828),(973,139104060137653),(978,3252549),(979,3318085),(981,3187015),(983,3252551),(989,140754468569269),(993,2515256503451195987853398637674500),(995,6174711881),(996,3187055),(1001,160532120567848),(1003,508942496047783977),(1005,104466155389053),(1010,98959805005829),(1011,918837140468826260),(1016,9371954918369550155922),(1017,1736709),(1021,17047568452),(1026,14966522007),(1027,983045),(1028,2089080),(1030,1085498367852232860),(1033,8892402629444485013660),(1034,131403384914083),(1036,92369178271801),(1037,959372835851509917),(1040,1071985916682657955),(1042,562985691509096496),(1047,34088820342822),(1048,139653010899039),(1049,14462535602308395532312),(1051,17114546266),(1053,1008926177526276180),(1062,959374476796428341),(1064,102266125508775),(1076,837768498012176421),(1119,1067459227311104173),(1150,1148550411030372527),(1158,105565196853305),(1160,959377234703327385),(1162,14462598659850004201478),(1163,8523382158137434161310),(1164,1008922878186094661),(1165,8389140533),(1166,869299194237984922),(1167,9408924951216685138086),(1169,139104127639708),(1170,1351778),(1171,210470662604424519479910858758),(1172,188186834760201105790816354310),(1175,14499483139698522718212),(1176,1071985916615409820),(1177,1139541013624758459),(1178,34088618967065),(1179,122060489056403),(1180,986391685037809818),(1181,972894627433300004),(1182,140754468577483),(1183,9298240007367009075354),(1185,7382851658),(1186,103366240927781),(1187,1085496718316355754),(1188,1071985917487964323),(1190,17114595424),(1191,6107602949),(1193,102258339913733),(1194,77380144655277889508679840),(1195,1148524020402397338),(1196,118761551667395),(1199,9150593983987880206434),(1202,1144036913785069742),(1203,118761551667401),(1204,139104396091548),(1205,113262516822174),(1206,140754468479157),(1207,986392784549527699),(1208,8120606725),(1209,53332488708122),(1210,508960090515644448),(1211,869297544769216676),(1212,8389140539),(1213,7449755727),(1214,53332488708128),(1215,1139516820946329748),(1218,9445818460806728736944),(1219,139650862145595),(1220,16980517057),(1221,6577365065),(1222,68725651284021),(1224,544971292999589924),(1225,35738087759904),(1226,98966449619093),(1227,62129789739081),(1228,292764765124861984),(1230,35738087784470),(1232,876612),(1234,6577365069),(1235,7181344845),(1236,954852741670437013),(1237,1548413),(1239,6308405267),(1240,1751945887061426180),(1241,6577299529),(1242,959370086870974617),(1243,62128917127216),(1244,117111478493332),(1245,876580),(1247,6174711828),(1248,959354142140342419),(1249,6577365042),(1250,6577365051),(1251,6174711876),(1252,50583239802953),(1253,62129789476905),(1254,6308904985),(1255,7181344841),(1256,6308929558),(1257,252230719546662932),(1258,828761847171620956),(1259,6577340469),(1261,292768064599400474),(1262,17114234932),(1266,32989107363876),(1267,869298094323605652),(1268,6308978713),(1269,1613922),(1270,9408924974858399916207),(1271,6510305302),(1272,6308978710),(1273,58829375422499),(1274,24483441382610166218039332),(1275,4169401060404647960601),(1278,62127776210985),(1279,270248416993779748),(1280,128657827389637),(1283,544968544220520489),(1284,15705358435),(1286,7084401006900703273116),(1288,35738087784486),(1289,17114284090),(1293,6308806681),(1295,4563836969),(1296,131957302050973),(1297,1459212463857270820),(1298,138552692867132),(1299,72846562326919315621159088),(1302,123156108107928),(1304,1058450378654703779),(1305,8302034751047589240992),(1306,17114497108),(1307,8389402715),(1308,7121298999197035692195),(1309,62129856700464),(1310,1736788),(1311,60755311598650549368701076),(1313,959370086870884409),(1314,1062978717293699247),(1315,30789681422383),(1316,1703910595355922394420617379184644),(1317,9445818464106941358256),(1319,633893007081312119729128022171),(1320,680004),(1321,6308978758),(1322,61026653847599),(1323,68725651185693),(1324,68725986730013),(1325,8744810636617775857818),(1326,1071986469458534605),(1327,140754468479163),(1328,1058450378654703789),(1329,252230719546728493),(1330,132507057873052),(1331,122608164495519),(1332,9445602264933326889115),(1335,139650057568318),(1337,1062978720179642575),(1339,815247751231381667),(1344,3578961118364319522841),(1345,50583239802957),(1346,53332018872397),(1347,563016477834649641),(1348,69516112662215539636289564),(1349,140204713009345),(1350,193137990638882247014594314246),(1351,7181320242),(1353,1153061159562985536),(1354,3136239257296285614109),(1356,15121510078609214046209153087049875460),(1357,139648178045010),(1358,6577414194),(1359,508960089106292777),(1360,6577102889),(1361,53332421550100),(1363,2679109),(1364,4464621008333893500969),(1366,918840439003750548),(1367,58829979541554),(1368,14647097636781016793092),(1369,33551602555355647738773510),(1370,53332421550153),(1371,14351949740946371952644),(1372,3615944675205281366052),(1374,62129789739085),(1375,360328106927792153),(1377,382838407678042141),(1379,3578961116714783645727),(1380,1071986469458256035),(1381,5704851492),(1382,50583239565331),(1385,46734747705364),(1386,963146972382850174830203944964),(1387,3578961118364252413977),(1388,14499523693536048365572),(1389,128657893621796),(1390,68727060938797),(1391,8389091381),(1392,53330676228116),(1393,7121289988698977624212),(1397,4464548950739855573017),(1399,8389091373),(1400,53332622811168),(1401,112161730027669),(1402,14698496159),(1404,3579091738697908314141),(1405,13624737989),(1407,62129789575241),(1408,53332018634781),(1410,851211119455780884),(1411,6308929606),(1412,13355434069),(1413,6308798531),(1415,436900845263757333),(1417,68725986779165),(1418,8389402701),(1419,8892402629446834282655),(1420,72846340749793457857699976),(1421,46734411997225),(1422,50512631414317250228884103559987396637),(1423,17181941821),(1425,7181082665),(1427,4169256928723025199151),(1428,83419239239165634297397269),(1429,139104395993269),(1432,8892344072205176938656),(1433,102265051635863),(1434,270246767524782099),(1435,30789681405974),(1436,1927017100693637863179502787624964),(1439,5503361059),(1440,8389042221),(1441,1459212463790161989),(1442,963140927015837297791067095046),(1446,2081017),(1449,382851052867067929),(1451,18776927656597554358921924727409786884),(1452,138554371817629),(1453,959370087072440473),(1454,7181082669),(1456,17114677347),(1457,6308929561),(1459,1724175665335251888982071854546948),(1460,1139543212849717450),(1461,1751954682080706564),(1463,436899746758762521),(1464,28110661563311823107014692),(1465,445903097857089556),(1466,6577430605),(1467,292764765661839405),(1468,153820591362847167424425154577499483668486),(1469,139103321989308),(1470,508942495779274799),(1473,382841706615603229),(1474,5704917069),(1475,292768064398032925),(1476,869299194237984938),(1477,13020446866),(1478,32439351427094),(1480,8302034751046783852729),(1481,1486237360290619461),(1482,594257162502744410186871980092),(1483,8389304397),(1485,1013427027301310612),(1486,698225990808482368784529850389),(1487,68724644552745),(1488,6510305305),(1489,140204712927420),(1490,4362510367),(1491,62129789476911),(1493,563003285440045109),(1494,4464548950739855515677),(1495,292768064398008357),(1499,68725584339004),(1500,50583239802947),(1501,1139513522209980564),(1502,831929559901820997195992203296),(1503,6577365011),(1505,53881573122067),(1506,129758144454863),(1507,5704826902),(1508,1053947874042003513),(1511,77380144857966264442429647),(1513,53332421025811),(1514,508946894698184713),(1515,4899495972),(1516,128656282918948),(1517,562999986905301060),(1518,6510305350),(1519,8389140525),(1520,1062978720179380399),(1521,30788473266196),(1524,139103993340097),(1525,369325957850538004),(1527,140204713017569),(1530,9445602264932790018197),(1531,102266259726501),(1533,932356736383549611),(1534,2535543866023266505106172600950800),(1536,1067481768373346498),(1537,130305551278274),(1538,414377900465627165),(1539,215509111209993),(1540,8892344068356080902325),(1542,436900846606229533),(1543,35738289086502),(1545,5),(1546,8892344072204908503200),(1548,140754468823221),(1550,53881573171235),(1552,112162871140533),(1553,918837140670292132),(1554,1062978718233223331),(1555,1139515171880214698),(1556,77380144857966264442167465),(1557,70126184012814281074090120),(1558,118761551470745),(1559,14497259618),(1562,8389353557),(1563,8389353549),(1565,129207516225731),(1566,1008889885857923154),(1567,68725181423645),(1568,68725181521949),(1569,7859195713916340969522),(1570,32989107363860),(1572,562985691710423069),(1573,140754468872427),(1574,70124486750212318741995656),(1576,101167217483874),(1577,101167217483883),(1578,878300893853974677),(1580,959372836119945369),(1582,319523),(1583,30789882658838),(1585,140204712665269),(1586,30789681332243),(1587,139652205445189),(1588,1071986469458370723),(1590,815244452293714068),(1593,101167216959509),(1597,249),(1600,70125113998057619821199513),(1601,4362559513),(1602,70125667485961969869537416),(1606,959377234703098004),(1609,35738087759894),(1610,12483723315),(1611,1040427732599865507),(1612,1062978718233215141),(1613,70126220762172394527023240),(1614,14351972229807048187922),(1615,873787398823288983),(1616,123159329726664),(1617,9445746390017477181599),(1618,1080994218401947820),(1619,77380144848943669944123561),(1620,106115020071065),(1621,7181320251),(1622,139650863153304),(1625,8670983144969795371167),(1628,860289794953273506),(1631,8707921659766498492578),(1632,1013427027838517396),(1634,436895898602479645),(1635,1067454278904684692),(1639,1085494517682479270),(1640,436900847075991583),(1642,139104395993275),(1643,74961259993876903796998308),(1644,140204713058491),(1645,145655974592827369775372087065332959723524),(1646,139101912670395),(1647,112163139592379),(1648,1884280),(1649,140204713058485),(1650,846777897163497635),(1651,105563317805113),(1653,1058467972921122988),(1654,112163139592373),(1656,9335137971623916118169),(1658,1035951623649009688),(1659,72846562344937562890952873),(1661,56826302738952798155849876),(1663,123709353566356),(1665,1080961229026295973),(1666,4464440851152175808532),(1672,138553900621877),(1673,139651869827258),(1674,139651802579102),(1677,1157548814259364036),(1681,14314961658515886014504),(1686,14462598669197799194630),(1687,1135033564565053525),(1688,72846562340426815028764842),(1689,8892402629446632571036),(1691,13825851550),(1693,138554169589828),(1694,77380144655278989490118816),(1695,83419460514522278003908626),(1696,139104060276923),(1698,7181205540),(1702,1013432526403297454),(1704,17047568581),(1705,5598185239388633745477825892360210),(1706,71032472490597288967921810),(1707,6577365045),(1708,69521499633979594542088254),(1710,12027646470815255904278),(1711,72846562344933714600403120),(1713,139653010849917),(1714,139654889996500),(1715,8301904131262011097236),(1716,129207717552335),(1719,918840439003709588),(1721,436900847075696665),(1723,846776247090618516),(1724,113263121064133),(1725,72846562344933715607232688),(1726,14647012060140618694660),(1727,139650057314361),(1730,139650057347131),(1733,1144037463138140328),(1734,140754468823227),(1739,103366643802266),(1740,138554573168797),(1742,633902075796035822704595034270),(1746,122608030015637),(1747,1071985916682657967),(1751,5030532815756409379344068084269208),(1752,869294245227561108),(1753,139652205051998),(1754,17047715932),(1755,120410080755861),(1758,8781713157804248031390),(1759,8892344072204908503199),(1762,1144019870548959289),(1763,129758144315567),(1764,8633923006041897058458),(1766,8671010166567828152483),(1767,126456320917629),(1768,986394981894971547),(1774,9150593983987880329397),(1776,74960485181075215703277716),(1777,1085498367852109997),(1778,71335294196275858717909156),(1779,118761551274137),(1781,139650862653499),(1782,139654889734330),(1783,139653681938632),(1784,139650863153215),(1785,103366241058837),(1786,869298094323605668),(1789,123709353795737),(1790,1071985917353828522),(1797,77380661380311125581226160),(1799,427872753006354440),(1800,117111143178397),(1801,1143997873135099913),(1802,123709756268698),(1803,117111143178387),(1805,1085491219281576092),(1808,15052921508301967499330),(1811,8389304349),(1812,11476992165),(1815,139104396075233),(1817,16913317980),(1819,436899746759024669),(1821,8670956115124821647541),(1822,139104060276917),(1829,8670956115125022998715),(1831,8670956114575267176635),(1832,71335294313372198815359139),(1833,138553900671035),(1838,1071985918628880557),(1839,72846082535912671397879968),(1840,8892393622247377756318),(1849,72846082585455016682102953),(1851,68725181620297),(1852,61028600242249),(1853,8389410861),(1854,4464404833902310891568),(1859,139104396058812),(1860,103366442524770),(1861,117111478722713),(1866,1058448727910678691),(1867,7527118359970660556956),(1868,441390150434840597),(1870,9335110950575706284185),(1871,8301940156211544694937),(1873,139103993036956),(1874,50583239548948),(1875,117111478845593),(1877,986405429940093114),(1878,1153060607526346933),(1882,139653681971413),(1888,846776247090651289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2450514 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec4538df11cf9 0x6260318e3c81db 0x6244488d4101d9 0x1b44153803d00c6) (w 0x18cc48481f71942 0x1a0c32c872900a2 0x19a015c02b0cc6 0x242432c84c7014e)) (q (w 0xb0c3668c2900a2 0x1a0c319802b0d9e 0xcfc0678a3e807b 0xe2c0cd889110ce) (w 0x60c0bc83f107ea 0x355421640a7878e 0x23542b589c10a9e 0x22440cd8bab10ce))) (q (q (w 0xdcc1d3815f07ee 0x34dc09680a706d6 0x196c32c84e91942 0xa9c366805111da) (w 0x30a445d8321057a 0x19c01e890b1212 0x18cc01586cf0586 0x242c1f781570d06)) (q (w 0x22ec1538321007a 0x242461486cd0d9e 0xf601586330d06 0x3b64768a3711c1) (w 0x162c410896f0fe1 0x22441c583f1078e 0x3b425a81351a62 0x198c4858a650caa)))) (q (q (q (w 0x61c2c840ed8d06 0x224471d8d9d02af 0x1b0c07686f50716 0x4d4332802b0c66) (w 0x22ec1908a3711c2 0x242c02888ed1212 0x62601e8a650cc6 0xfa4053807d0121)) (q (w 0x1bd41c588911c76 0x238445d866104a6 0x3b448588ed146e 0x199401586330312) (w 0x1a0c48488bb0642 0xf4532866300a2 0x291c2d587528123 0x2244168898d1682))) (q (q (w 0x213c40786551a62 0x238453281450d42 0x1a0c4848321146e 0x29e331890b11da) (w 0x224471d815707d1 0x198412986f50716 0x238409a8091014e 0x1a0c10388bb146e)) (q (w 0x2994332805111da 0x24601e86631216 0x242c51b858f11c1 0xdb41e38a6e814f) (w 0x195465080111a62 0x238409a80a7130a 0x242c53288ed146e 0x1b543328cdf0cc6))))) (q (q (q (q (w 0x2443198683058e 0x4601e802b00a2 0x2244164833b1035 0x25e456f86f31176) (w 0x29944858011114e 0x144476803d0cc6 0xae0bf840e8023 0x3a5a01ec4d10aa9)) (q (w 0x14619d881b19da 0x238407285310abd 0x1b9422b8af510ce 0x12415a84671a6e) (w 0x2d6c26582cb0862 0x188c02884d10676 0x3340f18b8b0862 0x132c19d82fb05f2))) (q (q (w 0x242a048c05109a2 0x2441b986e50dea 0x18cc163822e8123 0x3b62988caa814f) (w 0x15da0abc8a711fe 0xecc5ad863716f6 0x328c20941898676 0x37720fbc72b0356)) (q (w 0xad469b81f70dc6 0x153402484670312 0x78c5c582cb0862 0x2441d982f916b6) (w 0x134426584cf1c2e 0x36ca048c33b00a2 0x1e45c541899062 0x201403384b51a6e)))) (q (q (q (w 0x132c65285dd09e2 0x78c0c4858f0b16 0xbec17c80d904ee 0x1c741d980910676) (w 0x219a03cc72b0e52 0x1e44b64189864e 0x3c0488dee80f3 0x7de4b6871d00f2)) (q (w 0x1e40fb81fb1245 0x23546338bda80f3 0x2b2c46941f791c2 0xf6c69b4203918a) (w 0x87665c829b0437 0x8ae34a86971a6d 0x2e2a134c3db06d1 0x10c2145c2f903c6))) (q (q (w 0x78c33c8b8b0996 0x4ac469429b84ee 0xcec14d82f88257 0x244007807908aa) (w 0x80a14dc9e7018a 0x7de0e8810303ee 0x2bd46db8253122d 0x1b94313866103ee)) (q (w 0x1e422a842f1bea 0xa6c4f38091001e 0xcec4f380c50516 0x2b2c0e88db083ef) (w 0x289405686f5118a 0x45c528812a8407 0x1e451282030dea 0x7dc1b98091001e)))))) (q (q (q (q (q (w 0x1bec26786748257 0x1232101c6031832 0x9541b7428b8e5a 0x30ec49b8b8a8537) (w 0xaf666f836a856b 0x2412065c0cb1715 0xb0e47688bb13ee 0xb3e1f283e31a6d)) (q (w 0xdbc1b4817f07d1 0xc466398bb682ff 0xd0e39e8439125d 0x2bd21aac6110069) (w 0x1a2469b436d9966 0x25406043a78d0e 0x34da1dbc0fb01fa 0x2e2a1ddc5d10ba6))) (q (q (w 0x15b430540c98192 0xf7c20b43e38366 0x1cb420c43e5857e 0xb4c44843e98366) (w 0xf8420a42d3914e 0x2ae0558b8a87d7 0x34da1f7c49d19b5 0x38f21fdc6990d36)) (q (w 0x231a203c0631442 0x22ec476887b153e 0x102e1e1862c8813 0x104a20bc1990be1) (w 0x1c710442987ba 0x10de1688a9c885f 0x35a223c00b11b5 0x35e303860b0ba2)))) (q (q (q (w 0x117a14ac2951a05 0x67426c87790f56 0x271c2f685eb1616 0x111c4824453960e) (w 0x14f430c44478b76 0x2e2a22ac6d90de6 0xb2447641338266 0x106414a84128593)) (q (w 0x117669788cc852b 0x5560ae81550535 0x118646f85bb11d5 0x119e2e380eb13a1) (w 0x2152234c59319a1 0x218442b88530652 0x23c419988b08653 0xcce439885d1182))) (q (q (w 0x502078c01501e1 0x5c0a14015802a 0x5e00b81408287 0x2e2a049c0931715) (w 0x3145c5413d827a 0x31e0638b8a818b 0x2e2a061c0c31715 0x4c45c54137826e)) (q (w 0x3360668b8a8263 0xa020a0c6831019 0x34b413842818016 0xb64291873d0ec2) (w 0x11ae39183e284e3 0x186c30c81d50685 0x1e2c01a43438e7e 0x1b6436e8ab8806b))))) (q (q (q (q (w 0xb5c05982f088db 0xe1c0ee89e488df 0x11e62d882ba88e7 0x225a240c5930de5) (w 0xa143ae4483986a 0x265c35584db090b 0x139c24244878a16 0x7542368b3e890b)) (q (w 0x120624088a48913 0x2dc2246c6e31139 0x1cb41c044938c2e 0x1cb465043818366) (w 0x18cc1638c290da2 0x127636c898a8933 0x130c1a18a1f0089 0x77430f404580ba))) (q (q (w 0x6ac1f543438ea2 0x153423d8d7887d7 0x12861dd871688f7 0x29a257c56d1829) (w 0xb6c4f944b183c6 0x34dc15f86ce8973 0x1cb41e18bcf0786 0x132e3908e0a898f)) (q (w 0x135e1ed813b06d5 0x1cb435b851f07cd 0x295a26cc6090356 0x148465344df8b46) (w 0x1572273c72d058e 0x38e29885c701c6 0x13a6466845d0f8d 0x3562275c1ab1a6d)))) (q (q (q (w 0xca41178daf0c72 0x39f407a81ef054e 0xf2464989931422 0xdd417786e9068e) (w 0x744486834d192a 0x13fc2f540f59322 0x1d82194c5bd0b2a 0xe821a3c5c50b8e)) (q (w 0xa143ca43a18b76 0x13be35186ab04c2 0xa561d9829505f1 0x34da27ac13b1271) (w 0x365c2c5858f09e2 0xb0c46344f589ea 0x3060608be28587 0x13de482899711d9))) (q (q (w 0xf9a27ccd971a6d 0x25d448243e78356 0x91c69944fb91da 0x3f227fc6890cb6) (w 0xe5a280c14b029e 0x1d043ce874f0106 0x2dac01840838eb2 0xcbc041861b04c6)) (q (w 0x19fc120403183b6 0x107c4a180838ca2 0x1d643a087910a46 0x12fc04142418c1a) (w 0xaac58e4083957a 0x2a540cc844507ee 0x1ea404182410712 0x149c00387910f32))))))) (q (q (q (q (q (q (w 0x186c0ea81dd1542 0x268430686df0842 0x2c7c1774083865a 0x20e436f80830136) (w 0x18341a6884f101e 0x2242041c2d1065a 0x22ec482808306c6 0x20e47687351212)) (q (w 0x1cd40418d8d11fd 0x26e31c88f68107 0x16943a88b6b0c31 0x20e42398927138e) (w 0x2b0c4c8884f101e 0x2cc45d88a71212 0x229c45d837505de 0x268432e82ee8483))) (q (q (w 0x229c45d826386ea 0x3714169824111aa 0x20c47688911212 0x1394559439791fe) (w 0x11dc4db89970556 0x20e42aa850b0866 0xbbc0568ac7109e 0x24141cb864906ea)) (q (w 0x90446a88a71176 0x22444848dc505a6 0xe5e46388ed0106 0x2b41cb89b901e9) (w 0xdd412088d505de 0x23b44488dc505a6 0x20c45388bb1212 0x90629f8caa81eb)))) (q (q (q (w 0x1bc328867d1725 0x16a43db8b6704be 0xb7c1708ea5000e 0x1e21d860d0c36) (w 0x2a3a037c50303d5 0x90400381eb846a 0x3ab447f88d50ff6 0x203c41c85791832)) (q (w 0x1cd448288ed109e 0x3d404188a71176 0x9063088c1c800f 0x2f744d784270afd) (w 0x2384476880f1062 0x14ac2a284710dbe 0x1c47688e10b26 0xe5e2df846884bf))) (q (q (w 0x2b543b485bb1aa5 0x90412f86db05c2 0x14ac2a1843b0a8a 0x23b440788390b26) (w 0x238407a82e31176 0x20e04188a7000e 0x97e22f8aa70889 0x2f74353841f9616)) (q (w 0x11c4476806f1062 0x1fec47f890511c2 0x3d439a80831832 0x121c3a84007800e) (w 0xb0c27d85990b7e 0x213c40788390336 0x231c47689b7055a 0x7441ff88bb120a))))) (q (q (q (q (w 0x1fec4dd843f0812 0x3ab460c88e111fe 0x231c482873501ea 0x30643fd4083800e) (w 0x3d4003808318ce 0x1d943e840078e6a 0x1844340891b03be 0x11dc30c861f09ca)) (q (w 0x377444840839342 0x20c63384331236 0x2a7c4db82ab055a 0x11c445d850b09ee) (w 0x23b400389051216 0x3d648d88908107 0x1db424542c39176 0x54c13282c90b56))) (q (q (w 0x74437a86f306e6 0x186430f82e30c22 0x23b4427880f0586 0x178c58542c39216) (w 0x1e94023844513fa 0x2f7c07e87410e9e 0x155419b819b015a 0x213c407891110ce)) (q (w 0x16b42d38433118e 0x23b416480f50b56 0xb0c37988bb1216 0x1c041890b1212) (w 0x12b47254007920a 0x2ff2041c3d91b8e 0x23fc3fd89bb0c1a 0x292207ac90b109e)))) (q (q (q (w 0x183c2d685ab0722 0x186c30f86f30dea 0xba409c828e8587 0x183c37986f50b56) (w 0x203c41c86d90db6 0xffe0ea81dd109e 0x13bc3d285e30bdd 0x3202204c5ab0e82)) (q (w 0x3f416088670136 0x2c2c2dc85e719d6 0x1d3c3d28047088a 0x213c407874109de) (w 0x81c238853b07da 0xa14691409b83a2 0x1a9c35585c3090a 0xba404d84c1157a))) (q (q (w 0x186420486f905d6 0x23841f6883907fe 0x81c56f88a7146e 0x14ec23882c303ba) (w 0x21ec07a880f109e 0x203c16181db03ba 0x2964238853b109e 0x23b448589051122)) (q (w 0xaa4355409b800e 0x2fac26d85e30eba 0x74c22289b11616 0x102405687a50672) (w 0x9942aa87510e82 0x1bcc37a85ad0b56 0x1864219891110ce 0x213c40788390c36)))))) (q (q (q (q (q (w 0x3d6238853b07da 0x1eac06f8d5d0abd 0x99424587511252 0x15740b781288553) (w 0x2b406f83830146 0x15543b98b6b00be 0x288c21987a30f52 0x3a2c43382a90c3e)) (q (w 0x1bcc37a85ad0b56 0x1b6436d86110c1e 0x11c404d82e301ea 0x2424427880f1072) (w 0x23b40038a370a76 0x377204dc90b120a 0x183447b88ff077e 0x26c4858a3711c2))) (q (q (w 0x37e04d895f11da 0x1c426d819d12e9 0x1df40ed86810446 0x1bbc3ca87c916d6) (w 0x1bcc5a085ab0ea2 0x1c64db82850c1a 0x186c55089b309dd 0x37c4488a5900e2)) (q (w 0x26c463850b09ee 0x23b4427880f1072 0x1c485890907da 0x219a038cd65120a) (w 0xcec19e887b0162 0x213c41c80ad0602 0x20e4558409b83a2 0x34b41ab40b1901e)))) (q (q (q (w 0xcec2818977114e 0x24a40e0887b09de 0x2c436f852f156e 0x1d64497879d0736) (w 0x203c41c87510e82 0x1bc41f688ed109e 0x10ec448861b03a2 0x21ea058c61911aa)) (q (w 0x74405881d91bea 0x1c1d989050c36 0x23da058c0711122 0x76443d87030122) (w 0x37468240df8766 0x111428584ef1252 0x37c43387410f4a 0x20e418080ad01a6))) (q (q (w 0x14ec1f6884f101e 0x26da06fc1d10766 0x1e9418784450412 0x24a43a082dd01ba) (w 0xcf443d886703b2 0x20e406f83130676 0x37e29d884f101e 0x108420e8c590789)) (q (w 0x22441d980b101be 0x1864038800711da 0x2c648289090c36 0xcc407e85e71615) (w 0x37c753886681bf 0x14ec2228555015a 0x213c3a087a50866 0x37e28588c7101e))))) (q (q (q (q (w 0x23544938ab71785 0x142c3a7804701be 0x77427787510e82 0x20e405881db03aa) (w 0xfb4476884f101e 0x241430c861b000e 0x37418740b19212 0xce4104852305ba)) (q (w 0x1cc3cc81f503a6 0x5ac1428a8d0ec2 0x1a9c2f986ab09b6 0x131421c84c1157a) (w 0x203c41c80b100ba 0x1c1f688ed109e 0x2414484861b0c32 0xa7c56c88d48163))) (q (q (w 0xecc19e830101a6 0x7d455081d31122 0x219c03989150f32 0x17ac0cb818f09b6) (w 0x213c40788390be6 0x16430d81d107da 0x37e35186ab050a 0x1bc41d98ea3027d)) (q (w 0x1e4c2e1848481eb 0x3d444881db03ea 0x16a42f888e111aa 0xa1406f814d0b32) (w 0x213c41c86ab0d46 0x2424482861b07da 0x10ba02cc14500b2 0xc640ea8b0b0126)))) (q (q (q (w 0x3d42b5889118aa 0x238446a85550a9a 0x20e42f185990b52 0x16c2198909101e) (w 0x241428588c7028a 0x16e46b988668127 0x23842a6827b0ad6 0x20c420f8bdc81bf)) (q (w 0x37c2bc805b11da 0x231c21988ed11aa 0x37e4768b0105c6 0x151207ec33d05f1) (w 0x219c46a80b7046a 0x1c03883b301fa 0x2dc07a8830816f 0x3f443381970bda))) (q (q (w 0x24c06f88910766 0x51402c850b0a06 0x186c30c81d10162 0x2414038800711da) (w 0x355c46a40599212 0xd0c5b580939122 0x203c41c80b30a82 0x23b42d485a5109e)) (q (w 0x2ada058c89111aa 0xd0c2a386d90c76 0x1b6c6bf8492816f 0x224405880b70126) (w 0x2424427880f1072 0x235447685a90b4a 0x36cc2f28be28127 0x150430f40b190ce)))))))) (q (q (q (q (q (q (q (w 0x32a415b80b10136 0x3a8c335866910f6 0x183447b88ff00f2 0xecc38180590c1e) (w 0x23b42d285a90126 0x23544848071000e 0x140c2de85ea80b3 0x26e319817c8127)) (q (w 0x22ea058c32510f5 0x21ec18983350832 0x2c1a05bcb4d1212 0x242a06fc57f084e) (w 0x11ea07ac8d5186a 0x15b402740fd8bea 0xa0208ac111022a 0x259c0334129984a))) (q (q (w 0x5362b18966827f 0x49a0b7c33b12ed 0x22fc1ec8d150d2a 0x393c27a417d9cba) (w 0x4a6016813d0252 0x20c1ed84b31a29 0x20e0948e51184a 0x49a094c3db0e61)) (q (w 0x9540948d151b9a 0x33ac0be813c824f 0xf6c04187150b22 0xd9c27a41298966) (w 0x12cc094866106c2 0x4a609383db1a2a 0x163c0388d4d0279 0x392c15a84ad0cca)))) (q (q (q (w 0x1bc45a681270252 0xf643ed40838106 0x229a041c08304a6 0xbe2093c0831b0a) (w 0x6ac0154129875e 0x9cc1d78cc70c5e 0x73c0f783228057 0x36dc31784b51ba2)) (q (w 0xbfc43d88a705b2 0xac19d833d10ce 0x1c413b826d075e 0x20c0938b4d0de2) (w 0x23dc09581148057 0x3aac6d9833d0366 0x13443178b330b72 0xdb403184ad0b12))) (q (q (w 0x1bc4038802b0cf2 0xae0418127169a 0x9dc6d9833d0561 0x33464b86e6822b) (w 0x9dc69b81151982 0x12d432a85b90b9e 0x163c2c5893f095a 0x1c4093802b1ad2)) (q (w 0x187a015cb4d0de2 0x384406a8433128a 0x36ca093ca65022b 0x35a469b8293067a) (w 0x16e437982c90e5a 0x49c3788af50b12 0x4ae0158a650762 0xf1c16c808d0619))))) (q (q (q (q (w 0x1ddc20a80b70486 0x1cb40d88e5f0f22 0xb241c187590dde 0x1bcc37a82410b5e) (w 0x1bc4407884f08aa 0x9f446a83b1028a 0xb24379408d857e 0x12cc0468d1506da)) (q (w 0x15e437881270256 0x199c04188a70c92 0x36140158a650762 0xfa2015c083114e) (w 0x2ef42f6408d867a 0x2fdc06682fe816f 0x13fc5648e5d19da 0x4434183170cb6))) (q (q (w 0x26fa093c8a7169a 0x235469b85cf0592 0x3242c58e6100f6 0x12b4259806715e6) (w 0x1bc4056802d1b6e 0x582095c02b0106 0x19c676812f0346 0x35471482fe825f)) (q (w 0x6c401c417d99da 0x4cc0b0858b0156 0xb4539812f1cc2 0x34cc32c84ad19da) (w 0x34cc0be812b0d06 0x1a0c32c84ad0cb6 0x36ca01cc8f70056 0x173c0558127018a)))) (q (q (q (w 0x374458b85b9030a 0x18456482471a6e 0x29cc01680830072 0x1a0c32c84ad0cb6) (w 0x224201cc8f70056 0x2d344848039150e 0xe643d8083114e 0x19c06481331acd)) (q (w 0x2b241b68250824f 0x5f66e88e14825f 0x5f468a8247024d 0x196c2568ced025e) (w 0x1bc4038802d0cb2 0x21ec01c8a871122 0x2d344848083114e 0x1622093c02b14e6))) (q (q (w 0x1a5c69b85cf0cae 0x1c40158a73024e 0x4be5a686f10072 0x7940c2c629039d) (w 0x34dc097836d02fa 0x1c453981270d2e 0xe454388910de2 0x242404188a710f6)) (q (w 0x23dc015802d169a 0x36f440a8d148073 0x4be0f18df4824f 0x4be09783af06d9) (w 0x1c40978d69024d 0x4aa093c1e3169a 0x33b40288ae303c2 0x8bc0e6865f095a)))))) (q (q (q (q (q (w 0x78c093809b058e 0xcec01586f1169a 0x4ac180409b8072 0x32fc2568ced00a2) (w 0xe404d833b0106 0xe419d81290056 0x37940648066824f 0x371c2568ced0602)) (q (w 0x49c038817d1a2a 0xcec01686f1169a 0xac04d8bc50072 0x23b416485ec824f) (w 0x5842dc818b0362 0x19c06481330b16 0x32642568ced00a2 0x1bc404d812703ce))) (q (q (w 0xe4015802d0106 0xae04188a71b0a 0x1532016c6e5109d 0xb454440398892) (w 0x154036805300ae 0x19a016c06900d6 0x19b41da40538262 0x15e2d78a8280ab)) (q (w 0x19a034c07b02fd 0x93409b812d0956 0x2edc44c406b84aa 0x35f2036c897114a) (w 0x14c4159408385b6 0x379c00483bc8137 0xbdc5d18dfb0a9a 0x208a093c5670e36)))) (q (q (q (w 0x26e41c800b0136 0x3164676844d0aa5 0x12ba094c56b01a6 0x26ac43c412b8366) (w 0x21d2096c00f0766 0x30d4437412f9376 0x2c43d413190da 0x4a400781310267)) (q (w 0x744751812e8263 0x4c443c82f91952 0x4b6007833d025a 0xcf43958c150529) (w 0x11aa097c1b3001e 0xf7c2098ced0a36 0x1c8c19e81b30776 0x15b40d987230c0e))) (q (q (w 0x4b6192812c8263 0x1da097c56d025d 0x1bd437980e902a6 0x235401588ff13a2) (w 0x16e46fd800f10f6 0x103a03bc02d0136 0x5f61ec83690522 0x1dc00d8be91215)) (q (w 0x23fa00dc6e90256 0x1de11a88a71956 0x5f46fd890b0056 0x6cc2b68a3319da) (w 0x28cc6768b7b067a 0x5f62b681b30036 0xb9430a8153051d 0x270c57786f30dea))))) (q (q (q (q (w 0xac11a88ff172e 0xb64407890b11aa 0x135c453802d0136 0x1812015cced02c6) (w 0x5f40158d370a2a 0x33b45bd8dfb025a 0x15b40d9801b1466 0x37ec07a88e08037)) (q (w 0x114a00dc01b025e 0x226a015caf90272 0x3d644c88970902 0xcf402c829f12fd) (w 0x1ba411a8d651312 0xecc6548ea280b3 0x3a2c00d8058825f 0x1661ce84288037))) (q (q (w 0x237c469802b11d5 0x1184015c03b0206 0x1b601d806d0dee 0xec015c6f30055) (w 0x58c379846082c7 0xec37941638076 0x5f600584610016 0x235a0c7c29104cd)) (q (w 0x62c2f688cb0b02 0x4741b4818f081e 0x3d41ce895707ba 0xec1f6816302fa) (w 0x31467d41638016 0x69c1628017002a 0xf7402c8a690822 0x2c19e839d12ae)))) (q (q (q (w 0xac07a40598e42 0x34dc34887170b72 0x104c20881a7057e 0x1b41b987210076) (w 0xae1f680f30016 0x20ea0bec1f310e5 0x2a3405e85ed0a8a 0xb404d875d0ed2)) (q (w 0x16c0a580b6832f 0x5f43ae87b9032e 0x333c471813901d2 0xb64417830d03de) (w 0x1354350810308e2 0x34dc07a809b005a 0xac1e383df07c2 0xec0b1805900da))) (q (q (w 0xb8c1f684710262 0x2c007833d01e6 0x318c096801b0252 0x1c841f2401b8036) (w 0xee16c88a28057 0x22ba02dc3a51981 0xb43a8406d8742 0x40e016892e81eb)) (q (w 0x17a094c02d0e81 0xb43ac405f805a 0x4c601686ee825b 0x1ce04d802d00e5) (w 0x52e04d802d0e91 0x58e016809b0eb9 0x5f604d802d0ec1 0x65e04d802d1229))))))) (q (q (q (q (q (q (w 0x148a0cec09b0e71 0x26c39e41a38136 0x73604d85248383 0x2a320f0c09b0a4d) (w 0xb42d941f38136 0x90e04d873e845f 0x2b62123c09b156d 0xb459c42558136)) (q (w 0xb404d8b4484cf 0x26c016892684e7 0x26c016892884ef 0xa0604d853684fb) (w 0x2de2148c02d0731 0x2daa149c02d0136 0xb454c42958136 0xb41ca429f8136))) (q (q (w 0xac601687c28553 0x2d5a159c09b15a9 0x1e5215ac09b005a 0x26c18a42b7805a) (w 0xb0e04d89b08583 0x862043c09b010d 0xca10cc02d0136 0x93a019c02d0136)) (q (w 0xb4147424f8136 0xb4245428f8136 0xb404d822085cb 0x26c01681ba8443) (w 0x26c0168b668377 0xb404d8ab285d3 0xb404d835285d7 0xe0168002862b)))) (q (q (q (w 0xe3a124c02d0491 0x26c1f743318136 0xb41384339805a 0xb41a142718136) (w 0x26c01680448687 0x26c0168346808b 0xb404d8030868f 0xc604d8082805b)) (q (w 0x3d2041c36500cd 0x7343bb409b833a 0xd860d1817c86a7 0x19a1b2cc351199) (w 0x327407a43678496 0x23721b6c1990326 0x23a448485bb0016 0xe560a9822e871f))) (q (q (w 0x5ba1cccc211b2d 0x39c0ce439b83c6 0x26dc0c982b481cf 0xecc5bd43a192ea) (w 0xebe6f38922874b 0x44a1dfc0cd0aa1 0x46a089c1a9193e 0xada03fc07f00f6)) (q (w 0xb0c07a411b948e 0x147c1f38d368353 0x12821e2cd5f0a32 0x145c24a43db9b4e) (w 0xd0407f43e588ca 0xcbe19789d281ff 0x20e0af82790105 0x1e61d980790e05))))) (q (q (q (q (w 0x23da07fc0d101fd 0xc8445a43e79516 0xd60f0803487df 0xffe05980bb0135) (w 0x72204c44711cd 0x17c3df401d8532 0x166c4e342998a1a 0x4dc1b544198886)) (q (w 0x126c11d809a826f 0x192c32682df093e 0x51c092441f8dbe 0x128c5ce4097812e) (w 0x10a60e6876e8843 0x104a04ac0950619 0x1e62217c40f0d82 0x66c0fa807380e6))) (q (q (w 0x17ac2f982850b7e 0x2af428485950d56 0x2a7202ec05d0652 0x236471782d11412) (w 0x221c4718d110016 0x16e4304851f19da 0x12843488d370356 0x1adc304443991c6)) (q (w 0x6ac2dc8439082a 0x238c25086911a6e 0x16e447e871f113a 0x34dc0d584d911c6) (w 0x238c38f84a10d22 0x182221cc5b911fa 0x34dc28c83bb0e3e 0x2362223c3df07c2)))) (q (q (q (w 0x114e504800b153a 0x146416c84cb14ca 0x227469b81b10806 0xf741ef83e1088e) (w 0x2c4f488d887bf 0xf861ef85e10872 0xf8c2b384e91181 0x204033851f1662)) (q (w 0x2d641f0885d0366 0x2061ef871f0016 0x1c7c15f86b10941 0xeec35784a087c3) (w 0xec46e743bb8e3e 0x23d40408a651b4e 0xf8420a83bb0d26 0x105402a83df0e3e))) (q (q (w 0x1561ef83e10e3e 0x5e40d8896b0149 0x1cb47398ced12aa 0xfca040c5190a3e) (w 0x21ba052c3d102ca 0x19fc0cb41338266 0xb8420f43b192f6 0x5e41e143bb8dbe)) (q (w 0xb1c20889551852 0x1134065806682f3 0x20c2065c54d0aa2 0x2f213dc5b904f6) (w 0x27421f0c547043e 0x3ac186817582ea 0x5ee4bd817a87c7 0x10ec30b80310dbd)))))) (q (q (q (q (q (w 0x317416d830a8807 0xf461e8819685b7 0x35da1f4c2c707d1 0x104606986f506e6) (w 0x159c5988ced18b1 0x25641df44158366 0x6860b281a0883f 0x238221cc1d91375)) (q (w 0xf6410d4447906e 0x129c5fd80528437 0x94c126806b1a6e 0x7bc0db40538cb2) (w 0xdec508882506ae 0x20c2a8406b85b2 0x20e5d18bef0ac6 0xefa035c3c900d5))) (q (q (w 0xe406541b78072 0x76c4fa89fc8073 0x151a065c2af143e 0x5c40ba437b9d32) (w 0xefe5d7861a82eb 0x186c4c58baf0531 0x64407080f688c3 0x2cc02282b081c3)) (q (w 0x12745a985470a86 0x11619684730882 0x7a207bc2950c35 0xe7417f82fb0676) (w 0xac616b81a28323 0x11a638183731885 0x4a4174875707c1 0x11de36c8b7288d7)))) (q (q (q (w 0xfc412e809d06d9 0x26741ab835907e6 0x25204ec2d90792 0x83c17540958132) (w 0xdb61f181968133 0x3d40a8838905dd 0x2e9a0a8caf10bda 0xcb45bb447b8cfe)) (q (w 0x1216522817e8903 0x2abc1388329053d 0x276c47f8ac70246 0x229c00888bb06ea) (w 0x76c43d88f71be2 0x9c601181dd03aa 0x160a194c2d91539 0x26a243c5850bca))) (q (q (w 0x2422245c49f0936 0x12344514493969a 0x125652e8066891b 0x3d2105cc210415) (w 0x194c119449b8ee6 0x22ac2c988ae893f 0x12be5d08856894f 0x4a2160c2d10581)) (q (w 0x72c04544bf8062 0x72e00584468117 0xf6a0dfc209037d 0x14c32d43db8e3e) (w 0xd0411a835c80a7 0x1484322854d0983 0x1c7c4f686cf1af6 0x132e63d82bf0b72))))) (q (q (q (q (w 0x155400c84c10401 0x19545fa84b7123e 0x10b42658a650cca 0x17442dc86e50016) (w 0xbc2fd802b057e 0xae38f86850942 0x17ec01580550cb1 0x1a14372802f0942)) (q (w 0xae37283df0e3e 0x31ec673800d116d 0x12c2b68c2a801b 0x394c44e402f8c7a) (w 0x184414740558dca 0x15445842018c1e 0x117202ac02b0dca 0x1bcc49a888719ea))) (q (q (w 0x23cc19088f51236 0x62c06043df98f6 0x4c4304885d0ede 0x11742ce85a11bf6) (w 0x1bd43798887071a 0x31241ef82d105ba 0x23d445885190642 0xb3c38988f30ffa)) (q (w 0x2c22380550dca 0x31ec1e3802b0e3e 0x30638f8c4a80ab 0x22c444e832100d5) (w 0x1c7c25088f311ea 0x1541ed86e518f6 0xae342802b0182 0x38ca02ac6e51161)))) (q (q (q (w 0x1b9400584470b2e 0x2e47186e511ea 0xae1a4802b0dca 0x492035ca3711c5) (w 0xd0402440c18936 0x31ec2ba42318462 0xf6e63d85768693 0x23ea1efcc7b1201)) (q (w 0x31ec2b9442d98f6 0x126e63d873488bb 0x21da260cc7b116d 0x31ec1a544cb98f6) (w 0x135e63d8cd68697 0x3772227cc7b089d 0x31ec00844d998f6 0xf0663d83c08023))) (q (q (w 0x1c201dcc7b0075 0x31ec003407198f6 0x139663d8de0800f 0xb321c7cc7b071d) (w 0x31ec13842cd98f6 0x35bc55681e884e3 0x111a064c0670192 0x162422344e98b22)) (q (w 0x13d66e2849289df 0x10b227bcd7f0925 0xac008442d9792 0xf7e1f783de8023) (w 0xfaa1f7c971100d 0x18c41f243eb8e46 0x3fe2b580fe87cb 0xba2011c02305c9))))))))) (q (q (q (q (q (q (q (q (w 0x9a40344025804a 0x97e20e825e80d3 0x382134c02107fd 0x158c09f40e1863e) (w 0xb961968472827f 0x5e207ec4ed01f9 0xcc17741798676 0x600080028067)) (q (w 0x111a001c6db0401 0x12d42234201895a 0xc7e252844685d3 0x111a196c4b3088d) (w 0x173c22343ff8b96 0x11ce2548446883b 0x111a09dc13b088d 0x161c2234135826a))) (q (q (w 0x4f609e8446894b 0x111a254c58b088d 0x15e425b44478b1e 0x50e2bc8142895b) (w 0x5200bc579002d 0x31a402940158af2 0x7b629581ec80a7 0x80a0bcc63302f1)) (q (w 0xb5400042039656 0xe36c80028003 0xc76190831d0995 0x1612259c9af01bd) (w 0xb840c6816b0916 0xfcc12e823f0dba 0x4841ad835907e2 0x70c54e416b879a)))) (q (q (q (w 0x2f43b187b0831b 0x8645ee40bd88be 0x142c20b81cb0a0a 0xe8433e89968433) (w 0x39a1adc50b082e 0x58c1a3855d1616 0x39e298877f0eb6 0x13ca1a3c9ef10b5)) (q (w 0x12a21d0caf9023e 0x259a0ebc1d700fe 0x369422343cd8ad6 0x16a415d441789de) (w 0x1ec04580688577 0xdbc6cb808a80d3 0x5c00a80c48117 0x106e20d819c86df))) (q (q (w 0xbec17c80d90115 0x122e09e80aa88bf 0x29e1638231014d 0x1822118c13b06d5) (w 0x12a225ac51907fe 0xf0a25bc13b083a 0x307415944cb8356 0x13ce09e84a889db)) (q (w 0x1aaa27dc21b06d5 0x2f8c07c85e7041a 0x23b40728555015a 0x1a9c12f8a1a841b) (w 0x31644338819041a 0x26ec1d9806f0866 0x1c400388ed0ff6 0x81c29d84711122))))) (q (q (q (q (w 0x4d4223420d8c92 0xcb41ff84ee89ff 0x143e09a84a88a07 0x111a288c32d0cb1) (w 0xa6c0b080c305d2 0x277444840c3826a 0x30a18dc31b0a2b 0x37c36f40c3835a)) (q (w 0x13dc18d880881bf 0x34dc12883708637 0x1844132802284a3 0x19a1b8c6190c3e) (w 0x144227bc6590402 0x337c09b45118d2a 0xba4100821b1a6e 0x2f846348659065a))) (q (q (w 0x146e196821a826f 0x111c277818104a1 0x9462888201197e 0x1962291c2e90cb1) (w 0x204c09e44998932 0x34da292c1350a46 0x14445f0821b0462 0x14c48e4231873a)) (q (w 0x144667280cc80a7 0x204c4a480630959 0x13c430444ad8032 0x1464409894902aa) (w 0x146619684ee82ab 0x149e2db81310f81 0x13fc278821b007d 0x1c0c7518669026a)))) (q (q (q (w 0xb2e22482ca807f 0x942224c8090925 0x18c75189230746 0xf3c1e8452d80ca) (w 0x17dc26484ee87a3 0x346a297c5510aaa 0x265422384a90992 0x246c48544c98a5e)) (q (w 0x14de1698a8e8a5f 0xc7618e86eb0981 0x1b2260c3a916b5 0x25d21c7c38f0642) (w 0xf7c1218af91066 0x3a41818a9d0a62 0x224c0e58ce301d6 0x22ec3f688af1152))) (q (q (w 0x130474580f30642 0x346fd838f0626 0x90e521800c81d7 0xec246830506b1) (w 0x2ac08e83730982 0x36c18982fd03c6 0x155412183b90896 0xee006831d01a6)) (q (w 0x22ec055c9f10395 0x37ec1c780eb0642 0xe3c05540eb801a 0x3ac01d800d1bf6) (w 0x33201dc0eb0926 0x126c37f40ab88e6 0x90e2268c8c81d7 0xbf645d833510f5)))))) (q (q (q (q (q (w 0x18d2181c3db0aa1 0x300c00c81fb03d2 0x7ee0698c2d0aaa 0xbfc17d81e30695) (w 0x90a182cea301aa 0x19bc0fd424381a6 0x126c4b480d50606 0x22820fdc7030dfe)) (q (w 0x19f415a43358d92 0x65423a86a30d56 0x2b45f180f901c2 0x26740e888a71776) (w 0x23fc072843f1376 0x203c46389050ff6 0xec5958dfb10ce 0x1362070c1fb1176))) (q (q (w 0x3845d18b6113d6 0x3e621984d881c3 0x85c113849f0c59 0x65610587e709ca) (w 0x1b6425e84c30b05 0x98430c82090046 0x1a8c30f82db040a 0x95c6fe867b0d4a)) (q (w 0x37c419a814300f6 0xae203dc11d0866 0x584277807b032a 0x18042fb8afb0856) (w 0xc142a885551982 0x514031803b05c6 0x37ec75180d500c2 0x1c0c60c86630936)))) (q (q (q (w 0x16ec10c406381c2 0x238c46088b111e2 0x2e8c60981cb0dca 0x384381866300c6) (w 0x1ee5d088ec80c7 0x79417f81e709c9 0x158c75a40e185fe 0x1c0a0cac0630287)) (q (w 0x6540f3c0eb12d2 0x158c2a8419581aa 0x111c50084a883f7 0x3ae0fd80ea8413) (w 0xd2c10b862d0571 0x155423e82ff05f6 0x3ac0e28e870aa2 0x18a075c063032a))) (q (q (w 0x37c2075c0eb1d16 0x21820cac3c7184e 0x26642f4819b0d56 0x7162cc802304c2) (w 0x7120fdcae110bd 0x19444b9857d0972 0x12ec47184af03f6 0x8e4136811d15e6)) (q (w 0x2b41718c2706d6 0x192c14480e6838b 0x1e0c3d38b430ca2 0xb6c26a8baf03be) (w 0xb8c0e283c7059e 0x238c25781fb0c32 0x72c0568a091826 0x1b94504861b004e))))) (q (q (q (q (w 0x11c401d853b040e 0x3ac5d1806319c6 0x71637280ea81cf 0xd2c0e28a091d11) (w 0x19d2073c70301ce 0x1c0c2aa844d01c2 0x39c0758ce300c6 0x7445b0893a81c3)) (q (w 0x384069856b136a 0x3a8a031c06301d6 0x18e03180e1822a 0x32b2073cba110a9) (w 0x192a075c0630752 0x3d430981630cfa 0x48408f829f0672 0x9fc11f823b047a))) (q (q (w 0x45616c835706b2 0xcd408a83c900a9 0x1c6c60c8a131826 0x12ec1d483730076) (w 0x338c0e580630772 0x11fc450411581d6 0x7161e480e6823f 0xc220fdcb9511cd)) (q (w 0xd1c00182050a62 0xab40cd81930332 0x9bc00f83f107e6 0x12bc457419383f6) (w 0x64c0e281b483f7 0x72c671811503f6 0xdcc224803b01d6 0x18c1dc84bb0752)))) (q (q (q (w 0x116c2e28a5281d7 0x37ec0754115918e 0x203c04e88a68327 0xea41b9803b11da) (w 0x18c1dc81930976 0x27603183a902ae 0x111c0c083a70cb1 0x606334820109de)) (q (w 0xe8436f825d0005 0x2941ab85310b76 0x203c45388ed05b2 0x126c0c080a587e2) (w 0xec6f8809d1832 0x64c25d83a906e6 0x27645d80630772 0x60644d8cab11c9))) (q (q (w 0x228444f835b1129 0x2d8436f41938fd2 0x64c0e5853105b2 0x12ec29881810b76) (w 0x22520c9c2430396 0x16ec3f488a10432 0x31b443941c58396 0x136457d8c990dca)) (q (w 0x19a40448aa901a6 0x338c6fd83a90326 0xee40758243013a 0x22603183730892) (w 0x2240da83c90389 0x2746718dfb0752 0x18c1dc80eb0486 0x64e52a86a28113))))))) (q (q (q (q (q (q (w 0xb640b2845b03e6 0x2f742858af912ea 0x22d4457806d0a62 0xea404488931152) (w 0x338c6fd81cb01e6 0xee40758243013a 0x29ba01dc03b00c6 0x132433a826d045a)) (q (w 0x18e01d86ff0e06 0x24f40048569088d 0x260e38cdd0992 0x12a2031c03b00c6) (w 0x13fc09a8afb1a36 0x18c37f8ea3195a 0x10da004c03b0012 0x18e44888ff0c1a))) (q (q (w 0x2bfa044c0090076 0x4541e7829305d6 0x29bc06582e501c6 0x22ec43388c7120a) (w 0x3a8c0a2831b1122 0xec04486490012 0x2d425d80f48113 0x3941e78cdd02c6)) (q (w 0x29bc17280e3022a 0x224445d8867195a 0xc6c00f80090112 0x29ba004c4930076) (w 0x2466a8df10076 0x15444ca82088013 0x158c01d80630a9a 0x18401c40638012)))) (q (q (q (w 0xe2030cea30536 0x1840af83ab0632 0xec6568551132a 0x2603180090ac6) (w 0x350201ccafb0cbd 0x3a8a030c3cd075e 0x33fc05680d1160a 0xc6c44882d11d6a)) (q (w 0x2600485670076 0xc6c33a84d11099 0xec4ee8bef05ee 0x18e0048ba306e6) (w 0x57406b8567004d 0x1b9449189330cd2 0x2fbc38d8ba300c6 0x9e00480830012))) (q (q (w 0x240138cd502ed 0x111a004c009024e 0x57c0ac855515f6 0x18e0048006804f) (w 0x15542a680d107b5 0x26a041c1350412 0x16e422c8b0f135e 0x2bec07984ef0002)) (q (w 0x2b42a8855507b6 0xdcc66e84bb188a 0x203c29d808303ce 0x231c5ae88ed1176) (w 0xec4488009059a 0x2c3c622400191fe 0x2cfc0d181290712 0x14c454e8459013e))))) (q (q (q (q (w 0x42dd850513de 0x23b4463860d16ba 0x224440788bb11fe 0x6004803b059a) (w 0x20e292813b074d 0x1552044c201088e 0x89454d8afb018e 0x23dc341814118d2)) (q (w 0x22447685bb0a62 0x198c3818cdd075a 0x603180090002 0x21a443e82cd05e5) (w 0x24c43598237062e 0x2b41ed810d021e 0x9d401c85550a9a 0x9c1de8a0d04d6))) (q (q (w 0x312c331870306e6 0x403180090076 0x229c13188fe804f 0x224445d84f505a6) (w 0x9e000803b004e 0x23b41ba827113fd 0x22ec27a82d3114e 0x18c00080271122)) (q (w 0x149a000c03b0012 0x9ea013c5ed15e2 0x4d40f38cdd089a 0xe601d85b90952) (w 0x198c381808919b9 0xdaa031cd8d0936 0x75a04dc1e7026a 0xf342aa89950632)))) (q (q (q (w 0x26c66e83ad089a 0x79a031c0630076 0xf342a88cdd01a2 0xe1c013409b8ad6) (w 0x18c1e38bad1502 0xe404d88670336 0xec448853b0de2 0x2447688bb101e)) (q (w 0x5b406040398926 0x16145ae85950b32 0xb5c40784230afe 0x14c43068b3f0dbe) (w 0x182031c9f117ba 0x14c454d80618ad6 0x16ec03188ff0b76 0xd3400084710072))) (q (q (w 0xec00488ed1122 0x18e17482ca8073 0xa0c1e585c100e5 0x66c56b837f004e) (w 0x1bc42a8856b10ce 0x2b1c1ba880f0a76 0x362c10388ed04e2 0x12044c880070d42)) (q (w 0x2417780ad0926 0x224445388bb06ea 0xe401d82d309ea 0x9e37280018002) (w 0x72c2dd800911c6 0x16644be40398002 0x86446040738332 0x253401387fd11e2)))))) (q (q (q (q (q (w 0x240008cd90072 0x275a02ac00100aa 0x14c401d89dd1412 0xd7204dc0010396) (w 0x26c0e5853100c2 0x401380550072 0x1562cc8b6e8073 0x3a457c83750581)) (q (w 0x27bc44f88b3139a 0x604547860f0b76 0x1864a985310dbe 0x5442138125090d) (w 0x2f740398ba508e2 0xac0e581c50b76 0x7343bb82950902 0x1b7c30783ef167e))) (q (q (w 0xa7c02e8b288137 0xdd4503828705de 0x7843b487910136 0x19240e5853b052a) (w 0x183c59f848107de 0x14ec030409b8dbe 0x325400482cd0396 0xec00089dd0072)) (q (w 0x72c5e9809a80c3 0x14c444e837505de 0x18401588e311e2 0xb3400089dd0396) (w 0xec64a80270012 0x601388b10072 0x3382004c3cb164d 0xac2000c001004e)))) (q (q (q (w 0x319c30c402785aa 0x183447f40398002 0x36452d40398072 0x1b6c4c5403b9352) (w 0x13cc09a829a80c3 0x8041748cdd00ce 0x248c27b409b89de 0x143415a86aa813b)) (q (w 0x167c0a48544816b 0x1064124824f07e6 0x4ec25440c18a56 0x1a5c34a80c79a6e) (w 0x32c17a809a8197 0x35e20e8d368137 0x32e34b86950196 0xffc1d6813509f1))) (q (q (w 0xbd404d809d083a 0xbac0308a548137 0x19ec324809b08ce 0x235447b83211cf2) (w 0x2763e4868080c3 0x231c00080611175 0x26e065809a80c3 0x26c08a8467010d)) (q (w 0x22ec11a821f11ee 0x1840008c6711aa 0x32e08a808680c3 0x18648280610071) (w 0xb6452a83e305d5 0x192473c80eb8642 0x43646388d5114e 0x1b7c1f082950ed1))))) (q (q (q (q (w 0xf8c065821f008a 0xc8416c8c83012a 0x8d4009810d043e 0x231c45d880f0de2) (w 0x463388d5120a 0x18401c85e1114e 0x1161908a108073 0x124c0308df10071)) (q (w 0x1863dc80b48073 0x181424785b91611 0xcfc43d89fd09fa 0x41c087810b0866) (w 0x2eec17c89a10076 0x235448289bb03a2 0xea401c88bb11fe 0x2d63cd80011442))) (q (q (w 0x2eec17c833f0075 0x5d45c1403b8752 0xb5c013802502fa 0x75423d8a8f0876) (w 0x1fec30d817b03ba 0x8d444884f50c1a 0x22ec47f88d5120a 0x2d600080b5101e)) (q (w 0x1aac4fe82ad03bd 0x143433e81048197 0xacc3bf87b90196 0xb7c3fd89a70876) (w 0x229c30689bb151e 0x23fc46a8905046a 0x4171880f1176 0x2d401c84710bc2)))) (q (q (q (w 0x23fc11a85368073 0xe605a80010072 0x303c36d815b0521 0xa3452a83f1170e) (w 0x106417582ab079e 0x1924378809b08ce 0x25ec40788f7069a 0x224205ac8d5046a)) (q (w 0x248c4df879b0176 0x446a81450b3e 0x5ec04341058136 0x22ec04d8467020a) (w 0x23dc000890511aa 0x22ec48280b5046a 0x219a04dc0010072 0xbf419b83a91d3a))) (q (q (w 0x124c01c809b09ea 0x3ac45d409b9176 0x19244bd88a70926 0x2d600088d5046a) (w 0x2e0c16c83e3010d 0x235445388bb1be2 0x26c05a8001120a 0x241411a817b0072)) (q (w 0x124c45d83210002 0x26e5c282988073 0x224205acb2b0071 0x3ae46a88ff054a) (w 0x233a05ac0b50002 0x271445341058c1a 0x2d47178038820f 0x14ac2cf8c048073)))))))) (q (q (q (q (q (q (w 0x42e5ae80f4816b 0x43616b802506f5 0x42a087c039000d 0x25c2c0410b934e) (w 0x2bac23540978a8a 0x2a1430683bf0522 0xcfc67841259706 0x321420d874a824f)) (q (w 0x157c020804708ae 0x11740cd80e501f6 0x203c103812710ce 0x106463823511da) (w 0x157c1988e291be5 0x49418383d1032a 0x6e446386310082 0x41c16c88910752))) (q (q (w 0x1b7c25c8d570b82 0x203c08786f1046a 0x22ec190803911da 0x235447f860d177e) (w 0x3512020c8f70002 0xb5c012854705ce 0x492023c2470dbe 0x1bc41a684b9060e)) (q (w 0x27c17188d5101e 0x2744083860d0dbe 0x235447f860d046a 0x401c88bb11da) (w 0xc8445d409f8082 0x11a04fc09f01f7 0x42c5ae860d0912 0x27c1668891008f)))) (q (q (q (w 0x22ec4078041181a 0x235401c88ed11fe 0x25a020c4930002 0x80471e40978a56) (w 0x104331868316d2 0x198c3cd409f821e 0x1b745dc8030820f 0xdac4b284f28217)) (q (w 0x20c5f08c6919ba 0x1a0c32c82010a46 0x362c020810f0cc6 0x43c01c8011013e) (w 0xde41f9409f8082 0x27c47b41258332 0x43c0838040813f 0x3dc07a4041914e))) (q (q (w 0x150c13b83870886 0xb4405d80b30066 0x22442958aa30b26 0x203c45d88d511da) (w 0xddc05240338636 0x110c04a8125004a 0xc842a285430482 0x2354476852b0b26)) (q (w 0x124c4c3834d1176 0xe400080330082 0xd4c04b4033813e 0x14ac2a1843b167e) (w 0x1c6c1b14039959a 0x7aa04bc0330083 0x233c04b8a1305b2 0x26ea04bc0330002))))) (q (q (q (q (w 0xdc15782ad0046 0x9041f983f7023e 0x4240e88c6c813f 0x10b418e800d1376) (w 0x80c304818b013e 0x1bfc03284cf06e6 0xb8c2cf859b0f76 0x1c6c0208a1317de)) (q (w 0x72c04b852b1656 0x32ac47c409f8066 0x1ee428680ca814b 0x18344dd84ed0efe) (w 0x5cc1b040cb8482 0xb644ce809516fa 0x29426d80cb006e 0x9042a184190876))) (q (q (w 0x14ac4e485450042 0xb8c2dc809f0642 0x2cac0208a130bc2 0x27e01981cb012e) (w 0xb8421d81c10761 0x2a3c0b589a10776 0x253c29582410c1a 0x5ec15682928197)) (q (w 0xdc3eb83f108ce 0xc8429580a50196 0x167c2cd86ff06e6 0x2cac38d80411426) (w 0x32e01981cb012e 0x18435584dd0d49 0x48414f819d055a 0x160421d81470246)))) (q (q (q (w 0x29412085430832 0x14ac4e485450042 0x284c2f0809f0196 0x72c04b8b2b0082) (w 0x32ac45940218066 0x14ac0208a130042 0x8601981cb012e 0x1f5c1ac81230069)) (q (w 0x82004c2d90012 0x86019871b1832 0x73405b876f1a7d 0x150c085843b0f7a) (w 0x12e45df86df0832 0x164c3068aa31392 0x200c46888f90a56 0x2f7201ac8e7116a))) (q (q (w 0x27f454f850904be 0x72c510803b10da 0x445588cb0066 0xca444b40418f36) (w 0x268403781d10082 0x233c465860d1376 0xcc0e582e3006a 0x21c2020c0010042)) (q (w 0x101c3cd827d0076 0x2a8c2a2859f177e 0x183420c8bbb015a 0x268421d89bb03a2) (w 0xcc0e580410a56 0x5f201dc0210002 0x100c449847b072e 0x268401d818100de)))))) (q (q (q (q (q (w 0x1044a7852b1376 0x72c01082e3006a 0x2df201dc0010066 0x1edc3da814b0216) (w 0x22c08e85830946 0x150c0498bbb0876 0xe5c2c983a9015a 0x2394216889f1546)) (q (w 0x1064295803b1166 0xb8c01a8041129e 0x401981cb0042 0x1862958caa8077) (w 0xb640608b7d032d 0x22cc2168037072e 0x6042c9809300c2 0x14ac4a7803b069a))) (q (q (w 0x72c17180350082 0xd600080210066 0xd601a8ce30065 0xde0008a350065) (w 0xf3c52a86db08c1 0x1aac175803b8642 0x119c0bd8087056a 0x2efc01240418a56)) (q (w 0x1fe402088e6804b 0x164c253859f0b36 0xac32481cb0002 0xdc01a80330042) (w 0x18637280328083 0x21a037c02111c6 0x2df4039809305d6 0xe5c30d86db11e2)))) (q (q (q (w 0xbec0e8831300c2 0x1bc2a280ad1776 0x14ac02083a90c92 0xcc01a802b0396) (w 0x1844584037806e 0xddc07a4037806e 0x254004829506f2 0x110c21d8611008a)) (q (w 0xb642a185450dbe 0x239c44d81b50642 0x37a004c52b0ff2 0x228420482d9135e) (w 0x3a405e40458a56 0x2e845ee89ef00e6 0x253c4e480450126 0x14ac2a1843b0a8a))) (q (q (w 0xcc0e5802b0012 0x14ac03684b28013 0xb6455186df0fda 0x272400488af1126) (w 0x40208a350a56 0xcc01a82e30396 0x18467080370042 0x860308ce08013)) (q (w 0xbc201ac34b08bd 0x183c01bc26908ee 0x1b6c20c8481167e 0x2954175404193ae) (w 0x22c42958040808b 0x27740e586e5119a 0x240198001059a 0x2608686de8003))))) (w 0xf2000c0010041 0x9e465283b5082e 0x297c5f486fb0dfe 0x10c0010e56)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072768),(1,29923718192787046327877636),(3,139654084690112),(4,29621818896375254859661340),(5,140204645859552),(6,12886147129),(7,905329640121639065),(8,132506923622569),(9,139652204363796),(10,734173611150237787),(11,878288799226093659),(13,905329640121507961),(14,11476992167),(15,10201006085),(16,1139542662221307994),(17,22971509232241996432949276),(18,3615944682351502835740),(19,1787965339506991108),(20,75321915809860),(21,17114734827),(22,11327987038219267693487300229837608219092011073540),(23,596756620472152828833902698649),(24,218257487716356),(26,579420018538394047849948315800),(27,2008169023540219681743914255351842),(28,232760536037192887424912703492),(29,164715110575497528264874607246654618959876),(31,76473229064748771183124570),(34,4095654608808733720606),(35,3947986068532053114884),(36,13423018121),(38,11275534473),(39,13423149193),(40,959378883769442473),(41,71939794188725254859743413),(42,436899197002948633),(43,68725181661261),(44,77077913200373682459181209),(45,8301994212053134778540),(46,4169401059855160377369),(47,1842014031989407748),(49,8671010163268890681434),(51,13691617436),(52,9371999935123900637343),(53,126458870603867),(56,139654890127584),(58,139652204830811),(59,139653681938618),(60,1139537712271237289),(61,139653009858585),(63,15034212527),(64,72846082607973014214877320),(65,8892393622245230207066),(66,9445818464107142906029),(68,8892393622246438428762),(69,1053945679448416410),(70,72846082535912671397937305),(71,1080961229026328744),(72,8744797139563191902377),(76,33551602555361146035273758),(77,237710180205183683947848237060),(78,1751961285056643118),(83,596757225156387529087012618404),(84,1269911),(85,64382863973879465500647514),(88,139649252007993),(90,50033483751453),(92,46733271146521),(95,10182981046451145187346),(97,71031513192351460721107034),(98,873797844385079445),(99,999912379524694106),(100,7527145386516227129506),(102,959373385405841557),(107,1013432525530710106),(108,116558635663509),(112,1139539912636727477),(113,6107160601),(115,837753100084928570),(117,139653681938612),(118,7181393979),(119,10604445847),(120,10940039319),(122,1747438439814627332),(124,1008923427942604869),(125,139650862620729),(126,1013432526000758983),(127,7859218305039585222809),(128,9298113881829974696000),(129,1769956437951479812),(130,128657088340052),(134,242661940399106091659307532316),(137,557138306830746684840423358600),(138,139651399245903),(139,1135017065582338117),(141,1541621603129361850607931268235268),(148,1783467236833591300),(149,1085491218744877209),(150,1823999633479925764),(151,1139539911294492825),(152,1805985234970443780),(153,11275026472),(154,102814874558554),(155,71939794188746145781997658),(156,6510231583),(157,102815008776282),(158,873801142919979098),(159,1013427027637010588),(161,1144042963313795273),(166,123709353992393),(170,633898146676455130863257477283),(171,139653681725531),(180,139652204601375),(183,869297544567791780),(188,633898146602650122576448626857),(189,7583973455),(190,217708537167902),(191,9371810783939551150250),(194,1076487315944407203),(196,139648178266169),(198,53882176970787),(199,131953275003048),(200,7121285485099551572116),(201,508950742116483119),(203,215509513912350),(206,1751936541212688388),(207,10625756950164884652056),(208,87046201075376618645757980),(209,1787965338231652356),(210,1144030867007447131),(212,3062501813999003467780),(215,8892389116999288594608),(219,972894630990749858),(221,240174271744204526541881884676),(223,35187660742693),(228,95668787273893),(229,2089050),(244,94569275629730),(246,1135017063367745556),(250,11215908654132681343016),(251,4868365159487937339417254643966105),(254,8523323606392395554974),(255,8892344063958369771673),(256,129206375243866),(261,8744716069821694279861),(262,42207857199137475681478578978309963817),(263,499930348118155300),(264,752701396169895883961522225160),(265,17047568420),(266,1144037464883134589),(269,113262651236539),(270,7600927858111322349730),(272,4612167956369712259076),(273,544964694386090003),(274,1071986469458518211),(276,70729539901773598943952916),(277,131407411994782),(279,237712598388891330329757057028),(280,71335294367415394142429274),(281,9372022455321128034474),(282,1736787),(290,123159530176595),(291,1751946989861617668),(296,71335294367421991145013338),(298,1769961388371099652),(300,140204712665275),(307,235231579674516340720154148868),(313,14351918205854852464662),(318,2804202359321729925138),(320,1787979085415464964),(325,8892344075503913148573),(327,13626128583350277216233627902372184068),(329,2292105426830756178862231292985372),(330,213861655527428),(331,869297544567824553),(334,17047568549),(335,225328059175747842285173432324),(336,70126220865768382243831944),(340,188186231035255650212670308356),(347,188186230592479744849797677060),(348,2080998),(349,436895898602283033),(350,918840439607877786),(353,213860581916676),(356,1144052858851328093),(357,1040448625468580035),(372,129206240960602),(385,1008923427942367380),(392,6789217039383253393429),(394,118478899781830412624920601),(395,1144037462735388731),(397,1474617),(399,113813212455002),(401,27490542469145),(405,68725584339017),(406,129206509461594),(407,544964695325745172),(409,72544035579977146742013988),(417,14315015712157244555268),(418,8892402623947866644649),(420,119311240331416),(421,105565532782744),(426,1324112719359836199),(431,118761551470749),(434,126458065297499),(435,1058458074095050908),(438,14462630202641326948398),(439,54709723211336026663592027),(440,2804211377517107675164),(448,8892344059559786389657),(450,68725181472797),(458,237712598388891330330898038788),(460,918837140468916378),(461,869297544567791779),(466,139103321989301),(472,14462756321576257994782),(474,139101912703165),(475,683368291194011359987143745544),(480,77380144799411771362508952),(481,132507192058014),(482,5192893617573557325512256091717806),(486,117111747322009),(488,215509514068031),(493,123159866572952),(497,46733002686495),(498,8892371093803075444872),(499,139103993381057),(500,72846082535912671599206553),(501,9408852893623519674527),(508,77380144857965714686615757),(509,140203773485214),(511,123710025097306),(514,1144030861974020187),(517,8892375605648435757214),(520,959366237774880893),(522,8892344070555104092313),(524,6107603021),(526,123710024704090),(527,972894631259185314),(528,3680006813881576788103724478474304666730725397),(530,1468227909583437895),(532,1247533382947192836),(535,72846525257771540408631456),(539,6577414197),(540,7181017129),(542,562996688169050185),(546,11953868503918762827842),(547,13557252186),(548,120),(551,72846082666530256543350977),(552,126457663258823),(553,140203437899826),(554,8389304403),(563,6107602975),(564,76473265913202562736496690),(566,382851601817575460),(567,382836758209134611),(569,112713566543962),(571,54431530131476),(572,562996688168656921),(577,954865383973281850),(578,76775497467183221668536490),(580,46733002711075),(581,7158178962800133701722),(585,2080888),(586,8781713157804315213980),(588,596759038729742038647629684905),(590,5704933449),(592,9445881514501254660270),(594,122609170866266),(596,14899429466),(598,72846562340419668203036763),(600,596756921522908011636685324451),(602,9445818456958437687386),(603,123707608784986),(604,7181320227),(607,2804202364819757826052),(611,72846488539946320928448670),(613,8892407130847639511201),(619,7859177769894965215396),(620,1008923427942727861),(623,68725584076829),(625,5503574038),(626,7084364968206871494804),(627,8892393616748611903657),(628,122059347935322),(629,1013423178809458849),(631,14899822682),(633,999905782454829146),(637,927847638728401050),(640,274750365541539848),(641,129207717453914),(647,122058341326938),(648,64382458077957500022628501),(650,1474612),(652,129207516127322),(653,8670884051483536875610),(657,1071986469458436186),(662,9335110974216817090650),(663,139654888693813),(676,72846303896839356083912840),(797,53880633597987),(824,138554573168874),(862,126456723619965),(885,105564391546937),(925,8389402709),(931,3187007),(939,3252501),(941,3252517),(947,72844901930781155104465056),(949,8707732500335073534116),(952,959372836052836505),(964,3252519),(978,3252549),(983,3252551),(1001,160532120567848),(1010,98959805005829),(1017,1736709),(1021,17047568452),(1036,92369178271801),(1037,959372835851509917),(1064,102266125508775),(1164,1008922878186094661),(1165,8389140533),(1166,869299194237984922),(1170,1351778),(1178,34088618967065),(1187,1085496718316355754),(1195,1148524020402397338),(1211,869297544769216676),(1212,8389140539),(1213,7449755727),(1220,16980517057),(1221,6577365065),(1226,98966449619093),(1227,62129789739081),(1232,876612),(1234,6577365069),(1235,7181344845),(1237,1548413),(1239,6308405267),(1242,959370086870974617),(1245,876580),(1249,6577365042),(1253,62129789476905),(1255,7181344841),(1258,828761847171620956),(1262,17114234932),(1268,6308978713),(1269,1613922),(1271,6510305302),(1278,62127776210985),(1284,15705358435),(1295,4563836969),(1296,131957302050973),(1297,1459212463857270820),(1299,72846562326919315621159088),(1302,123156108107928),(1304,1058450378654703779),(1307,8389402715),(1308,7121298999197035692195),(1309,62129856700464),(1310,1736788),(1315,30789681422383),(1317,9445818464106941358256),(1319,633893007081312119729128022171),(1322,61026653847599),(1324,68725986730013),(1327,140754468479163),(1328,1058450378654703789),(1329,252230719546728493),(1330,132507057873052),(1331,122608164495519),(1335,139650057568318),(1339,815247751231381667),(1346,53332018872397),(1349,140204713009345),(1351,7181320242),(1353,1153061159562985536),(1360,6577102889),(1367,58829979541554),(1370,53332421550153),(1375,360328106927792153),(1377,382838407678042141),(1381,5704851492),(1385,46734747705364),(1389,128657893621796),(1390,68727060938797),(1391,8389091381),(1399,8389091373),(1405,13624737989),(1408,53332018634781),(1417,68725986779165),(1418,8389402701),(1420,72846340749793457857699976),(1421,46734411997225),(1425,7181082665),(1432,8892344072205176938656),(1434,270246767524782099),(1435,30789681405974),(1439,5503361059),(1440,8389042221),(1452,138554371817629),(1453,959370087072440473),(1454,7181082669),(1457,6308929561),(1466,6577430605),(1470,508942495779274799),(1476,869299194237984938),(1478,32439351427094),(1480,8302034751046783852729),(1483,8389304397),(1485,1013427027301310612),(1487,68724644552745),(1488,6510305305),(1507,5704826902),(1514,508946894698184713),(1515,4899495972),(1516,128656282918948),(1519,8389140525),(1520,1062978720179380399),(1524,139103993340097),(1525,369325957850538004),(1536,1067481768373346498),(1539,215509111209993),(1540,8892344068356080902325),(1545,5),(1553,918837140670292132),(1558,118761551470745),(1559,14497259618),(1562,8389353557),(1563,8389353549),(1566,1008889885857923154),(1567,68725181423645),(1568,68725181521949),(1569,7859195713916340969522),(1574,70124486750212318741995656),(1576,101167217483874),(1577,101167217483883),(1578,878300893853974677),(1580,959372836119945369),(1582,319523),(1583,30789882658838),(1585,140204712665269),(1586,30789681332243),(1587,139652205445189),(1588,1071986469458370723),(1610,12483723315),(1613,70126220762172394527023240),(1620,106115020071065),(1621,7181320251),(1632,1013427027838517396),(1634,436895898602479645),(1635,1067454278904684692),(1639,1085494517682479270),(1647,112163139592379),(1648,1884280),(1654,112163139592373),(1659,72846562344937562890952873),(1661,56826302738952798155849876),(1673,139651869827258),(1691,13825851550),(1693,138554169589828),(1694,77380144655278989490118816),(1704,17047568581),(1713,139653010849917),(1719,918840439003709588),(1733,1144037463138140328),(1739,103366643802266),(1740,138554573168797),(1747,1071985916682657967),(1753,139652205051998),(1754,17047715932),(1759,8892344072204908503199),(1764,8633923006041897058458),(1777,1085498367852109997),(1781,139650862653499),(1782,139654889734330),(1783,139653681938632),(1789,123709353795737),(1790,1071985917353828522),(1799,427872753006354440),(1801,1143997873135099913),(1805,1085491219281576092),(1811,8389304349),(1812,11476992165),(1819,436899746759024669),(1839,72846082535912671397879968),(1849,72846082585455016682102953),(1851,68725181620297),(1853,8389410861),(1861,117111478722713),(1866,1058448727910678691),(1871,8301940156211544694937),(1873,139103993036956),(1888,846776247090651289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2450514 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x55a019c3a50001 0x43958a5f17d2 0x8601980eb0042 0x860108be90001) (w 0x1dd43da85c50841 0xdf42a081a30072 0xbb4178846f0c3e 0x1224307800303ba)) (q (w 0x2d420c82d10dbe 0x2cc14a403388ce 0xe62208ad30686 0xe8c01f850f1d45) (w 0x1464063403d8002 0x1064f4885a807f 0x18636f80390059 0xada036c3b51d45))) (q (q (w 0x265c3558a5514c6 0x1ea037c50b05a2 0x28a039c8670042 0x14d40578b3506a2) (w 0x1ec62e81ba80f7 0x3941ea83d3061e 0x23b4168880f14de 0x1cc01e88a7040e)) (q (w 0x2244010831b10ce 0x1ec01e8d8a80f7 0x1a8a039c02100e6 0x231c08a850b008a) (w 0x3a8a03dc5310272 0x15ac0258119081a 0x27bc06d807b01fe 0x23b448283ed1526)))) (q (q (q (w 0x224401082d10636 0x1ee00083410c92 0x1ec46a852b0065 0x1924448831b101e) (w 0x2fc30784288067 0x14c44d786df167e 0x23b4407853b0b76 0x76c176814f01e6)) (q (w 0xcc43d832f0636 0x1ee010889105a2 0x2ad420c846f0059 0xbb40a7807b11aa) (w 0x21ec18b81db065e 0x23b440786f10066 0x224401082d10636 0x442016c0f3120a))) (q (q (w 0x1bc054843f0052 0x5140d680d102c2 0x142c29683b51d46 0x41f688c707ce) (w 0xf340364029901e 0x81c1a0802901fe 0x23b4000803d1b16 0x241444880210636)) (q (w 0x2a1401c4029805a 0xada019c49d0dbe 0xa9c5238c4d04b6 0x1143524039840e) (w 0x23dc31c803902f6 0x12c11a8169150a 0x229c5618033118e 0x41f68341007a))))) (q (q (q (q (w 0xb4418d88ed101e 0xb432489051122 0x84039802911aa 0x11b405d8060805b) (w 0xcbc58d82ed08de 0xb443d831703b6 0x1cc079802911aa 0xb4418d880f0de2)) (q (w 0xa648288910042 0x1e8c02a850b0889 0x14e4140819d0252 0xb6557805d151e) (w 0x12a422384f11801 0x1554510899518aa 0x203c29d802d08d2 0x2d7459182d111da))) (q (q (w 0x75418d87fb0866 0x23fc48280211376 0xb643388910052 0x33142808255180d) (w 0x23544e780b9008e 0x23b44078867005a 0x26ec0ea8b230636 0x224401488ff0042)) (q (w 0x1bc0a98e36805b 0x15ac463850b087e 0x41f6854d1886 0x10cc59182d1101e) (w 0x11a019c8ff11da 0xb401988d51602 0xc6c01488ff0ff6 0x224401088ed101e)))) (q (q (q (w 0x2e844334029920a 0xa403c88f6805b 0x3e455f40338002 0x241447688c70a16) (w 0x38447f403990f6 0x31644338039041a 0x401483b305c6 0xcc43d8021120a)) (q (w 0x231c00d802c8073 0xa44768001156a 0xb6010803911aa 0x142c55f812f10cd) (w 0x463388c71bde 0x21ec482802911da 0x11601080390066 0x1ebc0ec84250c35))) (q (q (w 0x2f1c59b817d04ce 0x24d454282bb0b82 0x5a416c8b6301ca 0x203c01e88a7046a) (w 0xcc43d832511da 0xb4010803911aa 0x11400d886708e2 0x9f2016c0010052)) (q (w 0x5a415d828f05ba 0x74c46a880f046a 0x26ec4d384390876 0x219c01688ff0ff6) (w 0x23b400080450036 0xcc43d83250052 0x86010803911aa 0x325422940298dca)))))) (q (q (q (q (q (w 0x4545802904b2 0x40108c630042 0x262400040218892 0x4447b40018042) (w 0x21ec59188fe8043 0xa2c25a80d68053 0x21415f80670362 0x18c42908a2707f2)) (q (w 0x13ca016c72d0d06 0x1bd2019c4ef05d2 0xf6220803986e2 0xa022c0011215) (w 0x447a404787c6 0x3d4123800880ab 0x12245a08c3f134a 0x4d453280828013))) (q (q (w 0x674222863a80bb 0x14d402f80f50f52 0x30fc086405f8a66 0x18624486df1682) (w 0xda036c2d10a29 0x4da01bc60f00ae 0x184401b406f8d06 0x2d044e180378db2)) (q (w 0x1b9428a806d008a 0x1b6c36e806080db 0x1f9401b800880c3 0x1b402a8b4100c2) (w 0x2618d8a3d0a2a 0x235201bcc350395 0xafc69b40618396 0x1341e183e5144e)))) (q (q (q (w 0x18c42b1812b1b7e 0x2dd4132822e80db 0x2e6a039c1530c36 0xcbc03cc867015a) (w 0x1b6c21988ed0086 0x187c51b8a230422 0x1e643d2891b1542 0x2d045cf812d0252)) (q (w 0x203c43d81db09be 0x2244004853b1216 0x1784110407b8002 0x203c48580090a76) (w 0x4448801111fe 0x21651b88ec8107 0x241404180011216 0xba4330407b80f6))) (q (q (w 0x299466f80c28107 0xe52037c06f0cca 0x21ec37a86f3173e 0x8845a088ff0022) (w 0x2244004853b0bc2 0x203c482890b00f6 0x1e9451140878002 0x2d0452c8b9f0252)) (q (w 0x2429d887b03b6 0x23b4407890b1122 0x17a049c001010e 0xe4c36f86f30b56) (w 0x1bd430682d10722 0x11c4049801111fe 0x242c44880090a76 0x21c476880f120a))))) (q (q (q (q (w 0x1bc709405f8002 0xbb41c588bb0422 0x4b409480270f32 0xa40ed8b9f17ae) (w 0x2d04407890510f6 0x317a013c0011216 0x29c0ce81ef0142 0x1b7c07a81d103aa)) (q (w 0x26ec21a88bb05a2 0x1fec297860d162a 0x9c319801111fe 0x2b7c5a08a59114e) (w 0x21c476805f118e 0x1ec4858905101e 0x1e2013c0011122 0x1b6c14a832f0446))) (q (q (w 0x76c50f8aa10866 0x28ec3404029901e 0x4b43e78a55056e 0x17c08d86a480bf) (w 0x3d401482d100bf 0x1c42f082211236 0x2d0429d880f0d42 0xf5a014c0011216)) (q (w 0xc2c62f874702e2 0xa140df81f50f26 0x1a8c355861f0db6 0x130c2628b9f16ea) (w 0x2d0437a83930052 0x242c48d86f315be 0x40048891004e 0xa647b80278dca)))) (q (q (q (w 0xac50484370395 0x23c1f583fa80df 0x94c12682070942 0xf74168836900be) (w 0x1bd444e88ef06e6 0x2b7c11087231682 0x1bcc61b88b10b46 0x1ff403788f11236)) (q (w 0x72c2f0853b11ea 0x2401389dd0002 0x199404440098052 0xa202fc05d057a) (w 0x401380090016 0x17c28d84468013 0x443c400b80ba 0xa60008670804f))) (q (q (w 0x19da02fc0010cf1 0x4462406f8002 0x1ee000886480f3 0x2d62043c0011171) (w 0x46f640898002 0x2560008d3a8127 0x7b204bc001022d 0x4080409f8002)) (q (w 0x2960008db48143 0x1c2053c0010591 0x46cc40718002 0x2a600484928003) (w 0x8ac69b821b1b4d 0x1252057c4b70a06 0xcb427d40b39bc6 0xba05ac05d09d2))))))) (q (q (q (q (q (q (w 0x140c69b402f8a42 0xc6c00440b7896e 0x1bcc2ce88ca8013 0x131455f40b9946e) (w 0x338205dc5070de6 0xe7c53040098012 0x2a43728008817b 0x2a617180098636)) (q (w 0x2fe0048563036d 0x2ae26980ab0aa9 0x2a4060ce7b0551 0x227407681ca8187) (w 0x31e15c802b11de 0x226a065c0b90395 0x1bcc2cb88af12f2 0x2206dc1cb01a3))) (q (q (w 0x25e405040df9bf6 0x38624180a18de6 0x22073c0e71135 0x1ac0e540e98036) (w 0x2342076c2b901d7 0x3b402a40f7986a 0x37405680a281db 0x183c14a82ff053e)) (q (w 0xa0451186df03a2 0x3d409481bd0f4a 0x1bd42d18373017e 0x2bbc42e86f305b2) (w 0x11c400d8c37113a 0xae4076853b0396 0x2f52051c0090ffa 0xedc0218371056e)))) (q (q (q (w 0xc543ab81a114aa 0x168c08181290ef6 0x230437982d90dea 0x227457780df10ba) (w 0x1ff405188f1186e 0xfb429d85e10396 0x2a415c80c701da 0xd940e540a38d7a)) (q (w 0x15405182b9018f 0x1b6473d80f48147 0x115c0f8855f0586 0x44316887b162a) (w 0x2c4c5c681ef0d06 0x1944270819681bb 0x2bbc1a781030c9a 0x23fc2d586f50c1a))) (q (q (w 0xf5458980dd0de6 0xb6449a8b3711da 0x7c453886701ca 0x2405186310036) (w 0x3b66f588a681bb 0x15ec54740dd81ba 0x39c16c88e50082 0x6c0e58a370de6)) (q (w 0x10600480dd0056 0x10602080db01b9 0x24036809109cd 0x1b403a802c80db) (w 0xd142658e5e805b 0x76415440db8012 0x6ac20e83c081bb 0x134415040e78e5a))))) (q (q (q (q (w 0xafc16280671a6e 0xf0c2638a270112 0x101407340f98c62 0xdcc06d804d01f2) (w 0x1b401686f30dea 0x2405180410036 0x34da016c0a30dca 0x3b2020c3c319ee)) (q (w 0x314089402d805a 0x326c1f284630082 0x15b419f804b03fe 0x10600485210c62) (w 0x2c6424b84d100dd 0x14842b6833f0096 0x1b94016406f8012 0x194128402d8146))) (q (q (w 0x7940c2865a80cb 0x158c02d81b70496 0xb4031806500e2 0x1c202dc0090146) (w 0x64c1b64063805a 0x11e404d82d90206 0x219c02b8aef02f6 0x229c482823511aa)) (q (w 0x7c23880630bc2 0x15e074805b005a 0x2cdc1868aef04cd 0xb644f4855f0b46) (w 0x14c43798c3701ca 0x16e40788a710ce 0x1c202bc05701d2 0x18e02b802d0286)))) (q (q (q (w 0x15e031805700ed 0x21ec43382d90645 0x7940e781ef114e 0x1c405f813f0496) (w 0x24400080290036 0x2402b802d0146 0xf8c59b81968003 0x16bc07282d90206)) (q (w 0x8d446a886702f6 0x54c4538383120a 0x6c37a86f3003e 0x1b940048001005a) (w 0x28c37280ed0146 0x7e37280a28003 0x2434180910931 0x3541b380cc805b))) (q (q (w 0x196c2918e291ade 0x34f202bc00900ca 0x37f400c8257043a 0x15543968cc10362) (w 0x35465483030a06 0x1994532866719da 0x24341802d00ae 0xb634184988033)) (q (w 0x322031cec10011 0x326c428894705d2 0x199c03180490a92 0x6bc676802d14ca) (w 0x28c19d8633058e 0x4a031c0090002 0x33b417f80ad18ce 0x196432d82011c52)))))) (q (q (q (q (q (w 0x6403186830396 0x4e00480010146 0x10bc67d818301e1 0xcf40d680cf0222) (w 0x383c00140778012 0x39dc4c5804316c6 0x231c43d88670706 0x1fcc37a88a711aa)) (q (w 0x33b403b81450002 0x4c3328a650cce 0x28c00c8063009e 0x4e00481cb0002) (w 0x4e00981cb01d9 0x24051806500a1 0x8bc2f080708033 0x304c37a84c302a6))) (q (q (w 0x241437986a315ba 0x14ec00c80570cf6 0x6605181cb0026 0x10e30c82d9008d) (w 0x319c5778b97070a 0x643f988a711aa 0xdc200cc1cb0002 0x24446a8c67172e)) (q (w 0x1bd40a980a3040e 0x72c00080190de6 0x229a00cc0090152 0x2ec43340478396) (w 0xe5448288c710f6 0x1c42f080470706 0x1bcc609853b18b2 0x4c00086f506e6)))) (q (q (q (w 0x4e00480190396 0x23546338b970085 0x54c00988a70706 0x460986f50de6) (w 0x4e0e580ed0396 0xdcc00ccc5900b5 0x1b9400480130dea 0x69400940438146)) (q (w 0x28c37280010086 0x225419588968027 0x7c00980ec8087 0xb1c14e82368027) (w 0x4c051833b0c66 0x11e00480010092 0x227c3068b750185 0x304c37986f502a6))) (q (q (w 0xdcc62c804680af 0x6a2023c0090dea 0x26ec65584c503a6 0xe0c47f81330ff6) (w 0x1bd4379805702a6 0x11c0098c1307da 0x11c0098156808f 0x113c0678e1a808f)) (q (w 0x34dc0c1841d0222 0xafc16284b50826 0x1cb419e808d0366 0x46f7405b8012) (w 0x37ac02380130003 0x178426c4047914e 0x18344d080730866 0x1c2031c0090a76))))) (q (q (q (q (w 0x1440044047808e 0xe5426287fa80cb 0x1bcc02385e100ef 0xfb402b83831826) (w 0x6429d80130dea 0x400486f506e6 0x11400f80930026 0x2172000c0a30dca)) (q (w 0xc9c42d4013864e 0x7e19288708033 0x13aa023c32710b1 0x39cc72f8d130546) (w 0x35a02bc00919da 0x3024227409387fe 0x105415f809300b6 0x2c4000405b8012))) (q (q (w 0x217419b88b08137 0x21e19080868147 0x2c600481f90961 0x1b4203dc32700f5) (w 0x9a05dc68d0a26 0x28dc0554027864a 0x144004851d089a 0x14600480b10122)) (q (w 0x1ec023c73b008d 0x6402880010032 0x4189801b00f6 0x1362028c00911ee) (w 0x3162055c009099a 0x31602280091356 0x6bc5328ced1d81 0x241638633005a)))) (q (q (q (w 0x23dc02880c51bde 0x2420f8064805b 0xb400c83db008e 0xc4c0588051008a) (w 0x113a00cc8f70002 0x147c52583c3030e 0x10541c083e919da 0x1cb41638633001e)) (q (w 0x26ac06d402d8012 0x6ac1a48b30808f 0x1b5c1e180570122 0x11c02480810daa) (w 0x64396802d00f6 0x41898633058e 0x6604d800911ee 0x3a7c0208a6500dd))) (q (q (w 0x3ea016c0090c66 0x6603880010032 0xf60548b970079 0x6400080df0311) (w 0x389c21e80388033 0x8d446a88c718ce 0x81c00780450152 0x40c480090032)) (q (w 0xc7c27440198136 0xc94436403987fe 0x400c80fa8083 0x6406f80ea8033) (w 0x3144004404780aa 0x402380128093 0x27a023c0190dca 0x418988cd0622)))))))) (q (q (q (q (q (q (q (w 0x3c02380190396 0x11e00c86e50012 0x11c028c6e500a9 0x1b9400940478032) (w 0x4e00c8001008e 0xc4c00f859713a9 0x6400080d30396 0x7e06f80090026)) (q (w 0x7c00c80370081 0x401380010026 0x4c00088190026 0x7e74580ca8027) (w 0x640e580a10085 0x34404340278026 0x4c00c81cb0002 0x21c00f8018806f))) (q (q (w 0x7e00480010026 0x72c00f80df01c1 0x400980870032 0x246fd80368033) (w 0x40438019004e 0x4c000800d0026 0x16bc48c83708003 0x1bd4379873b0b62)) (q (w 0x4e51e82070152 0x255c1ee8721149d 0x6600482c7073a 0xfa400c80130089) (w 0x1dc419e839d001e 0x302009c0090002 0x282437a8b7502a6 0x1ff4000834d0de6)))) (q (q (q (w 0x69402d40198152 0x3a40278215011a 0x4c02c8771073a 0x16402280090002) (w 0x4e00480010026 0x241ce81f70461 0x2304713803c803f 0x1dc451e8207003e)) (q (w 0x2400780130002 0xaa41328bd8804f 0x1bd460985b10b5e 0xfb41a680270de6) (w 0x3c0008771147a 0x28f461a80090152 0x9e00480010ee2 0x2b2a00fc01f00a9))) (q (q (w 0x27c056830103a2 0xcf41ce8095003e 0x9c03c80970026 0x43b88a3d001e) (w 0x3741b8400f8012 0x41a686f51596 0x2a473b844107da 0x304c46386f30b62)) (q (w 0x400d877111aa 0x69c1b7401b8012 0x63c180840f019e 0x255c1ee8b891c52) (w 0x2419e839d0396 0x7c00d8044803f 0x3e0008013001e 0x3a2c009c0a70149))))) (q (q (q (q (w 0x1044004401b8012 0x319c01087fa803f 0xba010c01b003e 0x19c016805d0072) (w 0xcfc0258b191d3e 0x125a013c0090c7a 0x12c2b6852113d6 0x9c0168a090c7a)) (q (w 0xe62013c0010042 0x17422380b70402 0x414039402d8012 0x12fc36f402f9826) (w 0x10ec2a0847704ca 0x54c1b8845517b2 0xbc05485af0dea 0x81c37a8c130de6))) (q (q (w 0x40168dfb0bc2 0x11401080270012 0xdcc5ad88d48043 0x23b42cb86f7186a) (w 0x9e0048021067e 0x840138dfb00e9 0x22010c0450012 0x1743fd40279d16)) (q (w 0x13642198afb088e 0x4c00480010036 0x12e40124013810a 0x1fec22a860d0872) (w 0x3104016801b91fe 0x9c43d88bb11aa 0x4c010800f0002 0x4c2b68c2c8043)))) (q (q (q (w 0x8601080750012 0x960048dfb0025 0x23543fd8c350059 0x4c010802518ce) (w 0x2b6a009c0450002 0xdcc4da81d1146e 0x4c01581cb0dea 0x4c0e580b90012)) (q (w 0x31a010c01300a2 0x4c01080df0dca 0x4e00986e500aa 0x22010c33b0011) (w 0x794004402583c6 0xe61ce8008806f 0x2201ec2fb0011 0x2474004404185fe))) (q (q (w 0x11e06980088087 0x22025c0d50011 0x25dc004404f8ece 0x16640d800880af) (w 0x2202dcc230011 0x135c004405d998e 0x1be26c800880cf 0xaa2039cc530011)) (q (w 0x2a401140798152 0x1ee10580088047 0x22040c2970011 0xd7c00440858122) (w 0x2360668008810f 0x22048c9570011 0x1394004409582de 0x26e5c48008812f)))))) (q (q (q (q (q (w 0x2204fc39b0011 0x64400440a182f2 0x30620f8008814b 0x22062c9b50011) (w 0x144400440c794ee 0x14e02980088193 0x22054c0a906e1 0x1fc2774009806a)) (q (w 0x15547148afb02fe 0x11c37a8373018a 0x7c00080270396 0x83c3404027801e) (w 0x40c0e887cb1376 0xe34298817b018a 0xdcc2d081531396 0x1bcc43888af11ce))) (q (q (w 0x4c6098a370dea 0x9c007801f0dd6 0x3c0e58006803f 0x7c05c40278026) (w 0x4c07b401f804e 0xd60e18022804f 0x4e0e580131209 0x11e00f80df00c1)) (q (w 0xa4c21d803107c5 0x2f7c0bd80a90252 0x1bcc2d785b10dea 0x22ec07d880f046a) (w 0x72c0078013008e 0xc6103801f01be 0x25ec01d86490139 0x272c4fe801b01ea)))) (q (q (q (w 0x4cc11a85b1071a 0x1bcc37a8b971176 0x72c2f08013008e 0x37c00780310fe6) (w 0x37c00f4013803e 0xa541aa8c648063 0xc843e986df16fa 0x157201dc6f5071a)) (q (w 0xfd40cf81670b8e 0xabc4fe84dd07a2 0x1784079803b1396 0x40c07a8531003e) (w 0x1df409487890eb6 0x30dc37a838d0262 0x1bcc2d187f3004e 0xc461a88ab0642))) (q (q (w 0x112007c013001e 0x3e00780550dca 0x292009ca2d009d 0x249404a401f8102) (w 0x1aa013ca090002 0x5c03e8451029a 0x10c415c81cb0122 0x32422580590956)) (q (w 0xe4010809f003e 0x9e013800100ca 0x1e9400284710889 0x30bc094802307b6) (w 0x3c73d80a90c36 0x1bcc37a81530a76 0x39ec0c68022800b 0x8e2d185a10c36))))) (q (q (q (q (w 0xee0e580318de6 0x22c40718bdf0005 0x168c2d0803b10ba 0x1ff40e5800d0de6) (w 0xae40138207001e 0xf64129809a804f 0x1ff406186f48077 0xd3437985b10b5e)) (q (w 0x36ca023ca090002 0x3c01c80b50b72 0x2dc038404f8002 0x9c51e8c35009e) (w 0x28f402380010076 0x9ca023c02707da 0x4a407a875b0fa6 0x138c45886f5071a))) (q (q (w 0x389c37985af01ca 0x217405188cd0a52 0x9c103800f0ffa 0xd436f4047808e) (w 0x233201ac2350c36 0x11c0e58c35004e 0x11e51b8870804f 0x6202ac66500f5)) (q (w 0xd2c024401987da 0xd341f680c28093 0x19a02cc6f50002 0x282402c8061924a) (w 0x72c37985a30b42 0x9c37a83730ffa 0x122015c2b90056 0xac1b2404987da)))) (q (q (q (w 0x1aa015c2b90396 0x12c046801707d6 0x28c405e80a5011e 0xe404883dd0076) (w 0xac00082b90396 0x11c41994017804e 0xe3409487a51446 0x19c0e8800f1162)) (q (w 0x1bd42d085a306e6 0x14ec3fe80170de6 0xac15c81cb004e 0x5e15c81cb06ca) (w 0x167446680610032 0x282437a86f306e6 0xae40e58027002e 0x29402580b2802f))) (q (q (w 0x378c0298c690436 0x10040aa88ec8033 0x2c51884ad146e 0x299403d804b014a) (w 0x1a0c6f180190cca 0x2e0008039002e 0x86c396801306d5 0xb1c04280bb0142)) (q (w 0xe4007863300ca 0x10e403c40138002 0x168402388e50033 0x118c09e4027946e) (w 0x18c4667840b03fa 0x3c114402b8276 0xac025c063008f 0x38a400e8041015a))))))) (q (q (q (q (q (q (w 0x1bd401c80430136 0x5c00986f31826 0x152c020401d8002 0x145c23281c90922) (w 0xae3188ccf07ca 0xf640158d5100dd 0x401c801d0436 0x5c009800f009a)) (q (w 0x1bcc0a980270016 0x41a686f51826 0x5c005801307da 0x9e609804a803b) (w 0x26c27783d90125 0x1042aa8e2915f6 0x401c8027015a 0x9944dd8046804f))) (q (q (w 0x1bcc0a985a100f2 0x1bd4000834d1826 0xff404483c48057 0x26c1e1801507b2) (w 0x1cb401c808b00d2 0x10401e80a51c52 0x1e412d802b015a 0x1bcc0a980270b42)) (q (w 0x7403686f51826 0x5c1a6800b0026 0x2e000803907da 0x2c51e8c35009d) (w 0x372406c803c8027 0x2c42d7807904b6 0xfb41a68021147a 0x54c60980010072)))) (q (q (q (w 0x3c00b86f50de6 0x760058d62802b 0x1e413280f917b1 0x178425b802f0b5e) (w 0xfb4000834d003a 0x1bd437981531826 0x4c00a804d002e 0x21b200ec00f0016)) (q (w 0x30d42d088cf0032 0x304c0a98015003a 0x2c00986f30dea 0x2e000834d07da) (w 0x16a008c011002d 0x25c0f4808d0956 0xd2c000865918d2 0x441a58055001e))) (q (q (w 0x1a0c6f1800b001e 0x358a008c001002e 0x1d40088001005a 0x2c45d40118022) (w 0x183426280048027 0x304c47f86f31342 0x1da002c2070022 0x1bcc009838d1826)) (q (w 0x4400285e10dea 0x38c00140058a76 0x22ec1c688670046 0x1bcc2d185a1001a) (w 0x81c00286f51826 0x23fa002c00b001e 0x1400ac34b00e6 0x16008800b001e))))) (q (q (q (q (w 0x2e43580191165 0xe3447f860d0069 0xbc2d781530026 0x1bd410380a70bc2) (w 0x4e00880050de6 0x21ea00cc0051ac5 0xbc0a980130036 0x1bcc37a80190bc2)) (q (w 0x1bcc2028011000a 0x460388005800a 0x31c041808d0915 0x2dc11580ef04a6) (w 0x40078011096e 0x80403d4011802e 0x38a411984850cc2 0x4007834b00ce))) (q (q (w 0x4c05780708027 0x1400886f506e6 0x10c2008c001002e 0x152c25582250c4e) (w 0x21400f80c10192 0xe4010809f00ca 0x5ec07182928027 0x22ec1c688670a62)) (q (w 0x168c2d086f5120a 0x81c009800d0de6 0x400b8005001e 0x26456e40138022) (w 0xc024401984ca 0x5ec071801900f2 0x168c2d085310dea 0x21ec4078867120a)))) (q (q (q (w 0x4400988190de6 0x3c000834d0c92 0x3f40554003800a 0x134c21882cb09de) (w 0x304064854b08e6 0x8404f8065003e 0x178411740118072 0x1fec003838d098a)) (q (w 0x1bd40a98c131176 0x14ec00080110de6 0x5c00180050052 0x15c0498b90800f) (w 0x4fc01b876b1472 0x9c2b180bf010e 0x1bcc01480710002 0xc00280070dea))) (q (q (w 0xc0078007002a 0x23fc3068022800f 0x1c00182070de6 0x14c407183b08023) (w 0x219c47f89051396 0x2c1c6810310f6 0x1bd42d185a11826 0x3c000834d0de6)) (q (w 0x440038003000a 0x168430680c28017 0x1bd440788ff0b46 0x1c00583ed0de6) (w 0xe000834d0006 0x2dc12285b91879 0xec37985a7007e 0x84a003c001001e)))))) (q (q (q (q (w 0x54c2d7807904ca 0x30d400386f50de6 0x41a683ed147a 0x3a52005c0031826) (w 0x1982008c02503f2 0x2dc1298d97094a 0x4e533822b00e2 0x1437a83730066)) (q (w 0x1d400080170022 0xe3414940118006 0x241445d8beb02f6 0x1154054854110ce) (w 0x29c2f0802f0b5e 0x54c005800d040e 0x1400886f50de6 0x412006c00f0006))) (q (q (w 0x1bcc00680310b3a 0x3600182070022 0x1e001800711a9 0x2f84100805d00bd) (w 0x12a401f84ef01b2 0x40098001001e 0x1c1a586f506e6 0x3c00b8003000a)) (q (w 0x160018075001a 0x34000800b0011 0xc00286f506e6 0x1b9400b4001801e) (w 0x14402280018002 0xe67080018002 0xc37280010925 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h43 h44 h50 h51 h52 h54 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450514 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3930,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z948 u91 91),Z1620,Z2480⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4051,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1832,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,(R Z1321 u122 122),Z2017,(R (R Z3208 u110 110) u125 125)⟩,⟨(R u71 Z727 71),Z1488,(R (R Z2299 u61 61) u173 173),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3958,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z985,(R u1 Z1649 1),(R u123 Z2625 123)⟩,⟨⟨(R u1 Z383 1),Z4086,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R Z1874 u5 5),Z2859⟩,⟨Z596,(R u27 Z1382 27),Z2054,Z3299⟩,⟨Z763,Z1510,Z2337,Z3613⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,(R Z1025 u5 5),(R u50 Z1707 50),(R Z2694 u114 114)⟩,⟨⟨Z446,(R Z4107 u51 51),Z446,Z446⟩,Z1200,(R u6 Z1918 6),Z2900⟩,⟨(R Z628 u69 69),Z1418,Z2135,Z3321⟩,⟨(R u1 Z798 1),Z1530,(R u43 Z2387 43),Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4028,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1773,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u27 Z480 27),(R Z4139 u63 63),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1235 57),(R u7 Z1974 7),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R Z682 u110 110),Z1456,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3385⟩,⟨Z872,Z1570,Z2435,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1627,(R Z2485 u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4058,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),Z1840,Z2836⟩,⟨⟨Z566,(R Z4166 u63 63),Z566,Z566⟩,(R u27 Z1336 27),Z2025,(R u123 Z3244 123)⟩,⟨Z735,Z1493,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3967 u51 51),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z995,(R Z1661 u161 161),(R u123 Z2638 123)⟩,⟨⟨(R u65 Z405 65),Z4090,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1170,Z1883,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z604 u5 5),Z1386,(R u57 (R u43 Z2067 43) 57),Z3305⟩,⟨Z772,Z1514,Z2342,Z3641⟩⟩,⟨⟨⟨Z164,(R Z4004 u51 51),Z164,Z164⟩,Z1035,Z1721,Z2700⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,Z1210,(R u70 Z1938 70),Z2904⟩,⟨(R u6 Z644 6),(R Z1425 u91 91),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u65 Z821 65),(R u27 Z1535 27),(R Z2406 u63 63),Z3818⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4034,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),(R Z1794 u107 107),Z2787⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4144,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1280,(R u71 Z1988 71),Z3052⟩,⟨(R u7 Z694 7),(R (R Z1476 u89 89) u125 125),Z2263,Z3412⟩,⟨(R Z894 u114 114),(R Z1585 u91 91),Z2450,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u52 52) u148 148),Z1635,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4062 u63 63),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z1848,Z2840⟩,⟨Z574,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2038,(R u123 Z3255 123)⟩,⟨Z745,Z1499,(R (R Z2328 u105 105) u125 125),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3972,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,(R (R Z1687 u105 105) u113 113),Z2679⟩,⟨⟨Z425,(R Z4096 u51 51),Z425,Z425⟩,Z1184,Z1890,Z2889⟩,⟨Z612,Z1391,(R u57 (R u43 Z2076 43) 57),Z3312⟩,⟨Z781,Z1519,Z2348,Z3651⟩⟩,⟨⟨⟨Z190,(R Z4014 u63 63),Z190,Z190⟩,Z1043,(R Z1743 u114 114),(R (R (R Z2725 u54 54) u61 61) u181 181)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1950 70),Z2908⟩,⟨(R u6 Z651 6),Z1431,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3372⟩,⟨Z845,(R u27 Z1540 27),Z2416,Z3825⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4040,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1799,(R Z2800 u114 114)⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z4154 u51 51),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z3158⟩,⟨(R u7 Z703 7),(R (R Z1480 u89 89) u125 125),(R Z2270 u107 107),Z3420⟩,⟨(R u27 Z900 27),(R (R Z1609 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,Z1639,(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),Z4081,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z1852,Z2846⟩,⟨Z578,(R u27 Z1378 27),Z2045,Z3292⟩,⟨Z755,Z1506,Z2333,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3977 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R u50 Z1699 50),Z2683⟩,⟨⟨Z437,Z4100,Z437,Z437⟩,Z1193,(R Z1901 u69 69),Z2896⟩,⟨Z619,Z1395,(R u57 Z2083 57),Z3317⟩,⟨Z789,Z1525,Z2382,Z3689⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4021,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R u43 Z1748 43),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z469,(R Z4134 u51 51),Z469,Z469⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨(R u70 Z667 70),(R (R Z1451 u61 61) u157 157),(R u43 Z2188 43),Z3378⟩,⟨(R u50 Z858 50),Z1562,(R Z2429 u107 107),Z3896⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4046,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2805 u114 114)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4158,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z720 71),Z1484,Z2276,Z3469⟩,⟨Z928,Z1615,Z2469,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z949 u91 91),Z1621,(R Z2482 u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),Z1836,Z2833⟩,⟨⟨Z560,Z4163,Z560,Z560⟩,(R u27 Z1325 27),Z2019,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z729 71),Z1490,(R (R Z2301 u61 61) u173 173),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3961,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z986,(R u1 Z1653 1),(R u123 Z2628 123)⟩,⟨⟨(R Z391 u137 137),Z4087,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1156 71),(R Z1875 u5 5),(R (R (R (R Z2880 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z599,(R u27 Z1383 27),Z2059,Z3300⟩,⟨Z768,Z1511,Z2339,Z3632⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,(R Z1027 u5 5),(R u50 Z1710 50),(R Z2695 u114 114)⟩,⟨⟨Z448,Z4108,Z448,Z448⟩,Z1202,(R u6 Z1920 6),Z2901⟩,⟨(R Z632 u69 69),Z1421,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u1 Z800 1),Z1532,(R u43 Z2389 43),Z3749⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4029,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1775,Z2781⟩,⟨⟨(R u43 Z481 43),(R Z4141 u51 51),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1269,(R u7 Z1976 7),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z686,Z1457,Z2260,Z3386⟩,⟨Z873,Z1575,Z2437,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1628,(R Z2487 u110 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4059,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),Z1841,Z2837⟩,⟨⟨Z567,(R Z4167 u63 63),Z567,Z567⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2028,Z3245⟩,⟨Z739,Z1494,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3968 u51 51),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z997,(R u65 Z1670 65),(R u123 Z2640 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4091,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1172,Z1884,(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z607,Z1387,(R u57 Z2070 57),Z3306⟩,⟨Z775,Z1516,Z2343,Z3642⟩⟩,⟨⟨⟨Z187,Z4005,Z187,Z187⟩,Z1037,Z1724,(R (R (R Z2721 u54 54) u61 61) u181 181)⟩,⟨⟨Z454,Z4115,Z454,Z454⟩,Z1212,(R u70 Z1941 70),Z2905⟩,⟨(R u6 Z647 6),(R Z1426 u91 91),Z2158,Z3351⟩,⟨(R u65 Z824 65),Z1536,Z2410,Z3820⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4035,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R Z1796 u107 107),Z2788⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4145,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1286,(R u71 Z1991 71),(R u123 Z3083 123)⟩,⟨(R u7 Z695 7),(R (R Z1477 u89 89) u125 125),Z2264,Z3413⟩,⟨(R Z895 u114 114),(R Z1586 u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3941,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z977 u52 52) u148 148),Z1636,(R u57 Z2505 57)⟩,⟨⟨Z368,Z4077,Z368,Z368⟩,(R u71 Z1142 71),Z1849,Z2841⟩,⟨Z575,Z1375,Z2040,(R u123 Z3256 123)⟩,⟨Z749,Z1500,Z2330,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1001,Z1693,Z2680⟩,⟨⟨Z431,Z4097,Z431,Z431⟩,Z1186,Z1892,Z2890⟩,⟨Z613,Z1392,(R u57 (R u43 Z2078 43) 57),Z3313⟩,⟨Z784,Z1520,Z2351,Z3661⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4015,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R Z1744 u114 114),Z2730⟩,⟨⟨Z463,Z4121,Z463,Z463⟩,(R u57 Z1223 57),(R Z1952 u110 110),Z2909⟩,⟨(R u6 Z653 6),Z1433,(R (R Z2167 u105 105) u122 122),Z3373⟩,⟨(R u50 Z849 50),(R u27 Z1545 27),Z2418,Z3854⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4042 u51 51),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),Z1803,(R Z2801 u114 114)⟩,⟨⟨Z527,(R Z4155 u51 51),Z527,Z527⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z704 7),Z1481,(R Z2272 u107 107),Z3441⟩,⟨(R u27 Z903 27),(R (R Z1610 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,Z1640,(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z4082,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),Z1860,Z2847⟩,⟨Z579,(R u27 Z1379 27),Z2048,Z3293⟩,⟨Z758,Z1507,Z2334,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3978 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,(R u50 Z1701 50),Z2690⟩,⟨⟨Z440,(R Z4101 u63 63),Z440,Z440⟩,Z1194,Z1905,Z2897⟩,⟨Z622,Z1412,Z2117,Z3318⟩,⟨Z790,Z1526,(R u43 Z2383 43),Z3690⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4024,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R u43 Z1751 43),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨(R u70 Z670 70),(R (R Z1452 u61 61) u157 157),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3380⟩,⟨(R u50 Z860 50),Z1563,(R Z2430 u107 107),Z3897⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4047 u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1826,Z2806⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4159,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),Z2005,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1485,Z2277,Z3470⟩,⟨Z931,Z1616,Z2470,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3932,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z950 u91 91),Z1623,(R Z2483 u110 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4055,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),Z1837,Z2834⟩,⟨⟨Z564,(R Z4164 u63 63),Z564,Z564⟩,(R u27 Z1328 27),Z2022,(R u123 Z3242 123)⟩,⟨(R u71 Z730 71),Z1491,(R (R Z2302 u61 61) u173 173),Z3496⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3962,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z990,(R u1 Z1656 1),(R u123 Z2629 123)⟩,⟨⟨(R u65 Z396 65),Z4088,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1880,(R (R (R (R Z2881 u52 52) u54 54) u64 64) u184 184)⟩,⟨(R Z601 u5 5),(R u27 Z1384 27),Z2060,Z3303⟩,⟨Z769,Z1512,Z2340,Z3635⟩⟩,⟨⟨⟨Z162,Z4000,Z162,Z162⟩,Z1032,Z1715,(R Z2697 u114 114)⟩,⟨⟨Z450,Z4111,Z450,Z450⟩,Z1204,(R u6 Z1923 6),Z2902⟩,⟨Z633,(R Z1423 u91 91),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u1 Z804 1),Z1533,(R u43 Z2393 43),Z3756⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4030,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1778,Z2782⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4142,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1274,(R u7 Z1977 7),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u7 Z688 7),Z1462,Z2261,Z3388⟩,⟨Z876,Z1576,Z2439,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,Z1629,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4060,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),Z1842,Z2838⟩,⟨Z568,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2033,Z3247⟩,⟨Z742,Z1496,(R (R Z2326 u110 110) u125 125),Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3969,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,(R u65 Z1673 65),(R Z2643 u113 113)⟩,⟨⟨Z421,Z4093,Z421,Z421⟩,Z1178,Z1886,Z2887⟩,⟨Z609,Z1388,(R u57 Z2072 57),Z3310⟩,⟨Z777,Z1517,Z2345,Z3644⟩⟩,⟨⟨⟨Z188,Z4011,Z188,Z188⟩,Z1039,Z1730,(R (R (R Z2722 u54 54) u61 61) u181 181)⟩,⟨⟨Z457,(R Z4117 u51 51),Z457,Z457⟩,Z1214,(R u70 Z1944 70),Z2906⟩,⟨(R u6 Z648 6),Z1428,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3352⟩,⟨(R u65 Z830 65),Z1537,Z2411,Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4037,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),(R Z1797 u107 107),Z2793⟩,⟨⟨Z501,(R Z4146 u63 63),Z501,Z501⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),(R u123 Z3086 123)⟩,⟨(R u7 Z697 7),(R Z1478 u125 125),Z2267,Z3415⟩,⟨(R Z896 u114 114),Z1587,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z978,Z1637,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z370 1),Z4078,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),Z1850,Z2844⟩,⟨Z576,(R u27 Z1376 27),Z2042,Z3257⟩,⟨Z751,Z1502,Z2331,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,(R u50 Z1696 50),Z2681⟩,⟨⟨Z433,Z4098,Z433,Z433⟩,Z1187,Z1895,Z2891⟩,⟨Z616,Z1393,(R u57 (R u43 Z2080 43) 57),Z3315⟩,⟨Z786,Z1522,Z2353,Z3665⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4018,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,(R Z1745 u114 114),Z2736⟩,⟨⟨Z466,(R Z4122 u63 63),Z466,Z466⟩,(R u57 Z1225 57),Z1958,Z2910⟩,⟨(R u70 Z661 70),(R Z1449 u157 157),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3375⟩,⟨(R u50 Z854 50),(R u27 Z1546 27),Z2422,Z3866⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4043,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),Z1812,(R Z2802 u114 114)⟩,⟨⟨Z528,(R Z4156 u51 51),Z528,Z528⟩,Z1307,(R u71 Z2002 71),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z706 7),Z1482,(R Z2273 u107 107),Z3445⟩,⟨(R Z921 u51 51),(R (R Z1612 u64 64) u160 160),Z2466,Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z983,(R u1 Z1644 1),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),(R Z4084 u51 51),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z1866,Z2855⟩,⟨Z580,(R u27 Z1380 27),Z2049,Z3294⟩,⟨Z760,Z1508,Z2335,Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,Z1704,Z2692⟩,⟨⟨Z442,Z4102,Z442,Z442⟩,Z1196,(R u6 Z1909 6),Z2898⟩,⟨Z625,Z1413,Z2122,Z3319⟩,⟨Z792,Z1528,Z2384,Z3691⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4026 u51 51),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),(R u43 Z1757 43),(R Z2750 u125 125)⟩,⟨⟨(R u27 Z477 27),Z4137,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1968 7),(R u57 Z2928 57)⟩,⟨(R u70 Z673 70),(R (R Z1453 u61 61) u157 157),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3382⟩,⟨(R u50 Z863 50),Z1564,(R Z2431 u107 107),Z3901⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4049,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1827,Z2809⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4160,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z723 71),Z1486,Z2281,Z3472⟩,⟨Z937,Z1618,Z2471,(R Z3927 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1624,(R Z2484 u110 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4057 u51 51),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),Z1839,Z2835⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R u27 Z1334 27),Z2023,(R u123 Z3243 123)⟩,⟨(R u71 Z732 71),Z1492,Z2317,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3964,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z992,(R u1 Z1659 1),(R u123 Z2637 123)⟩,⟨⟨(R u65 Z399 65),(R Z4089 u63 63),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1881,(R (R (R Z2883 u54 54) u64 64) u184 184)⟩,⟨(R Z602 u5 5),(R u27 Z1385 27),Z2061,Z3304⟩,⟨Z771,Z1513,Z2341,Z3639⟩⟩,⟨⟨⟨Z163,(R Z4003 u51 51),Z163,Z163⟩,Z1034,Z1720,(R Z2699 u114 114)⟩,⟨⟨Z451,(R Z4112 u63 63),Z451,Z451⟩,Z1207,(R u70 Z1935 70),Z2903⟩,⟨(R u6 Z638 6),(R Z1424 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u1 Z806 1),Z1534,(R u43 Z2395 43),Z3757⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4031 u63 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),Z1784,Z2783⟩,⟨⟨(R u43 Z487 43),Z4143,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1277,(R u7 Z1978 7),(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨(R u7 Z691 7),Z1468,Z2262,Z3390⟩,⟨Z882,(R Z1581 u91 91),Z2444,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z973 u52 52) u148 148),Z1634,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4061,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1847,Z2839⟩,⟨Z569,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2034,(R u123 Z3254 123)⟩,⟨Z743,Z1497,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3522⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,Z999,(R u65 Z1679 65),Z2678⟩,⟨⟨Z424,Z4094,Z424,Z424⟩,Z1181,Z1889,Z2888⟩,⟨Z610,Z1390,(R u57 Z2074 57),Z3311⟩,⟨Z778,Z1518,Z2346,Z3645⟩⟩,⟨⟨⟨Z189,(R Z4013 u63 63),Z189,Z189⟩,Z1041,(R Z1742 u114 114),(R (R (R Z2724 u54 54) u61 61) u181 181)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1215,(R u70 Z1947 70),Z2907⟩,⟨(R u6 Z650 6),Z1430,(R (R Z2165 u105 105) u110 110),Z3353⟩,⟨(R (R Z840 u89 89) u113 113),(R u27 Z1539 27),Z2412,Z3824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4039,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R Z1798 u107 107),Z2794⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4153 u51 51),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),(R Z3104 u122 122)⟩,⟨(R u7 Z701 7),(R (R Z1479 u89 89) u125 125),Z2269,Z3417⟩,⟨Z898,Z1601,(R (R Z2459 u64 64) u176 176),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1638,(R u50 Z2551 50)⟩,⟨⟨(R u1 Z373 1),Z4079,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),Z1851,Z2845⟩,⟨Z577,(R u27 Z1377 27),Z2043,(R Z3261 u125 125)⟩,⟨Z752,Z1505,Z2332,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,Z1698,Z2682⟩,⟨⟨Z434,Z4099,Z434,Z434⟩,Z1191,(R Z1900 u69 69),Z2895⟩,⟨Z618,Z1394,(R u57 Z2081 57),Z3316⟩,⟨Z787,Z1523,Z2354,Z3670⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4019,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),Z1746,Z2742⟩,⟨⟨Z468,Z4132,Z468,Z468⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2911⟩,⟨(R u70 Z664 70),(R (R Z1450 u61 61) u157 157),(R u43 Z2185 43),Z3376⟩,⟨Z856,(R Z1558 u63 63),Z2424,Z3868⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4045,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2804 u114 114)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4157 u51 51) u63 63),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1312,(R u71 Z2003 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1483,(R Z2274 u107 107),Z3446⟩,⟨Z925,(R (R Z1613 u64 64) u160 160),Z2467,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3956,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z984,(R u1 Z1647 1),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z382 1),Z4085,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),Z1869,Z2857⟩,⟨Z590,(R u27 Z1381 27),Z2051,Z3298⟩,⟨Z761,Z1509,Z2336,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1022,(R u50 Z1705 50),Z2693⟩,⟨⟨Z443,Z4105,Z443,Z443⟩,Z1198,(R u6 Z1912 6),Z2899⟩,⟨(R Z627 u69 69),Z1415,Z2126,Z3320⟩,⟨(R u1 Z795 1),Z1529,Z2386,Z3696⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4027,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R Z1769 u51 51),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u43 Z478 43),Z4138,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z676 70),(R (R Z1454 u61 61) u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3384⟩,⟨Z866,Z1569,(R Z2433 u107 107),Z3903⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4050,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1828,Z2810⟩,⟨⟨Z554,(R Z4161 u63 63),Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),Z2013,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z726 71),Z1487,(R (R Z2297 u61 61) u173 173),Z3488⟩,⟨(R Z945 u91 91),Z1619,Z2478,(R Z3928 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
