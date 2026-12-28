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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10200743943) (lf 286725) (lf 286725)) (lf 810742502202318980) (lf 106115557105825) (lf 141302345441489)) (node (node (lf 647199) (lf 119856968712216) (lf 647199) (lf 647199)) (lf 12684992683) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 83573018345606) (lf 15436775508) (lf 83573018345606) (lf 83573018345606)) (lf 103915996881045) (lf 132505178595529) (lf 17114587327)) (node (lf 6375596059) (lf 33539064504349) (lf 14899962058) (lf 3342661))) (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 252227970163589156) (lf 5570650179) (lf 6644342821)) (node (node (lf 663569) (lf 128654135607336) (lf 663569) (lf 663569)) (lf 11879702699) (lf 129207314800843) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 6107586627) (lf 3195139)) (node (lf 35736342749209) (lf 103916399665325) (lf 68725987057693) (lf 3162479))) (node (node (node (lf 1368199) (lf 11275477032) (lf 1368199) (lf 1368199)) (lf 128105521225897) (lf 112713432342723) (lf 136904835670185)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 5436465223) (lf 141303419117745)) (node (node (lf 120409073885339) (lf 139654620758136) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 118761551593620) (lf 3162383)) (node (lf 123708011454617) (lf 69823350956079) (lf 8523604059) (lf 10201636888))) (node (node (node (lf 9887797121271134814212) (lf 1884305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 1035941177416278150) (lf 130857655943338)) (node (node (lf 99516339658901) (lf 128655746220096) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 16040714439) (lf 17249018089)) (node (lf 6241361941) (lf 279256166205636650) (lf 136904298930329) (lf 3244321)) (node (lf 29139809902627) (lf 1144019321196232862) (lf 1144037465621381278) (lf 1884165)))) (node (node (node (node (lf 548883) (lf 12080021511) (lf 548883) (lf 548883)) (lf 10846892702916925472774) (lf 9445602264933595545776) (lf 1013431976446263456)) (node (node (lf 1695889) (lf 131951596797976) (lf 1695889) (lf 1695889)) (lf 846773498580123812) (lf 8560262142083443769480) (lf 69826438324303)) (node (node (lf 18143619768329) (lf 14228095060) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 132506252353741) (lf 141304358904033)) (node (lf 10805829787) (lf 35738221977645) (lf 122060489179290) (lf 3342663))) (node (node (node (lf 565253) (lf 15704580202) (lf 565253) (lf 565253)) (lf 97318121824421) (lf 13624729795) (lf 16040911015)) (node (node (lf 1712273) (lf 139649252048936) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 7969822190145161576584) (lf 16108011632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120705081) (lf 46734814781461) (lf 3293443)) (node (lf 53330676293657) (lf 864795044787683500) (lf 105181121531399715726917660) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 12483436602) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123428) (lf 918844288368394372) (lf 1117020816129196200)) (node (node (lf 46732801122323) (lf 119859250413626) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 7449731147) (lf 1153054011731607728)) (node (lf 120409073868947) (lf 101716973658265) (lf 6308905030) (lf 3293455)) (node (lf 8265006124671624741008) (lf 69823216705567) (lf 8523604047) (lf 12080685108))) (node (node (node (lf 1286277) (lf 16107315312) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 40136872591368) (lf 876621)) (node (node (lf 6641530511650192507012) (lf 139650862661696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 53331750412361) (lf 8389369917)) (node (lf 12684861595) (lf 105016045559979) (lf 1117012018828214424) (lf 3309863)) (node (lf 29140078370853) (lf 292768064666533936) (lf 53332555735073) (lf 16107044869)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 9445602263833815416992) (lf 1153045214162190496)) (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 12175328513094859710530) (lf 140203907735787)) (node (node (lf 252215324504653832) (lf 128657491050586) (lf 252215324504653832) (lf 252215324504653832)) (lf 4228177943) (lf 8855446076609906966672) (lf 141303956250817)) (node (lf 10671579287) (lf 68723839311901) (lf 51133398294605) (lf 3178833))) (node (node (node (lf 1613957) (lf 16644104312) (lf 1613957) (lf 1613957)) (lf 101716705222823) (lf 4899512387) (lf 136905372803303)) (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 663629) (lf 1974385)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 46734747664404) (lf 3211529)) (node (lf 106113677910173) (lf 864795044384964764) (lf 69825498701915) (lf 57349))) (node (node (node (lf 6198790635083801870468) (lf 13422960712) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034107016) (lf 1630279) (lf 7449960491)) (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 14027448523) (lf 811059)) (node (lf 2214830107) (lf 136902151184553) (lf 123709622493385) (lf 3227925)) (node (lf 2886000675) (lf 106115691405471) (lf 123710025195679) (lf 12885991488))) (node (node (node (lf 1679533) (lf 1187964) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 114912455614601) (lf 1024113)) (node (node (lf 1677910035) (lf 15436677192) (lf 1677910035) (lf 1677910035)) (lf 29140480991253) (lf 62128917192781) (lf 8523726942)) (node (lf 846764701413228692) (lf 104466222637226) (lf 52233044189211) (lf 3260715)) (node (lf 88253503491431971867082756) (lf 292766964886405152) (lf 53332622835744) (lf 1015813)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 5570601027) (lf 7181459523)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 129206375243971) (lf 132507192058063)) (node (node (lf 119307817394327) (lf 139652607492186) (lf 119307817394327) (lf 119307817394327)) (lf 34088618868758) (lf 5704933395) (lf 1157564758855909568)) (node (lf 14966579351) (lf 95509714830349899919622172) (lf 68725718605853) (lf 3277149))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 128105521160359) (lf 5167980613) (lf 128108608430249)) (node (node (lf 5570256915) (lf 128654940913716) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 13758980293) (lf 132507191877809)) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 118761551593620) (lf 3244301)) (node (lf 123708011454623) (lf 69823350956091) (lf 6510338079) (lf 1187845))) (node (node (node (lf 368657) (lf 14630920282) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 113812943986883) (lf 15973834954)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 13893198023) (lf 2040039)) (node (lf 2214830101) (lf 1116998273120764072) (lf 119311307448473) (lf 3244315)) (node (lf 11476967587) (lf 140200551866543) (lf 140202699612319) (lf 14630469637))) (node (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (lf 368677) (lf 128107668906181) (lf 8389533741)) (node (node (lf 2080563219) (lf 13422788680) (lf 2080563219) (lf 2080563219)) (lf 252230719546621972) (lf 101553901350691461298487312) (lf 17249067231)) (node (lf 4228128799) (lf 1548349) (lf 423388948615217178) (lf 3309873)) (node (lf 99517413531813) (lf 141300197744817) (lf 123710025179297) (lf 139271))))) (node (node (node (node (node (lf 155655) (lf 10201653272) (lf 155655) (lf 155655)) (lf 1368103) (lf 141300197728433) (lf 123709622460577)) (node (node (lf 9961593105864873607174) (lf 123155503644696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 86871553228934) (lf 128657088397396) (lf 86871553228934) (lf 86871553228934)) (lf 103366442524836) (lf 132506252353743) (lf 140203773386943)) (node (lf 4228112407) (lf 68723570860085) (lf 14899962010) (lf 3162439))) (node (node (node (lf 73733) (lf 1884167) (lf 73733) (lf 73733)) (lf 252224121671548936) (lf 3615931174303144902723) (lf 565285)) (node (node (lf 1187977) (lf 131952670539816) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 129207314768067) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 15033401440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639541) (lf 6107586579) (lf 3219847)) (node (lf 53330676293663) (lf 103916399665309) (lf 68725718556749) (lf 3211631))) (node (node (node (lf 1630343) (lf 12080021521) (lf 1630343) (lf 1630343)) (lf 128104984289417) (lf 117111478853827) (lf 1117024664621465800)) (node (node (lf 84672462880915) (lf 105565599039546) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 6376005711) (lf 1153054011731804368)) (node (node (lf 102815008776339) (lf 17046683772) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 6376022039) (lf 3211535)) (node (lf 7084274890716363292816) (lf 69823350956063) (lf 6376087583) (lf 11274616837))) (node (node (node (lf 1286289) (lf 15704342545) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 1035941177349128326) (lf 925803)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 16040845519) (lf 16712016089)) (node (lf 6241624093) (lf 279256166205636634) (lf 136903761928345) (lf 3277089)) (node (lf 2751766563) (lf 1581121) (lf 1144036915530023070) (lf 1884293)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 9445602264933595545760) (lf 1153045214564909216)) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 8560262142083443753096) (lf 69826438324271)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 132506252353737) (lf 141304358904001)) (node (lf 10805829783) (lf 35738221977629) (lf 53332555817045) (lf 3162443))) (node (node (node (lf 1122437) (lf 16107044871) (lf 1122437) (lf 1122437)) (lf 101716168335525) (lf 111063963566275) (lf 131407143297191)) (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 630859) (lf 9372026984762366017710)) (node (node (lf 7969822190145161560200) (lf 16644882552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825541145) (lf 51132995510293) (lf 3326211)) (node (lf 87045020344130017658339344) (lf 864795044787683484) (lf 105181121531399715324264476) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 12885426193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 954873085387358340) (lf 1117024664621220008)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 6375989319) (lf 9445818464106941382832)) (node (lf 837756402579759250) (lf 136901614280873) (lf 6308904982) (lf 3326223)) (node (lf 2617548835) (lf 8523341871) (lf 8523603999) (lf 12482723845))) (node (node (node (lf 1417349) (lf 16643981329) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 43985364631560) (lf 876589)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 62128917192783) (lf 8389361724)) (node (lf 10805813397) (lf 105016045559963) (lf 1117015867454455960) (lf 3162411)) (node (lf 3020234789) (lf 292768064666533920) (lf 53332622934096) (lf 16107217008)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 1597507) (lf 876643)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 120410416455883) (lf 132507192090831)) (node (node (lf 252219172996694024) (lf 131956025983066) (lf 252219172996694024) (lf 252219172996694024)) (lf 34088618967078) (lf 696403) (lf 141303956119745)) (node (lf 12819095707) (lf 68723570810925) (lf 68725718605909) (lf 3211601))) (node (node (node (lf 1105927) (lf 1015815) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 46734412128323) (lf 132506789404873)) (node (node (lf 5570207763) (lf 119858847760436) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 630853) (lf 62129789599792)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 50583239688212) (lf 3227913)) (node (lf 123705863954589) (lf 1564735) (lf 53332690034719) (lf 1105925))) (node (node (node (lf 7379382255801213173892) (lf 14227767313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 4899528771) (lf 7181459499)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 14027448519) (lf 679987)) (node (lf 1946378261) (lf 136902151184537) (lf 136904298930389) (lf 3277077)) (node (lf 6644097059) (lf 140200686117051) (lf 140202833862863) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 17046683665) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 128106595147913) (lf 925773)) (node (node (lf 2080579607) (lf 128656283091016) (lf 2080579607) (lf 2080579607)) (lf 33538661720085) (lf 62128917192777) (lf 8523726910)) (node (lf 1302559) (lf 104466222637210) (lf 51133398278171) (lf 3309867)) (node (lf 95119098552483) (lf 106115691421873) (lf 53332488618016) (lf 1089660)))) (node (node (node (node (lf 1597587) (lf 14630469639) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 6644342851) (lf 7181459491)) (node (node (lf 139273) (lf 119858042454056) (lf 139273) (lf 139273)) (lf 4228243495) (lf 129207314784459) (lf 132507192058031)) (node (node (lf 119307817394325) (lf 15436873824) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 745555) (lf 1157564758855778496)) (node (lf 14966841503) (lf 106115557187765) (lf 53332555767885) (lf 3342685))) (node (node (node (lf 581639) (lf 10200743953) (lf 581639) (lf 581639)) (lf 128104447402121) (lf 5704851525) (lf 136905372803273)) (node (node (lf 3025491222364862709779) (lf 131953475846196) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695688745) (lf 14027432133) (lf 141303419314385)) (node (node (lf 120407194837147) (lf 16107143280) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 14497259668) (lf 3260685)) (node (lf 106113677893785) (lf 4362592303) (lf 69825498701903) (lf 1089553))) (node (node (node (lf 630801) (lf 15033171985) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 127007083520195) (lf 15973834922)) (node (node (lf 99516339626131) (lf 119859653066816) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 14966972619) (lf 2089191)) (node (lf 4093911069) (lf 1116998273120665752) (lf 136903762026649) (lf 3277083)) (node (lf 11476983971) (lf 140200551866527) (lf 1144037465621479630) (lf 14630821978))) (node (node (node (lf 253959) (lf 102264782405656) (lf 253959) (lf 253959)) (lf 499757) (lf 119310502109321) (lf 1024077)) (node (node (lf 188435) (lf 139651399532616) (lf 188435) (lf 188435)) (lf 270245118056103956) (lf 114912858317001) (lf 141304358756543)) (node (lf 6375612447) (lf 35738222026805) (lf 414381199000682522) (lf 3277117)) (node (lf 774711505958748292) (lf 106115557171377) (lf 141302345490641) (lf 1187847))))) (node (node (node (node (node (lf 286727) (lf 11274616839) (lf 286727) (lf 286727)) (lf 2751782947) (lf 141300197728417) (lf 141302345441441)) (node (node (lf 1302673) (lf 15436283928) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 8560226109437932765320) (lf 69826572574799)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 123709085556937) (lf 1153061708313116862)) (node (lf 6375596055) (lf 68723570860077) (lf 122060489179290) (lf 3211591))) (node (node (node (lf 172037) (lf 1884295) (lf 172037) (lf 172037)) (lf 252227970163589128) (lf 13356277955) (lf 6577225764)) (node (node (lf 1319057) (lf 136350717116456) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 981897982156300482) (lf 131407411994799)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543145) (lf 1744981) (lf 3227907)) (node (lf 35736342732825) (lf 106115557138605) (lf 68725718556701) (lf 3285391))) (node (node (node (lf 1122313) (lf 12080783412) (lf 1122313) (lf 1122313)) (lf 128105521160329) (lf 117111747289283) (lf 1117024664621465768)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 7449747535) (lf 1153054011731804336)) (node (lf 120407194820755) (lf 106115288703129) (lf 5570617367) (lf 3244303)) (node (lf 8264866511433774596240) (lf 8523341883) (lf 69825364451407) (lf 11275378728))) (node (node (node (lf 1417361) (lf 15704662122) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 1646665) (lf 8389533803)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 417827) (lf 8781650092566125297862) (lf 16712016057)) (node (lf 10805813403) (lf 270248416591036442) (lf 1008925627771322520) (lf 3227941)) (node (lf 29140078338083) (lf 35738356260897) (lf 1843297) (lf 15704342533)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 9445602264933595480224) (lf 1153045214564843680)) (node (node (lf 1433735) (lf 10201563160) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 1663051) (lf 13503521126143666798638)) (node (node (lf 144128933447761928) (lf 123159932829786) (lf 144128933447761928) (lf 144128933447761928)) (lf 4228325399) (lf 8265082710607389065360) (lf 141304358772929)) (node (lf 12819112095) (lf 68723839311925) (lf 68725987057755) (lf 3195211))) (node (node (node (lf 1220741) (lf 16107233392) (lf 1220741) (lf 1220741)) (lf 92919941079177) (lf 1613893) (lf 15503777959)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 5436448837) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 1884284) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 50583239802948) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 864795044787617948) (lf 1826911) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 12886089792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 954875284410613892) (lf 1925227)) (node (node (lf 46731190542357) (lf 15436562490) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 7449731143) (lf 1153054011328954544)) (node (lf 981871590655615122) (lf 136901614280857) (lf 5503500310) (lf 3178773)) (node (lf 2885984291) (lf 8523341855) (lf 123710025195727) (lf 12483338298))) (node (node (node (lf 1417373) (lf 16644186232) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 43985364615176) (lf 8389484621)) (node (node (lf 7822230220957683957892) (lf 119860189937736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 53331750395977) (lf 2089087)) (node (lf 12684894365) (lf 103916399583387) (lf 1794139) (lf 3195179)) (node (lf 3557105701) (lf 292768064666468384) (lf 53332622934048) (lf 16643981317)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 4765294659) (lf 811075)) (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 129206509478091) (lf 132507192090799)) (node (node (lf 252219172996677640) (lf 136354072559706) (lf 252219172996677640) (lf 252219172996677640)) (lf 34088618967062) (lf 6107603027) (lf 141303419248833)) (node (lf 14966579355) (lf 68723570810909) (lf 51133398294557) (lf 3342673))) (node (node (node (lf 73735) (lf 1106044) (lf 73735) (lf 73735)) (lf 128104984289447) (lf 5704818755) (lf 132506789404841)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 761933) (lf 132507192074449)) (node (node (lf 10404224882845128286226) (lf 15704490090) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 119311307415701) (lf 3178765)) (node (lf 106113677910169) (lf 4362592315) (lf 6510338127) (lf 1089543))) (node (node (node (lf 7379454313395251101828) (lf 14228267092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831894059) (lf 5302198343) (lf 61030076801067)) (node (node (lf 83418980732527781374738436) (lf 12483264570) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 14966989007) (lf 6577340466)) (node (lf 4093878299) (lf 136901614182553) (lf 123709622493337) (lf 3162395)) (node (lf 6644129827) (lf 140200686117039) (lf 140202833862815) (lf 14227767301))) (node (node (node (lf 253969) (lf 17046839422) (lf 253969) (lf 253969)) (lf 368683) (lf 119311039013061) (lf 925741)) (node (node (lf 2080579607) (lf 131954818023496) (lf 2080579607) (lf 2080579607)) (lf 270246767524986916) (lf 101553310987325458780586000) (lf 8523595838)) (node (lf 2214846491) (lf 103366643761306) (lf 423388948615282762) (lf 3178801)) (node (lf 99517145063587) (lf 106115691421857) (lf 123710025179345) (lf 17046683653)))) (node (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 5033746499) (lf 811077)) (node (node (lf 270353) (lf 123156577386536) (lf 270353) (lf 270353)) (lf 7449468967) (lf 120410416439491) (lf 140203907735759)) (node (node (lf 101715094446217) (lf 128657893703776) (lf 101715094446217) (lf 101715094446217)) (lf 4362543157) (lf 680003) (lf 3162371)) (node (lf 8191210140627843104918) (lf 106115557187757) (lf 68725987057749) (lf 3318163))) (node (node (node (lf 1122439) (lf 10201735192) (lf 1122439) (lf 1122439)) (lf 128104984289445) (lf 5704884293) (lf 136905372803241)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 114362968260804) (lf 141303419314353)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 118761551593620) (lf 3293453)) (node (lf 123705863938201) (lf 4362592287) (lf 69825498701855) (lf 1187973))) (node (node (node (lf 368669) (lf 15033573472) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 127007486189767) (lf 130857655943338)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 16040714443) (lf 17047683302)) (node (lf 6241394717) (lf 1531963) (lf 136904298930377) (lf 3178785)) (node (lf 93469629776035) (lf 864796144299262110) (lf 1008928926708908190) (lf 15033171973))) (node (node (node (lf 647175) (lf 105563317338136) (lf 647175) (lf 647175)) (lf 11879686315) (lf 128106595131529) (lf 1024045)) (node (node (lf 253975) (lf 119860995244116) (lf 253975) (lf 253975)) (lf 270246767524872212) (lf 132505178595533) (lf 17114718431)) (node (lf 2080595991) (lf 68723839311931) (lf 423388398255423514) (lf 3350935)) (node (lf 810740302977712260) (lf 106115557171361) (lf 123710025113761) (lf 1105937))))) (node (node (node (node (node (lf 286739) (lf 11275395112) (lf 286739) (lf 286739)) (lf 3154452519) (lf 7121298999747529801888) (lf 1153045214564909264)) (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 8560262138234951729288) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 101167217803412) (lf 132505178579145) (lf 141304358969569)) (node (lf 6375858207) (lf 68723570860061) (lf 14698496154) (lf 3227975))) (node (node (node (lf 303109) (lf 15704342535) (lf 303109) (lf 303109)) (lf 252227970163572744) (lf 13624713411) (lf 16040927463)) (node (node (lf 1450129) (lf 11275305000) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 1053955576194228418) (lf 140203773485231)) (node (node (lf 7969822186296669536392) (lf 15705358442) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362543129) (lf 51132995624981) (lf 3260675)) (node (lf 53330676293661) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 12482723857) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 117111747322053) (lf 1080992019110232232)) (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 6375989323) (lf 1085498367650955440)) (node (lf 120409073901723) (lf 136902151184565) (lf 6375923735) (lf 3260687)) (node (lf 8265006124671624773776) (lf 69823216705583) (lf 69825364451359) (lf 12080021509))) (node (node (node (lf 1679505) (lf 16107044881) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 43985364631620) (lf 1024107)) (node (node (lf 117110136348821) (lf 12885917760) (lf 117110136348821) (lf 117110136348821)) (lf 417811) (lf 1712209) (lf 1153058409375531192)) (node (lf 10537361557) (lf 279255615845777434) (lf 1117015867454554264) (lf 3227943)) (node (lf 3557072931) (lf 35738222010401) (lf 53332690051105) (lf 15704563818)))) (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 9445602264933327044768) (lf 9445746397715736690848)) (node (node (lf 1695879) (lf 139648178307096) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 50033081278531) (lf 132507192090855)) (node (node (lf 252219172996694036) (lf 15436824666) (lf 252219172996694036) (lf 252219172996694036)) (lf 4228276247) (lf 8855378520966094717072) (lf 141303956250849)) (node (lf 14966595743) (lf 68723839311917) (lf 53332555816989) (lf 3342667))) (node (node (node (lf 1351813) (lf 16643981319) (lf 1351813) (lf 1351813)) (lf 128104447402149) (lf 46734143692867) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 6241787981) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 17047535742) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 50583239802900) (lf 3178761)) (node (lf 87046201075363972919820304) (lf 851282596235411612) (lf 6510338139) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 13422362641) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 954875284611965060) (lf 7449960523)) (node (node (lf 46732801155093) (lf 128655343566906) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 7449862223) (lf 811091)) (node (lf 1286173) (lf 106115288604825) (lf 6308806678) (lf 3195157)) (node (lf 6644080675) (lf 106115691405487) (lf 140202833862875) (lf 12885426181))) (node (node (node (lf 1679517) (lf 1015825) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 119311039013063) (lf 8389484589)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 62127843418185) (lf 69826438225983)) (node (lf 12684861589) (lf 105015911211163) (lf 52233044189259) (lf 3244331)) (node (lf 3557138469) (lf 292768064398032928) (lf 436900847076114464) (lf 16644087928)))) (node (node (node (node (lf 1597575) (lf 14227767303) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 5033730115) (lf 811043)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 120410282221763) (lf 140203907735783)) (node (node (lf 119307280507029) (lf 14630748250) (lf 119307280507029) (lf 119307280507029)) (lf 30789681332246) (lf 5704933443) (lf 1157564758855909600)) (node (lf 12819095703) (lf 95507501207548606221221916) (lf 68725718605901) (lf 3195229))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 101716168335497) (lf 46734412161093) (lf 136904835915977)) (node (node (lf 3422740499) (lf 15436513332) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 14027432139) (lf 141303419363537)) (node (node (lf 10404368998033204142098) (lf 139653681234026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 14497259716) (lf 3195149)) (node (lf 123705863954585) (lf 35738356244511) (lf 8523620447) (lf 139269))) (node (node (node (lf 237585) (lf 14630469649) (lf 237585) (lf 237585)) (lf 10994736874783114616866) (lf 12027628456416746422278) (lf 131407411765419)) (node (node (lf 99516071190675) (lf 139650460008506) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 16040730831) (lf 2089209)) (node (lf 6241361947) (lf 864792845361676440) (lf 136903762026697) (lf 3195163)) (node (lf 11208532131) (lf 140200686117023) (lf 140202699612367) (lf 14228168788))) (node (node (node (lf 385041) (lf 92369177608216) (lf 385041) (lf 385041)) (lf 401453) (lf 128107132035269) (lf 8389533773)) (node (node (lf 204823) (lf 136352864600136) (lf 204823) (lf 204823)) (lf 270246767524986900) (lf 101553901283135817486237712) (lf 69826371108926)) (node (lf 2214846487) (lf 104466155389082) (lf 423388948615282714) (lf 3211569)) (node (lf 99517413499043) (lf 106115691323553) (lf 141302345490649) (lf 17046741118)))) (node (node (node (node (lf 873787397950718084) (lf 15033171975) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 6644359235) (lf 811045)) (node (node (lf 401425) (lf 15436415016) (lf 401425) (lf 401425)) (lf 7449600047) (lf 129206509461699) (lf 140203907735727)) (node (node (lf 101715631349897) (lf 131956428636256) (lf 101715631349897) (lf 101715631349897)) (lf 3825639465) (lf 679955) (lf 3187075)) (node (lf 1318945) (lf 106115557187741) (lf 68725987057741) (lf 3342701))) (node (node (node (lf 1237127) (lf 11274616849) (lf 1237127) (lf 1237127)) (lf 101716705222793) (lf 97926090784102505085681668) (lf 132506789159081)) (node (node (lf 10403094675) (lf 12080611380) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 1695823) (lf 132506789224625)) (node (node (lf 120407060603027) (lf 16644014200) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 14295793812) (lf 3326221)) (node (lf 123708011454621) (lf 8523358271) (lf 6376087631) (lf 10200743941))) (node (node (node (lf 630813) (lf 1884177) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 927851487757353094) (lf 15772237994)) (node (node (lf 117110136283283) (lf 15436611648) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 14966972615) (lf 2039929)) (node (lf 4093878293) (lf 33539064487963) (lf 123709622395033) (lf 3211553)) (node (lf 1351717) (lf 1144019871287591070) (lf 1144037465621479582) (lf 15033475168))) (node (node (node (lf 385055) (lf 116558433779736) (lf 385055) (lf 385055)) (lf 11611234469) (lf 128107668971721) (lf 13429788193594112835628)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 123709085573321) (lf 17114718399)) (node (lf 4228112411) (lf 33539064504365) (lf 122610245001371) (lf 3227973)) (node (lf 810742502000967812) (lf 141300197728441) (lf 141302345490593) (lf 1187975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x251619183291159 0x19624a3c0e50a79 0x1d0c0414949884e 0x1d0a4a6c7231297) (w 0x2c04187210f5e 0x25461e286f2929f 0x16024a9c39b06e5 0x255e25089558bae)) (q (w 0x18438e87ad0e69 0x128c32f49598016 0x1c7638e800a92b7 0x257603087230e6d) (w 0x3dc18a495f8e86 0x258e0a4858292c3 0x25961b9819b0b05 0x18924b3c0c50a5d))) (q (q (w 0x1a6404b4969885a 0x1c8430a800a92d7 0x19e403047238e46 0x10ec312496d8cee) (w 0xb6c18f82f892df 0xb741c182f492e3 0x1d6c3d2877092e7 0x25d628a85308ee3)) (q (w 0x18923c3c7ab0f0d 0x9417c49778d9e 0x25ee16e8979804e 0x1baa3b3c7ab0ecd) (w 0xb4c208497d8b1a 0x26062d886f492ff 0x1bd24c1c3d312a5 0x944ba49858b5a)))) (q (q (q (w 0x111429b49758052 0x26261be86ea930f 0x1b224c5c5130a61 0x262a4c6c69d0a06) (w 0x103a4c7c029004a 0x1a14378499185a6 0x152426686f09327 0x265e2db86f4932b)) (q (w 0x1d0c3abc7af0ead 0x1bca4ccc083026e 0xf7a4cdc6f5099e 0x1eb43aa499d8336) (w 0x267e22385368eab 0x17c4262c4c50de1 0xabc04b49a18b76 0x26962d885ec9347))) (q (q (w 0xdda4d3c98f0fa9 0xb6c17c49a98292 0x26b61bc83729357 0x15da4d7c6d30a61) (w 0x17c24d8c51b0b5e 0xe0c1b149b389e6 0x26de1d98996936b 0x1cb6041872d0e95)) (q (w 0x1d2e1a182d3080d 0x25fa4dcc39b0605 0xd0c4c8497f8686 0x131626184c49377) (w 0x26f601380251355 0x16dc4dfc3bf0de9 0x1fb436c87e09383 0x27161df86f29387))))) (q (q (q (q (w 0x1f924e3c29307dd 0xf144cb49c98cce 0x27362d785ec9397 0x26f24e7c6810de1) (w 0x1a6c4b549bd8646 0x2746367896e92d7 0x4a24e9c55f0c1d 0x4524eac34f0382)) (q (w 0x276619b89d7808e 0xea61d5806d0751 0xeae21384b90899 0x1e9a3c5c7ad0f15) (w 0x20c34687490f3a 0x277606782f693b7 0x10324efc38d0dd5 0x1c724f0c3b306f2))) (q (q (w 0x253439b471d8e3e 0x144c067852e8e3f 0x278e39a8060929b 0xcd416e837b05e9) (w 0x279e067898a93cb 0xc5a4f4c0cb05ed 0x1b6c43a49eb81ee 0x257e4af808293db)) (q (w 0xc4a390c7af0e41 0xb6c4f549ef877e 0x27c607b811293d7 0x4424f9c3b50629) (w 0x147438e49f581ee 0x27e6072830893ef 0x1bc24fdc2e30629 0x27fe34189fd8b6e)))) (q (q (q (w 0x1bc2500c5130a5d 0x144c36a4a038d06 0x281e36c8860940b 0x14b2504c3b30de9) (w 0x1a043634a0b8a26 0x283e21d852c941b 0x152a508c0f70a95 0x7b417c4a138a26)) (q (w 0x285e5078850942b 0x20f250cc1ed05f9 0x4a441e4a1b9422 0x287e16d86d4943b) (w 0x2182510c37b06c5 0x7b417a4a238db6 0x289e27985ea944b 0xd6a514c9cf0d91))) (q (q (w 0x17b2515c35901ca 0xd6c18343e587ca 0x28be16d82f4945b 0x4aa518c3830dd5) (w 0x1ab432c4a3381ca 0x28de3388868946b 0x196251cc9531091 0x146c50846fd8dfa)) (q (w 0x28f60f688409477 0x189251fc0ef0629 0x16bc2a54a4183be 0xf1437a4a438a36) (w 0x291e503886c948b 0x1b52524ca2310e9 0x1d140414a4b8c36 0x29361dc86f28e8b)))))) (q (q (q (q (q (w 0x1962527c6810de5 0x1a3c4324a518d02 0x2a405386670d8e 0x28f651e82f894a7) (w 0x1bca52ac0c106e5 0x10ec2334a578766 0x296e1a7840694b3 0xc5252ec6810cb5)) (q (w 0x17b252fc2db0646 0xecc51f4a6182b6 0x298e3338864947f 0x2a405386c90d1e) (w 0x25c60f6897094cb 0xbd2533c54708d5 0x1eb43d04a6985ba 0x294e3198a528f43))) (q (q (w 0x29ae01680310a7d 0x1d02536c427094d 0x184c4934a6f8f5a 0x268e02089a294e3) (w 0xb8c539c3b50625 0x233c1be88e094eb 0xc0c0b780ea94ef 0x172c37a4a79860e)) (q (w 0x1baa53ec3cd14f7 0x153a530c5a114c2 0x13340d58a7f81ee 0xa7c1e680831342) (w 0x1eb43a086f50de2 0x1cec3d287630e6a 0xb8c1e283628e6b 0x1e0e3d687829503)))) (q (q (q (w 0xe7403985070d8d 0x21543eb8407073e 0x11427384889507 0x2a0c0cf81130be2) (w 0x2a162db854f08a2 0x2a1e38a850b0d95 0x120a544c51b11f9 0x4a2545c42d09ce)) (q (w 0x2a3602781c10abe 0x2a3e0dc81470339 0x2a460c481650389 0x102a549c203048d) (w 0x77c17a4a958736 0x2a661348370952f 0x182254dc5b10de1 0x27f447f4a9d8a0a))) (q (q (w 0x2a8631c8900953f 0x2954081819106e5 0x29540814aa38806 0x1a04541818b080a) (w 0x29564828715153e 0x2422552c6db1201 0x2a8452a8aa78ce2 0x2a8c552890b1032)) (q (w 0xcbc0894a559032 0x114027887f01ee 0x2aa613683709547 0x2402555c1db06e1) (w 0x1ac438b4aad8db2 0x17c427386c6955f 0x2abc4828a83033e 0x16dc31c824f0c52))))) (q (q (q (q (w 0x23fc552890b0dba 0x2ab452a804f151a 0x2a0e553890494ab 0x1a045424a8d8e16) (w 0x1c5447f8567153e 0x1b7431c8aa7120a 0x3dc1978a8d1216 0x2ab44838a5510fe)) (q (w 0x2a16027812094ab 0x18ba546c1d903fd 0x2abe2a78a9f88a2 0x2954558c2d31505) (w 0x2fc0b380ec94ab 0x1a043778aae9567 0x77c5508250955f 0x2a4a550c32305ea))) (q (q (w 0x158c3734a9383be 0xb6c5504ab58c82 0x10241bc839b1162 0x295455a8907009e) (w 0x2a4c18b4aa19562 0x22c455182db05ea 0x103c1bc839b033e 0x241c1978ab10812)) (q (w 0x2a8443f80f7155a 0xde454b4a5594aa 0xdc2549c40904a2 0xa3c1894a9784ce) (w 0x1eac3bf4aa18522 0x2a8e31c8aae8eff 0x2402390c7210015 0x32c0d74aa39546)))) (q (q (q (w 0x1cbc02681110226 0x1d043d287ad0ec6 0x16dc2e480830e8e 0x13455186f0809b) (w 0x1f5442983cb079a 0xc5418b8203102e 0xc6c552890b01ee 0xb6c10d83e308ca)) (q (w 0xd3c43f83431162 0x180c366404d94aa 0x29562c688fc8e83 0x2a8e2e0851b0a91) (w 0x1cf6030879d0e79 0x1bac558c16105ed 0xf2c4af4ab7872a 0x32c1ca82f69573))) (q (q (w 0x1c7e38f896c9577 0xf344b6c5bd0de9 0xa7c14e8312957b 0x2b061ca86ea957f) (w 0x19f40304ac38b42 0x1ebc39b8ac58cf6 0x205c4d080830e86 0x2afc55e88530faa)) (q (w 0x2b1e56182db0646 0xf8c39a87d51589 0x214c40b85b714c2 0x242c484871511fe) (w 0x1cd655389050e16 0x1962562caa51215 0x25c0398ac9892a 0x1a0c0c481651206))))))) (q (q (q (q (q (q (w 0xb3435989530d02 0x102420582b7058e 0x206442a87d70736 0x1c7a565cac50e6a) (w 0x242438fcabd1586 0x1f5440b86870d0a 0x2b2c4588ac510a6 0x2b3602688eb09e6)) (q (w 0x24242f885bb0e3d 0xadc550840f033e 0xb6c1918acd0d66 0x205c2798acb1162) (w 0x2b1439a88530faa 0x2ab4483804d11d6 0x29be53780828e3f 0x2b0c37989a11571))) (q (q (w 0xbd42548279157a 0x1cc16d8323158e 0xe740cf88b11212 0x103c1bc839b073e) (w 0x1c7c48282d30812 0x1f5440b88550fae 0x241c562873510a6 0x584375471f955a)) (q (w 0x2a4c31a89009573 0x22c402982db0646 0x1024207839b0382 0x23fc553890505a6) (w 0x206442a87d70e3e 0x1cd45568907009a 0x1c7e1308370809b 0x2a4e48086350d89)))) (q (q (q (w 0x2a9c48282d30e6a 0x25ac4804ac78d02 0x6e4549881910aa 0x27f447f8735081a) (w 0x2a9c48282d3158e 0x14243064a93958a 0xe7c1fe839d00e6 0x16b44fe88ff1526)) (q (w 0x1cd442a87d70de2 0x2a9c482804d158a 0x96415a404d958e 0x19bc336806087fb) (w 0x20c3a187af0e6e 0x102a39acac30d12 0x170447e473782ca 0x2a4e027812a8e87))) (q (q (w 0x1962553c32112c1 0xc4a562c4a10d46 0x135c3664ac78406 0x128432c4acb8d8a) (w 0x181c0e08568959b 0x12842c04acf8c1a 0x1a0c47e890315a3 0x1bd437985ad0b82)) (q (w 0xf3c1e880970766 0xf4c485881910aa 0x1bca569c905009a 0x26dc47f4ad58d06) (w 0xf4c4858ad30e2a 0x13c0944ad7809a 0x140c4cb88fe95b3 0x25ac31a8ad70d96))))) (q (q (q (q (w 0xf4404b83b31202 0x242c40c8855079e 0x2b4c169804d07a6 0x25ae03883b0809b) (w 0x29b21d5c0310755 0xb45594a6d8972 0x2a460528a909567 0x7ea0fec02f03f9)) (q (w 0xbc0ff41fb805e 0x113e018844e83ff 0x1132224c0310891 0x10410c444d8062) (w 0x85602082148433 0x8020e3c0a5038d 0xfc0814201805e 0x84e02082128207))) (q (q (w 0x40210bc041042d 0x2940e24101807e 0x14e01e8052838b 0x722028c03d00a1) (w 0x2940e141c9814a 0xb6605382d88387 0xb5a16ac0a705a9 0xb407642d7814e)) (q (w 0x3ae01680ea81db 0x143a074c02d01d1 0x2a4288450f8152 0x1436054850c8a23) (w 0x112a02ac03d00a9 0x10c230444b8062 0x117e021845e88c3 0x26e2231c04308c5)))) (q (q (q (w 0x9fc5464ad3868e 0x34e01280d2951b 0x13e227bc0a109ed 0x8c02444f98142) (w 0x12e011804a8093 0x10fa27ac0a109e9 0xec22b443f8052 0x82601c820888af)) (q (w 0x3520f8c02703e1 0x2740d640d5804a 0x6be04e81ae835b 0xafa0d5c09d0355) (w 0x27c16042bf813e 0x2ad61aa8ab48583 0x2a392c7250015 0x1ca400547278e4e))) (q (q (w 0x2e395800a8e53 0x182395c73b00c1 0x1cfc03047398e72 0x1cee3a3808280c3) (w 0x1daa041c7490105 0x1ebc3a7473f8f5a 0x1d263d7876c8e8f 0x1e5a3a7c7af0f19)) (q (w 0x1eac399476b8f5e 0x1d463d587508e67 0x1c923b2c7ab0ec9 0x1e9439347258f56) (w 0x1cae3d2872a8e4f 0x1ca239dc7a50e75 0x1e7404147298f3a 0x2e3be800a8107)))))) (q (q (q (q (q (w 0x7a030c77d00c1 0x23c00f403f807e 0x1db63d9801e811f 0x7a019c033003d) (w 0x10400f403d807a 0x10e021801e8083 0x7a045c08b003d 0x1ff400f408d811a)) (q (w 0x1e363ff801e8efb 0x7a3cbc81d003d 0x201c00f479d901a 0x1eae412801e8f4b) (w 0x7a3d6c803003d 0x205400f47af9016 0x1ff6414801e8f67 0x7a3ffc839003d))) (q (q (w 0x208400f48039062 0x202e41a801e900f 0x7a406c811003d 0x20b400f48119032) (w 0x4e0098096803f 0x25a00ac015012d 0xd40244017802e 0x12e01a804a8093)) (q (w 0x12a024c09b0091 0xac029404b8136 0x146015805080a7 0x2a3202ac02b00a9) (w 0x843b64097805e 0xce3da80328edb 0x1df201ec02b0079 0x1ef43c6477d8f76)))) (q (q (q (w 0x1e5e3ed87968f1b 0x1e923cec7cd0f39 0x1f8c3d547a58f8a 0x1eb63e087ac8f57) (w 0x1eca3d7c7c90f5d 0x1f9c3fe47b38fa6 0x1f163fb87fe8f7b 0x201a3edc7ef1005)) (q (w 0x1fcc40547e78fbe 0x1ff63e8880c8fe7 0x7a3ffc7d71021 0x128c215401f8fd6) (w 0xb741988a249007 0x126c2248536900f 0xa1c0fd480b8946 0x37c406c307060a))) (q (q (w 0x20560f689729023 0x52a2a2c545062d 0x64408481980de 0x207613e865a9023) (w 0x152410c0f71101 0x22c2f040558146 0x24c2ed4825811e 0xb418345db8bbe)) (q (w 0x2442f045df805e 0x24c2414c4e30d5a 0x230a416c6710cce 0x6540a54831937e) (w 0x20e63338936906b 0x118a418ca451061 0x9a432d4a8d89be 0xab415881dc95af))))) (q (q (q (q (w 0x2b760c781c495b7 0x2b7e1a08047044d 0x2b86197832d10ed 0x2b8e07383a70609) (w 0x1b1a572c6670f79 0xd8a573c47508f2 0x2ba646788e1076a 0x13ae27884eb12bd)) (q (w 0xed4575c37d07d1 0x135426f848895db 0x24842c6891495df 0x2bce171831295e3) (w 0x2bd649285af1231 0x2bd42db85c11219 0x201e1bd880695eb 0x2bde19683231121))) (q (q (w 0x2be644a83391159 0x2be419e83351121 0x1d5e3ab894a95f3 0x243a57dc0cf1429) (w 0x16bc47e4afd8db6 0x16bc4594aff91fe 0x2c0e36d891a9603 0x24aa582c6db116d)) (q (w 0x10f42964b078db6 0x1d8a585c59b1613 0x2c3e0d58b0d8e56 0x4d2588c6d9113d) (w 0x5460bb80b502a2 0x1e5a3abc7570269 0x216400b8013002a 0x2c4e30986d490b3)))) (q (q (q (w 0x2c56050809d0be1 0x278a58bc4f308d5 0x1b644964b19896a 0x2c763a887389637) (w 0x265a099c13312b1 0x146c36a4b1f8772 0xf241e3895e9643 0xaee15d86b29647)) (q (w 0x1b9a592c3c50629 0xcc41f44b2786a6 0x162c2974b29857a 0xdfc0f482f49657) (w 0x2cb615e83e886ff 0x17aa276c4ed0bd5 0x6ac2f94b2f89ce 0x186429086d49663))) (q (q (w 0x217c411895e9667 0x2cde1e486f4966b 0x1e7a59cc3b90de9 0x1c9233fc67f00c2) (w 0x162c50745238a46 0x145c28c871c8f3f 0x1b3c29486249677 0xdfa59ec2f90a53)) (q (w 0x2cfe19c837f85ba 0x29b25a0c2b70d65 0xa644cc4b4389b6 0x2d164e589429333) (w 0x11b25a3c1ed14d1 0x4c0204b49808e 0x34417b4b4b802e 0x2d3e16e8381169b)))))))) (q (q (q (q (q (q (q (w 0x95a5a8c25f0cb5 0x1f8a3b8c1370ee2 0x4b42c147e38db2 0x2d5626285ea96a7) (w 0x10ce28b84330a59 0x2d5e28c80c90a5d 0x88220dc41b0da9 0x14b25acc293053a)) (q (w 0x24ca4e8c43b13a2 0x27c1134b5b8c26 0x10ec2984b5d8136 0x2d861da88e896bf) (w 0x1c825b1c1db04d5 0x248a28bc5170a32 0x16dc5094b45968a 0x1c8e30b872296cb))) (q (q (w 0x1c823a7c74f1295 0x22ea219c9e30866 0x252a5b3c8b90d06 0x2d52219ca6f0866) (w 0x16745184b558b76 0x2dae266854896d3 0x95a4cac5c91329 0xce45a346558caa)) (q (w 0x2db633e89e2968f 0x29bc51885a30b4a 0x207c3ee885b1336 0xe0c14c836096df) (w 0x29ec5b786f305ba 0x2dbe5a283c516d2 0x24925b8c1790bd9 0x2dbe5a28b6f16d2)))) (q (q (q (w 0x2dce28f80b50a95 0x14325bac37f12b9 0x8c4fa4b778936 0x194c12b4023804a) (w 0x167c58785f093eb 0x2de62dd8b55098a 0x252c0d584e90be1 0x2de44a54b7b8ebe)) (q (w 0x147c2a54b7992ba 0x167c2764b7d815a 0x2c7658e80d489db 0x1e925bfc0150fb5) (w 0x1cac3cc4b81802a 0x55c1b14b838b4e 0x28c425a837f1706 0x216c3ee82dd0706))) (q (q (w 0x272c44e83c5063e 0x2dbe5b7856d168a 0x2e16274845508d5 0x2dbc5a288151151) (w 0x2e260238112970f 0x5f60be80b5026d 0x2e1a5c5c8151689 0x2dbe5b788a9063e)) (q (w 0x1e3c03087f90015 0x16345184b878922 0xd8c2b886f4971b 0x22745c6889a971f) (w 0x2dbc5a28b8b171b 0x29562ce8a549717 0x2d145c6831f1715 0x12c45984b4596de))))) (q (q (q (q (w 0x2d545378b790eba 0x5c00a87ae9663 0x11b25b7c8450026 0x6a41f54b8b886e) (w 0x12dc2864b8d86fa 0xe14258895e9723 0xf2437585eb16aa 0x22d25c9c6f5078e)) (q (w 0x2d165a288c11396 0x11aa592c2e31649 0xaea5cac4c5099a 0x9d41b042bb8d0e) (w 0x2742f94385870a 0x94c32d4b978142 0xb741c089e89733 0x95c0e8822293d3))) (q (q (w 0x2e7625a895c9737 0x2ac25cfc7230da9 0x6044cc4ab18702 0xbdc1b183610192) (w 0x12d44ac499985ba 0x2ac25d0c6170c2a 0x2c5c4094ab185ba 0x3a258bc03b006a)) (q (w 0x19625d1c167017e 0x11c5ca4ba5891a 0x6ac39d8762972b 0x2ea60ca8586974f) (w 0x2eae2c7812f0aed 0xd825d6c4910af9 0x5742f84baf84a6 0x2c325d8c4f3144e)))) (q (q (q (w 0x17ac0bb81ab09e2 0x1cfc12b44f18bda 0x2ece140865a961b 0x161a5d4cba90b01) (w 0x2bd437a4bb5906a 0x2ee633188e0976f 0x2dd2594c37b1651 0x2ca25bac33713d2)) (q (w 0x107c22b4b298772 0x2eee2898548883f 0x1522275c0a109d5 0xc7c40a4bbd8a3a) (w 0x7560ea89f4977f 0x2ef24fac0c50a7d 0x14542964bc188a6 0x2f161c18b469787))) (q (q (w 0x2f1e2c18ba30a7d 0x109c5e4c4b90891 0x298427689e29797 0x2f3e1c386ea979b) (w 0x19dc4f14bd18b42 0x1bca5e9c67917a2 0x19cc5ba4bd58d0e 0x21bc41985cb1296)) (q (w 0x2e6c1b34bd78fe2 0x12c2c1812d03da 0x252c48b87330e92 0xb742e585c10e8a) (w 0x21bc41985ad08ca 0x1a1c5eb8b3f0672 0xf144cd86f30d06 0x2cb23a4c93f1276)))))) (q (q (q (q (q (w 0xcc44724b2d86f6 0x1d245224b3f8672 0x2d262598b488e93 0x44a5cdcb2309de) (w 0x2dd40d784ef14ce 0x1a1c39d894b0ec6 0x172c2e48b9b0de6 0x27a64f4804706fe)) (q (w 0x27a25bac763035d 0x1fc443788330bca 0x126c28749e98672 0x15542c086090942) (w 0x10dc25a852c9737 0x24242898b4f12ba 0x1a1c49a894b1736 0x245c1e286f30d06))) (q (q (w 0x20cc2e585c90b82 0x24ec47c87f110de 0x7042d6833906fe 0x23e452289e9111a) (w 0x27a61f1893f1276 0x14b2596c3b91659 0xb022c8c4370b22 0x89e1138223051e)) (q (w 0x2e6e01d80370a99 0x2cb649d8b2d11cd 0x2f5e05280a90c21 0xb401885410fad) (w 0x2f6e0f68b5c97b3 0x25721e3c3c717a9 0xdfe1bf8b4f0ce6 0x1d263a489e91689)))) (q (q (q (w 0x229c3a48b3f1659 0x27a650189268e93 0x2cb621484d908bd 0x2ca649d8b2911cd) (w 0x276259fc6d91251 0x33c19b8b4f035e 0x17241e3873b0ec6 0x223448488f90b96)) (q (w 0x17942b085530aba 0x252a4ecc86f1066 0x14ec484837f17aa 0x20cc16e82f9018a) (w 0xdfe0f687f110de 0xdfa5a7cb9f1295 0xf8c4ec83c5063e 0x2ca449d85c90b96))) (q (q (w 0xdfe3a48b45148a 0x182a4ecc5131131 0xdfc5884b298382 0x1664591437f8e92) (w 0x194437947498b2e 0x2efc1bf465186c2 0x2f5633888a29623 0x95a5eec4570a99)) (q (w 0xd845efc1cd04e6 0xdfc5888bd497c3 0x3144b4853886ff 0x2f8e0e0840a92d3) (w 0x14ea5f2c2d10d91 0x14542bb4be7818a 0x2fae168840c97d3 0x2c4a5f6c5090c21))))) (q (q (q (q (w 0x17143784bef8a36 0x26c236884e97e3 0xc42a04bf38142 0x7040954541805a) (w 0x5400b803e97eb 0x31c17082f697ef 0x1474229854c97f3 0xc5414d831697f7)) (q (w 0x132c0c3894a97fb 0x30061a289b897ff 0x2ffa601c38305ed 0x1b525ffc03b12ba) (w 0x1f9a602c61705be 0x301e42e80150026 0x161a604c18f0385 0x202e29d8ba31016))) (q (q (w 0xfc2605c6d105e9 0x1822606c391034a 0xa041bb4c0f8312 0xa041d84c1186e6) (w 0x24ba609c37306ee 0x3dc4474c158db2 0x30662858610982f 0x122260dc42508c5)) (q (w 0xecc1b94c1d8a16 0x308631d848a983f 0xc12611c3790611 0x136c2c34c2581ca) (w 0x30a62898a10984f 0x7a615c59d0dd5 0x10d44ac4c2d8ce2 0x17044df443d887a)))) (q (q (q (w 0x185430b871c92b3 0x1b5430e852c985f 0x30c629582f88c3b 0x1b54619c6210a61) (w 0x278c17c81e71676 0x1ebc3d6867d019e 0x840068343069e 0x1eec3da8011001e)) (q (w 0x29ac3ff4c358636 0x3c006859d186f 0x99c32d4c398022 0x3434787aa9877) (w 0x1bca61ec011001e 0x252c61fc3cb157e 0xad2621c95d1883 0x1532622c20f058e))) (q (q (w 0x284418a8bfd17fe 0x1eec010851301ee 0x264e2e4899297ff 0x1bc2623c3cd1295) (w 0x312e3428c498b76 0x31360b1815f1401 0xfac0ae81591401 0x12bc5054c4f989a)) (q (w 0x56c1f444ad895a 0x157c0914c5187de 0x314e016802b0382 0x25b262ac33b13b9) (w 0xe6c1b8496d8792 0x31661a3830698af 0xc6c19185df0f91 0x317636d87aa98b7))))))) (q (q (q (q (q (q (w 0x317e008800f001a 0x3166016802f18b1 0x160a630c0cf1805 0x17642c04c63828e) (w 0x1cac3bd839698cb 0x319e1718316872f 0x3c0068b69186d 0x3f42a54c378022)) (q (w 0x2dc62dc8b7098d3 0x167c4f1829514dd 0xd8455e899b0626 0xde43758bd1070a) (w 0xbc18383090636 0x1eec3da802d0042 0x1fdc3e683c505c6 0x30dc3d7429598be))) (q (q (w 0x3c00687df052a 0x2fd214ac7cd0022 0x1f043f78c378ac2 0xac18d83210646) (w 0xac5fa4c6b805a 0x26645c14bf5805a 0x266c5c78ab1096a 0x28c41c286f3148a)) (q (w 0xb8c3dd87b50042 0x1ffa4ccc383078a 0x31ac4cc4c6d8a82 0x95a4ccc5e50fee) (w 0x1e941b082050ca2 0xc1c184834306f2 0x44007800d005e 0xb8c1e28385005a)))) (q (q (q (w 0x2afc0c280830ee6 0x29144cd83150626 0xb8c3dd87b50de6 0x1f243fb8c5b078a) (w 0x1fba62dcc5f1332 0x26643e48c5b18b2 0xa563e68c5f052a 0x1f361e282e312c1)) (q (w 0x2f624ccc6d90f55 0x4400787ff0aaa 0xa543f94bd9801a 0xa56008800f001a) (w 0xe661cc872b0ef5 0x44007800d0fe5 0xc545fe8c468ef7 0x316631a87aa988f))) (q (q (w 0x199c3de8c3d0d8a 0x30f6008800f001a 0x44007800d1859 0xe4c33d8c4298b7) (w 0x1bac5618abd16aa 0xb6c3dd87b50042 0x1c5461e4c438646 0x316c1698c430fbe)) (q (w 0x30f63bd8c5f0fee 0x310e18b8203155d 0x2ffa61ccc390fbd 0x27742d185a50726) (w 0x157c2a887ad0fae 0xb6c008800f001a 0x14e43ff4bff8646 0x44007800d0a26))))) (q (q (q (q (w 0x1f0262dc031005a 0x314e07780f718a6 0x15325fac34f17e9 0x121c2288c5b18a6) (w 0x1eaa629c0310056 0x30e45ff8c530c72 0x2ffe008800f001a 0x314e21c84af08cd)) (q (w 0x3ce1e680f30629 0x278c0f38b3b0a61 0x168c06782f90876 0x316e3dd87b50042) (w 0x1eb455d867d18da 0x44007800d17ea 0x2ffc3e9832305b6 0xb4c62c824a97eb))) (q (q (w 0x19c418b87eb0406 0xbc2aa87ad01ee 0xac008800f001a 0x311a62cc32305b6) (w 0x11b409084c501de 0x1cc43e080490382 0x10ec61a895d18b6 0x31643eb85a30b4a)) (q (w 0xb401580210cfa 0x86c16d87bb0f6a 0x2fd41918bff0fa6 0x30f462f87f70ef6) (w 0x3c406380ba97eb 0x1b5460286150e3a 0x2ee16d87b50042 0x1dec61e8bf51871)))) (q (q (q (w 0xb6c37482f481e3 0x1f023bdc32303da 0x14a430e4bd997b2 0x2cc25eccbd917eb) (w 0x2fd406a80ad17fa 0xf8c3da8bd90fbe 0x19ec39c875105f2 0xb6c17a83950f76)) (q (w 0x2cc6191867d0042 0x2cc25ecc0af0269 0x1bd23bdc1ed0ef6 0x2cc61e68315030a) (w 0x10fc56f8aa10581 0x1b3c31286710832 0x33c06381350176 0x1d543bf8b310ef6))) (q (q (w 0x25744f187390eee 0xbe417a83950cf6 0xf8c3dd80210cfa 0x7b419182db06ba) (w 0x44007800d0fe6 0x1dee3448a6e8177 0x1e920f4c1e912b9 0x3c00680f10176)) (q (w 0xa5462f87f70022 0x1f241cd83088177 0xa54016802f0176 0x3c606789708177) (w 0x2ee05d87e30fdd 0xa56388863b0dcd 0x6a418e80cf021d 0x1dfe07b80bb0fa2)))))) (q (q (q (q (q (w 0x1fbe28d85af1421 0x1f5a4b8c38d13b9 0x1f5a3bfca6b0efe 0x2582535ca6b129a) (w 0x10d43924bf5877e 0x1ce422a8c5297ff 0x2fec39087251296 0x14e42a887d303de)) (q (w 0x1ed4018802d0042 0xc5c1de81cb0f76 0xbd455d831517fa 0x1ffc07b838d17f2) (w 0xc7416d87f312e2 0x4400780bb0fa2 0x1dfc3ef8a6b001a 0x62e0c581028063))) (q (q (w 0xc43e085550a81 0x282c5d086248397 0x1dfe3dd87b50042 0x65c1da83730f39) (w 0x3bc0818191062a 0xc74008800f001a 0x25c616d80bb0fa2 0x29ae1df8c5d0fed)) (q (w 0x25c4091819f07d6 0x343f983b1071a 0xb40158011001e 0x1f04176806b00d2) (w 0x2ec3e8831d0062 0x25742568b8a80d3 0x172422a854880d7 0x12bc0f48048895b)))) (q (q (q (w 0x114c505846708d2 0x7a63dd8021085e 0x7840f2804900d5 0x1ed401081e90e42) (w 0xbdc17a80c90f76 0x324179877e80d7 0xe244ae84370a62 0x144c3dd802100d6)) (q (w 0x7861c58b4c80d7 0x1c841c481e505e9 0x119c21b842f0e72 0x15242a684c301f6) (w 0x1cbc3998a6f08aa 0x1eec3da802100d6 0x157c0f087d30a26 0x1f5c01887c100d2))) (q (q (w 0x1f4418e82db0396 0x130c52c41e58176 0x7944a584550a92 0x1f4c28987bb0f6a) (w 0xc43e080690abe 0xc520f2c1cb0fae 0xb6c18e83bd01fa 0x1d84399806a83d3)) (q (w 0x2a841f781ad0ebe 0x7840f481e50776 0xc74034855f0fa6 0x1f0416d80bb0fa2) (w 0x72c3eb85e50062 0x1a61c683e88063 0x1ae13383d906ed 0x277a0e5c2b307bd))))) (q (q (q (q (w 0x27043e841e18b3a 0x1f7c62f87f70176 0x164c29740318062 0x164c37541e58a2a) (w 0x1f2418d85de83d3 0x29ac3e842f38062 0x3dc18c43898176 0x1fca1dec7ad0777)) (q (w 0x9dc4af442f8ce2 0xfac1f4829302f6 0x84379899b0dea 0xefc17987bb0f6a) (w 0x2ec3e88c5f0fee 0x15043eb85a30b4a 0x3400780110fe6 0xb4017830906f2))) (q (q (w 0x1fcc37580310f92 0xde4006800f0022 0x1f24016802f0612 0x441c444af8062) (w 0x10ba1c4c00d001e 0x1506008800f001a 0x130e2f984c309ed 0x1f24016802f1845)) (q (w 0x2e140d645df8062 0x86c10e835b020a 0x29bc3af8777057e 0x1ed401089e312ba) (w 0x15043f180bb0f76 0xbc01887c9060e 0x15543e04761805a 0x1f440d381a50fbe)))) (q (q (q (w 0x1f7a3bfc4af0176 0xd6c2aa87610346 0x1f4414782bf0436 0x15043f184af0176) (w 0xbc01887c9060e 0x1dfc4ae8777005a 0x1fca3b0c7bb0042 0x44007800d0dd6)) (q (w 0x130427c477f8bbe 0x11b423485e909f3 0xafc3eb821d0876 0x1ddc2a0828f0ec2) (w 0xfac0ae895d0f26 0xe242ef83e904ee 0x8417980bb0fa2 0x8763dd877f096a))) (q (q (w 0x11b423484c114dd 0x18940f8821f0572 0xb9c17287250862 0xc6418981770da2) (w 0x1ce44f18765043a 0x9dc3bf815d096a 0xc43dd87b50042 0xe242ef83eb07d2)) (q (w 0x7c605d87d105e6 0xac017863f0495 0xbc2ac8a2c843b 0xc43e480bb005a) (w 0x1b52016c7e3095e 0x1f4210fc2e70a32 0xbcc1c480bb189e 0xb9c07d83148a33))))))))) (q (q (q (q (q (q (q (q (w 0x10ca2f4c38905e6 0x132c1028a6f1632 0x68450883190a9a 0x1eec3da802101ee) (w 0xe2417980bb0fa2 0x81439241a18a26 0x14c431184350446 0x1ccc3a8804b01a6)) (q (w 0x144c01887b50042 0xb43eb85190342 0x1ecc2f487a50572 0xfac1f4827703e2) (w 0x2ec3e883890bbe 0x44007800d05e6 0x12c425a85ea8867 0x10cc3a287390b6a))) (q (q (w 0x1f042af87df0346 0xae43eb85190342 0x1ed401087a5005a 0x17a41f482770f76) (w 0x177c1f581f10f66 0x44007800d095e 0x2ec3e882f30712 0x80c1a483bc8043)) (q (w 0x8431f821d04a2 0xfa415b81f10f66 0x1f44015802f0bbe 0xbcc01887c90176) (w 0x342a087eb0712 0xfa2006c011001e 0x1bd2007c29b051e 0x1962008c17902f6)))) (q (q (q (w 0x1532010c58109c6 0x1a4c32c402b8a26 0x1674505402d8942 0xc62708704805f) (w 0x257a05dc5c10de9 0x140c361417b8786 0x68e2e0854a8343 0x7c621886150c49)) (q (w 0x7b450a86d112dd 0x68e28d81a2843b 0x102c20386bd0e2d 0xae62c9852c851f) (w 0x32e1ca80cb05f9 0x1522179c5990dd5 0x280a1c4c51b0b5e 0x1a9461d43bd8b82))) (q (q (w 0x12be31e86e68867 0x87228cc55d0529 0x3dc087421d819e 0x79c16f82f8821f) (w 0x1534265854a8a83 0x16d6347862e8997 0x177e2e583c30ded 0x29122f4c323145d)) (q (w 0x5ac20646f78b62 0x1d962e086f08ec3 0x52a3bfc27f04d5 0x12e425247b582d2) (w 0x1f062ac81228f77 0x1ca3e4c55901d1 0x3453c4073801a 0x10e00680428fa3))))) (q (q (q (q (w 0x23a020c00d0081 0x3401f408f801a 0x22e006808a807f 0x2323e9c00d1049) (w 0x345a5408d801a 0x360068bf68faf 0x22123efc4151779 0x3a23f1c31501ee)) (q (w 0x4c3d640e982de 0x1fae41e8015002e 0x5323fbcc270b05 0x302a412c0df01ce) (w 0xb9439249718c3e 0x1c543084a2d843e 0xa4c4a54a6b8a16 0x29e6379899b0022))) (q (q (w 0x257a2f3c5e707d5 0x17ac2f684e902b6 0x154430344e989da 0x55c3ab4aa18a16) (w 0x1d5e2be857502fe 0x148a58cc2e90da9 0x187c36a45238a42 0xd2c1a680509697)) (q (w 0x19dc1c389e2969b 0x16c42bc4b8b8dd6 0x133422b4ba18b1a 0x2ef62db86f10a92) (w 0x60c2a484cd13b5 0xa7c2db8b650a26 0xe841d1807297ef 0x197a613c3031847)))) (q (q (q (w 0x25245e44c3584d2 0x151636985449793 0x122a61cc2d30d89 0xbe261ec4891836) (w 0x14ea623c6250da2 0x2f40814c5381ca 0x20f462cc1290256 0x28c042831b065e)) (q (w 0x182442e4c5b814a 0x2a405285ad0b6e 0x21041a7884c98bb 0x2dbc17c81ed077e) (w 0x48c09480c501ca 0x28c04380850112 0x29fc41e4c5f814a 0x1b4c07786f518be))) (q (q (w 0x113462d85490a9e 0x12242458451084a 0x317405480a300ce 0x1a140f1894e98bf) (w 0x147437886250d0e 0x1fec04c87b90d9e 0x2dbc0f68c46929f 0x253c298885501ca)) (q (w 0x31404380850112 0x2dbc2a08720929f 0x1a1c34280e51296 0x152428986f110aa) (w 0x10b43ef848308a2 0x31407e80fb129e 0x22407b883d0246 0x26404380850f72)))))) (q (q (q (q (q (w 0x1fec05480a50146 0x21a431c884118ba 0x253e07788610c66 0x253c18d83411439) (w 0x210405280a301de 0x253e4308c5f0c72 0x1e1431281e30e41 0x1a142418457085a)) (q (w 0x1144367851f0a3a 0x253c2a7854b0de2 0x18e4319884110d2 0x1ee42328c5d18be) (w 0x21843fd80a90146 0x1c8453e894a8f0b 0x1ee4216862503c6 0x214422a87fb0132))) (q (q (w 0x2524224494f8a6e 0x1a0c4328537143b 0x253c420863510d2 0x147c42a86f5053e) (w 0x153c2a58a130d9e 0x3174378868117f6 0x1e14428886100ce 0x2abc101854480cf)) (q (w 0x153c37886f518b6 0x19c4308c5d0a96 0x3ec1878b9e80cf 0x253e4a587fb0f72) (w 0x60c3fd8099095a 0x19c37a86f1053e 0x1e1662e878510a2 0xd3c0628a3d16dd)))) (q (q (q (w 0x21340948123068a 0xc3407b89bf107a 0x317437a87850da6 0x28c04380850112) (w 0x19e03380ef014a 0x92a109caab0425 0x5242c347858432 0xe5455c82fc947b)) (q (w 0x2ae613b83e8955f 0xcec4ee80cf135d 0x2776134878c935f 0x286a5cfc9bf1099) (w 0x60c4a74a1b8b5a 0x1bc437a86870d0a 0x144c2a587fb0132 0x316e2518580929f))) (q (q (w 0x277262ec0eb0611 0x164c5e149dd8946 0x317e33888709787 0x19c2b48a5310c1) (w 0x1c3c384886d10ea 0x21c42928c5f10d2 0xf041e1894a94a7 0x2daa62fc7fb0132)) (q (w 0x19e44ae4b6b899e 0x28da636c94b18d7 0x31be42688710e2a 0x1a1c638c3cb0de5) (w 0xc9c16d8bf498e7 0x28442d6860c98eb 0x144c52980a9014a 0xecc5274a53907a))))) (q (q (q (q (w 0x31de2898a0e949f 0xc6263ccba50ae9 0x172c43a4c7b8652 0x21d41e186f51446) (w 0x19c4364c7d9446 0x21d4640ca0718ff 0x10dc2964c839446 0x9dc1f844378b46)) (q (w 0x278c0d68329071e 0x179404c87b90eba 0x21b463e8871020a 0xfba642ca53140e) (w 0x6b437982930652 0x2574537876318be 0x1ee4642867d0e56 0x4142f287fb0132))) (q (q (w 0x281c436899518fa 0x144c511887510e2 0x16943754c7d94a6 0x31f2643c391190b) (w 0x21442898c87086e 0x21c45298c830abe 0x31f633d8870886f 0x21d45eb871318fd)) (q (w 0x31fe21b884d1446 0x29437589e10de9 0x157c50b49e1814e 0x218250bca5318fe) (w 0x10dc426871514ca 0x31cc636443790e2 0x1fec04c87b914fa 0x60c2a54a53932a)))) (q (q (q (w 0x21a2532c6f50307 0x285c2d2843714a6 0x288c43a887118fa 0x155450d44378a26) (w 0x146c05480a50c1a 0x214043808910b2 0x285e21b885517ae 0x2e0c0b0815d021d)) (q (w 0x103c18d86770cf2 0x29c04c87b913c2 0x1bd41d9856d0bca 0x2f5c2d68555107a) (w 0x173c43a843710aa 0x2a4052860d142e 0x21d42d68b9f10e2 0x2943068a170b9e))) (q (q (w 0x16b44df49e18152 0x278451488689437 0x16b450b85cf10ea 0x2a405380a50c1a) (w 0x278600c814a90d3 0x21a250bca3710e1 0xb9c3904a2398de 0xcbc5fd831505ca)) (q (w 0x294e3fd87b901ee 0x2e7e2cc859712b9 0x252a4fac9f505ed 0x266c5298319053a) (w 0xcfc1df8a7d01ee 0x2640338555107a 0x10dc42a8a230ff6 0x1c2443a870f10da))))))) (q (q (q (q (q (q (w 0x21d250bc869142e 0x182443480670df2 0x2192529c0a50152 0xdc44ae866d13ba) (w 0x1ee41bc8391071e 0x275c15f48658132 0x174606816102ba 0x219437584b50b4e)) (q (w 0x1dac3ba858112c6 0xf0462f8a6f10b2 0x177c2e485c10766 0x20f419f86f10de6) (w 0x22403385550bee 0x1fec04c8087010a 0x285c21b88550bca 0x1b7c38c86b110e2))) (q (q (w 0x21a43768a2307c6 0xe3416d82f680bb 0x16b450b86f08bbf 0x17443685530c12) (w 0x294054843710aa 0x1dd62aa8a3280bb 0xcfc19a883d108a 0x215405280a30636)) (q (w 0x1745244865886e 0x15544b0883c80bb 0x182443283b505c6 0x29438386f910da) (w 0x21a421b88550152 0x1c1e02e88491446 0xfa425a82771705 0x20f40d289890176)))) (q (q (q (w 0x1ee4033855507d6 0x10dc42a85e50132 0x1c1c43a83b906fa 0x2194438805d1092) (w 0x16b452240679446 0x21b42a9860910cb 0x294383887500ce 0x212421b88550152)) (q (w 0x394422405d80ba 0xfaa033c0c505ee 0x154452940a982ba 0x10dc42a805d10a2) (w 0x270442e405d948e 0x524135443780ba 0x19604380650f1a 0x19400c82690295))) (q (q (w 0x278a031c08500c6 0x128c03140658cea 0x1c1e1e186f480c7 0x18c2c1478d8b7a) (w 0x2242d685b110b2 0x17442e8087010a 0x1096212844c908b 0x2a9a424c2db15f5)) (q (w 0xd14612486985b6 0x2e84031885890eb 0x21c0428089091a 0x18e096805d10ba) (w 0x28e24eec68f10c1 0x211437a8a450766 0x21c432c865b00c6 0x28dc4ee8437109a))))) (q (q (q (q (w 0x298c438406390e2 0xf345bd406380c6 0x1c7410283130796 0x2df406a874d0e8e) (w 0xb6c2f482f902be 0x1ee41a7884103da 0x10dc42687fb0132 0x21c042806316de)) (q (w 0x2f0429281050112 0x281c436855910a2 0x17442e8c810b6e 0x101c51f81208e8f) (w 0x17a417c8379018a 0xb6c05380a50146 0x4841bc8066908b 0xc5c1d980ef080e))) (q (q (w 0x210412382030626 0xb6c42281df03da 0x213405380a50146 0x2dbc503886d086e) (w 0x224043808500c6 0x281c43683230e8e 0x21c042806316de 0x253c5fb40678112)) (q (w 0x265c37886d50c26 0x21742db87fb0132 0x265c187851300ba 0x17442e85b71426) (w 0x3102033c06710aa 0x1fec04c82db01e6 0x1ee433d895d0676 0x21c433e8ac30132)))) (q (q (q (w 0x17442e8067107a 0x21c042806316de 0x18e503886d0112 0x1bc4042c4cd14fd) (w 0x17442e80630b76 0x1764f68067107a 0x27d2031c2db062d 0xa4415f406785ba)) (q (w 0x2182043c3eb07e2 0x394549405d80ba 0x27ea044c3490ab2 0x156429d4099876a) (w 0x14cc062830a8147 0x7640fd40a583be 0x3ce3888b26814f 0x17aa15fc349060d))) (q (q (w 0x28ba189c5b10b1a 0xc1221bc38d063a 0xf145794747818a 0x1f5e00a87d68f73) (w 0x30a3fdc05d1345 0x1a8432d483d81b2 0x4c00b87fc8d43 0x1eaa420c05d002a)) (q (w 0x17400a8013002e 0x7660ec877e908b 0x752154c2a916c5 0x1b5c60a41d584ea) (w 0x1dfe3f08b3484eb 0x3182426c09d174d 0x1bb45a2485185ba 0xdfe176837e90ab)))))) (q (q (q (q (q (w 0x28b242ec6ed1621 0x2c5427848618da2 0x1aa404a86aa89e3 0x1740b380728d53) (w 0x21b61938bf48d57 0xdfa42ac2ed10a9 0x86c42e437f8dda 0x1f5e02e87d690bb)) (q (w 0x13c12748718562 0x268e0278250929f 0x11324eec6591059 0x27b624384890976) (w 0x4c3f949fb88c6 0x281e02e8015002e 0x160250bc16f0761 0x12dc2884a238756))) (q (q (w 0x164c4864a2d89a2 0x32519ca5511fe 0x2e32006c05d0026 0x22ac51bc327076a) (w 0x234251cc8ad10f2 0x7b44494a3f8ce2 0x292617188aa948f 0x294e31d855d0901)) (q (w 0x298e285855d0c0d 0x15d414f84c913b5 0xdc2553c6f50de2 0x137c3fd4afb850e) (w 0x2cd6106824c9623 0xb525b1c5fd0d91 0x3fc0454b7b84fa 0x2e862688b90971b)))) (q (q (q (w 0x2dba5d3c3551525 0x1b325ebc3d707aa 0x6045ec4bf58c7e 0x159a5ecc57b0aea) (w 0x7445864bf7809e 0x55c33289e3001e 0x2bcc1b18361096a 0xdf417189890cf2)) (q (w 0x2c361718b12801f 0x160a589c7151871 0x18fc4a74c0d8326 0x31060a08374929f) (w 0x303262fc3b31309 0x4ec2c14c0d8336 0x318602e849b00e6 0x31b600e849f04d9))) (q (q (w 0x31be26c84290949 0x12be1a88711095d 0x9aa63ec6d9116d 0x1bfc32c4c7f8556) (w 0x4c00b879c9903 0x9aa641c05d002a 0x322632f8659055a 0x14ec29f85510891)) (q (w 0x113403881fe9917 0x1892646c01b0032 0x5c5c04c8f83da 0x1746114b8180ba) (w 0x3e194800e9847 0x324649e83bf11c5 0x2dfe02e801716fd 0x18ba649c28703fd))))) (q (q (q (q (w 0x4c00b80150086 0x250a64ac05d0fae 0x18ba64bc9170176 0x3266319869908ba) (w 0x1ca64dc27b072d 0x174029407380ba 0x14602e805080a7 0x4a00bc05d002d)) (q (w 0x17400a401380ba 0x309e02e8c26802b 0xdc202ec05d1699 0x8144f74b4d84ba) (w 0x2ae24f7c32505ca 0x266c4ed4ab984f6 0x28ac1844c9d8de6 0xe740394c9f8606))) (q (q (w 0x1aec3054ca1873e 0x99613280149947 0x120a007c3b5001d 0x2e7c5c54ca580a2) (w 0x266c2e38a6f1296 0x2e7e1e386790dea 0x19e43a48a6f1715 0x1a145f847498792)) (q (w 0xf1c5cf8749194f 0x2e7e0fa83028e93 0x30263088c090c0d 0x32a6197832910f9) (w 0x9dc53c815d1739 0xe3403483eb13be 0x50424d807280d3 0x2caa5cec5830b02)))) (q (q (q (w 0xe940394b2b8a2a 0x1af41444cab874e 0x32b416c8288995b 0x15ea16cc09500e6) (w 0xf944cb4caf8b26 0xf962db859d0dd6 0x1dea658c0e10609 0xb24363477b8d16)) (q (w 0x31862e88c609967 0x14ea65ac1fb0615 0xa0c16b4cb78aaa 0xd0402381109973) (w 0x11a427c846c9977 0x2d4e5a9836289f3 0x1c1265ec4a31911 0x1f1265fc6970e16))) (q (q (w 0x1b22660c013002e 0x67c2f84cc3854a 0x331e1638246998b 0x6a41c68671010d) (w 0x332e3aa81349993 0x4ca666c3ab0909 0x7e41854133825e 0x274e28589d2999f)) (q (w 0x32c259ac1f51669 0x10aa658c0731956 0x33462208485096e 0x161a5e4cbc90cb1) (w 0x93a669c7f714da 0x2fb266ac2d30c6a 0x546604bed8e2a 0x1bc03883ae9983)))))))) (q (q (q (q (q (q (q (w 0x24b42c9890e99af 0x644060810299b3 0x31066118c408183 0x336e039849b0cb1) (w 0x211266ec27b12bd 0x33866608cdf8db6 0x24ec671c6631269 0xa2411a81dc99cb)) (q (w 0xdbc0a0807303e6 0x190c51187f7088e 0x8d62eb86db0c8a 0x1b5c11a836b0fed) (w 0x339e37a8838846b 0x3aa674c6130c49 0x33ae18183090692 0x33b60ef8a710c49))) (q (q (w 0x339e2d683b319cd 0x33924f4c9e91071 0x30d42c08ce799ce 0x16dc4904235846a) (w 0x33c64168ce499df 0x242a11ac2350942 0x772679c925005e 0x33d604a8217842e)) (q (w 0x33de49e85b7123d 0x248a67cc5b71235 0x24a267dc9430b6e 0xd2c5cf49e993d2) (w 0x33f64f4892c973f 0x33fe16a871b0d91 0x1b72647cc8f1151 0x2302680c5810bae)))) (q (q (q (w 0x18cc6804c8f991e 0x8d400e83ab0896 0x340431d844a9a03 0x309a680c235003a) (w 0x28ac62c8ba303ee 0x1cc1e981c70a76 0x340e38486069457 0x11e423e863f1456)) (q (w 0x255424984d10892 0x504049801d0bae 0x20e44a1447d8fee 0x341667c86f49457) (w 0xb62683c3b31456 0x341c303871519da 0x112423c86330c7e 0x160424984a109a2))) (q (q (w 0x5041b7801d085a 0x34043fb836b08fa 0x317c51542d9846a 0x136c61a823508fa) (w 0x228216ccd0105b2 0x189433388b903da 0x1bd4515436b94e2 0x160462fc5ad08fb)) (q (w 0x12e461a895519db 0xecc16c863b0892 0x161a11ac235003a 0x113403782d98296) (w 0x24c1d58019003a 0x144c4634d01846a 0x342628989049a0f 0x14ea4dac2dd1369))))) (q (q (q (q (w 0x52c3fb4d0b88f2 0x7400c844900de 0x52a686c093046a 0x2d144664d0f82ce) (w 0x1fdc687853a9a23 0x343423c80930032 0xb6211ac2351a02 0x64c2c242d98032)) (q (w 0xb6616c8d018336 0xb62686c7150d91 0x7422683ab00de 0xacc155865a85b3) (w 0x24a433189269a27 0x1bd467489369a2b 0x16b40ee81df1a2f 0x543fd83d904c6))) (q (q (w 0xeac61a85810336 0xb6411a83b3085a 0xf641ed801485b3 0x346e13181dc9a33) (w 0x1c042c04d1d855e 0x77c1d98d169a3f 0x1bc0a58cd29a2f 0x24400e80190892)) (q (w 0x14ec6878cd29a43 0xb6400c8d2108f2 0x303400a8d130122 0x1bd44a142d9846a) (w 0x16b42168d169a43 0x34741ec8a6d0b02 0xb6411a8c0d002a 0x1b2425d844885b3)))) (q (q (q (w 0x344c16c4d178c76 0x8d611a8c0d002a 0xb6603780710759 0x113a68ec4bb0d91) (w 0x2062691c4770976 0x3496225844f0036 0x317a693c807114d 0x348c36483b30df6)) (q (w 0x343a694c2a50566 0x1c046734d2b817e 0x339e1d585811a52 0x5c00988190899) (w 0xc7447248198b0e 0x2b945034d29928a 0x255400b80131a5b 0x7a697c3ab1a02))) (q (q (w 0x33b2698c7bd0cc6 0x339c69783ab0766 0x4c00f4ce7846a 0x24dc3098c8e99db) (w 0x109c6858448991f 0x64c69585810972 0x34ce6738d2f99a6 0x34d623b84bb0a19)) (q (w 0xb6469bc3490609 0x1c0469942d98892 0x17d42fb86c89a67 0x334c695853a9a73) (w 0xecc62f8d2e9a77 0x2302673cd3319ce 0x21a44464d2f8646 0x291c4554869917e)))))) (q (q (q (q (q (w 0x29b4213808e948f 0x1c6c36486429a67 0xecc68f8c5e9a7b 0x334c0a48d330b02) (w 0xf72673cce7046a 0x25ec3e54d1f812a 0x288616e8a2092f7 0x34fe6838a1110f5)) (q (w 0x350649b86651279 0xd8a6a1c0230f7d 0x351646988bd05ba 0x22fa6a3ccab0611) (w 0x23544a188a710ba 0x2d9e5b388c090bb 0x352645b837f1199 0x352e00984db1479))) (q (q (w 0x35364b18d330b01 0x19626a7c6f50f89 0xeac40c4d518566 0xeac6808d510042) (w 0x35466898ce69033 0x160c5e58d2b1a15 0x30343808d538b02 0x32226aacce71032)) (q (w 0x2f2c2c3814b00da 0x355c2218d4e9aaf 0x20646068d550766 0x35562d6823519ce) (w 0x138c6958d0b1791 0x354c6aa80130fee 0x35446738819181a 0xacc4a4808c8fef)))) (q (q (q (w 0x18ec31b86ac9033 0x353e2d68d4e9aab 0x196438184e3002e 0x340451e85811032) (w 0x339c11a83b30756 0x1bfc32d47038fee 0x339c3fb8b9d04c2 0x196c52787c49033)) (q (w 0x258c5ce82611032 0x1fdc673823518b6 0x35442eb8cde9033 0x197a527cc0d1032) (w 0x34065e5858706de 0xecc68084431a9d 0x35446a58ce7046a 0x1c0c60687f71032))) (q (q (w 0x308c1844235949e 0x1fde50589088e07 0x5c00a801315c9 0xf82527ca071033) (w 0x1c445f24ae5812a 0x3406655830499cf 0x22b2661c2b31985 0x2326a8c38306fa)) (q (w 0x3dc43d4d5783ba 0x2b960498ae49ab3 0x235a6adc5131211 0x2da43ff4d5d968a) (w 0xdbc2c44b69940e 0x984348865a9abf 0x358e31f84489ac3 0xa9615582a50511))))) (q (q (q (q (w 0x13926b2c63b0891 0xd1c1824d678b9a 0x24a434189269ad3 0x28e651c88b48d07) (w 0x2ba26b5c1ed19d1 0xb6c4668d510cce 0x28e6090892d1472 0x1a7c16486f90d91)) (q (w 0x31942c0814b0026 0x1bc25d858712aa 0x1b6c5e584490c92 0x240c615891c95d3) (w 0x29b253bc66714ee 0x35b62c08d530126 0x29dc4964a239446 0x1b6c51185d91a76))) (q (q (w 0x340e2e78d029a77 0x293a6b7c0130295 0x1b226b8c5d70bb2 0x35c434f8d738596) (w 0x340c69d870b1446 0x340e574847908ee 0x239a69dc1ed117d 0x16026bac8d50772)) (q (w 0x199c4674d779796 0x35ee2a186d49af3 0x35f61718a45164a 0x49a6bfc6671265) (w 0x4ae09588110316 0x23520c5c3c51af1 0x11f40c58d81878a 0x199c493418b9456)))) (q (q (q (w 0x24b26c2c92d1b07 0x16b40c54d878cce 0x288e5118d030317 0x340e34086f1125d) (w 0x362634d82cb1a19 0x14ec6c5c1951a55 0xb6c5244d8d99a6 0x363e69583089493)) (q (w 0x2fc6c8cb510115 0x364e2c18d530d56 0x1be436482a116f5 0x126c1d5853b1b26) (w 0x288c34886590cb6 0x2ba431f847708f2 0x196c00a826a9b2b 0x2f9436485d90596))) (q (q (w 0x11dc6ca870b0e0a 0x1a4411a895715d2 0x35445a34ae99446 0x2e046418b7f16de) (w 0x646444b478026 0x19626cac587106a 0x2f2c3248d978d1e 0x16046c585869b33)) (q (w 0x9ac06e808c9b17 0x2d1c5034d9b80e6 0x23a44fe88dc9b3b 0x366431986dc9b3f) (w 0x1ca574cae91446 0x364609d81451b22 0x1c425c8d951aed 0x2ba46b1863f00de))))))) (q (q (q (q (q (q (w 0x20743644a239446 0x358e0cc80c295d3 0xd926cac2650cb5 0x6e45354da18706) (w 0x36961df88c29b47 0x35b26d3c4dd14d9 0x1a0c3784d6d9b1a 0x36360fc83028d07)) (q (w 0x32226d4ca2319e1 0x1c432f8ba904ca 0x1136562844d0756 0x111c29d86271b25) (w 0x192c3228479089a 0x28fa6d5cda91446 0x1ca42ec85d168a 0x39c31387d316a2))) (q (q (w 0x1b6c42e853b01be 0x11e422684471b56 0x36a4511864b0c8a 0x1a940ca8d6e8c8b) (w 0x35dc32c858700de 0x18e45628bcb0892 0x35be338892890bb 0x21745118dab925a)) (q (w 0x22a322cda90c8a 0x96c32d4145828a 0x2443564dad8d4e 0x128429d8d531b26) (w 0xd3c0e34d938b02 0xbda0e3c7c1024e 0x291446647c18646 0x36c652288d09b5f)))) (q (q (q (w 0xeac30481891aa5 0x16042c1847908ee 0xeaa6d9c5cf1aee 0x14ea6a9c5811aa6) (w 0x365432d825b1b36 0xf146a74db58d4a 0x4c00a8c831982 0x192c23c84471b6a)) (q (w 0x1734511844d10ba 0x36a43228db31aa6 0x1964156865e889b 0x196c12d8d9a90bb) (w 0x340c42e849b1b2a 0x21741d588450a76 0x11343218479108a 0x36cc6a985ad0b9a))) (q (q (w 0x11365118da90c8a 0x160c23c8477181d 0x191422685d11aee 0x19162ce891a889b) (w 0x1782511c35b1019 0x2f401f4c0f8db6 0x242c614888e817b 0x14c40b0852c9a9f)) (q (w 0x366e1da88e29aa7 0x1024206834f1521 0x1bf637e85809b53 0x9aa6d9cb1510b5) (w 0x36d6036813f011a 0x1d826dbc0db1a8d 0x5a439b476182de 0x1cde4bc87c682d3))))) (q (q (q (q (w 0x230a6dcc6910e09 0x36b40394dbb871a 0x36426dec013027e 0x160c25c8a6d0d22) (w 0x31962ec809318ca 0xd941b1829704ad 0xa5e508888484af 0x29b26dfc17f026d)) (q (w 0x37062c185870bae 0x196c4388d570d59 0x12842e685809aaf 0x371641485809b87) (w 0x23a21d7c285075d 0x232a6e3c8c1066a 0x9946ab4dc98b6e 0x372e16182889aaf))) (q (q (w 0x32da010c4a10041 0x9042064dcd81c6 0x27f4465428f851e 0x242a6cfcd9f149a) (w 0x6442c24dcf8a26 0x33be67789409ba3 0x237a6e8c1991ba1 0x231a6e9c8cd0772)) (q (w 0x375646a88cb0b3a 0x22ea5b0cb6111ad 0xc226ebc8d106fe 0xfec1844dd9818a) (w 0x374c37a43fb860e 0x247401789029ba7 0xbc48d4ddb926a 0x314a6eec92d1202)))) (q (q (q (w 0x36ec4554ddf8aaa 0x277c4614dbb9aa2 0x35463758d511156 0x250c4738b1f1245) (w 0xd340754b1f91aa 0x24b26f0c3090606 0x167448f46458c8a 0x19144804de39276)) (q (w 0x237c40388b69bcb 0x1b5c2264807913e 0x21740108a349bcf 0x29b40498d2a946b) (w 0x33c26f4cd8b19a6 0x18ec6f383ab146a 0x37ae226844b0c6e 0x30226a4cd49125d))) (q (q (w 0x314c23b8ded8dc2 0x37ac2a9853b01ce 0xa0c1814477889a 0xd1c65587130812) (w 0x8d4073807308ee 0x111c22685530a76 0x379c3208d491bd6 0x2f2c6c54477889a)) (q (w 0x154c29d84771a93 0x352223bc44d1bd6 0x154c29d84770c76 0x352223bc44d1bd6) (w 0x154c29d84770c6e 0x2d4223bc44d1bd6 0x379c6c987d31052 0x39c03980df08ee)))))) (q (q (q (q (q (w 0x37ac22384790a76 0x11e46f5853b1bd2 0x19046f384771a22 0x362c29d4477889a) (w 0x27a2414c6e30c6f 0x27a6515892d19f2 0x11dc414cbcb1051 0x20a223bc44d1bd6)) (q (w 0x11346f584770c76 0x336a226c44d0db2 0x300462e44778d22 0x346c00a48298736) (w 0x317606285309803 0x1eaa688c5cf0b01 0x199c3f94d1b986a 0x346c6c24d498f7a))) (q (q (w 0x364e22683ab147a 0x300456d82a30d91 0x189c32c4de7802a 0xad26f7c3ab1bd7) (w 0x5410882630c4e 0x18cc6f78cf09be3 0x7a225c44b1b26 0x1674481442f885e)) (q (w 0x17342fb8de69b27 0xdc412e87aa9bdf 0x37ce2238c2300e6 0x37c07386438c86) (w 0x37c0738df29beb 0x91a6fcc53b1bef 0x82c164837105fe 0x37ee0fa801504c6)))) (q (q (q (w 0x35dc5d485cd0f56 0x37e45e5864900a6 0x14ec06f8c531bea 0x98412e8d309beb) (w 0x111c611807306e2 0x37e629d80df01ce 0x37f60fa820d1801 0x35dc5d485cd085e)) (q (w 0x37c6fc8bcb0c96 0x11342258df50a76 0xb2c6044df9846a 0x17346f880150d7a) (w 0x37fe07b8cba9be3 0x1f6c3d987ad0f4a 0x35dc5d484bb1be2 0x18cc31a8bcb0892))) (q (q (w 0x113411a8df51bf2 0x37c07380c518a6 0x35223d6c44b0a76 0x1cc1b8825d04c2) (w 0x26fc47047db9846 0x24b41cd86671be3 0xc0c1208d3c9beb 0x138c5158df50e96)) (q (w 0x7d46fd8c3512aa 0x19245d484bb0c86 0x161c548844700a6 0x1f6c25c85810b5a) (w 0x14ec07380df0f5a 0x1134225823518a6 0x1ef423b87d29a7b 0x160469e87f30cce))))) (q (q (q (q (w 0x190c3ed80710972 0x37c073844d046a 0x190e3d6844b0a76 0x51c3f9808f1031) (w 0xdcc12e826104b2 0x111c611807306e2 0xefc5dc8c908fb7 0x1c5c1b6828f08fa)) (q (w 0x30d436d81dd1456 0xa3e32581f5041a 0x161c147808f181d 0x2b742d68bcb1752) (w 0x190c06f87db1aee 0x1eb46298235089a 0xa3e225853b01ce 0x23cc4438dff1141))) (q (q (w 0x37fc44647ad8cce 0x1eb63d688a711f2 0x1eb45dccd7f127d 0x18d46cc86350f5b) (w 0x37c32187db051e 0x14ec62980c501ce 0xa3e226844b046a 0x11e45e58d110db9)) (q (w 0x29443de4643851e 0x7c3e286630de2 0x2382331c64b1bfa 0x34461df87db8cce) (w 0x11f46888ce91269 0x546f78d8903be 0x34f62e785cd0b5a 0x2034184839b06b5)))) (q (q (q (w 0x36645158d3d03f6 0x190c2e786630c6a 0x28f42168ddf0b9a 0x12ec0388bcb1752) (w 0x14d46bb85ad0892 0x112c1478479089a 0x1a0437887c48c87 0x192415f856a8cc7)) (q (w 0x290668d8a711482 0x303e5d48ac5181d 0x192a68dc39b10e9 0x7d415f4cff99fe) (w 0x178404a8d1b19fe 0x2ea436d856b0c4e 0x190c5208c0f1a92 0x35dc51e80710976))) (q (q (w 0x11e429a8bcb0892 0x1134225842d051e 0xdc41cd8dec851f 0x17343d5801504c6) (w 0x11246bb8ba90976 0x377c2268df31796 0x14ec06f80e7046a 0x1b64225828f0aa6)) (q (w 0x2a5416a42bf851e 0x18f437086e51a2e 0x2ea42f0809509c6 0x39c56e844900e2) (w 0x2f2c36b8c3519fa 0x14ec6fb8d770b5a 0x112c15f8c53046a 0x1b5c3e9828f089a)))))))))) (q (q (q (w 0xa3c11a8df71aee 0x14ec06f82bf089a 0x1b8c14786d90896 0x9a41bb428f851e) (w 0x112e6f18904857f 0x2b3a321c3bf11bd 0x34ec45347d38e2a 0x2a5611782b49483)) (q (w 0x1ebc3d28d6b0f79 0x2b7612e81dc8f4b 0x84660082110029 0x17a23d2c42d0f49) (w 0x24cc45c88a103da 0x33a43338a409803 0xe541c9895e981f 0x24d460083cd0796))) (q (w 0x22e443188270fca 0x10b4515847d181e 0x84425f85ad0952 0x1e9422480710402) (w 0xa3c31a8a3d0db6 0x18cc6bb8bcb1752 0x3d2c44d19e2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,113261375897751),(7,37783396483965495401381892),(8,8523096095),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,15772377295),(17,3758301189),(21,5704826902),(22,132506923524303),(23,68725986992196),(24,9445881505703953752254),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(36,145138219417609),(37,145140366901257),(38,954869236425367636),(40,11275534473),(41,13423018121),(42,13423149193),(46,136901614280841),(48,15089778950057228369924),(49,30789882658838),(50,14315182349739825954820),(51,7859195713916542320693),(52,2576175524320915706143607032430596),(53,1148547110146531482),(57,13691617436),(65,14942214005766452543494),(66,61029204221977),(67,752701396206807393104721936416),(68,7859218298442515480729),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,12080996517),(76,35738087784470),(81,117111478493332),(82,56826302738908812119932965),(83,94569476980901),(84,3431387165774643134493),(93,8523571262),(94,106663500767381),(96,1269911),(101,4611938249145994944537),(105,10182836931263069331474),(106,10182981046451145187346),(116,851279295821291666),(117,954848893111279762),(118,954862087519248530),(120,46732801286169),(121,9187564043775398912153),(128,10201784466),(129,10604437650),(135,30788473266196),(149,534854479060395820786889425032),(153,15121510078609214046209153087049875460),(162,986394981894971547),(168,1270046982970499095),(180,9445602264933326889115),(189,172876403910419723494068121908872589918212),(190,1270064574820999191),(193,51682549948447),(197,139653682028730),(208,9445818464106941522127),(209,8523571222),(213,10625612834976808796184),(214,10625756950164884652056),(215,10625756967207516225564),(225,864779649745649816),(226,1008894837821505688),(227,304928894237698004548296326711805285138568),(228,1008911880453079192),(229,1144045709878091934),(234,163833876693035),(236,102266259726501),(240,563003285440045109),(242,68725584338964),(244,68725584339004),(248,4899495972),(253,94569275629730),(254,98967322140834),(255,98967590576290),(256,98967590600869),(260,1324083581899038754),(264,8523323606392395554974),(265,7010609527555590783143),(266,126455112851618),(267,8486285993711320203427),(268,126455515504802),(270,3136275286093304504345),(271,6577365011),(275,752701396169895883961522225160),(282,128107803091135),(299,737844302162181460226912567322),(306,1058459173606678686),(314,2039934),(327,1049459122922602677),(330,9187564034978299257016),(331,126454038511698),(338,860290894666244260),(340,102266125508775),(348,562999986905301060),(349,572019280452116521),(351,1058450378587398298),(352,11216124835161333678124),(362,864788446912544936),(363,1080961229026328744),(364,4056969727745799163420627789095060),(377,68725584134173),(393,572025878663094352),(437,8634112153377687183428),(447,1080956278068961333),(450,562984042241605677),(452,6510305350),(459,1541621604640814286542195166150660),(460,2515206977083842388215272709423108),(468,105565801365684),(469,14228742341),(471,851282596235452572),(477,34088618868761),(478,69826572542043),(483,69826572148783),(498,572025878663045185),(509,869294245764432020),(510,71938096872088344611627174),(525,45084607799346),(527,1468227909583437895),(530,116561924382917),(535,131954415779986),(537,129208119943343),(539,68723839246372),(542,1724175665335251888982071854546948),(543,11953868503918762827842),(548,112163609419970),(549,1080987070099226717),(550,1049459122922602682),(551,116561924391109),(555,1468216364308684866),(559,113263121064130),(560,126457663258823),(561,126457663250626),(571,9408924974309382127772),(574,139653680971838),(598,69824491937865),(599,1121528812863496361),(609,831929559901820997195992203296),(610,8523489359),(613,5503574038),(628,1393928620086824383383787193400215114419847172),(629,2292152470062705267505270049783812),(630,563003286044123209),(632,18777313066954025957681440975088705540),(634,12396644407632502292552),(635,12396716465226540220488),(636,101553901350688712183808008),(646,1008921229322191048),(647,1080978823360118984),(648,1080987069898670284),(651,14499523693536048365572),(652,9187564039926101582008),(657,14647124667723489001476),(660,46734814511125),(672,30789882634260),(674,45634497740838),(712,409874300838453321),(730,8892389116999288537254),(749,139653010940122),(751,562985691307745300),(755,29319956425899265936031800),(756,66524480446500),(782,50583239802930),(795,986407079945781434),(801,126456723136575),(802,126458870341717),(808,4685954913971242229810),(810,90069069184355891866329122),(817,9372022456418894495838),(831,307042983576775559181114671108),(833,1080992568865448030),(848,140203505017002),(852,1144046262788374758),(853,112161730027669),(891,69825498669115),(894,140203504918730),(897,918837140468826260),(899,69825297129503),(910,14351864145614343290884),(911,1058450378654703789),(912,14499438098204019703812),(913,1769969080590188548),(914,14647012050793696116740),(915,14794586003383372529668),(916,14942159955973048942596),(917,14794631044877875544068),(918,15089787958356128956422),(921,3252489),(922,172884213834883293242057598706275743481860),(923,98959805005829),(924,14610163604140780027908),(925,14794640053176776130566),(926,14942204997467551956996),(927,3186987),(928,77380144830938618357219489),(929,981901275522916436),(930,14610172612439680614406),(931,103366442524693),(932,314474553079723567647203311620),(933,72844901930781155104465056),(935,12212095882857438904326),(936,3252501),(938,3186971),(939,127961291594075644193300841144209903845382),(944,9445602264932790018197),(946,8523726939),(947,3252519),(949,3219805),(950,106663500726277),(952,17614096474918247351157474233877225490),(954,68009936495060139323367560),(957,117572721930475793989894150),(958,106663500726289),(959,69516112662215539636289564),(961,3187015),(962,574473697957081921931403608200),(963,3252551),(965,3187019),(966,69825498456095),(971,981891382267494490),(974,873800593164091450),(975,436899197338927177),(976,3187055),(978,74962034941799226370728130),(981,126456857641106),(982,9150639012835180609556),(983,873797294629208116),(985,900826588974825544),(986,851282594758877330),(988,69822948245542),(989,981897982089142466),(990,1053948976305422442),(992,544968543817842708),(994,1144020968852832382),(996,65592084932391524614971538),(998,69822948245529),(1000,7822248249101095469202),(1001,614091105568215146606508966081),(1003,113261375971486),(1005,128655746375744),(1007,6308798531),(1009,1035911481340133426),(1011,1008912980031717472),(1013,927837191354384408),(1015,6510305305),(1017,106663500726396),(1019,116556554797124),(1021,113262516822174),(1022,873803891698974784),(1023,954869784503271508),(1025,1058466322244468931),(1027,1035933479492452411),(1029,71032472549158379721228440),(1030,828761848514101396),(1032,959367887847751827),(1034,562982392772861993),(1036,1053955574180593789),(1038,130857655738541),(1040,119856968712215),(1042,8043739782374401204373),(1044,64080189725060445274079378),(1046,16108044413),(1048,105565599555678),(1050,1004404981955256466),(1052,139653681234045),(1054,959351393294139539),(1056,927847088032825408),(1058,126457663045790),(1060,382836758209175577),(1062,193137990638882247014594314246),(1064,4612068856835065946137),(1066,1008898684031033397),(1068,981897980142665818),(1070,15772237999),(1072,14647097636781016793092),(1074,14966317115),(1076,98966248063038),(1078,69823350849561),(1080,131405465313438),(1082,959372836119945369),(1186,105565196853305),(1187,972894630655205529),(1188,130857655902403),(1189,14462598659850004201478),(1190,50583239565337),(1191,72845197051658138817970329),(1192,8523726907),(1193,869299194237984922),(1194,140202431078602),(1195,140203504918735),(1196,8523571265),(1197,129207314702506),(1198,14499483139698522718212),(1199,1582216129875072045039775274549252),(1200,34088618967065),(1201,122060489056403),(1202,986391685037809818),(1203,81919790981202),(1204,972894624077348885),(1205,923343489412268188),(1206,69825498406943),(1207,53881774612516),(1208,54429852565557),(1209,562982392772861988),(1210,6107602949),(1211,5570592804),(1212,30789882757125),(1213,102258339913733),(1214,68725987041340),(1215,77380144655277889508679840),(1216,69825498669118),(1217,1148524020402397338),(1218,14966317118),(1219,118761551667395),(1220,68725651284027),(1221,5704810516),(1222,9445881516150522241200),(1223,696325),(1224,77380144655278989221634208),(1225,8523751503),(1226,8523497551),(1227,8523620414),(1228,136902218104978),(1229,8523472958),(1230,1144036913785069742),(1231,118761551667401),(1232,69825498570784),(1233,70125113957525223174865049),(1234,572010485164761120),(1235,1736709),(1236,986392784549527699),(1237,30789882642452),(1238,104466155257917),(1239,4464494909193460293657),(1240,53332488708122),(1241,508960090515644448),(1242,562984042241630234),(1243,12818833505),(1244,869297544769216676),(1245,77380144655278989020307616),(1246,8120606725),(1247,8523595841),(1248,8523620417),(1249,983045),(1250,8523726913),(1251,4095469952427918483488),(1252,15704498181),(1253,8523620411),(1254,53332488708128),(1255,16040058974),(1256,50583239729188),(1257,77380144799411770624311449),(1258,68010047216050380687458440),(1259,2693476858882863341588),(1260,116559507513384),(1261,277332120402480537225142599686),(1262,131957368897661),(1263,68725651284021),(1264,837759151493054619),(1265,14315015698961427202052),(1266,544971292999589924),(1267,46733808017433),(1268,1144046262452797664),(1269,30789882658841),(1270,70125667485961969869537416),(1271,69823350775843),(1272,30788473266184),(1273,292766415130607638),(1274,7859195713916340969522),(1275,14351940706808008589316),(1276,959370086870974617),(1277,574473699432992604957456220296),(1278,8523726945),(1279,69826572542049),(1280,6174711828),(1281,69826572542046),(1282,6577365042),(1283,113261375897724),(1284,12818833502),(1285,6174711876),(1286,1085495067505197167),(1287,50583239802953),(1288,6308904985),(1289,6308929558),(1290,252230719546662932),(1291,864795044384964757),(1292,270246767524913172),(1293,14966317121),(1294,1071985917622288581),(1295,6577340469),(1296,292768064599400474),(1297,74960485181075215703277716),(1298,270246767524986921),(1299,508960090515800137),(1300,9445818447610508206174),(1301,17047568510),(1302,131956429430987),(1303,32989107363876),(1304,68725651234869),(1305,1008926177526521949),(1306,9372026982563074236618),(1307,563003284097818649),(1308,2609500285227928736136922747978951236684677146),(1309,6308978713),(1310,120410080764051),(1311,131953878605882),(1312,98967321804837),(1313,6510305302),(1314,8523595835),(1315,837768498012176421),(1316,12483723315),(1317,58829375422499),(1318,69826370871355),(1319,128656686301342),(1320,15772237935),(1321,75264524615078472987492548),(1322,981901275388715101),(1323,12818833518),(1324,46734613487686),(1325,58337681405927365620793497),(1326,15771975791),(1327,66524614664214),(1328,68725987065885),(1329,9445854494552758141129),(1330,69825297268767),(1331,427885949964443656),(1332,270248416993779748),(1333,8892344072204908503200),(1334,128656686538949),(1335,14351918195407746891782),(1336,15705358435),(1337,292766415130607654),(1338,35738087784486),(1339,8634085149373720117373),(1340,118479416074478498493890566),(1341,8523333663),(1342,1040415),(1343,6308806681),(1344,69823015378970),(1345,16107864148),(1346,60755311598650549368701076),(1347,72846562326919315621159088),(1348,119860995194963),(1349,7969898772228406386757),(1350,126458804101314),(1351,557140121141952939102823506070),(1352,123156108107928),(1353,65289410679062857581273236),(1354,589329885639389040764133908645),(1355,1058450378654703791),(1356,1058450378654703779),(1357,69826371133531),(1358,8302034751047589240992),(1359,1071984270166507591),(1360,9445818456959444754633),(1361,8523571270),(1362,17114497108),(1363,21103766325432849949307763448952782854),(1364,70729171056983362311127202),(1365,855787295844130979),(1366,16711843924),(1367,562980743303954461),(1368,418867204697006109),(1369,116560313409685),(1370,1153058407294771353),(1371,562980743304069149),(1372,35738289111085),(1373,4611938249146934468633),(1374,8523620383),(1375,61026653847599),(1376,68725651185693),(1377,68725986730013),(1378,129208120205519),(1379,91813382127666),(1380,130857655984333),(1381,1153054011328946352),(1382,130857656082639),(1383,633900261816965556605950689473),(1384,129207516225743),(1385,1121502422638174372),(1386,69826572542014),(1387,130857655820451),(1388,65289410679062857581273238),(1389,131403384914083),(1390,842268249215500451),(1391,4464440855001540362265),(1392,92369178271801),(1393,959372835851509917),(1394,139651869827258),(1395,8892402619549820166320),(1396,9445818464107142709421),(1397,4611978786491987329072),(1398,562985691509096496),(1399,8560293671679284551816),(1400,9150593986731625611357),(1401,34088820342822),(1402,139653010899039),(1403,98967321780281),(1404,864790095776915513),(1405,855786745148817573),(1406,17114546266),(1407,1008926177526276180),(1408,981883681323606068),(1409,17114595424),(1410,17114234932),(1411,17114792056),(1412,50583239802957),(1413,53332018872397),(1414,7181320251),(1415,1541621599501957116888347532460036),(1416,1004412131129745566),(1417,8892402627797767954601),(1418,6510329873),(1419,109958746873863),(1420,53881573171235),(1421,2039932),(1422,1703910586891928834940339568640004),(1423,1144037463540842620),(1424,6577414194),(1425,21103076649220553042591711637287256068),(1426,69822948245526),(1427,9445854489604351598745),(1428,9445746397715736567961),(1429,53332421550100),(1430,13624737991),(1431,114905475432540),(1432,69822746869791),(1433,58829979541554),(1434,70126220762172394527023240),(1435,69825297080351),(1436,69825297129531),(1437,14351949740946371952644),(1438,3136320322089578283044),(1439,16712073328),(1440,97314363261008),(1441,128657827389637),(1442,1144037462735388731),(1443,5030547671037102182853398811099261),(1444,360330306286592025),(1445,5503336485),(1446,855787295844180131),(1447,1663350721258835474842090330963972),(1448,130857655705763),(1449,8191340691134322532402),(1450,69825498677327),(1451,50583239565331),(1452,499930348118155300),(1453,136355146301539),(1454,30789077336081),(1455,46734747705364),(1456,1144019870951653439),(1457,77380144857960216524095649),(1458,69825498619926),(1459,9372026982009962094644),(1460,35228720545051952369395732155032100917),(1461,7449755727),(1462,14315236392935354400772),(1463,927840490963058740),(1464,53332488478751),(1465,6308454419),(1466,14757827639718455787548),(1467,71032657030107717078442184),(1468,11602063174931137406660293283271579478954893950980),(1469,864788446912536744),(1470,6308405267),(1471,9150512897751291936888),(1472,7600842277073078861864),(1473,1947341606001797778061369811271684),(1474,53331616145416),(1475,17613853160288775911932482322849480708),(1476,2693476858882863341590),(1477,960679253586696574746052657156),(1478,873787398823288983),(1479,38386826277023841251713074),(1480,1008921229322182856),(1481,21104029974474776713742284939205853188),(1482,4685972937716472815641),(1483,6510313489),(1484,15973834795),(1485,671751),(1486,1058467972921122988),(1487,1121499673456353443),(1488,123159329726664),(1489,98966449619093),(1490,15973834827),(1491,75263602169766953224446100),(1492,14698496159),(1493,3579091738697908314141),(1494,6693457640906494178224127781388314),(1495,770149625167831090),(1496,508960090515644445),(1497,130857655836845),(1498,8228234256256012091538),(1499,1144037465285189694),(1500,16644915320),(1501,6308929606),(1502,12027849146543121170498),(1503,68723436593193),(1504,6308831299),(1505,68725584339012),(1506,563016477834649641),(1507,8191340774156578226328),(1508,130857655926981),(1509,13624737989),(1510,960679252996409779283183140868),(1511,68725651234845),(1512,68725986779165),(1513,117270416697597545500770308),(1514,131952670646312),(1515,9408767325230800994356),(1516,698225990808482368784529850389),(1517,30789882683409),(1518,12027646474113857896470),(1519,1342130966160039973),(1520,737844302235972945069583220773),(1521,77379554359468630784540825),(1522,9445818464105330647213),(1523,14497259541),(1524,423388948615307290),(1525,77380144655278989490102432),(1526,8892344072205176938656),(1527,7181393970),(1528,69826371084367),(1529,13422329873),(1530,9445818447612186329257),(1531,74961665934849711573115017),(1532,270246767524782099),(1533,4899495958),(1534,30789681405974),(1535,119989023854011543407607812),(1536,9150639001840063955004),(1537,4611951761595285520404),(1538,5503361059),(1539,8265069193209423577184),(1540,77379554463061318086918296),(1541,445889352217042980),(1542,14698406047),(1543,98967321665604),(1544,104466155413658),(1545,7084405511050086285466),(1546,17047691390),(1547,139648178307095),(1548,9445818456959042003104),(1549,126457663250629),(1550,72846340934460285912662152),(1551,103366643630143),(1552,75264524574546076341141640),(1553,112162871140533),(1554,959370087072440473),(1555,918837140670292132),(1556,6308929561),(1557,68725986992188),(1558,1080970574069645437),(1559,1751954682080706564),(1560,28110661563311823107014692),(1561,445903097857089556),(1562,129206173786275),(1563,75263934175139728844816520),(1564,9445818464106941259945),(1565,130857655820463),(1566,70126184012814281074090120),(1567,69822746869807),(1568,8080592741425252483229),(1569,574473998380472121307271938070),(1570,71939609532131683140452521),(1571,306275564543836180),(1572,69826371133519),(1573,69826572460111),(1574,5704753181),(1575,382841706615603229),(1576,292768064398032925),(1577,118761551470745),(1578,4464494904794943995929),(1579,869299194237984938),(1580,7969822190145497145480),(1581,129207516225731),(1582,81919321194564),(1583,139653682028606),(1584,8670983144969795371167),(1585,122060489056415),(1586,9408924965511812890783),(1587,32439351427094),(1588,6308904991),(1589,118781573972104285016686596),(1590,7637866384454172639403),(1591,119860459299015),(1592,8523726895),(1593,8523751471),(1594,69823350874137),(1595,6174711881),(1596,8781708576681399902290),(1597,544971293200793622),(1598,16711581748),(1599,860289794953273506),(1600,140203504779455),(1601,927843789497942074),(1602,68725181480989),(1603,68725181521949),(1604,1058456975590129826),(1605,1013427027838517396),(1606,954871434978828435),(1607,9371999930724578738244),(1608,1144046259633258559),(1609,103915929772194),(1610,8781695141206715383966),(1611,139652607475774),(1612,1085494517682479270),(1613,188186231035255650211596468228),(1614,314470623812424791535372075014),(1615,74961259993876903796998308),(1616,112163139592379),(1617,72846377827951732873371808),(1618,65289669010057028514939032),(1619,69826572410959),(1620,105563317805113),(1621,112163139592373),(1622,77682376290325531360313508),(1623,4612095892728226332698),(1624,7527140877968797434009),(1625,8892402627796626956457),(1626,56826302738952798155849876),(1627,123709353566356),(1628,1080961229026295973),(1629,4464440851152175808532),(1630,8670956110176750764194),(1631,9408924972110560370878),(1632,1144027566728003710),(1633,1153054009718202543),(1634,88517196365904),(1635,58337459986447837458366600),(1636,6166162033838778608563748044341273),(1637,14351828114618972332050),(1638,70125519893996081396629640),(1639,6936804533563641110676),(1640,8560212598639050645640),(1641,128657558904986),(1642,72846303896839356083912840),(1643,112712626946228),(1644,126458467688533),(1645,1071985918628692124),(1646,1582216134408617655570929517903876),(1647,140201558392990),(1648,113261375897726),(1649,15704490097),(1650,16108044412),(1651,9187564047073396924589),(1653,64080005230591513344573586),(1654,72543150109230114912059504),(1655,1144050659827318879),(1656,1966314),(1657,9371954912317672497220),(1658,8486434612499023429795),(1659,1144046261780742239),(1660,126458870620255),(1661,139653010128991),(1662,1144046262452797534),(1664,918840439205175444),(1665,139654017630302),(1666,126458870620222),(1667,116560715472954),(1668,131955623329875),(1669,1049455824656179348),(1670,8892402623948336406704),(1671,837756402512601234),(1672,1053947874444812351),(1673,15772147887),(1674,16108044518),(1676,1148531167496462499),(1677,959372836052836505),(1678,9445818464105129353392),(1679,932350688801276062),(1680,139646298996798),(1681,128107333427397),(1682,7822320315492702863515),(1683,756672911481724981),(1684,1116998272784212021),(1685,102265185853589),(1686,70729761379808171150000274),(1687,1144013269855313977),(1688,1080992566449815698),(1689,1053953926456688786),(1690,1049461872507076805),(1691,846776247090618516),(1692,8892402623949343236272),(1695,954865385785245754),(1696,1144046262451945597),(1697,10201006085),(1698,74960263815616336570581018),(1699,918840439003709588),(1701,8228234248008869593235),(1702,8634076146023091626146),(1703,1144030863786229854),(1704,864793395117138012),(1705,46734747664413),(1706,76775977100566077822804142),(1707,42207857226377294665286538751282233490),(1708,102264782405655),(1709,14228095059),(1710,9371954898027645567102),(1711,8191340768108928786603),(1712,1148550411902738605),(1713,1004390138414006419),(1714,9187564044324349452482),(1715,71939388288306286689861830),(1716,1121502422705283220),(1718,70730757616601235317104826),(1719,16108011645),(1720,1148546562806997166),(1721,9445818464105330647215),(1722,864793391560359999),(1723,122060489162949),(1724,128655343722554),(1725,53882445512727),(1726,69825565515832),(1728,102263105224767),(1729,15705358461),(1730,1917158),(1731,1884267),(1732,8892371098750944813231),(1733,120410080755861),(1734,846777897163530409),(1735,6936813540762291781787),(1736,71939757223185560984871067),(1737,8634031058343663771741),(1738,1071985917756203166),(1739,132506923622602),(1740,74962293205224555795751080),(1741,1080969471201894459),(1742,614080526249646262555346534558),(1743,9371954901326582767726),(1744,4611951759945816686618),(1745,8892344072204908503199),(1746,864793391559860282),(1747,131407344656581),(1748,633893007081312119729128022171),(1749,1966310),(1750,140203504558253),(1751,126456320483422),(1752,1080966173674045534),(1753,15033155601),(1754,66195846798365096429199515),(1755,7527140876318389018771),(1756,9445881516151193452734),(1757,864793395117137981),(1758,631420452508048057631379775635),(1759,10404369016175146000402),(1760,1148546562538381466),(1761,129207717552335),(1762,76775645059171102991540426),(1763,9371810779537410564153),(1764,1008908579635978298),(1765,7121289985400711233700),(1766,123709353599129),(1767,139652204838995),(1768,120410080534679),(1769,1035933479894769758),(1770,1008922877246545978),(1771,8855274923878597517424),(1772,103366241058837),(1773,1053965472334954564),(1774,126458871316548),(1775,123709353795737),(1776,75263454537274165730443410),(1778,126458871316573),(1779,633898145569519861157883830430),(1780,1053962722549907605),(1781,129208254521546),(1784,1053947874444656734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198e51e86630cb1 0xdca674c963085d 0x984039853b02de 0x196c25c83ab0afe) (w 0x33a42d686270cc6 0x113411a864b08f2 0x37aa313c7a50db6 0x1e9431386391796)) (q (w 0x18cc31a8d988c4f 0x540a383768cc7 0x10cc331862704d2 0x113411a87a5158a) (w 0x12e40a080728c4f 0x33d2331c5810b06 0x16043318a6d04ba 0x1be469a8de68f4b))) (q (q (w 0x31943d285d70b9e 0x17346ee47a5889a 0x33a651e87aa98cb 0x189c2268d4d1686) (w 0x97457d87a499ff 0x1e9622682350cc6 0x2bee34f870b1ae5 0x345e49686671801)) (q (w 0x35c4131837106f2 0x189c14782350f4a 0x1e96678844d19fe 0x98c10582c90569) (w 0x2f2c4aa80150d3e 0x51c67887a50c7e 0x33fc22682351b82 0x24b23d2c6270dba)))) (q (q (q (w 0x273c686495586d6 0x2b5c56d8014939f 0xdc44b182870f56 0x16042508627046a) (w 0x2e741308583028e 0x352a67fc7a5089a 0x34ee2ec814900d6 0x34f62c3836d0cbd)) (q (w 0x5bc3d58d631a95 0xddc130826700e6 0x352669e857f057e 0xafa6b1c57f06e5) (w 0x33fa6b5cc350afe 0x33a411a844d1ac6 0x11343d28cff1ad6 0x3522674c627046a))) (q (q (w 0x33fc6748d3d0972 0x1e94313844d046a 0x28f431887aa8c4f 0x358c51e89988f4b) (w 0x8d42268a990c4e 0x33a66aa8bca9333 0x8d44cc871f1739 0x5bc609471f889a)) (q (w 0x2f2c65084790a76 0xa3c25c857f0756 0x113469e8235089a 0x33a432d44798e3e) (w 0x355a4ccc4a1011a 0x128422689990422 0xa1c36b84b91aca 0x160c5ce814706da))))) (q (q (q (q (w 0x1c7c23c89630b02 0x255223cc627089a 0x1c7e216863d0c62 0x26665a18a3d1a61) (w 0x542e686d913d1 0x1c7c4cc837104c6 0x1c7e36b8b431752 0x1c7c6a68b4d0cc5)) (q (w 0x189c226828f046a 0x1e944cc471f88f2 0x1c446f347a59686 0x12ec1d8820119ea) (w 0x18f43188d6500e2 0x161c1b681411752 0x189c38f87a51686 0x33f423c844d051e))) (q (q (w 0x189c23c86d90b5a 0x85a100c6270dae 0xa1c04a8d770c82 0x198c536836d0db2) (w 0x8042c085831a9a 0x189c22684790e3e 0x8442e80168403 0x347403940219752)) (q (w 0x11f2147c259055a 0x32821b6ca2b0c86 0x28ac1b689cf0976 0x1924164828f06e2) (w 0x842c38141046a 0x25521b6c201084e 0x5c1b6844d8c7e 0x842d6842d0b9a)))) (q (q (q (w 0xdb610084271752 0x11e626a84e30d91 0x1ca26ac2c91451 0x319423c8445059e) (w 0x34d426a4627885a 0x19245158627002e 0x2ea401081410b5a 0xdb410084270b0e)) (q (w 0x11e413e837086db 0x10b4226836c89ab 0xdb610084270042 0x308c51584bb1451) (w 0x5c164828f06e2 0x16b411a86490c4e 0x9f423c8016889b 0x1cc611837104b2))) (q (q (w 0x8d41b6844d0882 0x161c5d480210282 0x5a1b6c201084e 0xa3c144444d89aa) (w 0x2aa226ac44d058a 0xa841b84627803a 0x12ec313869b0d92 0x740fe84d500e6)) (q (w 0x1c7e0f3862489ab 0x1e962168c0f1801 0x18d411a84d506f2 0x2ea42c381410042) (w 0xdb61b68201084e 0x113600e844d04d9 0x1134147c2a1051d 0xb5423c444d86e2)))))) (q (q (q (q (q (w 0x26fc4734479802e 0x225223ec47d1a22 0x28aa26ac329065a 0x26661cd847d88fa) (w 0x16b411a836d089a 0x842c381411752 0x2f321b6c201084e 0x2474226c68d0f42)) (q (w 0x303c3f2893511e6 0x28ac5f986f1053e 0x5c25f85cd18be 0x1cc138828904b2) (w 0x740fe85ad085a 0x2364614887c939f 0x17fc1ac8c59137e 0x16b42f087150bee))) (q (q (w 0x189c04a8c8f00aa 0x10b44e78071088a 0x3943d643598d62 0x113c13f8703018a) (w 0xefc47245f780e6 0x7ec414847c8c4f 0xdc42fb8071088a 0x7400d823506b2)) (q (w 0x18cc35e81410b5a 0x1e921accd850c6a 0xd644cc83790c6a 0x161c2d6836d1b0a) (w 0x80421380211752 0xdb612c8dca86b3 0x112e482844b1415 0x33c21b6c39d06d9)))) (q (q (q (w 0x804213802106b2 0x11f636d8d8486b3 0x804213802106b2 0x22c40f6889886b3) (w 0x109c010818a8bef 0x19220c5c20106b2 0x30451c47038db6 0x8bc11c823b0616)) (q (w 0x1c0c31a82c9056a 0x2812117c69f025a 0x166c4f1871d05d6 0x248c3fb81eb03c6) (w 0x20cc4378909114e 0x18940138a7711aa 0x110c319863f14e2 0x8d42168afb045e))) (q (q (w 0x53c3da8d8b0826 0x20d4036826f02ca 0x841ac801b0b0e 0x109c5d48017003a) (w 0x173c2eb8d350402 0x109c0108cf10316 0x12d4375418b8402 0x7ae651860883c7)) (q (w 0x24d2117c7b51b1d 0x62c2c042398c26 0xff20c5c201084e 0x1cc10a86bf0d6a) (w 0x742a984450c22 0x8ee38786310c7a 0x8ec69186e30c21 0x17442e680170e1e))))) (q (q (q (q (w 0x8ee21385870282 0xb14137cd030d91 0xd66387844500e6 0x9be38782cb04dd) (w 0x24021fec3b106e1 0xd3440680c51316 0x1c413781c307fa 0x8ec2fe8359089e)) (q (w 0x18ec2d6801d085a 0x8d436b86310c7a 0x109c2c38141051e 0x173400b818b0e1e) (w 0x18da11dc2010ba2 0x34942c3426f8aa6 0x109c2e8863b04de 0x8ee100818b0476))) (q (q (w 0x328416886e50811 0x37c2137c0730e22 0x28ac31885ad1b0e 0x1b5c010823504de) (w 0x161c0a084450316 0x255211ac201084e 0x1c40fd842d15a6 0x8d431e801d089e)) (q (w 0x18ec10084270042 0x11e2137c18b0c62 0x18f42f080950dc2 0x2ea436b823b04de) (w 0x113c0388201084e 0x8d60c5863b046a 0x8ee227806f1769 0x109c01082351ad9)))) (q (q (q (w 0x8ec0c586e30402 0x8d40c5863b0036 0x103211ac201084e 0x1b6467e423b8596) (w 0xa84204426f8b5a 0x8d4137428f86e2 0x109c010818b0dae 0xd1c147418b8402)) (q (w 0x364c48e42358736 0xd662a981ea84df 0x804213818b0b01 0x8064c488e88317) (w 0x1fdc22586651bb5 0x11165f5807287fb 0x182a225c3c516c1 0x22f2227c6e30dc2))) (q (q (w 0x162223cc8e5071a 0xec22cdc017028e 0x26543bf4631850e 0x1c0e5f280728dc7) (w 0x15aa24ec49d002d 0x1e9629b853f01ca 0x8ea1c9c3930dd5 0x344c54b423b879e)) (q (w 0x1fde34a8c3a8f5b 0x32c2406c01316fd 0x11fc3054835868a 0x2aac56e487d8c1a) (w 0x1f2429b439d873a 0x125c03947c98a7e 0x262e2c185810282 0x128432d82b10d59))))))) (q (q (q (q (q (q (w 0x266661a826903ba 0x524e7cc2306e5 0x27a61bb82b5028e 0x258a514c69d0d91) (w 0x5041d84a399a96 0x189e31389408763 0x224a555c6430de9 0xb741b04b4d865a)) (q (w 0x94c52e4b7f8706 0x14fa52ec3610de6 0xc8c4584bb581ce 0x303e19188ae97d7) (w 0x278a4a3c559128d 0x160a609c5a50b46 0x25444684c5f8ba2 0x323e06f853e98cb))) (q (q (w 0x10fa651c50900e5 0x5940e14cb18f02 0x7044e941c38312 0x313437549d38e2a) (w 0x321c0bd4ce98b4a 0x29e13f80a682f7 0x321267ac5510a6d 0x126c25e4c85872a)) (q (w 0xe4405486ea99fb 0x33fe13080728153 0x2f9403981bf10f9 0x1baa43ec50b0e2a) (w 0x252c4ae85a10722 0x33f2681c5bb0b7a 0xa6c1104d1d8316 0xa465ac86f30522)))) (q (q (q (w 0xa6e1b8814119fd 0x33fe6118b5986e6 0xa6e655829b12a5 0x13da5e7c5a5179d) (w 0x12f227bc5f10f22 0x2e02692c49b0a0e 0x98432d4d318026 0x14fc6c88d0e9a6b)) (q (w 0x343e2c18c5b191e 0x34f604e809f07dd 0x12f26a4c5b710b5 0x352e24d8507088e) (w 0x342a6aacca116b1 0x5ea685cbb501ce 0x355e034817b8782 0x2a646b1c49b1941))) (q (q (w 0x7e41444d65986a 0xe861d082cf04c2 0x1ca6b5c6430de5 0x16743f34c419882) (w 0x126c61a47e78ffe 0x91c1a188409adb 0x23c01e80411312 0xc2201ec79d0116)) (q (w 0x6e44bf4d71817e 0x262446f4d738e2a 0x128c32c4d7f919a 0x363e28988b09b0f) (w 0x364e0f9825f0511 0x36526ccc71512fd 0x7d46754dc18d2a 0x32f600e8cbc99d7))))) (q (q (q (q (w 0x37060168dc10029 0x372e30681650b05 0x1cc43c9804909f1 0x1e4e2848d1c89f3) (w 0xd0c38a8cab0811 0x376e3c98d1d85a6 0x34e26eec2f10a61 0x39c0398d0f059e)) (q (w 0x2fca687c5370a7e 0x91a6f1c8530876 0x1b52123c34303f2 0xf3c2064b3d967a) (w 0x5c6034de79942 0x17e40e08ca49bd7 0x6fc12380728bf3 0x376c6cc8d730ff6))) (q (q (w 0x2d8a652c2d30f26 0x12f26b9c2cb0d2a 0xaac1b94ddb8926 0x37be15086c89bdb) (w 0xd841b283b7026d 0xba600382e9039a 0x314a1dbc5130c39 0x2e4432e4c538ab2)) (q (w 0x2cc06a4df18d92 0x37d628286069be7 0x7726fbc6711259 0x1e6c2d44df984d2) (w 0x82c6634dfb80c2 0x36366c68072998f 0x118a6fec2f10c49 0x29726ffc493092e)))) (q (q (q (w 0x29761dc837b05ba 0x14da700c5ad1555 0x2e8c6694e038ab2 0x28e07180a29c0b) (w 0x160c6c8836f07b9 0x344c32d84a306df 0x173c703c7051902 0x3292704c7090d22)) (q (w 0x7643248303048a 0x38241e98cab10fa 0x1c140168d130cb6 0x1a442e787090f26) (w 0x4c3ff42458dba 0x21f61ed8d19002e 0x1b743488d3508ed 0x28e425187aa994b))) (q (q (w 0x1ac1ed865904d2 0x1b40a08cff1882 0x1b743488ca500de 0xdbe380836e9473) (w 0x32963ce89890ff9 0x35c400985d90b05 0x1fcc3f38ca49ae3 0x9fc2518d71194b)) (q (w 0x196c32c8dad0502 0x2d4451c8245005a 0x62c3248d2500e6 0xf2704c6dd0d22) (w 0x128c6b887f30fce 0x196c32c8dad0502 0x2d440fc82cf005a 0x382401ec4770d22)))))) (q (q (q (q (q (w 0x1fce51c82450dba 0x30c0778a131201 0x382e2c185ad1c13 0x37042ec8d910b05) (w 0x36d47058ca49c1b 0x196c7068ca501b6 0x1fcc037806d197a 0x91436e86911472)) (q (w 0xa6c24d86fc8fe7 0x17cc603429b87a6 0x281c00b80130fce 0x10240cf81b507aa) (w 0x351a51cc3450822 0x36b413f8d7101d6 0x1cc65586910cb6 0x1afc2808b511472))) (q (q (w 0x1a44381807309ce 0x32ac36e870b048a 0x1fcc0c586491a4a 0x9ac6db808c8e07) (w 0x32f434881fb0cb6 0x3494381829b00da 0x1b743f9818b0c92 0x28e62ec87048e07)) (q (w 0xa6c01e4d7187ae 0x1bc4ab850c807b 0x18fc16986c9007a 0x1c2c6b88dc10e06) (w 0x91436e86910fe6 0x9163808b9c807b 0x327a14dc3d319fd 0x1a445d9865b04fe)))) (q (q (q (w 0x1ca380c6dd007a 0xb8c3f147039a16 0xc6c1d983d51906 0x7142808411081a) (w 0x32ac14d82d117ca 0x1b4380870b1ae2 0x352c67a89470e06 0xf436e86910c92)) (q (w 0x343c3d2429b8316 0x1c0634880730742 0x1c04381c07108ed 0x2ed431f818b0dba) (w 0xf601e818b0536 0x2ba214dcd610db9 0x1c0634887090a16 0x316c2c18d91168d))) (q (q (w 0x1a4437c802d125a 0x7f40388cad04b6 0xa6c1d4869116a2 0x28e45a347f38dba) (w 0x36b449684a306de 0x1c437e802d0cb6 0xa6c3f98a398d22 0x1f9c59747f38dba)) (q (w 0x1be43648a07180e 0x16b42ec85cf1a76 0x160c251826905aa 0x1bf4016865b0fee) (w 0x1b7423b81410d22 0x24b2574c03d0fe6 0x201c6ea4b479aa2 0x142c6e54b47968e))))) (q (q (q (q (w 0x1cc5a385cf0e12 0x19240c586dd1a4a 0x1fce01e87f315d2 0x11dc24d839f16b1) (w 0x1a441e9829b0cb2 0x4c5b4429b8dba 0x128c6418b6f180e 0x1c0428086fd1b5a)) (q (w 0x1c2c6b88dc117ca 0x1d84704439f8d22 0x1c14165808d0b5a 0x196c63f826b1b6a) (w 0x32f43488d711b82 0xa6c1cf870b08ee 0xf436e86490fe6 0x21043f389de873f))) (q (q (w 0x1bf65b78013140e 0x1f9c3d789df0ff9 0x176469d8017140e 0x196c1338b9d0bae) (w 0x1a443848d6115ae 0x9166b082448e03 0x173c3fb80170df9 0x2b5c38285d70bb2)) (q (w 0x1b743488701048a 0x2ddc32c4245807a 0x1b2438285d70b9e 0x91438582d307a6) (w 0xe7c31f86dd0d22 0x36f46e08ca4848b 0x126c25185831b22 0x1bf6348802d0cb2)))) (q (q (q (w 0x1bf2010c4a30041 0x91436e87090df2 0xdbe251836e8dfb 0x1bf42e787931c0d) (w 0xdba380c6dd0d22 0x320432d8d130936 0x11da1b7c6910e0a 0x37c4286825b00de)) (q (w 0x329400982c90d92 0x175c2ec8dc10042 0xe7c31f870106de 0x1b7434886fd048a) (w 0x281c1c18bae8dfb 0xf545eb865b1906 0x26343828a490766 0x1a443858d710b9e))) (q (q (w 0x32040168b768e03 0x1c0a016c6910e0a 0x175c286470380de 0x1c0c380802d805a) (w 0x1bf438582d30d92 0x1a441cf863f048a 0x2e72122c03d0dba 0x1bf6348839f9a6a)) (q (w 0x370469d80210f55 0x1c0636e86fd0bb2 0x36443c9cd2b0a7d 0x1a4462d85830f5f) (w 0x352c380818b0dba 0x96c65647f3848a 0x5c42ac81c88ffb 0x263609f80dd0a72)))))))) (q (q (q (q (q (q (q (w 0x352c04687fd00e6 0x37040fe80211b3a 0x18fc3f985d70bb2 0xea438482450316) (w 0x7f636e803d0e02 0x316c2c18cfd0f5d 0x9140c586dd0d22 0x2a523d7c7010d76)) (q (w 0x1af635e87fd04b6 0x1af403980dd0a7d 0x8467e8845011a 0x175c2ec86fb1b82) (w 0xea40fe86490f5e 0x1b7434886bb0e02 0x7f6122818b007a 0x21121b7c6dd06de))) (q (q (w 0x192428686c90592 0x28e44c684768d77 0x37041d48021011a 0x62c35d863f1b3a) (w 0x173c2eb87030d22 0x9140fe836f0bb2 0x1eaa0fec6dd007a 0xe7c2ec8d3b1b82)) (q (w 0x1b7434881fd0042 0xdbe3c9858283fb 0x192401682d30d91 0xb636e870b0d22) (w 0x320c5b78bc51701 0x11fc29b43a98026 0xea4503447795f6 0x173c016863f08ee)))) (q (q (q (w 0xf4381895706de 0x1c2c6b882450316 0xa6c36e869103fa 0x2b5c046402d83fa) (w 0x7f60df860c807b 0x19e1bd833500cd 0x91647388d5117e 0x221c14dc1a9021d)) (q (w 0x360a23bc8e1123a 0xd8a016c92d005a 0xa6c446447f85c6 0x24d214dc8e71246) (w 0x7b441f426f84de 0x1af66b8836e8d77 0x24aa37dc3b30e09 0x64c695402d805a))) (q (q (w 0x11fa380c5830a7e 0x11fe46f88cd06fa 0x35fa0c4c1891a55 0x22a322c9010c8a) (w 0xf54382470392c6 0xf5c42247938d3e 0x2ea424d8d908f5f 0x101a3f9cc5b0b06)) (q (w 0x3fc41e47fd859a 0x26360168d6e907b 0x297a51cc3431a01 0x26344964a9581fa) (w 0xd0c0fa830a931b 0x4c00a8c2c95d3 0x6340cb8128968f 0x196c14083ac96d3))))) (q (q (q (q (w 0xeb626e85808503 0x16025bbc12d06cd 0x5d43b84b8198c2 0x5d61f483eb051a) (w 0x347a146c25316ed 0x258444347718126 0xf541eb880c96ef 0x2ece18f88bc975f)) (q (w 0x231a5ebc5091955 0x62429d4c07878a 0x6262c1855306b2 0x36ba1acc43b06d5) (w 0x75c020436b99f2 0x31640cb840a985b 0x31fe0e085610252 0x7ae0e0856103d5))) (q (q (w 0x3941a6855b0255 0x246c21d802e8257 0x24044c6863b11e2 0xcac3f14c81925a) (w 0x1f8e46682e3110a 0x3040db8d2b024d 0xd342b085830c16 0x320438783c50fc6)) (q (w 0x18f444f88cd00aa 0x263431d86d7125e 0x201e40388cc8183 0x2d144f3888503d6) (w 0x23c4480843b0c7a 0x233445b898d0c76 0x3064c686d70182 0x24bc060818906d5)))) (q (q (q (w 0x1602060c98d0dae 0x10ec47d41898936 0x54676436b9216 0x32062a98536931b) (w 0x36aa641cdd71279 0x341449740c18182 0x3296466892f078a 0x230a656c4630909)) (q (w 0x33b646b8cbd9382 0x8064e582011285 0x235c65eccbd1195 0x8061008cec99fb) (w 0x259e36989670609 0x102a676cb251151 0xc1408d8d2b0326 0x2fc0b380ea8237))) (q (q (w 0x1b3415386ae81d7 0x141c680c4930d86 0x3ac1828cab0936 0x12dc68045658aca) (w 0x159408d8cab0936 0xd1c37385830b02 0xeda08dc7110182 0x24046f288b705ba)) (q (w 0x236208dc11b119a 0x167448585659382 0x340408d82009a03 0x80608d8b1f0236) (w 0x2a02322c6451259 0x23741be8583025a 0x232c49289230236 0x46e36b8dab0402)))))) (q (q (q (q (q (w 0xed4171832712c1 0x158446f88850403 0x46c060870f0dce 0x1b2c301840e963f) (w 0x75c10c82b1055e 0xabe169824f04a2 0x227c49783c50fc5 0x15842ae8053055e)) (q (w 0x30438786e70dae 0x1d0420846038236 0x93c12881d71926 0x180c58f474185a6) (w 0x87619b821c8c07 0x181a19bc6031199 0x201a301c70f0a16 0x2584442834d06aa))) (q (q (w 0xc6c46f83b505c6 0x23c23f1c8cd066e 0x22dc44f8885043a 0x298c1a3835106a6) (w 0x1c3c19b89010fc6 0x2c9a08dcd6f0236 0x180a19bc7130ac2 0x46c49647e38aba)) (q (w 0x5c40c681c88237 0x21740ec865e8393 0x2c7e0ef830a900f 0x1a2593c3550dcd) (w 0xd343734d01863a 0x15845934d058ac2 0x2e9e2b18ba6964f 0x27da685cde51461)))) (q (q (q (w 0x80447449f78a3e 0x1b52687c8d7111e 0x2bc12b4d1f94e2 0x268e1a789a29a4b) (w 0x31b2213c4270f75 0xbb469447bb812a 0x1e4e385879298db 0x294a225c35d0895)) (q (w 0xb746d04a538a16 0x34ee0a08db49a53 0xf2123c2cd048d 0xb74601403d8d4e) (w 0x8d61e782349807 0x2d1a6a8c5ff1ae5 0x1c445314b47802e 0x17fe2ff8b6294c7))) (q (q (w 0xcda147c3cf051d 0x17f42fc41eb83d6 0x29e604f8a788bf3 0x71a5b1c6ed1b3d) (w 0x1c543a041c78ab2 0x33261998cc88e83 0x2e4a274cb1509d1 0x14546574b93962a)) (q (w 0x71e02781c6995f 0x1cd25c5c6791715 0x34429747358d16 0x35ce08d892a9ac3) (w 0x343a6bfc63d0d89 0x543ff4d919062 0x5c00a87b29b3b 0x5c6ce47b38026))))) (q (q (q (q (w 0x158c14a4d9d8026 0x342c496429586a6 0xb246bf4d0b919a 0x367e338893c9aff) (w 0x1d061a88741095d 0xa5431e805518b1 0xcdc0e083530ac2 0x36b60288c3c9b43)) (q (w 0x36d62ae850b095e 0x1b9a60cc55d1831 0x374c497435786ae 0x1b9a6dbc5cf0b5a) (w 0x22126dec3510c82 0x16b46d08dcb9852 0x36dc4968d6f1202 0x24ac6b98d0b0ba2))) (q (q (w 0x35ce4df88dc9a17 0x16b436b8daf125d 0xa8c10c4db78236 0x24aa126c251049a) (w 0x291449742a39b6e 0x46e08d85cf0b5a 0x142c373805d1879 0x233202ec70f0aba)) (q (w 0x158462c411b8236 0x128c134808a9b6f 0x375e16d8a049ba7 0x2b5a680c3bf1a01) (w 0x265a6f8c6f10d02 0xf6443e4e0796e2 0xf4251866090fb 0x166a01ec6a704ce)))) (q (q (q (w 0xf6c420459b8946 0x166c3814e0987b2 0x51c15f80910bb2 0xf40a4806a8e07) (w 0x1ae1ed8702807b 0x16dc381caab125d 0x382e36b891b125e 0x1f12706cc1104d9)) (q (w 0x159447f4e0f947a 0xdd46b68c228acb 0x196c3498015028e 0x1c926b6c2690fee) (w 0xb945ff4e1185ce 0x16dc3414bff85ce 0x22dc16d861c8d07 0x2404496859d0a26))) (q (q (w 0x37945004e139236 0xc140628de59202 0xd1c36f82a30736 0x2242151ce131c16) (w 0x144218ec31d064a 0x144624484870976 0x384e375866704dd 0x289270ac6671171)) (q (w 0xa9c16a4e1785b6 0xdd270cc6cd0d86 0x386e0a08ded9bda 0x1f94413886312bd) (w 0x244049859a9c3b 0x258c15f808a8b37 0x317a15fc59b028e 0x441f5459b828e))))))) (q (q (q (q (q (q (w 0x387e62d87aa98bf 0x543d682871331 0x258c6e18b9d1c3e 0x26661518583028e) (w 0xd4c0e085610249 0x388602982509c3f 0x1c0a4ccc99919e1 0x388e4cc87038b5a)) (q (w 0x31fe389835318fd 0x36de1a981c11b6d 0x31643238243081d 0xcdc1a981c10ac2) (w 0xf3c28982970e26 0x388c2d688451202 0xa8c4cc85cd0ba2 0xb0e1618de68c8f))) (q (q (w 0x191e15186470235 0x33043f58c7516dd 0x262c04649999082 0x258c13182591c4b) (w 0x18340e1858284b3 0x38a62cd82a29c4f 0x38a44cc85031c4d 0x191c387863d164e)) (q (w 0x262c3d549998546 0x258c3e881f903ea 0x18f459389990696 0x1f4615186470e1e) (w 0xdc412581410c61 0x254156887106ee 0xb2431e8d7f0122 0x18f45938053055b)))) (q (q (q (w 0x191c3e882a30e1e 0x26660e58d7e9317 0x244151870f1316 0x38924c5c6470fa2) (w 0x94410581f912c6 0xb244c5834b049e 0x18f459380530fa2 0x1f4615186470e1e)) (q (w 0x14c4cc870f0559 0x1f442e685d1108a 0xa8c387863d164e 0xac436542ad8c8e) (w 0xd2c373824f0bea 0x174442282c9055a 0x2c9c02987d10b9a 0x191c151870f0c7a))) (q (q (w 0x24c15f86ae855b 0x367410e8b6e8d5f 0x1f463f58d310f66 0x22fc453821d1119) (w 0x211210ec90911f2 0x181a4c5c5cd0ba2 0x385a4ccce270ac2 0x2304454838d063a)) (q (w 0x1c3c4cc4d7f91d2 0x140c2cd88449333 0xa8c323898b1332 0x2b5c401808c9317) (w 0x1cc16286c49b3b 0x1c3c2c181411c2f 0x191c15189990a12 0x129c2c04e259316))))) (q (q (q (q (w 0x96415a8215003a 0x14246918d9d012a 0xa8c4b189990d7e 0x25423082ad0c8e) (w 0x22e210ace251316 0x266c3f288271aae 0x199c33d831d1a7a 0x196c48088df0cfa)) (q (w 0xecc155892d1afe 0x8564c582ad042a 0xab44968aab1afd 0x35fa10ac2150b5a) (w 0x854340892d1ad6 0x29c6f04215855a 0xdcc1b881410292 0x1424381899888c3))) (q (q (w 0x118615184611846 0x854156870f1986 0x1afe32382a31316 0x29c4478896f1201) (w 0x308c62082a503be 0xaac3fb86bf0a12 0xab410a898b08c2 0x12ba10ac2a30c8e)) (q (w 0xa963878351055e 0x18f43a08b2700a5 0x17443e842ab8e1e 0x6843e842ad8b9a) (w 0xab44b18101151e 0xa8c155870f066e 0x7ac2e88db6855f 0x6fc6ed807283d7)))) (q (q (q (w 0x1c3c673818b0c1a 0x2a3c3e884618a06 0x7ac15689630202 0x8541558055055e) (w 0x1f42080c6470546 0x7ac15686af075a 0x40410a82ab00aa 0x23c2080c6470546)) (q (w 0x94c15a42af86b2 0x87461d82ae856b 0xaac0488da11202 0x191c10a81010546) (w 0xd6434a82ae86b3 0x3684155821d1202 0xa8c10a81010122 0xfdc30641018c8e))) (q (q (w 0x87628185cd0d96 0x2404157869308c2 0x24b40f587d1055a 0xf441e782ab00aa) (w 0x191c151870f0202 0x18f402a4101842a 0xa920f5c33718fe 0x3ac1ba80a70c7a)) (q (w 0xd1c18281eb00a6 0x8540808ad30736 0xa8c08d82a30c8e 0x7ae2e882be8203) (w 0x13fc22c849d1acd 0xd5c08f8c18842b 0x18ec11f86cc854b 0x1f8c2e68c3d054a)))))) (q (q (q (q (q (w 0x18ec38786e70a16 0xa8c080855d1c46 0x1742e68602847f 0x1574711863b047e) (w 0x355202ec2a30202 0x1742ae87131bea 0x372a11fc2a30202 0x40c1bb8ab31c3e)) (q (w 0x173442282671352 0x24040f5823f0b5a 0x21120f5c05d0546 0xe741b687ab042a) (w 0x51c0a0809700e6 0x37d4650858306e2 0x15740f586a912c6 0x17415187130202))) (q (q (w 0xb0c70d807283d7 0x85628285fd1942 0x15746de83371b59 0x37fc2fc423f8e26) (w 0xa3c65084bd0c22 0x85411f818b0dca 0x7ac2e685d1108a 0x1c4c080855d1b7a)) (q (w 0x181a0f5c2a300ba 0x211410ac5cd09fe 0x15740f583d1079e 0xa8c02e87130202) (w 0x704075837483d7 0x32e42088305014e 0x2b4c1cd8347046a 0x4042ae8dbd03d6)))) (q (q (q (w 0x7ae151805d0e26 0x18ec6da85cd14c5 0x40402e81eb052a 0x176151811b0546) (w 0xdc41bb82850761 0x1c45ce410193d2 0x1c3c31e8b268237 0xa3e08d8d5483d7)) (q (w 0x25aa02ec6d700b9 0x1b6402e42a580de 0xab670683768557 0x1982157c3bf11cd) (w 0x80446642c38d4a 0x2f2c3304357910a 0x175c2ec801686b3 0xe760da8a5a86db))) (q (q (w 0xeb646a8a2111cd 0xa221d8caf905ed 0x8ae16684070456 0x233445b806711bd) (w 0x102c1d7840e8513 0x22dc1c1892c875f 0x237c007892c88c3 0xdc2007c7e110be)) (q (w 0x17e600a82631a32 0x1b122fec2cf0d8d 0x1a7c38586038596 0x175c4224647908a) (w 0x5469646a98bb2 0x23541da83ac8d5f 0x28321d6c8e7117e 0x7e412846bf89ce))))) (q (q (q (q (w 0x155459446e5859e 0x1d0601e88448e07 0x23323d5c5d90bae 0x1b6c3d58929001e) (w 0x39416c400f88fa 0x1b6c007892a85b3 0xa84363400f8dae 0x1e943a082888fa3)) (q (w 0x173c36d86d70bb2 0x1c72144c47d0bae 0x9e44f1875505d2 0x27945e084ed0156) (w 0x21145308dc1011a 0x22dc49688cd08c2 0x217c46f88f11236 0x842b687e11046))) (q (q (w 0x1b6c2ec85ad0f56 0x11f42eb85cf001e 0x1186010847c85d3 0x11fc1c2817506c1) (w 0xed41718af3040a 0xcf446f88cd06fa 0x14ec2b582d9113e 0x370404680ab01be)) (q (w 0x16b4326856d14c2 0x246c46f846105d2 0xa243d585d9108a 0x11f436b85cf0bae) (w 0x3e00786db125a 0x112432e84bb0fa1 0x3c49542899796 0x36aa007c6d70db6)))) (q (q (q (w 0x36fc1b242d98db6 0xb64016864685d3 0x1b5c36d85d90bae 0x35dc1b7400f801e) (w 0x11fe5378bd288c3 0x1b52323c06b1089 0x3c37e465d93ee 0x3c23046fd88fa)) (q (w 0x3c3f982d90dfa 0x3e23e82d90d22 0x1c12035c06b1019 0x14e2230c3d50d4e) (w 0x10aa353c0d90ab2 0x804471442b88b6 0x308c2fc46fd9112 0x233c03388e08e83))) (q (q (w 0xc9c08740679172 0x380c5e347ab8352 0x125c045814a8fa3 0xd3c56c449780de) (w 0x1f463e8800e8fc7 0x234c47282011115 0xc8c197887892d7 0x31b44a288bc9317)) (q (w 0x22fc19d89ea9333 0xd5c46f49a9911a 0x27a65ea88a686af 0x19a4f5c671127d) (w 0x300a033c2450cce 0x24fc472888b0666 0x19e03388bd11a6 0x1c2c16583d50ec1))))))))) (q (q (q (q (q (q (q (q (w 0x3a40b38ded00ce 0x1f2429f8559018a 0xb6400786d70a6e 0x210c5ed883e80cf) (w 0x19c1b686ae81d3 0x345a033c5d90bae 0x18c408082110416 0x17e40a0826306f2)) (q (w 0x1a7c2ec85d707b2 0x40666986d705b2 0x59e36d8d830759 0x3c221808d0202) (w 0x19e0338cd3025a 0x1c2c165802d0d89 0x1b5c03381018db6 0x175c52782d90d3e))) (q (q (w 0x199c14d40678bb2 0x222a105cca908ee 0x82c49088e50f56 0x82c4b54211818a) (w 0x251c36b82108417 0x19c108c53f001e 0x103c17f840c848b 0x91438582cb07aa)) (q (w 0x251c0e282d90a7e 0x19c5da85d9001e 0x1a5c319862e838b 0x1f5c00a80430d52) (w 0xb6400781c506da 0xd6a0e2c5d90bae 0xc1423a81f515f6 0x314c3da8637045e)))) (q (q (q (w 0x2d0c16c86d719a6 0x110c04687411bd2 0x175c2ec800f088e 0x175c52781c500ce) (w 0x2bec15240678bb2 0xf641b984a70a0e 0xb640078149147a 0x31410541c58036)) (q (w 0x3c03386a70a7e 0x176400981c50dae 0x1b5c08085d700ce 0x176403380130d3e) (w 0x19c64782d90bae 0x716319802c8203 0x82e107804f0495 0x91603982c515cd))) (q (q (w 0x334c51e8637027e 0x1a7c0808b43088e 0x175c2ec80670026 0x1f44033c00f05b2) (w 0x98e16d89608203 0xa6e16c870b0d79 0x1564244804f12a9 0xa14573853a854b)) (q (w 0x97416c800f06e2 0x2dda12ec6631a9a 0x189445c847705e2 0x29c44a288690cce) (w 0x222c6368262858b 0x9741d982c5117a 0x1b6c28082a51746 0x16042c18a6d09b2))))) (q (q (q (q (w 0x10b436b82d9038a 0x976033800f0202 0x16244b181470d5d 0x9746d3869f0d3a) (w 0x404221806705b2 0x160c0968167001e 0x1404361416780ce 0x1c2c6d38a6d04bb)) (q (w 0x4040b382638b02 0x1b5c00782d9038a 0x59e108810180ce 0x14d4244823715b9) (w 0x7dc1848303193e 0x7146a686631846 0x136416c8501088e 0x19c2c0816714da))) (q (q (w 0x84636b8101001e 0x7e416780190f09 0x8ba0a5c0730296 0x52c09f8d3303ea) (w 0x52e53680950126 0xd6c18288110f69 0x111c16c86d70296 0x37a45368093001e)) (q (w 0x37a429d847b0db6 0x160c62981670422 0x3c16c81c50b02 0x52e08080670dae) (w 0x14434e86b91959 0x32fc382840d093a 0xf4c1cd81470e96 0x251c16c870b0f26)))) (q (q (q (w 0xb4c0284167801e 0x141c6ff86cd090a 0x84465584448423 0x59c14d87010d2e) (w 0x7142c085831522 0x4044a38bb50dae 0xb640a5870b001e 0x19c0a5826300ce)) (q (w 0xb6400786d7038a 0x40664a884480cf 0x7140338691007a 0x17642eb86d705b2) (w 0xa8432d414b801e 0x52c36d835682cf 0x1a4437c8e170146 0x1b5c0e280671a96))) (q (q (w 0x402051c2d9001e 0x714033814b8d22 0x1b5c16c85d90bae 0x14ea051c0a3001e) (w 0x1b2c3b0853f08ea 0x1a4416583d51c2e 0xb64385800f1a96 0x1b5c00781c50296)) (q (w 0x175c2ec80a305b2 0x2441b780a380ce 0x2320a5c067007a 0x14ec122813f1b82) (w 0xf40488d2b1a96 0x160c0338c5b0d22 0x3c0a582d90146 0x255c3f981008297)))))) (q (q (q (q (q (w 0xb640e280670d22 0x52c05186d7001e 0x28e3848aa080cf 0x3c16c80670b9e) (w 0x19e15b82b4801f 0x2132080c00f1549 0x1912083c177020e 0x1b6c007847d007a)) (q (w 0x17b426081068297 0x2eec5098b9b0bd6 0x16742898a611402 0xf8c145892d020f) (w 0x1b6c0a585ad1606 0x176466f41018202 0x2d3a080c1010bae 0x28b4666414b81f6))) (q (q (w 0x8be2dc8c688423 0x191211bc03d08f9 0xb8c30e42458f26 0x3c12282d884c7) (w 0x8de36d8101046e 0x28b41088bf70901 0xdf45a942458756 0x23da152c2e30537)) (q (w 0xdc01542b58876 0x144c58642c58076 0x1c7407d84ca85b3 0x9fc13642f194de) (w 0x258407d80d285ff 0x1ce43a98861062a 0x2c2c33e84350e56 0x3ec5fe43338a26)))) (q (q (q (w 0x1ce44f1872505e2 0xd5e19188ba85e3 0x268c1b6c1d70431 0x7c3388a0686df) (w 0x9845ce401f8d22 0x5400f839e875b 0x11f415f8237002e 0x11f44ab810112c6)) (q (w 0x1db40f08332803f 0x5400b877d0066 0x313c289852f0026 0x382401783290766) (w 0x281c007887d07a6 0x546f587e707b6 0x8dc5038013002e 0xafe00f83db001e))) (q (q (w 0xafc2508d5f0cc1 0x11f4080801f0dfe 0x7c4ab806a803f 0x36e200fc47d046e) (w 0x19146d582bf8e16 0x3c080847d003e 0x1b6c32287af0db6 0x7e007801f046e)) (q (w 0x8de33c8c131715 0xcce09b81cd06c9 0x11f40808ad1003d 0x234433888d4803f) (w 0x4c24b84a68203 0x7a222c5830b02 0x1c24678401f8dae 0xa944714475803e))))) (q (q (q (q (w 0x366c00f85cf11a2 0x1b6c49642a591a2 0x1c1434f882c88ef 0x11dc00f85cf07b2) (w 0xb64466447b88ea 0x3c23d82d99202 0x11ee36d89270db6 0x11f600f85cf18c5)) (q (w 0x1ef224bc1ad07dd 0x127600b8013002a 0x132e336866f0e71 0xb4281869d0d85) (w 0x11f44228929003e 0x11dc23a86650db6 0xbfc1b8402d88f6 0x249a17fc39b1052))) (q (q (w 0xb62016c02d0db6 0x249c01686db001e 0x1b6c323402d8db6 0x2d40ba42d9807a) (w 0x2a41b0836303a2 0xed433c8a7313e6 0x2d619488cd06fa 0x237c05a82e31199)) (q (w 0xb642b6864d125a 0x24ea05ac01f0e1a 0xb6436d80b5054a 0x7c3868709005a) (w 0x5d609b8256816b 0x2d2152c0171319 0x211205ac02d12ae 0x3ac0ce44759ae2)))) (q (q (q (w 0xd1410b895b017a 0xb34141827d07f6 0x3c655840d0816 0x2e040dc84610db6) (w 0x35ba10bc01f0b9e 0xa0e36d84770d62 0xf7223dc81d0d89 0x1c1423d8b811a26)) (q (w 0xb6406089290d22 0xa0c00f85cf0db6 0x24a2060c02d016a 0x1a4423a42d98db6) (w 0x1b6c060846105b2 0x2d4141801f0b9e 0x7c2e78ad1005a 0xf403540b5805a))) (q (q (w 0x222a01ec0b5005a 0x27ac49c406b864e 0x30605a801f0e12 0x24fc47283b50535) (w 0x173c01e88d305c6 0x2032141c0b5003e 0x6245d78461042e 0x3c01e8d0b117a)) (q (w 0x173c01680c10db6 0x2b4414180b5003e 0x1b5c00f85cf005a 0x250c5018934801f) (w 0xad4483401f9276 0xf61e68a94805b 0x7e2d6800f003d 0x2d60bc81770629))))))) (q (q (q (q (q (q (w 0xbe2060c2030c5d 0x5e619d82e1018e 0x2a120c4c45b19a1 0x367a10bc0ff036a) (w 0x33ca141c94319aa 0x12142af8559085a 0x330427d845d0912 0x28e44a18283041e)) (q (w 0xd3c31c804f042e 0x116c6688a388507 0x18e459a82830f8a 0x93a141c34f009e) (w 0xfc6168a850802 0x24b214dc34f009e 0x3c64483fd1466 0x121412286dd085a))) (q (q (w 0x22454984fb0abe 0x100c2008013156a 0xe6c02782d3058e 0xd3c10b8305074a) (w 0x196c3c98cf0856b 0x3c04a82b10bba 0x2a4c2af86dd0432 0xe941cd82a9174e)) (q (w 0x40a16cc34f060a 0x1b1428884630036 0xc9e10c80950562 0x18b43eb84fb0911) (w 0x13c08c8327041e 0x1bd41e281008233 0x91427d84e50b5a 0x18b414187d70d8a)))) (q (q (q (w 0xe6c36d820f0c52 0x4641d381c7156a 0x7040da8305080a 0x28e418381f50452) (w 0x1b346784101869e 0x33c2122c3ab1912 0x1214270865b0d8a 0xaa43eb84fb048a)) (q (w 0x3c2ee8704848b 0x91404a82b10dba 0x2ad408c81c70202 0x7040da83f5080a) (w 0xe941cd8a39009e 0x8a40fa8305074e 0x862080c34f060e 0xc1c0fa82d90122))) (q (q (w 0x2b9c2424119869e 0x1f5c20784fb0e2e 0x334414d821707c2 0x1b6c10786290c5a) (w 0x2e9c549855f0232 0x28e402782290202 0xc1c0fa83050736 0x1a8c6784101869e)) (q (w 0xfa08cc45d0c5e 0x46400680ff0312 0xb4c18381f51472 0x93c2008121058e) (w 0xd3c182804f0202 0x11440158a828233 0x3bc07f803f19a2 0xad45468030807f))))) (q (q (q (q (w 0xfc00681030036 0xfcc20180890232 0x28e418381f505a6 0x93c2008121058e) (w 0x13c1a783050202 0x100c55a81190dba 0x13c1828101049e 0x333c0394031869e)) (q (w 0x6ec25d803f9956 0x13c5498489090e 0x1fec2034101869e 0x25404882c7049e) (w 0x46410c824e8233 0x28cc2c589168233 0x246c5b2892e8313 0x15642af80ef1202))) (q (q (w 0x85e08b8030838f 0x245a10cca330dd5 0x86610c89231486 0x3c2ac855f01de) (w 0xd3c1828379038e 0x18e410b4117822e 0xb1c1274117822e 0x1ff403941c7841e)) (q (w 0x121c25d82179956 0x2a4c22d80e10912 0x3fc0cb81b50116 0xd3c0278b35022e) (w 0x35c08142458c72 0x3422e81010207 0x13c31c81c7048a 0x462006c117069e)))) (q (q (q (w 0x11046558073059a 0x40c0184101817a 0xdcc4038cf08207 0x121c18084290e96) (w 0x65c05e8101049a 0x384006804f0322 0xd3c08181b51526 0x744fd4101822e)) (q (w 0x24c0da80890202 0x3408b804f0206 0x2261bc8218803b 0x40648f86711245) (w 0xeac6e8808919d5 0x624297408981de 0x290c47e41038a26 0x374408081030233))) (q (q (w 0x2242418a2d0313 0x66431f80ef153a 0x622044c197042e 0x11042418505096e) (w 0x18fc0778089017a 0x2260cb8217018a 0x224228802b1201 0x3fc0da8a9301c2)) (q (w 0x45c077834f009e 0x1b72044c01d001a 0x2a2c2f940bd801e 0x114448b8a33005e) (w 0x464080802b1486 0x67c0e0802f8202 0xd3c027808918b2 0x2f431f811701de)))))) (q (q (q (q (q (w 0x314c006801d0c82 0x761238072801b 0x384044c1bb1525 0xa8c36e40ff869e) (w 0x3c2f04117801e 0x62622c81198bba 0x6460fa8cc70029 0x6d402789d50231)) (q (w 0x242210bc00d0fc6 0x86608185ed1466 0x18e432080bd0202 0x16b410b8aef0c7e) (w 0x49c07280c513aa 0x1f8c0cf804f069e 0x151c1c44217801a 0x40410c810311fa))) (q (q (w 0x86631f802f805e 0x12240eb84590081 0xb4c280824f1346 0x864017834f009e) (w 0x35c07280c513aa 0x67c027834f024e 0x268a0ebc00d0fc6 0x1cc122c1f9059a)) (q (w 0x18e422e848909f6 0x45a123c0ff009e 0x27541a7812701ca 0x75c123800d009e) (w 0x1cc283802e83af 0x31461e824d03f2 0x116c2148581033e 0x75c0da81910086)))) (q (q (q (w 0x275407f80e5042e 0x13c1a7812701ae 0x160410c800d0fc6 0x3144ea80430852) (w 0x75c0c8819f01ca 0x35c10b87e3036a 0x34027834f024e 0x12ec3728072805f)) (q (w 0x86461e84870a22 0x71c00b89ec8323 0xd3c09380e50c72 0x343f181b5009e) (w 0x64210bc02f03ae 0x75c0178217022e 0x1f8c06280e5033e 0x13c09389d501fe))) (q (q (w 0x102017c00d069e 0x141c4a784850882 0x1cc1a7804f05a6 0x3fe1a7804f0dca) (w 0xd3c027836f049d 0x15642af8de4822f 0x6ec5424127805e 0x646006834f01c2)) (q (w 0x28cc2f685af121d 0x245c2c589cc8377 0x4040dd81d79212 0x67c018863f017a) (w 0xd3c09380c5150a 0x158c2ac855f001a 0x18e41224101805e 0x84421541278202))))) (q (q (q (q (w 0x40431c85590abe 0x2cd4217802f009e 0x4041a7804f0c72 0x6ee220842e805f) (w 0x6ec017845b085d 0xd3c0278639166a 0x64409380730202 0xbc06b8030805f)) (q (w 0x1b1a017c1010c72 0x30b2018c5070d32 0x48406b80ff08b6 0x268c01887d7036a) (w 0x1cc01782d319aa 0x18e40e38b35024e 0x13c00681910202 0x8340ff400d869e))) (q (q (w 0xb4c1a78cd51346 0x28aa017c04f001a 0xecc32d8c0d176e 0x17f2018c4850d6e) (w 0x3234018862b08de 0x1c542ac812101da 0x10445b4819707ae 0x1b413f82870456)) (q (w 0x268c3eb81b5005e 0x71c00682d319aa 0x14c2017c04f069e 0x462018c90b1b9e) (w 0x11cc02a40ed8332 0x248c2c5890881ff 0x192080ca33122e 0x177c4a140658ce6)))) (q (q (q (w 0x326a093c8e91182 0x64637584ab02aa 0x6ee6088a1706e5 0x71e473859311b1) (w 0x236a0ffc5131511 0x10ec47c4211877e 0x8660f28531042f 0x8ae48b86671221)) (q (w 0x9165b0844b1b49 0xdd41b881930395 0x373c00781fe8397 0x250c67d89be848f) (w 0x804465424d91ce 0x14ea13fc8dd1106 0x66409442838aa6 0xa8e26384908537))) (q (q (w 0x240578caf17d2 0xad6058861c8563 0x34c1778c2f0da9 0x278c3958753056a) (w 0x14b413d815f0966 0x21ca15ac51503d2 0x383a166c857001e 0x15746de42d98042)) (q (w 0x2bbc30342ef8e26 0x7042274301987a 0x3342974327866e 0x242c2ce894286df) (w 0xdb61b68250874f 0x2f345bc8b9514dd 0x2af433e84ed14c2 0x1df43b680331382)))))))) (q (q (q (q (q (q (q (w 0x16dc0098015002e 0x34c44fe8997053e 0x18bc31986350f66 0x10c3eb89fd0d02) (w 0x21140098017002a 0x1b52152c671054a 0x52a1eec51d0c32 0xd1c373414b8a86)) (q (w 0xfce19b87131746 0xfd62ae863b1839 0xae21fec6d91089 0x16d215cc5150876) (w 0x2d1c40c84018c6a 0x5c00980430fae 0x10164228a07002a 0x10a6169863f150d))) (q (q (w 0x10be285863f0911 0x17b21c9c58d0725 0x1a2225cb55109a 0x46c67f444f866a) (w 0x152420e84908237 0x116628d85c10eae 0x53403683a31551 0x540098b6f055a)) (q (w 0x118628a861c855b 0x118e0f385230da9 0xbd40af827b0731 0xbb41d4439985f2) (w 0xff44068a07080a 0x8dc6ef87fe8753 0x25845378c9d0fd6 0x193419682e3157e)))) (q (q (q (w 0x1e5c1d48b6f088a 0x16dc2e085cb1bd6 0x1bcc4cd86f50b5a 0x34c43be876d0066) (w 0xff44068a07080a 0x5c00980150f3a 0x4c3ce83c50753 0x1962222c017002a)) (q (w 0x11be1308b9d0afe 0x1bc07b88350fd5 0x11bc42c814d0346 0x11be0098b6f04c2) (w 0x14dc3258d390b01 0x62c17f84a719ea 0x9b40a0807104fa 0xdc46f5846f055a))) (q (q (w 0x281c20282a512a6 0x2104222839b07fa 0x1f5c3178b6f0766 0x5400b80130086) (w 0xeb440c4043908a 0x16b41b887650f2e 0xecc02186810de2 0x5c50380150026)) (q (w 0x21042228b6f0736 0x9b63338a068087 0x1e5c136839f0939 0x1bd434085ad0176) (w 0x5c00980430de6 0x297a021c445002a 0xcc37784cf0296 0x54009877d0eda))))) (q (q (q (q (w 0xb6c55f803d002e 0x20342028d310672 0x29fc06a414b87fa 0x1d4461784cd167a) (w 0x278c39c8b7d1296 0x7b455782f912ba 0x2afc0a5867b0cfa 0x1db4019803d05b6)) (q (w 0x5400b80130efa 0x20340218339140e 0x10e2028d3107fa 0x4c3b2828f0f2d) (w 0x11144208017002a 0x1bc42d686f30766 0x10e50388190086 0x9b424e83df0235))) (q (q (w 0x2dbc2d685c10f2e 0xefc03486f50752 0x281c02183e3067a 0x4c3be876d0066) (w 0xff44068015002e 0x338437684051a62 0x56073853a8027 0x1b9a00bc51b0aed)) (q (w 0x2642019c3470e26 0xa7c37a4043869e 0xe4031411b8de2 0x1054298414b806e) (w 0x236a136c7210a2e 0x2c72147c8e9001e 0x1c2a082f502be 0x13c21742a583ce)))) (q (q (q (w 0x150c59242ad8abe 0x39c03942ff948a 0xea65218924873f 0x245a1d6c27d05ad) (w 0x142c2b443fd8b82 0x4a202c60d0c16 0x245220ac69b0d32 0x2462217c9070b26)) (q (w 0x93a222c90b0b26 0x18f42ad805306da 0x7042af87e286db 0x11ce6308c6e88df) (w 0x11d665083d10819 0x11f631a868f0d89 0x3014209859705e1 0x146c16d89df0cfa))) (q (q (w 0x31844608919094a 0x12dc039814f184e 0x20dc3fa86590d86 0x5cc049868f10e6) (w 0x48444744139286 0x18c06280ef01ee 0x235a093c8c1024e 0xca44a18aed0826)) (q (w 0x8a44a082b711d2 0xb4c16786350462 0x1424361441388fa 0x100423986588907) (w 0x1a3c31a84830826 0x4a209c47d059e 0x11f416484130342 0x277a209c6350d1e)))))) (q (q (q (q (q (w 0x2304645890b0b26 0x8a409e8c270376 0x127c20080410462 0x1a3c56b865918de) (w 0xf7c037894311d2 0xb240098ac51232 0x121657688d688fb 0x23a4194894308fa)) (q (w 0x1214474447d856e 0x1002243c2b7090b 0x164c485447388e6 0xb6c1c689df13ea) (w 0x31844608919084e 0x11cc1188229184e 0x11f404984870cb2 0xca44a1868f00de))) (q (q (w 0x242a239c2cf11d2 0xc1c06280df03ca 0x23a41948943024e 0x305c2a641278406) (w 0x117c28d848b0abe 0x49c020430788a2 0x8a411986590932 0x2464039820d0462)) (q (w 0xb3c347847319b6 0x15340278c168083 0x126428d845f060e 0x100422886590972) (w 0x1cc31a80930082 0x1a3c2398cdb1232 0x2b240094041859e 0x1a3c23980730082)))) (q (q (q (w 0x10f2020c2c9059e 0x3340588a0b05ca 0x14bc447867d08c2 0x4c48581b70b26) (w 0x12e424a851b0a6e 0x1bc66d89190cb2 0x1a3c43988370fea 0x235a093c2c9059e)) (q (w 0x223c07b809906e6 0x6f40b6816507be 0x181409380730366 0x1b0416782c90082) (w 0x1c5447483291286 0x26634786c68083 0x250420980410c6a 0x242c1b58bc2824f))) (q (q (w 0x2464213853702cb 0x4c12d807282db 0x316c6ca85831a76 0x196c32c816d0fe6) (w 0x17ec30085030a16 0x104c4a1868f024e 0x49c28486c6824f 0x1a3c4a084130082)) (q (w 0x12dc32c40418c6a 0x5b634786c7024f 0x33541258343012d 0x134c286865b08e2) (w 0x18d4363816d0802 0x235a0d9c2d30d1e 0xecc17189191aaa 0x3dc18c83170752))))) (q (q (q (q (w 0x2e44017888f065e 0x5b44a0865909a2 0xb4c34786350d8e 0x6ce02081b30406) (w 0x1c6a114c36b19e5 0x2a120d9c0410366 0x2304447834901c2 0xfa41f7838d0352)) (q (w 0x8c61d98197031a 0x20f429c8dd3084d 0x784447890b0ab2 0x5bc1f888c10352) (w 0x8c41b983790746 0x13445d080130272 0x104492865b0cb2 0xca416482b70d86))) (q (q (w 0x250c4a08c3911d2 0x6cc36282cf00e6 0x1214093868f0c6a 0x23a415b83291286) (w 0x250461c86c30d8a 0x1060d986350d1e 0x4a093c5c11489 0x3632046c08f011a)) (q (w 0x23e1a18ae31956 0x6ce05d88210a99 0x68a0f0c75d035d 0x22c046423181ee) (w 0x18d416982488117 0xb2628d8b0c811b 0x4a183c32f1111 0xf441b8431787a2)))) (q (q (q (w 0xea6632893c8747 0x104e22d84430901 0xdd20fec71503f9 0x258c045445f84d2) (w 0x16f423f446198b6 0x11ce650837288e3 0x4a06ec0dd0115 0x1c921edc3db07b2)) (q (w 0x31dc478447d980a 0xdc40c983de88ff 0x31845d4419386ea 0x1a4c34a80128903) (w 0x174c2ea8012890b 0x36e06d808a890f 0x2c042db800f1181 0x12960978362893b))) (q (q (w 0x1842253c4dd084d 0x228225bc1c10abe 0xf5420744bb8cce 0x1c5420844c78596) (w 0x170448744d18382 0x137622880c089a7 0x242a061c0c30115 0x265c48644e5980e)) (q (w 0x141e36c8d1489f7 0x14461418e051901 0x145e45683bf1181 0x24ba29ac3211105) (w 0x1c4461c45398d06 0xd2c28845478c7a 0x1c3c37382ab06aa 0x141c31e82ab0aa6))))))) (w 0x6ab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,15089733908562725355524),(6,905329640121639065),(7,2089179),(8,8523096095),(9,13825851550),(10,118761551470749),(11,51683221266458),(14,61662338058802992224895112),(15,1080992568396439676),(16,15772377283),(17,3758301189),(21,5704826902),(22,1117009269243183173),(23,596757225156414555084433989785),(24,1144030862040924180),(25,9187523507530461880501),(30,69827108970527),(31,61662338072320388378099860),(32,76775940216086230847529086),(33,77380144655278988214927513),(36,145138219417609),(37,145140366901257),(38,954869236425367636),(40,11275534473),(41,13423018121),(42,13423149193),(46,136904634491092),(48,15089778950057228369924),(49,30789882658838),(50,1747458779705901060),(51,8781505959233354866731),(52,2576175524320915706143607032430596),(53,1116976278525190201),(57,13691617436),(65,14942214005766452543494),(66,61029204221977),(67,752701396206807393104721936416),(68,534850852614991881575043637396),(69,13020446866),(70,72846303896839356083912868),(71,959378883769442473),(75,12080996517),(76,8892389116999288619184),(81,9408924968812025651401),(82,56826302738908812119932965),(83,11476992165),(84,562985691710423069),(90,30789681291295),(93,8523571262),(94,16644882651),(96,1071984270166769703),(97,873787398487720084),(101,4611938249145994944537),(105,10182836931263069331474),(106,10182981046451145187346),(109,873797844385112213),(110,959373384130732181),(116,98967321247761),(117,116558635663509),(118,123160269275287),(120,46732801286169),(121,9187564043775398912153),(127,128106460676233),(128,123159933780061),(129,8265123246295388692500),(131,4612122919273994125358),(135,30788473266196),(139,574473698879504697858763071641),(140,123160269275294),(141,8523595823),(147,8523571259),(149,9187437914945064476808),(153,15121510078609214046209153087049875460),(162,986394981894971547),(165,3758530567),(168,1270046982970499095),(178,9371900862525074284635),(179,130857655738543),(180,9445602264933326889115),(182,8892389116999288594608),(186,3323194890705046176260710890452920916756365330),(188,544964694386090003),(189,172884213307468836678417861077559169564676),(190,1270064574820999191),(193,51682549948447),(196,8265145758253057597598),(197,15638159557),(200,2535529004093407875217087199838212),(201,9371810783939551150250),(208,9445818464106941522127),(209,8523571222),(213,10625612834976808796184),(214,10625756950164884652056),(215,10625756967207516225564),(217,8043465033105216684094),(221,7084405511050086269077),(225,105563922063512),(226,1117025214377189577),(227,954868680360681536),(228,554655173086694864564186710164),(229,9372022455321128034474),(234,163833876693035),(235,981901275321606176),(236,102266259726501),(240,14315105781949426548764),(241,8389238844),(242,68725584338964),(244,68725584339004),(245,1121528813467279513),(248,4899495972),(253,94569275629730),(254,8892344075503913148573),(255,14631469139),(256,4362559513),(260,1324083581899038754),(261,574474001110883039772300050585),(264,981890280406597695),(265,7010609527555590783143),(266,9445746396066469241033),(267,109959484973125),(268,900769958958088212),(270,5192893617573409751573961408782527),(271,6577365011),(275,752701396169895883961522225160),(276,9371954912322638561405),(277,15705260122),(279,6510231583),(280,8523571225),(282,9445854468161928601775),(283,117270416697590948431003652),(284,15704490083),(285,77380144655277889911382176),(287,616564265748172723577484288193),(290,139650863153215),(291,14228111443),(294,139653010686076),(299,737844302162181460226912567322),(300,999919526350282923),(302,9445818464106941374665),(305,50583239802939),(306,1058459173606678686),(310,973046563171566498791085359108),(311,1053965472334954589),(314,2039934),(319,1008911882130751584),(320,8781708630563980001436),(321,136904298897556),(324,596759038692835022658696921263),(326,770200752592740402),(327,105561572720704),(328,571987942156083236),(330,1121528811856863385),(331,126454038511698),(333,67405584265705722054123656),(337,12175328522440708546626),(338,13958435557536798704387263746931818500),(340,102266125508775),(341,16711901396),(342,8892344063958369771673),(343,105561640108095),(344,6693504686254801415542853827993619),(346,2535529008929885763787269200723972),(348,68725584339017),(349,572019280452116521),(351,9408924974309583626430),(352,11216124835161333678124),(353,1058472919582498986),(354,696327),(356,7181393979),(358,8456454161),(362,864788446912544936),(363,1080961229026328744),(364,76775460501642977702330494),(372,5719862356479637961961729977188370),(375,1121520015763841193),(376,914434009946566418066521127126900178807734276),(377,68725584134173),(383,69824558882872),(384,633895426298168051824252756104),(387,1080947481573720121),(393,572025878663094352),(395,927847638929727662),(398,98967321321529),(403,1121520017173127321),(409,46857112416853251385123362696354562066),(411,1121523865665151129),(426,1121524965176991913),(427,1080962874736508985),(428,1071985917353828522),(437,1144030867007455301),(438,41377109999037996752905982617736036521),(439,414377900465430553),(447,1080956278068961333),(450,562984042241605677),(452,6510305350),(457,563003285842599981),(459,1541621604640814286542195166150660),(460,20604575556269930076148371261491380228),(462,58337681405927365620785305),(463,959378882964062357),(464,8892389092256921264297),(465,869298094726267039),(467,1144030862041161821),(468,1144046259230605422),(469,14228742341),(470,1080961229026320552),(471,633883637795511625313502363804),(472,475423382946119661184352665620),(475,6174711858),(477,34088618868761),(478,69826572542043),(483,69826572148783),(493,140201558532283),(494,7181197362),(498,572025878663045185),(505,75264192573689543724851349),(506,9187564039926101622920),(509,869294245764432020),(510,119855291269215),(512,8892389116447317893286),(514,633900262407274883261364699288),(521,70126220906305177406480579),(522,132507192058014),(525,45084607799346),(527,1468227909583437895),(530,116561924382917),(531,119860593516741),(532,8892402623947866644649),(533,1040442578087477443),(535,9150566961835326505053),(537,129208119943343),(539,68723839246372),(542,1724175665335251888982071854546948),(543,11953868503918762827842),(546,9371927890719908274269),(548,112163609419970),(549,21103462059577628735272111629614120966),(550,1393949039853733143900089053615494075552759812),(551,2576175541245987888234455499849732),(555,1468216364308684866),(556,3679795838814065491658518570914565929669099526),(559,1058449279075770522),(560,1058467972921122978),(561,982954013232718636370347737092),(567,8301940162808614428822),(568,172884213875423353045034717900634402635780),(569,918840439607877786),(570,77378779596215884910428319),(571,2089084),(572,9150449850652828827709),(573,9445818464107142906029),(574,119988913160046747628650500),(575,126457259720789),(576,1058469622188441759),(577,9445818464106941522125),(578,132507192090782),(579,140202833862830),(587,5841571669986556092340422500909080),(590,98962556837940),(594,3357586677581344030749),(595,131406270914757),(598,69824491937865),(599,1121528812863496361),(603,9445746390018148540569),(605,128654135762984),(609,831929559901820997195992203296),(610,8523489359),(611,77380661380287484470354080),(613,14610384315157137457156),(616,72846082535912671599263897),(617,126458467967071),(618,105564391546937),(622,1071984270165729319),(626,1144030866067587135),(628,170157302256692429612278710131862196502532),(629,2292152470062705267505270049783812),(630,563003286044123209),(632,18777313066954025957681440975088705540),(634,12396644407632502292552),(635,960675323987496034489292357664),(636,970578844264804520998457376792),(637,1008926171821981758),(643,16712073450),(646,1008921229322191048),(647,1080978823360118984),(651,1144019870548484148),(652,9187564039926101582008),(657,14647124667723489001476),(660,46734814511125),(666,1008889885857620021),(668,1144046262452797537),(672,30789882634260),(674,45634497740838),(675,1121528814339891369),(690,1008922877649477716),(712,409874300838453321),(717,123709756498079),(749,139653010940122),(755,29319956425899265936031800),(756,66524480446500),(763,954862088324022309),(767,8892402623949342900385),(769,9445818464106941259951),(782,50583239802930),(787,1144050657679835199),(801,126456723136575),(808,4685954913971242229810),(810,90069069184355891866329122),(814,14352008269599585910788),(831,307042983576775559181114671108),(848,140203505017002),(853,112161730027669),(861,92362533806097),(863,1085495065357181009),(881,569490804491656017881661161500),(882,72846340749793457857699976),(891,69825498669115),(893,1153061708313116735),(894,1080969473886650427),(897,9445746397715535241369),(899,69825297129503),(910,14351864145614343290884),(911,53880633597987),(912,14499438098204019703812),(913,1769969080590188548),(914,14647012050793696116740),(915,14794586003383372529668),(916,14942159955973048942596),(917,14794631044877875544068),(918,15089787958356128956422),(921,3252489),(922,21104030009141027007087100420042047492),(923,98959805005829),(924,14610163604140780027908),(925,14794640053176776130566),(926,14942204997467551956996),(927,3186987),(929,981901275522916436),(930,14610172612439680614406),(931,103366442524693),(932,314474553079723567647203311620),(933,72844901930781155104465056),(935,12212095882857438904326),(936,3252501),(938,3186971),(939,127961291594075644193300841144209903845382),(946,8523726939),(947,3252519),(949,3219805),(952,113812339941562),(954,68009936495060139323367560),(957,117572721930475793989894150),(959,69516112662215539636289564),(961,3187015),(963,3252551),(965,3187019),(966,69825498456095),(975,436899197338927177),(976,3187055),(978,9150593983987880329397),(982,129205234262191),(988,69822948245542),(989,932356736383549611),(992,544968543817842708),(998,69822948245529),(1001,614091105568215146606508966081),(1005,128655746375744),(1007,6308798531),(1015,6510305305),(1017,1071985918830403743),(1019,132506923262127),(1021,113262516822174),(1022,58337681405931763935813792),(1025,1058466322244468931),(1027,129206173778085),(1029,71032472549158379721228440),(1034,562982392772861993),(1040,119856968712215),(1042,8043739782374401204373),(1046,16108044413),(1048,105565599555678),(1052,139653681234045),(1060,382836758209175577),(1062,193137990638882247014594314246),(1064,4612068856835065946137),(1066,1008898684031033397),(1068,981897980142665818),(1070,15772237999),(1074,14966317115),(1078,69823350849561),(1080,131405465313438),(1082,959372836119945369),(1188,130857655902403),(1189,14462598659850004201478),(1190,50583239565337),(1191,72845197051658138817970329),(1192,8523726907),(1193,869299194237984922),(1196,8523571265),(1197,129207314702506),(1198,14499483139698522718212),(1199,1582216129875072045039775274549252),(1202,986391685037809818),(1203,6936804533558204604467),(1204,972894624077348885),(1206,69825498406943),(1207,53881774612516),(1208,54429852565557),(1209,562982392772861988),(1210,6107602949),(1211,5570592804),(1212,30789882757125),(1213,102258339913733),(1214,68725987041340),(1215,77380144655277889508679840),(1216,69825498669118),(1217,1148524020402397338),(1218,14966317118),(1219,118761551667395),(1220,68725651284027),(1221,98966248038457),(1223,696325),(1225,8523751503),(1226,8523497551),(1227,8523620414),(1228,136352328220729),(1229,8523472958),(1230,1144036913785069742),(1231,118761551667401),(1232,69825498570784),(1233,70125113998057619821199513),(1234,572010485164761120),(1235,1736709),(1236,810731504132890662),(1237,30789882642452),(1238,104466155257917),(1239,4464494909193460293657),(1240,53332488708122),(1241,508960090515644448),(1242,562984042241630234),(1243,12818833505),(1244,869297544769216676),(1245,77380144655278989020307616),(1246,8120606725),(1247,8523595841),(1248,8523620417),(1249,983045),(1250,8523726913),(1251,4095469952427918483488),(1252,15704498181),(1253,8523620411),(1254,53332488708128),(1255,918838790139060378),(1256,50583239729188),(1257,8892344075503443386521),(1259,2693476858882863341588),(1260,116559507513384),(1261,277332120402480537225142599686),(1262,131957368897661),(1263,68725651284021),(1264,837759151493054619),(1265,14315015698961427202052),(1266,544971292999589924),(1267,46733808017433),(1268,16107503656),(1271,69823350775843),(1272,30788473266184),(1274,7859195713916340969522),(1275,1751945887061426180),(1276,959370086870974617),(1278,8523726945),(1279,69826572542049),(1280,6174711828),(1282,6577365042),(1284,12818833502),(1285,6174711876),(1287,50583239802953),(1288,6308904985),(1289,6308929558),(1290,252230719546662932),(1292,270246767524913172),(1293,14966317121),(1294,1071985917622288581),(1295,6577340469),(1297,74960485181075215703277716),(1298,270246767524986921),(1299,508960090515800137),(1300,9445881516149381390512),(1301,17047568510),(1302,131956429430987),(1303,32989107363876),(1304,68725651234869),(1306,9372026982563074236618),(1307,563003284097818649),(1308,918840439003750548),(1309,6308978713),(1311,131953878605882),(1312,98967321804837),(1313,6510305302),(1314,8523595835),(1315,837768498012176421),(1316,12483723315),(1317,58829375422499),(1318,69826370871355),(1320,15772237935),(1321,9187564039926101622980),(1322,981901275388715101),(1323,12818833518),(1324,46734613487686),(1326,1058415735782989877),(1327,66524614664214),(1328,68725987065885),(1330,69825297268767),(1331,427885949964443656),(1332,270248416993779748),(1333,8892344072204908503200),(1335,14351918195407746891782),(1336,15705358435),(1338,35738087784486),(1339,8634085149373720117373),(1340,14462819345029113585670),(1341,8523333663),(1342,1040415),(1343,6308806681),(1344,69823015378970),(1345,16107864148),(1347,72846562326919315621159088),(1352,123156108107928),(1355,1058450378654703791),(1356,1058450378654703779),(1357,69826371133531),(1358,8302034751047589240992),(1359,1071984270166507591),(1360,9445818456959444754633),(1361,8523571270),(1363,21103766325432849949307763448952782854),(1366,16711843924),(1367,562980743303954461),(1368,418867204697006109),(1371,562980743304069149),(1372,35738289111085),(1373,4611938249146934468633),(1374,8523620383),(1375,61026653847599),(1376,68725651185693),(1377,68725986730013),(1378,129208120205519),(1379,91813382127666),(1380,130857655984333),(1381,1153054011328946352),(1382,130857656082639),(1383,633900261816965556605950689473),(1385,1121502422638174372),(1386,69826572542014),(1387,130857655820451),(1389,131403384914083),(1391,4464440855001540362265),(1392,92369178271801),(1394,139651869827258),(1396,7121289988698977624212),(1397,4611978786491987329072),(1398,562985691509096496),(1399,8560293671679284551816),(1400,9150593986731625611357),(1401,34088820342822),(1402,139653010899039),(1403,98967321780281),(1405,1148550410090848431),(1406,17114546266),(1407,1008926177526276180),(1409,17114595424),(1410,17114234932),(1411,17114792056),(1412,50583239802957),(1414,7181320251),(1415,1541621599501957116888347532460036),(1416,1004412131129745566),(1417,8892402627797767954601),(1418,6510329873),(1419,109958746873863),(1420,53881573171235),(1421,2039932),(1423,846777897163325477),(1424,6577414194),(1425,21103076649220553042591711637287256068),(1426,69822948245526),(1429,53332421550100),(1430,13624737991),(1431,114905475432540),(1432,69822746869791),(1433,58829979541554),(1434,70126220762172394527023240),(1435,69825297080351),(1436,69825297129531),(1437,14351949740946371952644),(1438,3615944675205281366052),(1439,16712073328),(1440,97314363261008),(1442,1144037462735388731),(1444,360330306286592025),(1445,5503336485),(1446,837761897788293177),(1447,1663350721258835474842090330963972),(1448,130857655705763),(1450,69825498677327),(1451,50583239565331),(1452,8670956115124821655739),(1453,136355146301539),(1454,30789077336081),(1455,46734747705364),(1457,1008911882130546798),(1459,9372026982009962094644),(1461,7449755727),(1462,14315236392935354400772),(1464,53332488478751),(1465,6308454419),(1466,14757827639718455787548),(1468,11602063174931137406660293283271579478954893950980),(1469,864788446912536744),(1471,562984042241630250),(1473,1947341606001797778061369811271684),(1474,53331616145416),(1475,17613853160288775911932482322849480708),(1476,2693476858882863341590),(1478,873787398823288983),(1479,38386826277023841251713074),(1481,2576175533993503016814243766910980),(1482,4685972937716472815641),(1483,6510313489),(1484,15973834795),(1485,671751),(1487,1121499673456353443),(1488,123159329726664),(1489,98966449619093),(1490,15973834827),(1492,14698496159),(1493,3579091738697908314141),(1494,6693457640906494178224127781388314),(1496,508960090515644445),(1497,1116991671687913513),(1498,117111143178397),(1500,16644915320),(1501,6308929606),(1502,12027849146543121170498),(1503,68723436593193),(1504,6308831299),(1505,68725584339012),(1506,563016477834649641),(1507,8191340774156578226328),(1508,130857655926981),(1509,13624737989),(1511,68725181472797),(1512,68725986779165),(1515,8892344068356080902325),(1516,698225990808482368784529850389),(1518,12027646474113857896470),(1519,1342130966160039973),(1520,737844302235972945069583220773),(1521,77379554359468630784540825),(1522,9445818464105330647213),(1523,14497259541),(1524,423388948615307290),(1525,954862085169905721),(1526,8892344072205176938656),(1527,7181393970),(1528,69826371084367),(1529,13422329873),(1530,9445818447612186329257),(1532,270246767524782099),(1533,4899495958),(1534,30789681405974),(1535,14647097638430284234756),(1536,9150639001840063955004),(1538,5503361059),(1540,77379554463061318086918296),(1541,445889352217042980),(1543,900818889641361465),(1546,17047691390),(1548,9445854494552757969056),(1549,126457663250629),(1551,103366643630143),(1552,75264524574546076341141640),(1553,112162871140533),(1554,959370087072440473),(1555,918837140670292132),(1556,6308929561),(1557,68725986992188),(1559,1751954682080706564),(1560,28110661563311823107014692),(1561,445903097857089556),(1562,129206173786275),(1563,75263934175139728844816520),(1564,9445818464106941259945),(1565,130857655820463),(1566,70126184012814281074090120),(1567,69822746869807),(1569,574473998380472121307271938070),(1570,71939609532131683140452521),(1571,306275564543836180),(1572,69826371133519),(1573,69826572460111),(1574,5704753181),(1575,382841706615603229),(1576,292768064398032925),(1577,117111478722713),(1578,4464494904794943995929),(1579,869299194237984938),(1580,7969822190145497145480),(1582,81919321194564),(1583,4685765762786892644383),(1587,32439351427094),(1589,118781573972104285016686596),(1590,136352327213109),(1592,8523726895),(1593,8523751471),(1594,69823350874137),(1595,6174711881),(1596,8781708576681399902290),(1597,544971293200793622),(1598,16711581748),(1600,136904298897604),(1601,9372026955621683495024),(1602,68725181423645),(1603,68725181521949),(1604,1058456975590129826),(1605,1013427027838517396),(1608,1144046259633258559),(1609,103915929772194),(1611,139652607475774),(1612,1085494517682479270),(1613,188186231035255650211596468228),(1614,314470623812424791535372075014),(1615,74961259993876903796998308),(1616,112163139592379),(1617,1085491219281576092),(1618,139653413601466),(1619,69826572410959),(1620,105563317805113),(1621,112163139592373),(1624,15052921508301967499330),(1625,8892402627796626956457),(1626,56826302738952798155849876),(1627,123709353566356),(1628,1080961229026295973),(1629,4464440851152175808532),(1630,1008911882130546746),(1631,9408924972110560370878),(1632,1144027566728003710),(1634,88517196365904),(1636,752705326396335277715820445721),(1637,14351828114618972332050),(1641,128657558904986),(1642,72846303896839356083912840),(1643,112712626946228),(1644,126458467688533),(1645,1071985918628692124),(1646,1582216134408617655570929517903876),(1649,15704490097),(1650,16108044412),(1652,8389304349),(1654,9371702626621201907734),(1655,1144050659827318879),(1656,1966314),(1659,1144046261780742239),(1660,126458870620255),(1661,139653010128991),(1662,1144037463540842554),(1663,8670956115124821647541),(1664,38388006751546017595834372),(1665,172884213550899841883573532533079089922052),(1666,9445854489604955480217),(1667,116560715472954),(1668,131955623329875),(1670,8892402623948336406704),(1671,1144019870951866494),(1672,1053947874444812351),(1673,15772147887),(1677,959372836052836505),(1678,72846082585455016682102953),(1679,128658296160306),(1680,139646298996798),(1682,6044420523312590522178867751460883),(1683,756672911481724981),(1684,562982392571445274),(1687,1144013269855313977),(1690,130857655820461),(1691,846776247090618516),(1692,8892402623949343236272),(1694,35738289111057),(1695,954865385785245754),(1696,1144046262451945597),(1697,10201006085),(1698,74960263815616336570581018),(1699,918840439003709588),(1700,123153825914897),(1703,1144030863786229854),(1704,72846451614928575923609761),(1705,46734747664413),(1706,8670956115125022998715),(1707,1416267475414784710069598859733495475620331524),(1708,102264782405655),(1709,14228095059),(1710,9371954898027645567102),(1712,414377900465627165),(1713,8670956114575267176635),(1714,8670956109077507694755),(1715,71939388288306286689861830),(1716,1121502422705283220),(1718,8892389109849510027427),(1719,16108011645),(1721,1008911878170869854),(1722,864793391560359999),(1723,122060489162949),(1724,128655343722554),(1725,53882445512727),(1726,69825565515832),(1728,102263105224767),(1729,15705358461),(1730,1917158),(1731,130857656082627),(1732,8892371098750944813231),(1733,120410080755861),(1735,116560312819764),(1736,1144019870951866462),(1737,8670816488142069375139),(1738,1071985917756203166),(1739,132506923622602),(1740,72846082535912671397879968),(1743,139654083887229),(1745,8892344072204908503199),(1748,633893007081312119729128022171),(1749,1966310),(1751,126456320483422),(1752,1080966173674045534),(1753,15033155601),(1755,9187491964736991600776),(1757,864793395117137981),(1758,9445854480807251943593),(1760,1085496717510729886),(1761,129207717552335),(1762,76775645059171102991540426),(1763,9371810779537410564153),(1764,1008908579635978298),(1766,123709353599129),(1770,1008922877246545978),(1771,6577365045),(1772,103366241058837),(1774,3136315825087020687397),(1775,123709353795737),(1777,116561654915089),(1778,126458871316500),(1779,77378779596215884910551200),(1782,103366643802266),(1783,9445818464105330499755),(1784,1058448727709048926),(1785,10182981076687983411221),(1787,1884273),(1788,1058448727910678691),(1789,2515256503451195987853398637674500),(1790,441390150434840597),(1792,126458804043903),(1795,69825498677279),(1797,136904634532032),(1800,14647012060140618694660),(1801,1053965472335110204),(1802,128654941069364),(1804,77380144830929270830629032),(1806,579387977797812130688010534940),(1808,70125077064037075755761816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac3f482b50205 0x24ec48f858d10ce 0x102a081c9051226 0x204346451187a6) (w 0x3bc0d1454980fe 0x15a619280688ac7 0x257a2bfc0bb1225 0x32e420845b58262)) (q (w 0x10461cd89b9046a 0x4aa2dcc2db1641 0x3c489412b80aa 0x36dc14d83268b9f) (w 0x17b214dc3530382 0x41a193c15b02c6 0x1e0c22b41078236 0x1f7c0d584c10eba))) (q (q (w 0x2eec50585ed0bd6 0x16bc2e78cf688af 0x157c30444c18bca 0x144c4ca45cf8382) (w 0x4fe09f808a8baf 0x24021d3c3a71249 0x15fc49e45d999b2 0x239c0d4888c8aff)) (q (w 0xabc4a141a99246 0x245c2d78922855f 0x177e07e8a128bbb 0x236a2c8c5150b21) (w 0x32ec47c45e1838e 0x22322f9c88d114e 0x17e643f888103d2 0x53200cc0190299)))) (q (q (q (w 0x2ac045401b8036 0x2fe05f808a8157 0x22a0a4c1490115 0x36404540d781ae) (w 0x50e0a1808a81b3 0x22a09ec13d0115 0xa9c0b3408b81be 0x5360078a3481bf)) (q (w 0xec2144c6950511 0x3c16c42a785da 0x248c279893a85b3 0x17f638684b68763) (w 0x18060c081871a89 0x2cf2302c7690411 0xbe2303c6cf0da6 0x25c230cc2e10192))) (q (q (w 0x271c379462b84f6 0xad615a81e48c5b 0x1bca0d5c0110355 0x18de34386318782) (w 0xdba320c3c314f5 0x20424846458b4a 0x15dc2ba82b1026a 0x105c33382b18a2a)) (q (w 0x278c3c587550aea 0x14b4259884704f6 0x162c29786eb02be 0x29ba323c7cb0a2a) (w 0x3012267c4cf0526 0x2352303c1e70c0e 0x35640d146478c8e 0xa5402a829a8c97))))) (q (q (q (q (w 0x3ca330c553095e 0x1b6446640f38ab6 0x18863108c308cc7 0x1a0e0e087150085) (w 0x113a2e3c5c70e0d 0x1c545d0469b877e 0x18d41698c390d8e 0xb6c1918ab68d4f)) (q (w 0x6be00881ae8d53 0x11645b980091759 0x18cc12e44598a36 0x1abe243870484bb) (w 0x10240df82d100e5 0x1ade38a8cab0816 0x1af6453832b1119 0xcac360c667110d))) (q (q (w 0x238235ec6bd0976 0x1be625d8667064a 0x1be4453832511cd 0xcb458d8bb8864b) (w 0x199c47946f9914e 0x1c0633389028dff 0x1be425d831f1c29 0x1740ff8a0e8e0f)) (q (w 0x17411585930db2 0x1b6437f812b0e02 0xc9435e8cf1052a 0x2992095c7070df2) (w 0x157c53543258b96 0x1c1e333891c8d7b 0x12ec095832d1771 0x7f4039412b8df2)))) (q (q (q (w 0x1c5425e8be50df3 0x1c5e2db87068e23 0x17345f284930df1 0x124e38a85031ace) (w 0x1be6333867d1c39 0x199c33e87e50899 0x1bc408d882d0d62 0x1e9421b8e14889b)) (q (w 0x42421686230356 0x1cac5c284670ec6 0x11543f2854f0cfa 0x113426286891342) (w 0x1bc436f84650b42 0x1ba470984b51b66 0x2d5422641098e2e 0x1c5c3838db30212))) (q (q (w 0x6ae16986c68213 0x13b45b88a610df1 0x1c1c37a811b16aa 0x105436344378e2e) (w 0x119e0fa808c889b 0x4a276c2e51495 0x32fa301c4150c06 0x684301474187ae)) (q (w 0xad20d0c715082a 0x1c2c51446038b26 0x17b400886f88ec3 0x16342d88a610236) (w 0x20b41698d0d0e0e 0x1db61fc86c68ed3 0x1b023bec11b0df1 0x3dc5c4478393ae)))))) (q (q (q (q (q (w 0x10341a2819f0d82 0x1cc70a83a50d6e 0x42438a814f0d52 0x7046f3440d905a) (w 0x2e5434486c1119e 0x1c541658a450de2 0x103437c85c9105a 0x42453e8d890a12)) (q (w 0x18cc37f84bb0cf6 0x18d409582cb0516 0x209c64e4109905a 0x1b6c0848a2a881b) (w 0xe1c328840c8213 0xb8c59886f900ae 0xf54515899b1af2 0xa2c08483b3079e))) (q (q (w 0x18d4095867b0d62 0x10845c34109905a 0x3e40c285790aee 0xc54374838703a2) (w 0xb8c1b1836715e6 0x3c11581310102 0xecc33d817307c2 0x20633e87e51af2)) (q (w 0x12fc70e83870949 0x3c1eb822b0026 0x3e633e83b30cf6 0x81c07c8c9d1455) (w 0x209c431808115e6 0x1ac46bc82e30cce 0x18d425d812b0212 0x1c02040c3b3105a)))) (q (q (q (w 0xd1468d830b18ba 0x3854023839b0d82 0xb6c11281df0c46 0x81c14882930da6) (w 0x103407cc6ff187e 0x29f437986b110c6 0x20436d8a2b0766 0x18d425d812b0c66)) (q (w 0x13643884081905a 0x202098c5030926 0x170411540818cce 0x1bac0aa8016830b) (w 0x1bd41e686f90b32 0x1abc51581850236 0x204084867b0e2a 0x20b434c84bf0456))) (q (q (w 0x19ec55e877c802f 0x74636d8a2a830b 0x1c1c25f8a61030a 0x32fc51543e1802e) (w 0x1c1c1f085ad0b62 0x8ac040882d002e 0x1bcc07c8d78802f 0x3e661f83cb05c6)) (q (w 0x57c20583450f05 0x3854375837902b6 0x3e437c86a90b32 0x171438387150372) (w 0x16b465f8a2b0b62 0x4ac31986ff0cf6 0x20441686350976 0x5c00981730456))))) (q (q (q (q (w 0x209c3a743e18212 0x1084264864f0922 0x1bac0aa85790aee 0x2a9a210c0570b32) (w 0xb6c15286e90a46 0x1c0468d8e151802 0x1f9433e8a590e72 0x13345ca86890d82)) (q (w 0x1be403c807d098a 0x1bc45228d790842 0x1b7c33d86b10236 0x12ec09586330dfe) (w 0x5cc115882d0c6a 0xf8408480170026 0x26b4600401783a2 0x20436f814712a6))) (q (q (w 0x20b431a8a451af2 0x1f600b800f1456 0x1f400984bf13b5 0x3e4358882710c6) (w 0x42437a83cd0de2 0x18d425d812b0c66 0x5c0078a2b105a 0x51c4a9407d8cce)) (q (w 0xe542e486f887c3 0x35e41f08e151802 0x1ac40b9840d078a 0x3e404086df0cf6) (w 0x4ac00b800f1456 0x20b431986350976 0x206333886300fa 0x105400981310e2d)))) (q (q (q (w 0x28ac03e85ad0102 0x42400b800f0316 0x46412c4017905a 0x16840c2407d8026) (w 0x28ac38b8707086e 0x14040d582128103 0x12fc04086ff1932 0xe6c1b8807d012a)) (q (w 0x20b400b81a1082a 0x19f45bc407d801e 0x2c5437c84cd14fe 0x29f4530811b0296) (w 0x19ec38b89fd137a 0x4261918a2b0e0e 0xf8c03e81319c2a 0x3c41680170342))) (q (q (w 0x14043b6825c80fb 0x4c25f80810dfe 0x68420a807d079e 0x1f6007882d002e) (w 0x35e451589cb0e0d 0x684007807d0103 0x8aa03ec82d002e 0x684383807d0dee)) (q (w 0xc4a0d5c82d002e 0x8ac16586c709ce 0x1c1c36d8a2b00fa 0x20b420a80170342) (w 0x1da41fc821284b3 0x140412e8c990d8e 0x10dc70a86ff0736 0x96400984bf0212))))))) (q (q (q (q (q (q (w 0x1b6c51581ab1af2 0x1c1c03e822b0b1a 0x19ec41684150342 0x61203ec01707c6) (w 0x16c42c68a6116aa 0xf440a383728213 0xf441f08130830b 0x424115808107c6)) (q (w 0x2062f2807d0dda 0x1b0c2d6858d165d 0x3c38587410456 0x5c41680811456) (w 0x17543a0408180fa 0x328409c83728263 0x32741d983c51af2 0x218c0988a2b01f2))) (q (q (w 0xb443338073104e 0x12ec095850b0a12 0x1c5461c86c30d8a 0x20b435880810e0e) (w 0x5e03e8173002e 0x1c5435c850908e9 0x3e630680818372 0x25443788d790b5a)) (q (w 0x6e441687150d02 0x5c34b8a2b00fa 0x2b0c70a4131905a 0xecc1e583e10df2) (w 0x1bc43798d790b76 0x19ec084822b12a2 0x28ac340807d02e6 0x1c1c41680170d2e)))) (q (q (q (w 0x270451540178262 0x1f600b87db0db6 0x266c33d86410df1 0x42600b87db1a22) (w 0x31ec1f780f70359 0x42403f829d0526 0x1d7c68886f30652 0x1f6c03e89c912ba)) (q (w 0xca455c867b002e 0x1f600b8d110fb6 0x1f403a80770df1 0x5c688867b1336) (w 0x1f6c1948d110152 0x2ee200bc1d1002e 0x1b1200bc0170db2 0x2bec34f850b0c92))) (q (q (w 0x5e00b8d8280fb 0x2fd2084c5991581 0x4c638a82d30a16 0x2dc4f1835f1995) (w 0x2e5c36a857702ee 0x146c2a583270bda 0x16bc2c686eb04f6 0x5de0c58c80816f)) (q (w 0x152a0d5c3c318bd 0x3d628d85c301ea 0x74638785530dcd 0x21e2109c5d918ed) (w 0x221212cc31f0656 0xa4e45b890110a2 0x1bca189c1b90025 0x192193c6ed0a2e))))) (q (q (q (q (w 0x71445d82bd18a2 0x1c843178bfb115e 0x15344a58a6f08a2 0x80c14e899514fa) (w 0x27bc18c86d305ce 0x210c3e3880910da 0xc9c34088ad0a2e 0x21e407b800f1182)) (q (w 0x22b418e88911166 0x145c05d41c598fa 0x1b6c193c8c1063b 0x34920e2c8b7038a) (w 0xa3a1cac0d5000e 0x2fc2147c5af0b6e 0xf0e2e38a6f0ef6 0x4a1f0c14712c9))) (q (q (w 0x37b42c1858709b6 0x36c06143e187c2 0x1036347865a87f3 0x217c3f086430ad1) (w 0x239a210c8df1046 0xc0221bc8db0b1a 0x18ec2ae80510db2 0x1b0a180c50b0e1e)) (q (w 0x178a248cc1b09c2 0x32da249c0950122 0x142c24883f5023a 0x1b64180855d0dce) (w 0x3082248c70f0c76 0x142c248853d023a 0x157431d870f0dce 0x47c308411d8602)))) (q (q (q (w 0x18ec37383011842 0x1246387850b0aba 0x306408f842507e9 0x157431d870f0dce) (w 0x476248811d0602 0x142c08e80711c31 0x2ea08ec63b0e1e 0x1ab208fc90f0c86)) (q (w 0x854009430195b6 0xe8c0e080eb104a 0x10440538d6906ea 0xd1c56982350736) (w 0x6e423a42358aba 0x1046648857e8747 0x3146b4839b1b5d 0x1b6402e8af51bca))) (q (q (w 0x291460a4425982a 0x17411a866309a6 0x305421287130db2 0x37dc02e8410846b) (w 0x336a11ac6d9046a 0x104634a865b04b6 0xa1e143816f00e5 0x250a212c6171631)) (q (w 0x124649e84758ce2 0x12965d481190b01 0xf3c42e849b1aa9 0x131631a80bc8977) (w 0x4a266c32d1151 0x379c00944d38866 0x1576101806289b3 0x21cc3fa88370569)))))) (q (q (q (q (q (w 0x15e648589430b26 0x206a20cc4190835 0x185423e441b801e 0xb7436a87f90f6e) (w 0x4dc0ea8d2888fb 0x15c23e87590ede 0xb7436a807700ea 0x32430f82fa88fb)) (q (w 0xe0c2c986d508fa 0x11f6518851305ba 0x2fca2bfc5b71629 0x10b42bf885b0aa2) (w 0x15b4166853b0a7e 0x2c822bfc47d10a6 0x215c16e89730c3e 0x1f022bfc3230afe))) (q (q (w 0xe0c16e857f018a 0x170e190883a8aff 0x156c2e145d58cc2 0x21cc2ea8855095e) (w 0x19c443345c38dae 0x156c2ab8e208bab 0x12bc31e835105a6 0x25cc0ef86bb0ab7)) (q (w 0x15fc43585d50b86 0xfb223ec47d10a6 0x27c04e83830772 0x21ca1f6c47d1096) (w 0x15fc43583ed0dae 0x19c4415865c87db 0x193400b447d8c3e 0x170e52e80168aff)))) (q (q (q (w 0xe0c48081e9121d 0x4da155c2ab0db2 0x19c459f45e380fe 0x4b443285828c23) (w 0x79c39e877304ae 0x2b0c1f682dd004e 0x1bac33e864d096a 0x9ac1ac46438706)) (q (w 0x161c5d484e313c2 0x35dc0378071094a 0x155c2248bcb0512 0x31429f853b0316) (w 0xd74010864305f6 0xe0c30882ab05ba 0xc841ca406f802e 0xe0c16e8a6905f6))) (q (q (w 0x156c44d418b8a4a 0x1d4c0c581df03da 0x236c39e872b0ee6 0xfb433e806f0fb2) (w 0x25f430882ab0b86 0xe0c37584b51586 0x2272037c0170c9a 0x62e0ef81ed0ab6)) (q (w 0x227431e80f30a69 0x23740c58a69063e 0x170c1c1861100de 0xc8443b406f8556) (w 0x227a0c5c2ed04b2 0x12bc330818b102a 0x1bc15586d90aa6 0x62e36c85c311be))))) (q (q (q (q (w 0x62c2e1867111c5 0x32040bb84a684b3 0x94c416865f0cb6 0xc6c37383c516fe) (w 0x1c4c155818b0aa6 0xbda0c5c06f04b2 0xe0c16e818b17ce 0x9d403782ab0aa6)) (q (w 0x247c4be891280df 0x118a0c5c3830ce2 0x207c19185e912e2 0x16643ee87390fba) (w 0x19f44be84b515e2 0xfb41c182dd0dd6 0xd9212cc00f00de 0xc8c4fa426b8266))) (q (q (w 0x3c38284db084e 0xa265cc8b7e84eb 0x196413a82ab8766 0xe0c3758a5505ba) (w 0x245448680170d22 0x3c0c5806f04b2 0xbdc664839484eb 0x9d43858437066a)) (q (w 0x1ce43bb87730ea2 0x12d42ce895d0e7a 0x2b0c375867d0cce 0x24543ec890d178a) (w 0xe0c16e818b04b2 0x62e007806f07da 0x15cc29181cd1a51 0x2ccc329826a84b3)))) (q (q (q (w 0x95409785b484d7 0x20bc1f68b7f136a 0x131a097c06f0fda 0x1c2415f86af1aa2) (w 0xd3c14942558d22 0x109c2fa807d0a6e 0x174c57d82cb0636 0x1b6c15f86af04aa)) (q (w 0xbb434886590556 0x62c384800f00de 0xed4144407d802e 0x9d628d891484ab) (w 0x2ac413c851b1705 0xb7419a89e512f2 0xe0c37584b507da 0x1794007806f04ea))) (q (q (w 0x96213ac5250316 0x149c5c18739102e 0x25e417b8ab104f2 0x9d4217833513ca) (w 0x3c03783ed05ba 0x1bac25a818b0bca 0x146c46d42758706 0x237a13ac00f04ea)) (q (w 0x19bc13542898d2e 0x31b44fa426b8c36 0x19642f085d3084e 0x236c36a826b11c2) (w 0x12d43e7880f001e 0x1bc14483ed0dd6 0xb741c1818b04ea 0xa4c37d83608527)))))))) (q (q (q (q (q (q (q (w 0x9ac470865b04a6 0x203c46d86d50512 0x3c1f682dd0f9e 0x1bac25a818b0e12) (w 0x952129c2750706 0x94e00b82530d22 0xb7413582590da9 0x95625a83ed0706)) (q (w 0x132a03ec07d04a5 0xe0c375859904aa 0x20ac3f4897307da 0x3c03e86651226) (w 0x15c414b42538646 0x96436a81cf04ae 0x41439c89730296 0x1cf43b981e9072a))) (q (q (w 0xfb4395875305ee 0x2ac416e8979096a 0x73e1c186790dd6 0x73c2d3861f1bad) (w 0x1e6c4b9818b0bca 0x1bac25a8ab100c2 0x25e433c83ed0706 0xc8c36d892905ba)) (q (w 0x1bc583807d04a6 0x62e5ef8b7e80fb 0x1bac16e82591695 0x178c0ea41cf8706) (w 0x4dc0bf8b7f136a 0xb7429380c90daa 0x164c64283830dd6 0x1d4c3b9839504ae)))) (q (q (q (w 0x3014395873d0eb6 0x941f682dd0cfa 0xe0c3758161096a 0x5c326838305f6) (w 0x30bc5b641d585ba 0x75419d80c7105e 0x29a403783ed0daa 0x1bac0b084b5004a)) (q (w 0x31e16e838305f6 0xfb43a9867d0e55 0x7561c186eb096a 0x2cc0ea832101a9) (w 0x9453480c70a4e 0xe0c17d86eb02c2 0x157c02a40c785ba 0x5a0eac121024a))) (q (q (w 0x2e3a05ec0bd158a 0x2aec40b88fd1646 0xb742fc833b18aa 0x1bac25a802707da) (w 0x94e06382790706 0x2aec5c183c5171d 0x9c1f682dd0676 0x9e41c186eb096a)) (q (w 0x73c39c4255818e 0x200444082598b32 0x2f4129852504aa 0xe0c37584b504f2) (w 0x31c013806f07da 0xb4c4524253897e 0x24cc24281ed0d92 0x24542cc8b23025e))))) (q (q (q (q (w 0x1bac25a8279017a 0x31c01383ed0706 0x1bc41784bf0126 0x1c5428185e504a6) (w 0x229431a892a817b 0x952097c06f177e 0x94e1c182dd18aa 0x12d401383ed04b1)) (q (w 0x31c13c83830dd6 0x954262888084ab 0x1bc129880110ee 0x4be2f2812f178a) (w 0x15cc002857f04ad 0xbdc2938b8304aa 0x9e439e87730bca 0x1bac25a861f0daa))) (q (q (w 0xfb406380270706 0xc8c558825385ba 0x4da12cc3830dd6 0x1d6c39286d50a42) (w 0x9c39587390c3e 0x92c43881730cf6 0x77c61c813100a6 0x2294169882f0e2a)) (q (w 0xf145bf81cd04e6 0x2f406383ed1502 0xb745fc8abb025e 0x964037888b0706) (w 0x1bc12c888b0642 0x291205ec0c703da 0x2a0405c81370c02 0x1d6c03782ed06ba)))) (q (q (q (w 0x12d413c83ed0e56 0x31c01383830dd6 0x15b4561861f0daa 0x31c16e8af11242) (w 0x1bc05e83830dd6 0x95c4b68136825f 0x2e0c3ad877303ce 0xcec55d872b0e7a)) (q (w 0x9e401383ed05ba 0xe0c37584b5018e 0x1b541ca80b304b3 0x1cf430f87530ee6) (w 0xc8c17b8ab10e56 0x9c1f682dd0a4a 0x1bac25a80c704f2 0x19342b6812f0706))) (q (q (w 0x2fe412c40b3802e 0x9ae1c1887f0676 0x9ac2ce89af1105 0x5c32680b30c46) (w 0xe0c05e86eb018e 0x962059c56d025e 0xcec12ccbf90cce 0x1bac08085251102)) (q (w 0x207c12a426b8706 0x4bc059826b12fa 0x962059c383017a 0x222412a833b18aa) (w 0xb7405989391056 0x2ce338806f0706 0x2b0c4f181e708f9 0x9e401383ed05ba)))))) (q (q (q (q (q (w 0xe0c37584b5018e 0x147c28e8728817b 0x187c12b86d50ee6 0x4be13c80270cce) (w 0x2e0c0ab8d29039a 0x9e401383ed05ba 0xe0c37584b5018e 0x1b5212cc6711056)) (q (w 0x964292861f1a12 0xb744158255017a 0x2cea05ec0c70ce2 0x15cc5c1813700f6) (w 0x2dfc4da81cd0172 0x1b5457b80430766 0x1c540e0861f04a6 0x2cc16e82ed0bca))) (q (q (w 0x1cac3ad89e3017a 0x1bac25a827907da 0x10e06380270706 0x207c4be866702e9) (w 0xe001807b000a 0x4dc03f817f0315 0xb7433382570172 0x1cf43b9872b0eb6)) (q (w 0x1bac25a83ed004e 0x1606382790706 0xd841b283c9026d 0x9540028007039a) (w 0x10c30f86d50006 0x1cac39e875b0ee6 0x9e401383ed05ba 0xe0c37584b5018e)))) (q (q (q (w 0xc1918ab08007 0xeba001c3830dd6 0xc6c38a81c10766 0x55c558892106c6) (w 0xbb41ae814f0b42 0x19c449c838305ba 0x1436a404380de 0x20bc16e861f039e)) (q (w 0x9c1f6873900de 0x1bac25a80c704f2 0xf145bf81cd0706 0x31c1c186eb0086) (w 0x12001c0030166 0x187c36a80438ae6 0x2dfc4da81cd02ae 0x31c16e88e50772))) (q (q (w 0x1bc00183830dd6 0x26d40e6804280ff 0xe0c37580c716fe 0x1400383328087) (w 0xf241dc880f04aa 0x187c3ad86d50086 0x9c1f682dd0e56 0x1bac25a80c704f2)) (q (w 0x4ba059c0030706 0x34a419a81cd101e 0xb7405981571562 0xe0c00186eb018e) (w 0x34bc558400380fe 0x25041c182ed0dd6 0x1fe03e800300de 0x77c029855d0495))))) (q (q (q (q (w 0x29aa059c88f01ee 0x18d449740b98aa2 0x368c20a892e817b 0x223c067890b0aa2) (w 0xb4c31f84291346 0xb4c08280b2825f 0xbdc05e81df025e 0xc338893d0706)) (q (w 0x2ce16e807d018e 0x1a0c12483b3158d 0x2f4059888f069e 0x19c449e82dd05a6) (w 0x1f400180c703be 0x1bc4a082ed1a5e 0xba2059c07d0006 0x10c0028007039a))) (q (q (w 0x1cac30f875b0daa 0x25f43758279096a 0xfb41c182dd124a 0x1f400180c7004e) (w 0x371c129400580fe 0xbb403f80050166 0x1f403780031282 0x145e288a8800b)) (q (w 0x1bc03e80031282 0x160424d808e8007 0x1e61a82d8800b 0x1cf2021c99f00e5) (w 0x1be37583910cf6 0x1bc2cc85970e79 0x1c6b183e080df 0x4a003c0210292)))) (q (q (q (w 0x330203ec4a10fee 0x30d425d83d10942 0x2302003c0071aca 0xe94181407f8006) (w 0x2f61a284d08167 0xc22063c4c30bd9 0x361c65581d90116 0x2d1432d841116a2)) (q (w 0x235c60a80410d1e 0x17441d38a00825f 0x3704048890b0026 0x1cc35580db0b06) (w 0x846c5849b0942 0x5c209bc007018a 0x1cc655813b0362 0x39c053830882af))) (q (q (w 0x6fc07641759956 0x4fc0b885830186 0x8456281571b82 0x336c32c849b1956) (w 0x336c0ba81370d1e 0x1a3c32c849b0cb6 0x35c6a74157925e 0x6642e880c3025e)) (q (w 0x4c0a287f30b5a 0x55c0368b5104b6 0x196c5628021000e 0x24bc34786590936) (w 0x1b45e288c080db 0x1c46b8c151282 0x1204132406d9152 0x55e0368d9e825f))))))) (q (q (q (q (q (q (w 0x4da0bac62903b9 0x32ac0478ae91b26 0x9240ed865f0936 0x7d424884c505a6) (w 0x5fe0ab8343182a 0x32ac04781370615 0xd0c0038c890936 0xd0c059815702fe)) (q (w 0x17b2059c49102ae 0x67c0df8925074e 0x4fc2c181710b5a 0x32ac047807301b6) (w 0x2cc0fc88070936 0x55c010800702fe 0x1e00388d700fe 0x314072810f1075))) (q (q (w 0x214c29f807f813a 0x3a4236842d0876 0xcb410d809b0142 0x219c338886e8167) (w 0x2cc4278633026f 0xfba059c6d910d6 0xcf404f809d077e 0x5c636c886a82af)) (q (w 0x1b64435833901d1 0x21ca074c8430436 0x1b6443581570db6 0x1acc43341579096) (w 0x27c05086810d1e 0x77412f812e82ff 0x35c08a883a825f 0x45604d809d018a)))) (q (q (q (w 0xfec24d816d13b9 0x35245dd418b9a8e 0x1fc08a8853025e 0x215c22e845b0316) (w 0x2842358aa3109e 0x80c31784510136 0x2d740ef817f044a 0x21ac36d8873065a)) (q (w 0x21bc07481570db2 0x5c04f809b0166 0x21bc3338e1c80ff 0x3a618882248167) (w 0x14da03fc07f10dd 0x1fc3bf41158886 0x16403c805700b6 0x2e5a03fc07500ee))) (q (q (w 0x121400b412f8b1a 0x1bcc1d989bb0372 0x121c30641578e2a 0x5fe2848715098e) (w 0x21cc0c5c9850c19 0xecc655850902fe 0xb4c38a8683017a 0x20ec42581c1026e)) (q (w 0xc8c19783291086 0x6c618d807f107e 0x344278d1b1bc5 0x211a0e6c07f107e) (w 0x6c442d81cd1396 0xcbc41d41cd90e6 0x4bc43741cd839a 0x216c0e686ed059a))))) (q (q (q (q (w 0xc8c421412f8362 0xca4425412f825e 0x16dc166412f825e 0x20ea0d8cb150b5e) (w 0x26c04e868313e2 0x736097807f107e 0x17520e7c34f17c5 0xefc425886f039a)) (q (w 0x219c03e80b2839b 0x15c05080590d66 0x1e403b807500b6 0x16042c18147013e) (w 0x16b42d886ef10ae 0x2840e6885b0be2 0x2744f8407d813a 0x1dfa04ec12f0136))) (q (q (w 0x16403e88730db6 0x1dc03a805b00ae 0x4f4039407d80f2 0x2ce0978d3c813f) (w 0x27441d86830ba9 0x20fc059884b10de 0x6c442d409d80fe 0x1f603e809d027b)) (q (w 0x212a04ec34f129d 0x1c5410e41b18166 0x218a0e6c635082a 0x4f20eccad5158a) (w 0x215c0ec8867039a 0x1fc41f86dd0176 0xf3c1e880130dbe 0x2cc42583d310e6)))) (q (q (q (w 0x4da03ec07d0766 0x272c340885b0852 0x20fc36d887312a2 0x6c403e884700fe) (w 0x211c36d8873078a 0x299c592407f80fa 0x4bc37a809b0142 0x213c36d8873078a)) (q (w 0x1f603e884700fe 0x11bc62c81990e05 0x1fe027834f0382 0x15c02c807d0efd) (w 0x1e403b807500b6 0x26e169809c80fb 0x1e43bf807d02e1 0x15c02d807500ee))) (q (q (w 0x168c584405780b2 0x9441068c9280b3 0x1ca02dc403049e 0x9840a181390932) (w 0x127445a407584d2 0x23540f488c880ef 0xc3c5a74079918e 0x3ec2eb86f50236)) (q (w 0x384203ec0571426 0x146c5cd409d85ca 0x5ac11f8c088143 0x154c2858c19042a) (w 0x2ce387805d0506 0x208a097c465162d 0x106c41b41378db2 0xec2a78a430b6e)))))) (q (q (q (q (q (w 0xb1440b4139806e 0x5ae191814a827b 0x31ea0b8c72b16e9 0x20bc01c8037077e) (w 0x28440d41b1826e 0x2860d88837001e 0x314400819f0219 0x16b429f87030c1a)) (q (w 0x11a42a784e7085a 0xd401b803b08d6 0x4e440f8715027a 0x20ac050880f1026) (w 0x6c629b813c821b 0xcec55d81710225 0x1ec01b87b10cf2 0x4dc41780a1006a))) (q (q (w 0x209a03dc0571066 0x32ec40280050cce 0x1ec404853f018a 0x206c0d885551002) (w 0x13bc369851b0b5a 0x11ac2a6854f085a 0x434097881f08d2 0x4f401a80370076)) (q (w 0x20bc41980a1101e 0x20ba002c813026e 0x1ee404813702d6 0x67c0628a9d007d) (w 0x153c08981110b5a 0x341a18801002a 0xdc01d814b1012 0x1544050880f006a)))) (q (q (q (w 0x2a1a01bc005027a 0x19c441586330d1e 0x2844078823002e 0x89415b80051066) (w 0xdc4028039006a 0xd409c881e806b 0x20140068800806b 0xd403d832d065e)) (q (w 0x20bc050880f000a 0x111c29e4005826e 0x156407288751956 0xde0e086bc806b) (w 0xe64f4859d113a 0x229c1bc88990dd6 0x229a01dc035001a 0xfe44d889903ca))) (q (q (w 0x29c01f895b0255 0xec01a83450606 0xc1406b80c5001a 0x226a01dc03b068a) (w 0x1444c87c30c06 0xe444c403f80ae 0x276413188928073 0x19c445180171ada)) (q (w 0x2264082803f0072 0xc3405d4039801a 0xd401c403f8346 0xe600688a70076) (w 0x102c65585050bf9 0xd140e0848707aa 0x704386860b0e1a 0xcb401c403b8abe))))) (q (q (q (q (w 0x1ee6268c9a8073 0x28602b89a70cf6 0xdc086c0071a81 0xdc415084068223) (w 0x3a4509412b879e 0x101c44988c7056e 0x28fa074c3b30256 0x291437a80e90736)) (q (w 0x377c01c800d0222 0x70462c80450b5a 0x174400980370abe 0x2a5a088c3450b9a) (w 0x291446a839b079e 0xdc088801f1286 0x16b42e685d10026 0x291407486f4803f))) (q (q (w 0x1bbc5a0840681d3 0x344c20341118766 0x2b5434088cf02ce 0x1e5427a81110de6) (w 0x29f42eb867b0e5a 0xa2c46a88c711a2 0x5f2088c057000a 0x19541b0836702aa)) (q (w 0x1b5403981d304e2 0xbfc070875b0ee6 0x266c092873b0106 0x2544598812f81de) (w 0xb8c59287b9078a 0xa2c2b680e90222 0x141a28cab0256 0x2c3449b40e980ae)))) (q (q (q (w 0x250c003824711ae 0x1794006846501d2 0x32ac09589d31bbe 0xd140e0855f153a) (w 0xd140488c59008a 0x157c0e0801f0072 0x2460868942800f 0xf143dc812f12a1)) (q (w 0xb8c0488b25187e 0x15c002856d068a 0x252c6748c6a8123 0x234463985d70cf6) (w 0x235446b87cb118e 0x61400280570122 0x2422048ccab02e6 0x13fc30440e99402))) (q (q (w 0xe400380910026 0x7c54e89d31bbe 0x2322003c55f0382 0x244a00fcb250346) (w 0x17041fe8a6f046e 0x29f41718a45187e 0x2352048c00500ae 0x175c04888c903ca)) (q (w 0x2ec47e4091931e 0x494062809109ca 0x246248801f01de 0x263c53e85c100f9) (w 0x19c4489410d800a 0x2a0c0868111922e 0x704535849103fe 0x157c6558875000e))))))))) (q (q (q (q (q (q (q (q (w 0x43428284b6821b 0x242c03d86ea824b 0x4ae02b87f51286 0x15da050c0a10dd5) (w 0x1d0c47e8c9b02aa 0x7fc37580a10faa 0x1ea050c12b00ae 0x116203dc057131e)) (q (w 0x46c65383bd0e9e 0x250c49d8c9714fa 0x4ae02b8005122e 0x2841d986f50889) (w 0xd741cd812b080e 0xd1417683e30122 0x16b424982d71bbe 0x141409287150b9e))) (q (q (w 0x1c08680710952 0xe400681c10abe 0x2eac1178456800f 0x231c32388ca8123) (w 0x298422540a19192 0x180a086c0050236 0x43447f890d0fba 0x2132092c057000a)) (q (w 0x265459581d702a6 0x245c484892317d2 0x1bd408d83cd024a 0x140ff8af50202) (w 0x2462092c10507c6 0x41401a81250af2 0x1b441c4125800e 0x1b600684911286)))) (q (q (q (w 0x432095c5b700f9 0x23fc4848a7d0b6e 0x144c4c7812a825f 0x3372095c0051662) (w 0x175c33d86eb19d2 0x30fc09589230fba 0x4ae00280571662 0x3ec5ee413792ce)) (q (w 0x252c3c487230273 0x30fc50284190e5a 0x175c53e898f0a26 0x1d1209ec057000a) (w 0x52e02b800517fe 0x4c37984a114a1 0x6140a5828b0796 0x14c409e82e31baa))) (q (q (w 0x29f44c7851308ca 0x4f609b87470bae 0x5240c484411005 0x37c45ac837308c2) (w 0x1bd46ea83b3030a 0x23fc09785b71396 0x161209ec3e3027a 0x29141b185ad025a)) (q (w 0x59e6ea82e3078a 0x1bac09582e311a9 0xe6c24d8167025e 0xf8c09e83791956) (w 0xe6c37588d4827b 0x4ac171813706f2 0x14c2095c3e3025e 0x1dec3a680d30296))))) (q (q (q (q (w 0x41417686f30d16 0x15c00282e70da6 0x1d34069826c825f 0xc3c537894b0a9a) (w 0x263c2d2812f0796 0x1b4c53e810505da 0x15c00282e705ca 0x265c187854a825f)) (q (w 0x248a09bc6d30b6e 0x265409b88ff025e 0x1c92097c26f0da6 0x1cb43a287890272) (w 0x175c289898f0c36 0x1461f8a7d140a 0x213427b413780ae 0x16842cf86890ef6))) (q (q (w 0x24244ff85b713fa 0x30fc1ee813711fe 0x4ac1378a7d025e 0xf8c232806d027a) (w 0x1c01c8345020a 0x314c02b8005024a 0x1b61cd8510800f 0x245c48480911245)) (q (w 0x1774048c10103fe 0x1e608080790dd6 0x269c278861d11fd 0x24433c83870a96) (w 0x1e4171810103fe 0x187457f412586ba 0x4040ff82e3024a 0x1ee33b807a824b)))) (q (q (q (w 0xbb41f18aff0dd6 0x3c2ee800f0202 0x4be15083ac8257 0x17b447f8be91219) (w 0xdc40978407033e 0xe6c4c183d3025a 0x40c092812b0142 0x40e007810107c6)) (q (w 0x6c00c80d71969 0x5a420481b505a2 0xe6c4c183d300da 0x1b6385800f068a) (w 0x23fc48687dd0569 0x16b405080910bda 0xb2c009869d0e0a 0x102c204819f036a))) (q (q (w 0x1e41bc870b0202 0x141f18105001e 0x81c44f409180ae 0x17b42978afe824b) (w 0x29bc3a6884d01a6 0x31a095c057000a 0x1e44095805f02b6 0x8bc07d812514de)) (q (w 0xc541018c991236 0x7fc23282e315e6 0x1402b84bf0d62 0x232c2d780a0824b) (w 0xf5c00981251192 0x1e404883b307aa 0xec080810300da 0x41417683e308ca)))))) (q (q (q (q (q (w 0xd4007800d068a 0x131a003c039000e 0xb8c46940398e16 0x1e61cf8c8a8077) (w 0x4a435a81990c1d 0x1c3c2b0834d1a0a 0x10844964091836e 0x3054050c8b7113e)) (q (w 0x15414d80910dae 0xa5408e40918ac2 0x244242410383d6 0x155c5e540918db2) (w 0xdb2092c53f0a76 0xd4416986950aae 0x3712095c547095e 0xf440098acd0942))) (q (q (w 0x1b5c36c8d55079e 0x4b424d814c825b 0x272c466412d8db2 0x270446f8137825a) (w 0x1b6436b891b182a 0x1b5c36c891b0a72 0x4f636c8d848273 0x161c1f0816f0249)) (q (w 0x17469a8cdb0282 0x1b8436341418db2 0x196c5d0827d0d92 0x26145e3414b8cb2) (w 0x2f2c0928bb501c6 0x30540a08663078a 0x336c36c805d0dae 0x196409e81390296)))) (q (q (q (w 0x25443314125827a 0x49434086d7182a 0x51c52b83768283 0x1b5c60a86570282) (w 0x4f409284850d02 0x49434984a50272 0x2372092c139027a 0x1b647054139851e)) (q (w 0x1a04053865a8283 0x1b646d789fd15a6 0x4f436b8c150b6e 0x267c04786d91236) (w 0x1b6402e81250aae 0x4ac09b891a8297 0x305436c805d027a 0x18ec079412b8dae))) (q (q (w 0x14ec09683e11746 0x4ac5a286631942 0x267c09e86d70296 0x1b6402e81250aae) (w 0x270460a40f38282 0x121432c41258dae 0x1441fa8bcb1752 0x1746408dc31836)) (q (w 0x2445e4412b8db2 0x174640812b0206 0xd2c40540918db2 0x7ac31e81d10166) (w 0x1b6402e85530122 0xa1c18080be8123 0x12ec32d849b0376 0x840a68d130f5a))))) (q (q (q (q (w 0x99c04882830dae 0x370c02e859b0026 0xdfc33180b38db2 0x1b6436b8c15116e) (w 0x2d42081c0f30122 0x126c03981f70602 0x54010814d0116 0x154c14186d70206)) (q (w 0x24436c8dc300ba 0xc04140410381e6 0x126c0fa8b9f184e 0x840a680330116) (w 0x370c14186d702ee 0x1742a980150122 0x237a010c34b0db2 0x2f2c33182ef14ba))) (q (q (w 0x8445b814d0166 0x1b5c60a80910206 0x1b6402e80f31902 0x1602019c5070043) (w 0xcc08e8bcb1c02 0x30540bb83f306aa 0x334c2a982830dae 0x1740798c810042)) (q (w 0x1439a40218db2 0x15c4f1403380ae 0x24602b895c80bb 0x182059c0570e71) (w 0x15c39e406180ae 0x40e02b872a81e7 0x20e00280570105 0x47600280570e59)))) (q (q (q (w 0x4ae02b800514dd 0x4b600280570e89 0x4de00280571295 0x1c9209ec0050e39) (w 0x143904141800a 0x53600287268297 0x1ca2005c0050015 0x145c94167800a)) (q (w 0x5ae00284ea82d3 0x2de20b7c0051099 0x2e0a0b8c00500ae 0x14391417780ae) (w 0x6160028b3a82fb 0x13a20c4c00514f1 0x1429141b1800a 0x1402b87568377))) (q (q (w 0x1402b8aa6839b 0x74e02b8c9a83a3 0x75e02b80050e91 0x76600280570ef5) (w 0x1a20edc005185d 0x4ca034c057000a 0x3272099c00500ae 0x340a0eec057000a)) (q (w 0x5ea10ac057000a 0x355a0bdc00500ae 0xe5a10ec00500ae 0x15c6fd422580ae) (w 0x15c0028d00847f 0x93e02b867e8493 0x8da128c00513ed 0x15c178423780ae))))))) (q (q (q (q (q (q (w 0x15c1cc4253800a 0x64602b819084ab 0x96600280570879 0x96e02b8005089d) (w 0x98e002805708e1 0x192135c0570549 0x142b4406580ae 0x14267426d80ae)) (q (w 0x15c1e1426f80ae 0x15c3014273800a 0x15c34d4275800a 0x15c5874279800a) (w 0x15e02b806e84fb 0x272037c00500f9 0x8c44424005800a 0x1b646d5407d921e))) (q (q (w 0x8436c890e813b 0x305436c807c8507 0x28203ec6d70042 0x1b6403e81eb0cc2) (w 0x27636b809d182a 0x243c36b81a31829 0x377c44280f70042 0x17204ec6d9013a)) (q (w 0x1b6408f40a18256 0x47e01086d7182a 0x8d20f5c13d00b9 0x8d61a382ef0a32) (w 0x23c2143c09d1559 0x8d401086d90426 0xa1c36b809d023e 0x15d452281908427)))) (q (q (q (w 0x294c30841918aee 0x10b461b80ff00aa 0x7fc0f2852d018a 0x17644968901121e) (w 0x221410d833706a6 0x3fe48085d9129a 0x3fc44f8dbd08fd 0x22dc4a688850ac2)) (q (w 0x27436c89010bb2 0x84c010811f0e26 0x3fe0a0812c813b 0x163428d822f0219) (w 0xf8c0108af5021b 0x27436c891b0506 0x2bd450886d7182a 0x146c36b8021013a))) (q (q (w 0x97c039411f8506 0x47e08f8b1a8427 0x1b5c57a810d1829 0x236c03e8105013a) (w 0x35cc010811f024a 0x27457a811f182a 0x239a010c6d70042 0x47c01089231382)) (q (w 0x8636b8c15013a 0x1f657b8bb31149 0x33bc2d7800f1229 0x19b402e409d9242) (w 0xec36a411f8cde 0x24cc19188b8824b 0xa0e1578d20846b 0x2ca143cc231bd9))))) (q (q (q (q (w 0x22c29d42898ea2 0xa4e0cd8b10851f 0x17214ac7870259 0xcac3e6429b84de) (w 0x4ac0ac81e0854b 0x2e3409141e18226 0x1a1409b4123836e 0xaae2d080a0836f)) (q (w 0x140c28483a30025 0x30ec35742b59a1a 0x1adc11d8316858b 0x140c284801f1956) (w 0x16b40ea8acf01de 0x29f4298806f018a 0x7041a287d903fe 0x23b421d889b065a))) (q (q (w 0x7e47e8021122a 0x4a20eac26f07dd 0x2bbc0768119031e 0xbf460589688233) (w 0x14042444129871a 0xd3c044418f88ba 0x7fe19c8a148113 0xb84312800b1961)) (q (w 0x222005c6d105be 0xcec442408981c6 0xb3619488e281c7 0x181216bc671123d) (w 0x3440f5416782ce 0x130448f40d18192 0x2ec40b785f083d7 0xba60ed862485b3)))) (q (q (q (w 0x171c177c11b026d 0x50e0a1837285e3 0xbde05781530269 0x536069814d0ea5) (w 0xbee32d8b7b0d91 0x172056c0ad0629 0xb6c20c42ff8cfa 0x1e04312843f0603)) (q (w 0x5e4030805d03b6 0x1f8433e867b0196 0x7b423285250676 0x3e60dc80f88197) (w 0x140c24387090c19 0xc361ea83d70026 0x4c1fb85030ec1 0xc361ea83d7061a))) (q (q (w 0x23c2187c0211255 0x50406a84310196 0x96405989010ea2 0xb7c170862502c2) (w 0x19f417a8c0b05fa 0xcc40f687e1071a 0x32e187892d096a 0xca41df85e7137d)) (q (w 0x232419787cc8623 0x1d7c24b431f9102 0x17404886f304de 0x1fec00e417b82f6) (w 0x32ac4bf818d037e 0x140c28487151a3a 0x23f42d18090803b 0x1f54048426f8fb2)))))) (q (q (q (q (q (w 0x9be13785970b26 0x74a195c6cf18f1 0x17ac37581690962 0x63420a416994c2) (w 0xb4c204897f1872 0xb4c0b6808e831b 0x4c06c81228663 0x13c125820b041a)) (q (w 0x265433d80a08417 0x14c46a980d28497 0xc540c38a1281a7 0x57c11240fd81fa) (w 0xc5636d8918844b 0x2322199c2d309a1 0xc8c48a43358006 0x220219bc8b30042))) (q (q (w 0x2454629833b865e 0x1b221a3c3370042 0x1c2c34886591742 0x232448689cb1232) (w 0x244c16980171a36 0xcbc46d88810ce2 0xcdc48a83470652 0x2c7c29443478042)) (q (w 0xd2e2968533018a 0x10ec476800d0675 0xc6c37583790696 0x23f448a8101066e) (w 0xcee46d8021068e 0x18421d8795018d 0xde41c883e70696 0x19c433d86eb0636)))) (q (q (q (w 0xcdc3ec833b0cfa 0x24341a388fd0202 0x31c196889a818f 0x13e2063c021122a) (w 0xc9409541018122 0x55e34081568677 0x55c3658635121d 0xb4c0638715066e)) (q (w 0x8da0abc9191136 0x55a11bc3c70256 0x3664655850902fe 0x226c0e086711226) (w 0xcbc19688db1102 0xc6c01089150652 0x21d2063c0c7066e 0x7042aa8bed1956))) (q (q (w 0x5fe4c3828e82af 0xc7e010831f1229 0x243a19bc671122d 0x142c38a86c30c66) (w 0x2421a3c3371226 0xe6c6ec434b8cf6 0x3dc18f81df1976 0x8448a810515be)) (q (w 0x22040ab801e869b 0x226c1a388ed069a 0x244c38a82b705a6 0x1424686401f866e) (w 0x343448943479956 0x2084089434d866e 0x11c15a823b033e 0x23b4029801d1136))))) (q (q (q (q (w 0x220418f834d0a16 0x31c00f8347017a 0xcdc4898715122e 0x3e420a890e803f) (w 0x254446486f10b5a 0x244c38a801f0d02 0x2bf448c401f866e 0xc5a00fc01f01f3)) (q (w 0x70441042b5879e 0x1bd42d6860d14be 0x24641d9801f1166 0xc5e010891515fa) (w 0x3ec2a1817d0da9 0x2cc452f8137063f 0x1bd44cd868705b6 0x1f6438a89130de6))) (q (q (w 0x24641d9801f1166 0xc5c010891515fa 0x140c15a8334862f 0x245c18b83371226) (w 0x22cc191801f1166 0xc5e0108915003e 0xd1e010803d1229 0x4c24a87bb013d)) (q (w 0x1d6133826100ea 0x2abc312852b02ed 0x7b433e897105fa 0x2f144648ca10952) (w 0x1b24169889b0dd6 0x7c45985e50fb2 0x31c38a8021122a 0xde419b8913122e)))) (q (q (q (w 0x14246508334813f 0x244c00f88b3013e 0x196204fc917066e 0x1d41b9433580ea) (w 0x27c1b88a990cb2 0x245c18b80031192 0x245c00b801f1166 0x27e16d8c3e803f)) (q (w 0x7c487868f002d 0x19a00fc111122e 0x29d457683610406 0x1b1a033c2e306fa) (w 0x236a18bc6c50bf6 0xd3607c801f1436 0xa3a033c3b500cd 0x321c1254115822a))) (q (q (w 0x6ca147c7d90a26 0x31ec3698203153e 0x377c440882110da 0x9e437988b30d02) (w 0x8448a87d90422 0x24620d9c01f11b6 0xd3448b81b30146 0x442051c11111fa)) (q (w 0x28e48780a30c66 0x7c46d89891191 0x34d413081ca8223 0x1bac0d9c379002e) (w 0x72e00f86ed0222 0x6ce00f86ed0365 0x78e05481e302ed 0xefc19485e50fb2)))))))) (q (q (q (q (q (q (w 0x8448a801f11b6 0x23220e5c1cb04e2 0x236c0e5837d0366 0xe140f141b3803e) (w 0x232408882e306fa 0xefc19485e50fb2 0x8448a801f11b6 0x1bac55c81e28223)) (q (w 0xefc19485e50fb2 0x8448a801f11b6 0x12644a484bc8397 0x1cc56b85090116) (w 0x1455f41e381ce 0x77c53e81f10256 0x17405981e30612 0xde44cd80170cf6))) (q (q (w 0x1bcc34081cb071e 0x2a43ec825b1166 0x244c0d98111077e 0x23f405188ed0652) (w 0x7c46d8021122a 0x2d22002c337122e 0x1407c40a38962 0x2ae41378188800b)) (q (w 0x4461f583e90dd6 0xa3c0bd829d0775 0x4441c78a7d0cf6 0x321c37989bf1336) (w 0x1429285e50fb2 0xefc01089150652 0x245c00f88db01f2 0x7e6fe8530800b)))) (q (q (q (w 0x16ec61f826303b9 0x24343ec8a450b7a 0xb8c1e280c7000a 0x19dc33c82aa8223) (w 0x1bcc48986eb0796 0x1a0434783790b76 0x2b5c54c8df1157a 0x19343ec81111192)) (q (w 0x246448b8005121a 0x144868919136e 0x13ea0bdc90f0db6 0x19341154189800a) (w 0x315c19a89528367 0x2bd40c48df10766 0x1448c81111192 0xcdc489868f122e))) (q (q (w 0x44636d81b31222 0xc24182834303f5 0x44448741b38736 0x243c36d85da8223) (w 0xcc37841cb800a 0x246462582ee8067 0x17aa0efc005121a 0x77c0b580910b3e)) (q (w 0x19e44868ac30fb2 0x246408d81111166 0x246455e8005122e 0x1457a8005121a) (w 0x77e33d891682d7 0x9ec048809f026d 0x1f6470386eb16aa 0x1b6c4868ac31232))))) (q (q (q (q (w 0x22cc48b8005018e 0x78e0ef890f0222 0x1b6c48c8af50235 0x18a115c005121e) (w 0x7b40f380ef0412 0x21640cf8a2f033a 0x77425f89a10766 0x2443b3822b026e)) (q (w 0x2b0c32687d90166 0x10cc374890d03be 0x5ec32d834700ea 0x244c347865903c6) (w 0x232436d891902d6 0x31c48781cb0006 0x4444598917000a 0x1bc2031c9170cfa))) (q (q (w 0x4da03ac5bd0a92 0x24455e80330b76 0x1f64488866d0cde 0x44445980631586) (w 0x27c002890d122e 0x245c08888b3018e 0x502002c90f062a 0x39469b406385c2)) (q (w 0x9643a880d2818f 0x1b3c61940ef8166 0xee42f38b388223 0x3e4108818882d7) (w 0x2c40564005800a 0xbd40af8064815b 0x250207cc1ed03fe 0x198c469417b982a)))) (q (q (q (w 0x67656480728313 0x67e27184d70c11 0x120e5c20501fd 0x33412c41df801e) (w 0xb120f1c52d0a5e 0x4743d442098e12 0x84619a865a823b 0x27449f8af10ae9)) (q (w 0x8400780050a36 0xd3c12382968457 0x34e428586490a6e 0x1c243768afb0d8a) (w 0x109c01082cb0b5a 0xe42e986db001e 0x1a4435782bf1aa2 0xc3434886590e12))) (q (q (w 0x49601081248073 0x84654806b11c9 0x185430b825280d7 0x19f433d86d504b7) (w 0x344c00981730152 0x24b43f083b30652 0x146c46682e31256 0x1401c87710db6)) (q (w 0x1b6c46f8021001e 0x76c36a42638072 0x53c45b805d05b6 0x8f405580730606) (w 0xda424f84950482 0x196436482fb0d86 0x19f433d8ad70cb6 0xe449687e107b2)))))) (q (q (q (w 0x146c69a83db0a06 0x1a4438482630db6 0x19a11ec00f000a 0x24b446f88cd0652) (w 0x8438486af1256 0xe411e82090db6 0x1b6c46f40398d22 0x25f41af86d480cf)) (q (w 0x1449685770656 0x3c002858d001e 0x24b42d786db0d22 0x146c36d800f000a) (w 0x74a104c00f000a 0x824466423d8cf6 0xe436d891b0db6 0x2b5c10889828413))) (w 0x2418d22 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8389091381),(2,1785946),(3,905329640121507961),(5,207996898847144977467435155460),(6,905329640121639065),(7,2089179),(8,8523096095),(9,13825851550),(10,118761551470749),(11,1917053),(12,981874339568910491),(13,981891931754954907),(14,72846082607973014214877320),(15,3615944689499939184691),(16,249),(17,3758301189),(21,5704826902),(22,1117009269243183173),(23,596757225156414555084433989785),(24,1144030862040924180),(25,314474552858389679604389625860),(26,959377234502000793),(27,1085491218744877209),(28,140203907703009),(29,136351925076019),(30,69827108970527),(31,8523571257),(32,76775940216086230847529086),(33,972894630990676124),(36,145138219417609),(37,145140366901257),(38,954869236425367636),(40,11275534473),(41,13423018121),(42,13423149193),(43,14942425699690299621380),(44,68725181661261),(45,5213153742139295092640780224110728),(46,1747438439814627332),(48,1842014031989407748),(49,14647012061241271402500),(50,213312839319556),(51,17114333248),(52,38388006751550968082898948),(53,12886147129),(54,77077913200373682459181209),(55,4685896379821946290180),(57,13691617436),(58,13503588680687833325599),(59,123157382684724),(60,8301994212053134778540),(61,37783101209958976860930100),(62,136351522816057),(63,633893310161420840716457025689),(64,72846599188873469018726559),(65,222656339492894),(66,61029204221977),(67,752701396206807393104721936416),(68,65289853477495015019356313),(69,959373385405841557),(70,72846303896839356083912868),(71,959378883769442473),(72,1769956437951479812),(75,12080996517),(76,8892389116999288619184),(77,8892235973167320187033),(78,136354475212895),(79,69822746894383),(80,23576857594774246886965252),(81,42336096952345),(82,56826302738908812119932965),(83,11476992165),(84,562985691710423069),(85,13020446739),(86,34088618729491),(89,1783467236833591300),(90,30789681291295),(91,4612127424523291688964),(92,8892344070555641061536),(93,8523571262),(94,72846082535912671397937305),(95,106663500800149),(96,1071984270166769703),(97,873787398487720084),(99,959370086871015577),(101,1035879045948416041),(104,210472778704296257388619669508),(105,83419017869234500008083474),(106,10182981046451145187346),(107,873797844385079445),(108,959373384130699413),(109,873797844385112213),(110,959373384130732181),(111,15772033199),(113,1035911485299564597),(116,116556554797076),(117,116558635663509),(118,123160269275287),(119,14124710800984834217077121922566864900),(120,46732801286169),(121,1823999633479925764),(122,6107160601),(124,960678044660714827232160587780),(126,46733002686495),(127,23576488659887275137712132),(128,18611139240499724157555140947368673284),(129,1805985234970443780),(131,4686035998008270299200),(132,68725584076829),(134,38388006895683750693699608),(135,30788473266196),(136,54431530131476),(138,972894630990749858),(139,574473698879504697858763071641),(140,574471886302535611694217109640),(141,8523595823),(142,201765618565150),(143,1747465382077366276),(145,557138306830746684840423358600),(146,102262635249746),(147,8523571259),(148,65289853135151067010867236),(149,213860246470686),(150,217708537167902),(151,131953275003048),(152,1085491218744877225),(153,225328059175747842285173432324),(155,215509513912350),(156,123158187991104),(158,1751936541212688388),(159,986394981894955163),(160,1787965338231652356),(161,7158192487895150117023),(162,986394981894971547),(164,986394983572717723),(165,1769950939722170372),(166,163423802475829897463320428548),(168,1270046982970499095),(171,8892344070555104092313),(178,9371900862525074284635),(179,19948973304261590514810884),(180,314474552489441286232543232004),(181,38386973859985279450308664),(182,8892389116999288594608),(183,23576414872910430543773720),(184,172884213550852796534602243949049405440004),(186,1076487315944407203),(187,237712598388891330329757057028),(188,544964694386090003),(189,17046683768),(190,216060678782980),(191,972894631259185314),(193,51682549948447),(194,1751946989861617668),(196,12483231802),(197,9445746390015396536382),(198,5192893615759983984531638177931433),(199,72846340961481884079562888),(200,2576175533086734860636024220319748),(201,9371810783939551150250),(206,1071985917823385756),(207,1076484020496883872),(208,8892375605650247917726),(209,8523571222),(212,1008911879848820769),(213,571992890830946335),(214,10625756950164884652056),(215,10625896596390231154716),(216,20771155060631400099155115982893334532),(217,7121285485099551572116),(219,14462819373070820950046),(221,1787979085415464964),(225,105563922063512),(226,864790095777169460),(227,954868680360681536),(228,554655173086694864564186710164),(229,193138595101828088074137124868),(230,1906771832616264286537480967405586),(231,77379554359468630784417945),(232,314470623812568932016309551134),(233,22971952030670855738720260),(234,963150901760694301900329451550),(235,4686036006804161781764),(236,1751970081485447198),(237,213861655527428),(238,4685977456158769004574),(239,2089050),(240,15952318135841326992377609119970009096),(241,227806659927640986616747671556),(242,68725584338964),(244,68725584339004),(245,131956428636255),(248,4899495972),(253,94569275629730),(254,8892344075503913148573),(255,544964695325745172),(256,4362559513),(260,140203907702970),(261,2587200901325506140908254995742686302023483545),(264,1071985916481126555),(265,1058458074095050908),(266,2576175533993539838248096891240452),(267,109959484973125),(268,900769958958088212),(270,21104029944759379477345926459632746500),(271,6577365011),(274,188186231035255650212670251012),(275,752701396169895883961522225160),(276,9371954912322638561405),(277,140202765910090),(279,6510231583),(280,8523571225),(282,1117021362528796729),(283,314474553079696556497685430276),(284,15704490083),(285,77380144655277889911382176),(286,37781293320950063128870916),(287,307038147393944822736010575876),(288,9408924974307637420213),(290,139650863153215),(291,14228111443),(292,572025876515299332),(293,314474551935822764848581935108),(294,139653010686076),(295,37480832956149360251600900),(296,213860581916676),(297,13626128583350277216233627902372184068),(298,2515206977083731698748580476256260),(299,737844302162181460226912567322),(300,25692219515670119061798916),(301,2008161595899615007554243760717828),(302,9445818464106874265801),(306,1058459173606678686),(309,1703910590519628748094148406607876),(310,38388006751550967881474052),(313,14352138905328686735406),(314,562999986904825860),(316,4686036011200463413252),(318,188186230407953749620159610884),(319,1008911882130751584),(320,8781708630563980001436),(321,139650862645342),(323,918837140468916378),(324,1247538881176502276),(326,770200752592740402),(328,571987942156083236),(329,122608902725799),(330,179775386009630),(333,274851403513696068247367155716),(337,12175328522440708546626),(338,69822948122649),(339,58034637992479510613082132),(340,102266125508775),(342,8892344063958369771673),(343,139650862645311),(344,30146615845181663144001649294737274715635636731925),(346,113262651236539),(348,68725584339017),(349,572019280452116521),(351,9408924974309583626430),(352,11216124835161333678124),(353,1058472919582498986),(356,7181393979),(358,1080969471806275641),(362,864788446912544936),(363,131956428742752),(364,18777313066950399696862055333311528984),(372,1751937640858533892),(376,14462819362624118571073),(377,68725584134173),(379,1270046982769172501),(381,633898146676455121516401901736),(383,1747465379996991492),(384,4631060533),(387,1080947481573720121),(391,1884280),(392,4686017983609693544508),(393,1013423178809458849),(395,8892402627797768200368),(398,9371810779537477427252),(399,1769966883714555908),(402,8523497503),(403,1144019870548713524),(408,596758131887785350791488250025),(409,72846082535912671599206553),(413,1751970079539052590),(421,1769983375986360324),(427,1080962874736508985),(437,1144030867007455301),(439,414377900465430553),(447,1080956278068961333),(450,562984042241605677),(452,6510305350),(457,563003285842599981),(462,58337681405927365620785305),(464,8892389092256921264297),(468,1144046259230605422),(469,14228742341),(472,1080987064193392713),(475,6174711858),(483,69826572148783),(498,572025878663045185),(508,7158151941202839290006),(512,8892389116447317893286),(514,633900262407274883261364699288),(518,132506923622570),(521,70126220906305177406480579),(522,132507192058014),(527,1468227909583437895),(530,5503410211),(532,8892402623947866644649),(533,1040442578087477443),(537,129208119943343),(543,11953868503918762827842),(550,8892375605649106927774),(559,1058449279075770522),(563,596756921522908011636685324451),(567,8301940162808614428822),(569,918840439607877786),(570,17046683761),(571,2089084),(572,9150449850652828827709),(573,9445818464107142906029),(577,9445818464106941522125),(578,132507192090782),(584,17047617662),(598,69824491937865),(608,131948912320607),(614,1144006672785547321),(616,72846082535912671599263897),(617,1058472919851032734),(618,105564391546937),(620,633887567320965733768578203806),(622,1071984270165729319),(630,7181320227),(646,1008921229322191048),(647,1080978823360118984),(651,1144019870548484148),(672,30789882634260),(674,45634497740838),(676,1648379043718709279),(689,10134478939),(690,1008922877649477716),(712,50033483948105),(732,6577414197),(739,69825095802911),(747,8523522127),(751,6308929567),(756,66524480446500),(761,60452489771355546346242068),(763,954862088324022309),(767,8892402623949342900385),(771,46733002711075),(780,382836758209134611),(782,50583239802930),(784,29924345512703687286759474),(787,1144050657679835199),(789,54429584105517),(790,4685765762786624135200),(792,69826370871343),(795,69826572197935),(800,8523358239),(802,562996688168656921),(805,837753102098194490),(833,8892344059559786389657),(848,140203505017002),(851,72846562322403621298774185),(863,1085495065357181009),(881,569490804491656017881661161500),(882,72846340749793457857699976),(894,1080969473886650427),(897,9445746397715535241369),(911,53880633597987),(921,3252489),(923,98959805005829),(927,3186987),(933,72844901930781155104465056),(936,3252501),(938,3186971),(946,8523726939),(949,3219805),(954,68009936495060139323367560),(963,3252551),(966,69825498456095),(975,436899197338927177),(976,3187055),(978,9150593983987880329397),(998,69822948245529),(1001,614091105568215146606508966081),(1007,6308798531),(1015,6510305305),(1022,58337681405931763935813792),(1046,16108044413),(1048,105565599555678),(1052,139653681234045),(1060,382836758209175577),(1078,69823350849561),(1192,8523726907),(1193,869299194237984922),(1196,8523571265),(1207,53881774612516),(1208,54429852565557),(1210,6107602949),(1211,5570592804),(1213,102258339913733),(1216,69825498669118),(1217,1148524020402397338),(1218,14966317118),(1220,68725651284027),(1221,98966248038457),(1223,696325),(1225,8523751503),(1226,8523497551),(1227,8523620414),(1228,136352328220729),(1229,8523472958),(1230,1144036913785069742),(1232,69825498570784),(1234,572010485164761120),(1235,1736709),(1236,810731504132890662),(1237,30789882642452),(1240,53332488708122),(1241,508960090515644448),(1246,8120606725),(1247,8523595841),(1248,8523620417),(1249,983045),(1250,8523726913),(1251,4095469952427918483488),(1253,8523620411),(1254,53332488708128),(1255,918838790139060378),(1256,50583239729188),(1257,8892344075503443386521),(1263,68725651284021),(1266,544971292999589924),(1267,46733808017433),(1271,69823350775843),(1274,7859195713916340969522),(1276,959370086870974617),(1278,8523726945),(1280,6174711828),(1282,6577365042),(1284,12818833502),(1285,6174711876),(1287,50583239802953),(1288,6308904985),(1292,270246767524913172),(1294,1071985917622288581),(1295,6577340469),(1297,74960485181075215703277716),(1298,270246767524986921),(1299,508960090515800137),(1301,17047568510),(1302,131956429430987),(1307,563003284097818649),(1308,918840439003750548),(1309,6308978713),(1311,131953878605882),(1312,98967321804837),(1313,6510305302),(1314,8523595835),(1315,837768498012176421),(1316,12483723315),(1318,69826370871355),(1327,66524614664214),(1328,68725987065885),(1332,270248416993779748),(1336,15705358435),(1339,8634085149373720117373),(1342,1040415),(1343,6308806681),(1344,69823015378970),(1345,16107864148),(1347,72846562326919315621159088),(1352,123156108107928),(1357,69826371133531),(1358,8302034751047589240992),(1360,9445818456959444754633),(1361,8523571270),(1367,562980743303954461),(1371,562980743304069149),(1372,35738289111085),(1374,8523620383),(1375,61026653847599),(1377,68725986730013),(1381,1153054011328946352),(1386,69826572542014),(1387,130857655820451),(1391,4464440855001540362265),(1392,92369178271801),(1394,139651869827258),(1397,4611978786491987329072),(1403,98967321780281),(1409,17114595424),(1410,17114234932),(1417,8892402627797767954601),(1424,6577414194),(1426,69822948245526),(1430,13624737991),(1432,69822746869791),(1434,70126220762172394527023240),(1435,69825297080351),(1436,69825297129531),(1442,1144037462735388731),(1446,837761897788293177),(1448,130857655705763),(1450,69825498677327),(1451,50583239565331),(1453,136355146301539),(1455,46734747705364),(1457,1008911882130546798),(1459,9372026982009962094644),(1461,7449755727),(1465,6308454419),(1469,864788446912536744),(1478,873787398823288983),(1484,15973834795),(1488,123159329726664),(1490,15973834827),(1496,508960090515644445),(1500,16644915320),(1502,12027849146543121170498),(1504,6308831299),(1505,68725584339012),(1506,563016477834649641),(1509,13624737989),(1511,68725181472797),(1512,68725986779165),(1515,8892344068356080902325),(1516,698225990808482368784529850389),(1520,737844302235972945069583220773),(1525,954862085169905721),(1527,7181393970),(1532,270246767524782099),(1533,4899495958),(1534,30789681405974),(1538,5503361059),(1541,445889352217042980),(1543,900818889641361465),(1551,103366643630143),(1553,112162871140533),(1554,959370087072440473),(1555,918837140670292132),(1556,6308929561),(1557,68725986992188),(1566,70126184012814281074090120),(1567,69822746869807),(1569,574473998380472121307271938070),(1570,71939609532131683140452521),(1571,306275564543836180),(1572,69826371133519),(1573,69826572460111),(1574,5704753181),(1575,382841706615603229),(1577,117111478722713),(1579,869299194237984938),(1580,7969822190145497145480),(1587,32439351427094),(1592,8523726895),(1593,8523751471),(1594,69823350874137),(1597,544971293200793622),(1601,9372026955621683495024),(1602,68725181423645),(1603,68725181521949),(1604,1058456975590129826),(1605,1013427027838517396),(1608,1144046259633258559),(1615,74961259993876903796998308),(1616,112163139592379),(1617,1085491219281576092),(1618,139653413601466),(1619,69826572410959),(1621,112163139592373),(1625,8892402627796626956457),(1629,4464440851152175808532),(1630,1008911882130546746),(1634,88517196365904),(1642,72846303896839356083912840),(1643,112712626946228),(1649,15704490097),(1650,16108044412),(1652,8389304349),(1654,9371702626621201907734),(1656,1966314),(1660,126458870620255),(1661,139653010128991),(1662,1144037463540842554),(1663,8670956115124821647541),(1667,116560715472954),(1668,131955623329875),(1671,1144019870951866494),(1677,959372836052836505),(1678,72846082585455016682102953),(1679,128658296160306),(1683,756672911481724981),(1687,1144013269855313977),(1690,130857655820461),(1695,954865385785245754),(1697,10201006085),(1699,918840439003709588),(1703,1144030863786229854),(1704,72846451614928575923609761),(1705,46734747664413),(1708,102264782405655),(1709,14228095059),(1710,9371954898027645567102),(1712,414377900465627165),(1719,16108011645),(1721,1008911878170869854),(1722,864793391560359999),(1725,53882445512727),(1726,69825565515832),(1728,102263105224767),(1735,116560312819764),(1736,1144019870951866462),(1738,1071985917756203166),(1739,132506923622602),(1740,72846082535912671397879968),(1743,139654083887229),(1745,8892344072204908503199),(1748,633893007081312119729128022171),(1749,1966310),(1752,1080966173674045534),(1757,864793395117137981),(1764,1008908579635978298),(1766,123709353599129),(1771,6577365045),(1774,3136315825087020687397),(1775,123709353795737),(1782,103366643802266),(1783,9445818464105330499755),(1784,1058448727709048926),(1785,10182981076687983411221),(1788,1058448727910678691),(1795,69825498677279),(1801,1053965472335110204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a131c0391605 0xe4c30a867b045e 0xb6c36a8c0514c2 0x146c4de892d0646) (w 0x1baa117c00f000a 0x1f1c2c68a61047a 0xafc2d6822f117e 0x1436d83d30482)) (q (w 0x98c104835d001e 0x2e94115406780ce 0x19e03386910072 0x76a104cd2711a9) (w 0x17405b857716e6 0x1bac33e867b0722 0x24b42c6851b0b5e 0x22d2115c91b0fc2))) (q (q (w 0x12117c8bf0b1a 0xe4033800f0456 0x282c3ea400f8db6 0x1e340e840398052) (w 0x3c0bd864d0d62 0x33fa033c5130b3a 0x841f184791412 0x126c6cb892a8457)) (q (w 0x19c0028c2b0456 0x5ec04e89890312 0x24fc483859d001e 0x1b72033c0211242) (w 0x84445422b8042 0x90601088bc847b 0x15aa129c021120d 0x8447b42638042)))) (q (q (q (w 0x9c6010893e84df 0x24e2147c0210e35 0x8449942978042 0xaae0108566853b) (w 0x248215fc02111c9 0x8445242c58042 0xc36010871885df 0x327a18ac02106b5)) (q (w 0x843e9432b8042 0xcde01087a4866b 0x2ee21a3c0210c4d 0x84016434d8042) (w 0x1060108040805b 0x2d6a1a8c0210809 0x8401d43538042 0xd560108a228077))) (q (q (w 0x1f204ec0210139 0x844cc407d8042 0x86010823486b3 0x36c6a38a3903f5) (w 0x162400240db80e6 0xd6e2c08004846b 0x5ea1afcaf705dd 0x2d340c443639a5e)) (q (w 0xd9e5f5825286cb 0x1021b4cc0f04dd 0xb3414b4041801e 0xdb64de89c2859b) (w 0x9721b8c5511539 0x18cc0c7425d8d32 0x2262ac8088831f 0xba12cc02904b1))))) (q (q (q (q (w 0x94068402f8c72 0x10e2a8804281a3 0x9c21bbc9a904e1 0x1c5456543838be6) (w 0xcc631f83308727 0x1fa02dc3ff00b5 0xd0c0c6407f8ab2 0x27e191809e831b)) (q (w 0xac2000c00104d5 0x1b4412d426b8b26 0xac624d800484b7 0x121cac4a30009) (w 0x173400243978942 0xe7e2e880048733 0x120a3c1470009 0x4fc002413b8276))) (q (q (w 0x5260a48004827f 0x120a2c1450009 0x161c00243a38b06 0x6e2b6801a800b) (w 0x84200cc56d0031 0x145410c421195ae 0xe9636886208433 0x632083c5b7020d)) (q (w 0xb7c000418d8c6a 0x96e367825a8003 0x10520dec1bd0c11 0x7cc36380d90246) (w 0x142c20982cf0416 0x366156845d009e 0x7ce4c5868300f9 0x1920a5c0fb0295)))) (q (q (q (w 0x265c162420b8256 0xeb63448c48874f 0x6600d801901ad 0x8f200dc5b102d1) (w 0x51c1b943218642 0x140c1cc860c875f 0x51c1cf83a2876b 0xef60dc84148777)) (q (w 0xf0e24484e11879 0xe8a1e4c11b04e5 0xad41b943d18292 0xbb419c835e87ab) (w 0x2ef45b582948673 0x146c3b2811b064a 0x14042268116852b 0x25631f82d3012a))) (q (q (w 0xd6a08bc5b10219 0x19621afc3970732 0x4ec1d143d7872e 0x4c13282c287b3) (w 0x262c190824084cb 0xc8622a854e8587 0x5c21edc0030311 0x2821eec3cb079a)) (q (w 0x1bcc4cd81810532 0x1bd45408361070a 0xed415a8a491156 0x7a437584b50b4a) (w 0x1c540e083b3117e 0x2304161835903e6 0xd9c19187c7160a 0x1bc435f85ea8143)))))) (q (q (q (q (q (w 0x28461588b48303 0xc8c45f83670646 0x175c53e81368143 0x19e41c2c0910533) (w 0x2841ab87c718e6 0x168c1918b051182 0x22fc1b386eb0b4a 0x19f40b840a18646)) (q (w 0x2af425a85a10796 0xd641f186eb0de6 0x22d43e382c3020a 0x22fc1918b051182) (w 0x19c41ab43e18646 0x22fc37983b303e6 0xd641918b051182 0x63c01741f387c2))) (q (q (w 0x1dc53e82d887c3 0x4141f188b509e6 0xd5c33888be85b3 0x22da1f6c32307cf) (w 0xc8c03e83ed0c6a 0xfb458983e687db 0xc8c1ac81f30d02 0x16c3fe43ef80fa)) (q (w 0x65c1b8807300fe 0x122a02dcc590332 0x98451680730972 0x1a045b3865b0cb2) (w 0x15644e588ab07c2 0x230445a804f0112 0x1964010407f960a 0x1a0435388bf0cce)))) (q (q (q (w 0x2840f983ed00fe 0xfbc03e83590586 0x1a1416c40218646 0xda401083570d0e) (w 0x2304161835900fe 0x28403e8323160a 0x22dc1f783ed03e6 0xac403940218646)) (q (w 0x22da03fc6591a6a 0xa3432d40a18646 0x2d9c2d680bb0746 0xf143798a450d02) (w 0xb8c1918b051182 0x230403b86f48333 0xb4c2688323160a 0xc6c161835900fa))) (q (q (w 0xf140cc802106f2 0x6661918b051182 0xbe01780930129 0x1f4050835907ce) (w 0xd5a04ac3230586 0x22fc01083e300f6 0x1ee1ac83230332 0x1bcc1ad839716cd)) (q (w 0xad437a85ad0b82 0xd6a0f9c8c10766 0x114459684df1546 0x316412182330c5e) (w 0x4c2aa8093033e 0xb1c460803f075e 0x22ac04a81f3080e 0xc8c58280a10332))))) (q (q (q (q (w 0xccc03d83670382 0x1f4161802106f2 0xf5a01fc31b06b2 0x2824460407b8d46) (w 0xc8c01f8077160a 0x24c66284068127 0xc6c34c86c709ce 0x1dc45a802106f2)) (q (w 0xd641698323007e 0x24e03e80a10c6a 0x83c62280970119 0xad41ce84150026) (w 0xd6418d82d30126 0x841bc807d0586 0xc8c0cc88ab0142 0xf344c9816e8043))) (q (q (w 0x26cc37a85a10796 0x1dc0108357144e 0x2541b4803f116a 0xc8c58288c1117e) (w 0xb0c082835907c6 0xfe34381b68043 0xad40098ca10285 0x19641cb83950562)) (q (w 0xa5a03bc43315ae 0x84138808d8ce2 0x2561cb82b48127 0x141ad819504c9) (w 0x25e03d82b11912 0x11ba050c9cb0311 0x18e402781c100b6 0x196202dc5590112)))) (q (q (q (w 0xd4c5904089872a 0x49c1b14143801e 0x90416d80930286 0x43416241278042) (w 0xe4c15a410d8b82 0xc3c31a810d0d06 0xd8c169810507c6 0x90416d80930286)) (q (w 0x6241ac807d0586 0x841388021024e 0x335c1da82b4821b 0x32841ed41278e2a) (w 0x1a0c1388241024e 0xb0c19981c1021a 0xd64049831b00fa 0x1a9c32c407d8042))) (q (q (w 0x19f41ee8996824f 0x4141f1867b14c2 0xb141b189c30586 0x841ac8271013a) (w 0x8603e810d03be 0x1f60448ad70291 0x10cc15a83af0025 0x254a086c39b00f6)) (q (w 0xac432f41438422 0x5be1cb835a8293 0x10aa0cac1030f31 0x61c0c141998886) (w 0x61e2e483208307 0x1bd404e83290271 0x2704162419f848a 0x7ce01d8b20836f))))))) (q (q (q (q (q (q (w 0x15ea119c6fd11a1 0xee446842438da6 0x307c05d4261927a 0x14fc5e5800484cb) (w 0x18d4106862e851b 0xafc0db817a8587 0x1f40a38484836f 0xb1e158800500fb)) (q (w 0x26004841d0399 0x26540968787177a 0xe540cc41cd8306 0x2600482948333) (w 0x18a14ac0c503fd 0x16541b7406385be 0x47608e868c85b3 0x16a2190c5cb0bbd))) (q (q (w 0x283c2368d5309de 0x51c1d143238876 0x1a9435183578026 0xd9e1cf801286c7) (w 0xd8e35286a306c6 0x25ba1b4c51300dd 0x94a1b7c6d51bba 0xd4c12083719bae)) (q (w 0x8fc2e083c8873b 0x70c1d143af80ba 0xbea1e4c60d0387 0x30fc0ee43cb8c6a) (w 0x14542ca8d60879b 0xb8412c801e87af 0xdec5f089e4803f 0xdb43e342dd85ba)))) (q (q (q (w 0x9c62387c686db 0xda2013c029004a 0xca4474437b957a 0x145470381d087c3) (w 0xbe21f3c58b0b62 0x1b52088c0d10222 0x2d42f643ed803e 0x170403740b58b66)) (q (w 0x3ec015406f9162 0x4b43c38141083e 0x281463986070c2a 0xae4c982db0642) (w 0x2544592831f007d 0x76a07dcb31148a 0xc7e5af80650192 0x310a1f7c1eb1b61))) (q (q (w 0x34fa1f9ca451ab2 0x5bc1ab43f5948a 0xb6c09580f882df 0x147428f81ca81f3) (w 0x154424541cb8a8a 0xfde020892e86af 0x6221fdcb5704b1 0xa246f943fd854a)) (q (w 0x29a417c84390702 0x7b4309866b0c4a 0xb7c17082588513 0x22fa17cc6d50c8a) (w 0x356c50f4381802e 0xe9417c43ff8472 0x33c2a081850a62 0xe9600b83fe85f3))))) (q (q (q (q (w 0xffe48186671211 0x1da1d2c3a50701 0x80c63d44038d1e 0x71445685170802) (w 0x1bc3e688ab0806 0x3dc2a6832108a2 0x230445888791b1e 0x1be1d280210f8e)) (q (w 0x2d7c453842911f1 0x223406782db03fe 0x33c1578a5e819f 0x33e4468d5b01ee) (w 0x6fc0fe83b506cd 0x120c23d82cb00e6 0x1a3c319850b150e 0x96c6eb41bf8e2a))) (q (q (w 0x321433e867b0642 0x1a3c01080cf06da 0x22a2067c06f074a 0x33c447804101e2) (w 0x1da067c06f074a 0x236400188c70346 0x21fc48480f718ea 0x1a3c03780cf1216)) (q (w 0xd4c1b8406f874a 0x10a401689e6819f 0x33c347884905de 0x8f40bd8c75057e) (w 0x84037824104a6 0x33e17c805c80df 0x3c61ad839507a1 0x375a037c6db00dd)))) (q (q (q (w 0x71600b83810472 0x1bcc0ee8a49157d 0x6fc0de851700fe 0x1934358855f0a16) (w 0x34a0dec8c10d1e 0x2cc12d8751043e 0x6f4457843b0cfa 0x41413a83690b5a)) (q (w 0x23041928ce90f8e 0x363c01088bf00b2 0xa62069c1c500de 0x1cbc0258223040e) (w 0x1b5430c81db02fa 0xb6c3f888a71482 0x122c1d5865882fb 0x142c0be81bd809e))) (q (q (w 0x41423286330abe 0x844a1868f00de 0x3420bec1c501a6 0x14c430a84b50c56) (w 0x85c5058c050daa 0x846ad82db02fa 0x27c09b40d181a6 0x19ec2eb83250122)) (q (w 0x1a3c0de417d8a26 0x92a0dec55f0c66 0x19f40be41c5864a 0x3f412d417d990a) (w 0x91c02c82db1bae 0xdb433e8c8502fa 0x34606880d30042 0x186402e825905d1)))))) (q (q (q (q (q (w 0x181c33e8c850cf6 0xdc46c40d383da 0x3f648487d504f2 0x17412884ad0675) (w 0x19ec55782910002 0x19f43ea88990bee 0x23620bec9091162 0x1f5402681fd84f2)) (q (w 0x5f447542079212 0x231c103810501fa 0x22c448480210006 0x1b6c068890b00de) (w 0xafa07ec39d01a3 0x270c01b834704da 0x6f20bec17b04e2 0x5f417741bd8a16))) (q (q (w 0x344120806f037a 0x1ba451240fd81fa 0x94c2898271141e 0xad41ed417d84de) (w 0x9c416986830726 0xafa0dec6350482 0xbbc0de834700d2 0x3f401082db02fa)) (q (w 0x90413889c300de 0x1be36d80d102f6 0x6141f640d1916e 0x19f4642867b00ba) (w 0x1874067888481fb 0x3f436786d100b2 0x38c33e8c850c0e 0x344037892d0fc2)))) (q (q (q (w 0x38e037892c819f 0xf0c10e842911bd 0x18fc027867b0bae 0x34c2af850b113e) (w 0x3f2069c7e10cfa 0x34c49740fd8c0e 0x26c149868281a7 0xd6419c89d3055a)) (q (w 0x1bc06980e28137 0x26e06880cf0136 0x3241b781db05fd 0x32145078b5f0b46) (w 0x1f8447885130876 0x1bc068809b125a 0x145450f8b048137 0x3c0378a7103be))) (q (q (w 0xe413a409b8136 0x10fc38f40c98b26 0x18402e8781027a 0x34628e851f019f) (w 0x26e04d806f1201 0x7a069c04d0671 0x181c36a867d190a 0x1bc04d830e803f)) (q (w 0x2c1408388c080df 0x22d446083e5117e 0xb6c04dcb05117e 0x16408840e380de) (w 0x33ec1bd40598c2a 0x1cdc088c9231286 0x1620bec0e300de 0x281402cc6cf0c2e))))) (q (q (q (q (w 0x38e071817d0cfa 0x5f636d806f0136 0x7e36886d3003d 0x7c39b805901f9) (w 0x3f649680598cfa 0x19ac1eb83fb0a59 0x248c49a858b180a 0x77c007801f0a2a)) (q (w 0x26c0be80fc803f 0x1fc4088409b80de 0x189418080ce81fb 0x89c025817903b6) (w 0xf8c02688990bee 0x1ccc02e8003118e 0x19f404887770166 0x22c4561867b0faa))) (q (q (w 0x3c48581fd1212 0x1f5423286b107fe 0x242403788ff1162 0x16741db409b8136) (w 0x26e010809a819f 0x57c0488c3f026d 0x1bac369853316aa 0x283c703867d0cf6)) (q (w 0x2304457859d0876 0x2c1445f87c7116a 0x1bc04d80e30223 0x1b6c00f8d1e81c7) (w 0x38c0ef800f0a2a 0x84037809b0222 0x11c03a8170803f 0x22642fb82270522)))) (q (q (q (w 0xc46383e3009a 0x19ec04887a30eee 0x22c433e8ac30faa 0x3c48581fd1212) (w 0x1f5435883ff0c9a 0x1bc47f809b11d6 0x26e00f88b11212 0x231c04d80d306b1)) (q (w 0x7c45889090006 0x9c406782c4803f 0x274614409b85b6 0x1bc04d8240813b) (w 0x22ea00fc01f04a6 0x1be00f88bf0ce2 0x263c49d802b1285 0x1bc00f846500b2))) (q (q (w 0xc7c1b7402b8042 0x85c49d8d5b1aa6 0x7c013805911f2 0x7c049802b00de) (w 0xae00f8dab0db6 0x7e015801f1505 0xae28586330d85 0xc94256829f0239)) (q (w 0x16628d80bb0eca 0x63c54382cb0025 0xdc6d18051082a 0x1d92037c6330aa2) (w 0x22ba049c05903b2 0x8bc037809b80b2 0xac04d40cf9176 0x26e45d868f0e2a)))))))) (q (q (q (q (q (q (q (w 0x22d40e985b114c1 0x33c375809b168a 0x7c00b86670cf6 0xf8c46087c7117e) (w 0xf3204dc8c1063a 0x2924067c3c51662 0x199c34780771156 0x34e45d88bf002e)) (q (w 0x2922071c09b1182 0x1a341458c3f02de 0x199c33d805d0f42 0x266c05485ad002e) (w 0x44633e89bf0de6 0x26c07188ad0a2e 0x19c446087c7117e 0x56c0e9409b917e))) (q (q (w 0x16c43758a450bde 0x139c58988b5045e 0x5c33d80990d1e 0x18d446087c7117e) (w 0x26e04d82d307c6 0x38e05c83bd0851 0x26e45d809b064d 0x22b43e38111117d)) (q (w 0x111c6e680728223 0x18d402780d90916 0x44206cc5510a16 0x230404d80d30a2e) (w 0x16aa04dc8bf0ce2 0x58c17e40d3832a 0x142c1ab411182c2 0xa2436a415b8c66)))) (q (q (q (w 0x7c4023806304aa 0x10b4022815b11f2 0x184c3bc8625044e 0x149412780f30166) (w 0x19a402c40459276 0xf8c037804511f2 0x57c13d88a71276 0x7420adc9ab0bd2)) (q (w 0x19a425984b512ee 0x2d1449182550b62 0x290416d803d02b6 0x7420adc02707c6) (w 0x1ba409b81bb0b8a 0x8842f4803d040a 0x2cc048866703da 0x19ec07987790582))) (q (q (w 0x225a0b0c67d0212 0x58e451806f00b2 0x58c44e858d16a9 0x2440b0803d026e) (w 0x19f433d8109013e 0xf8c013815b0cce 0x34a01ec09b003e 0x9ca069c7f10222)) (q (w 0x93c02e81d90c62 0x3fa0adc5c70fe2 0x15dc20b83c10b8a 0x1b4c16f824307d6) (w 0x1894058815302b2 0xe2c4b88a1905ea 0x171c3f880d302b6 0x1d6405781408163))))) (q (q (q (q (w 0x185c30a8bd90af6 0x12ac3128c470d9e 0x17e02f84b3096a 0x2be47382af1571) (w 0x2c40d381111349 0xd7402f80af02b6 0x229c52088e70412 0x26c00f85250fe2)) (q (w 0x27c0b0405f807a 0x1b4c2be40af912a 0x7b450c82f505ee 0x4d428d857c8163) (w 0x2c404381ad17f2 0x4dc2e286f10992 0x277c2e383c10b1a 0x1d54057838d00d2))) (q (q (w 0x24402e87790ebe 0xc084802701e6 0xf402f867b0cfa 0x17042ba403d8136) (w 0x6ec3748bd880bf 0x18c00081ff05ea 0x2f140f681f1008e 0x424081875b0166)) (q (w 0x2da000c67b0cfa 0x1bc0bc892503b6 0x89c00088fb0096 0x1740f6852507c6) (w 0x24439880f30ef2 0x19ec33e87f50212 0x24f43478659091a 0x250c4548667126e)))) (q (q (q (w 0x10c42a888fa8003 0x16343128063124a 0x4a44ef897105ea 0x7b400088e9071a) (w 0x1fd433d81090166 0xf44a188a90cfa 0x2ea000c09b003e 0xf628d80930306)) (q (w 0x1054040895111a9 0x1c5458986cd0d02 0x162025c2d30c6a 0x38c47c806997de) (w 0x732040c2db1276 0x16c428d838900d2 0x248c2d88a451302 0x27c16d801f0102))) (q (q (w 0x2ea034c0010136 0x1a60348081855e 0x18d400b868f1625 0xc9408d811c810f) (w 0x146c2e08765132a 0x1a4057c6670127 0x2c65d0865880d3 0x16e00f834f00b5)) (q (w 0x24f405bc041002d 0x600080691286 0x1a62f4815f1355 0x2b7c13b80a30089) (w 0xde411d88d4808b 0xe7c2f48a450026 0x70438183b50b5a 0x11444640a38e2a)))))) (q (q (q (q (q (w 0x290447c80690146 0x9c03783e3114e 0x14fc5248294804f 0x196403b8bcb1126) (w 0xc00f80170d1e 0x9e00f806f004e 0x24c4022c36300ed 0x449d8c830cce)) (q (w 0x9e000809b004e 0x19a43ef800b04a9 0x1dc11c89350c4a 0x149446a87f107c6) (w 0x1bc43408a41003e 0x19a416d825480d3 0x1fc41f18077126a 0x1bc4051c68111aa))) (q (q (w 0x404d8a4119f6 0x26aa071c027168a 0x1a340b889a10216 0x1de43d3822700ea) (w 0x29844fe811b01e6 0x291c6e4889312f6 0x19ec34780771196 0x19f41f180170cce)) (q (w 0x2d14000809b01c6 0x1a0403b40e3804e 0x1d409585bb0de2 0xa44498805d0f42) (w 0x199c33e867b1586 0x320c451891f03da 0x9c071893b0fd2 0x5a013c0010136)))) (q (q (q (w 0x100c00b4077808a 0x12e025893a81c7 0x1dc468410b810e 0x12e085804b0006) (w 0x7642f8815d00b9 0x7bc49a84e7096a 0x28c20186c70302 0x1bc434088d50fe2)) (q (w 0xddc26e8a7e80ef 0x29f403b40a3911a 0x18d44918cfb148a 0x12c49d809b05a6) (w 0x1de00080270136 0x27f44cb802f07e5 0x232c6e48a490a1a 0x38c0b6807b0132))) (q (q (w 0xc1698635002e 0x214095402f8096 0x46c02e8a7d07ba 0x298433e867b0dea) (w 0x1fa41f181eb13fa 0x12c03b802f123e 0x9e01380010136 0x10cc56b836707a1)) (q (w 0xbe347807b0112 0xb6c4df8d7b14bd 0xbc11c804b855e 0x1de473809b0412) (w 0x142c36380df16f5 0x216347865b0c66 0xa9c55b802502ed 0xbc6dd8a490dd6))))) (q (q (q (q (w 0x149400b867d0cf6 0x26c03b801f0bca 0x9c000824d004b 0x1b1415082d480ef) (w 0xbea06fc65b08f6 0x37c3198ba11bde 0x5c347865b0cb2 0x94147807701bf)) (q (w 0x1f7a012c0270002 0x2cc3128063042a 0x302c17a829102ee 0x1bac33e867b0222) (w 0x228c47181ed071a 0x1494012893b0fd2 0x9c000809b003e 0x1de14780de804b))) (q (q (w 0x772025c04b11cd 0x19041578613013e 0x26c01388e70096 0x27e0e186088097) (w 0x15442858245130a 0x2f2c4fa40d981b2 0x914524898506b6 0x7c04d8dbb01b2)) (q (w 0x364017801681b3 0x37407680c281b3 0x1fc1088ad70746 0x5c0cc868f04ba) (w 0x1b0a06ec003197a 0x5c34780b18162 0x12c06c828f01ba 0x404d801f0c6a)))) (q (q (q (w 0x134a012c025004e 0x3661dd804b80f6 0x4001882d11a2 0x1baa06ec93b0136) (w 0xe3406e891f0622 0x26c012893b11c6 0xbc49b4025804e 0x26c001866711ae)) (q (w 0x9449e89430002 0x35740718076804f 0x9c49e89430002 0x24f44a180b7004a) (w 0x105c02f4001804a 0x1b44369800b0c4a 0x19cc33a825501a6 0x14943f884650bca))) (q (q (w 0x2904358837f003e 0x3e2005c0010136 0x229c00586370b8e 0x4653809b0fe2) (w 0x2232005c0010ce2 0x2c02d80258462 0x2e00086710102 0x60c0d1814b007d)) (q (w 0x146c3b280bb180a 0x26c3f885c11782 0x2e000800b11f2 0x2c013c6710001) (w 0x146c00483888017 0x11944e589810b62 0x46008820a8013 0x23e451389b30b1e))))))) (q (q (q (q (q (q (w 0x329c2d886870012 0x43f889231536 0x2600086710016 0x239c46a8d7505b9) (w 0x1904041877301b2 0x2352005c8e70c6e 0x1fc416d80fb008a 0x338c326800b19c6)) (q (w 0x4004809b1326 0x16dc03482828017 0x2c5a289230136 0x26ca017c00908ca) (w 0x1fc42db8bb10022 0x23e41d882bb1896 0x248c35888a7005e 0xf42017c0010016))) (q (q (w 0x13c1a78df10232 0xabc0518d810ab2 0x33ec4cb86f10d02 0x11649186390332) (w 0x2ec44d9811b0021 0x23e462587f10b6e 0x2c491802f008a 0x7c004800119c6)) (q (w 0x1b6c0008475004e 0x22da004c92d0003 0x5c004400b8002 0xe646a880128023) (w 0x1c541dd8aa10172 0x2ac56f80d4804f 0x2b5c04482c103fe 0x2cc3bb875100c6)))) (q (q (q (w 0x23c40f88aaf0122 0x5841dd8027090a 0x23340f6867b0522 0x19f40018525113e) (w 0x9e3f083e30d62 0x237c44f80cb13bd 0x35bc000801f004e 0x400480110016)) (q (w 0x23c2005c001125e 0x1934358813100b2 0x449780110016 0xe6415884d8804f) (w 0x12141d180050bfe 0x9c46683bb00fa 0x2400088b70006 0x4400582d30e2a))) (q (q (w 0x461c382f28017 0x4d4178848f0af9 0xb8403186f10a92 0xc2e0851b0daa) (w 0x2441c689710cce 0x1d6c02b87a70166 0x19f433d81090206 0x22dc46f87e10d62)) (q (w 0x121403f40278002 0x9c0bb83bb029e 0x277c46689270cf6 0x149400186670cfa) (w 0x237c3f085e5003e 0x44978001116e 0x246b7800b0012 0x16e40ef40038002))))) (q (q (q (q (w 0x24b46b7800f14e2 0xe0018001160a 0x6c2004c3250dc5 0x34433380750dd2) (w 0x1b3c07987a70236 0x17412881e705ea 0x1b4c530867d0cf6 0x19ec33e811b0012)) (q (w 0x1f8448d8cf914c2 0x1f416384728013 0x22dc004892e8017 0x7c29286b1125a) (w 0x46d580030002 0x2600780168007 0xc49686711252 0x25400240018002))) (q (q (w 0xd2a001c07d0016 0x31c4095400b8cfa 0x2e841e5401f83b2 0x1a3c21986590162) (w 0xbe333829c804f 0x9c4120800307b5 0x193404940458002 0x23402280578d62)) (q (w 0xbc000827102f6 0x672022c00104e2 0x270c124405b9a6a 0x9c415f817b0482) (w 0x1efa022c0450002 0xe5c1ea405f81ee 0x5a2031c07d046a 0x2d54011811d0066)))) (q (q (q (w 0x45c378811b1c0e 0x23fa011c58d0b62 0x5444e640338b1a 0x2cda034c9b11486) (w 0xd7c00940758b96 0x8400040838776 0x236151826a8003 0xc3a048c2311111)) (q (w 0x1cfc12b40018002 0x11436d8000812b 0x4cc04a40018042 0x862cb859900ba) (w 0x11664386370389 0x6a04ac2ed0001 0x1214364401b8b1a 0xa6c1f4409b802e))) (q (q (w 0x19f459c8a4d0356 0xdf44c480a90b46 0x7a411281e48147 0x154408a40b1812a) (w 0xee405440b38002 0x2ec33d8176816f 0x28c05b816b0cfa 0x4f205bc37d1312)) (q (w 0x2d4404540b985d6 0xe5415880791916 0x6a065c00106b6 0xb240ef401b812a) (w 0x8ac0078927119a 0x34e6ef800081a3 0x206ac97504e9 0x3446b740d9800e)))))) (q (q (q (q (q (w 0x1fa413a890481a3 0x346068892c81bb 0x1512076c6710465 0x29fc34084510182) (w 0x21ec6e486f11422 0x272c44140c191ae 0x94417f40f3911e 0x19ec22882050a9a)) (q (w 0x1a3c020862f19da 0x5c5e88c670406 0x3cc07b87cd124a 0x18cc0038d430182) (w 0x342060c00101a2 0x9fa079c28f01be 0x3cc6298041132e 0x406080d1048a))) (q (q (w 0x2bac09c40f9802e 0x1b1402082b71062 0x34453b868f01e6 0x3e467e8245051e) (w 0x2406886330182 0x1be098806e8183 0x3e638a868f0055 0x1c540dc839f06a1)) (q (w 0x42e31981a08213 0x34406080f9002d 0x1054167831681f3 0x27c00a839f0086) (w 0x142c31985511bbe 0x32cc00941118002 0xa142264117882a 0x7dc04f832b073e)))) (q (q (q (w 0x540598ddf0086 0x428586330aa2 0xac41ec8072802b 0x1a3c03d8659022e) (w 0x16b40498099059e 0x1ac432680411062 0x30428580d10c66 0x35c091404381f2)) (q (w 0x2cd40c7845b022e 0x157c1a4804f055a 0x13e000850b0c66 0x5a021c043002d) (w 0x30407c8043010a 0x1c404b404381a2 0x124433883ee80e3 0x7dc0ba865a810b))) (q (q (w 0x154403c811504be 0x10c0cc8071010a 0x28fa03cc00101a2 0x7e406d40978086) (w 0x27e3e688888133 0x264c11b87cd10fd 0x25c6cf8075013e 0x36403c80431a86)) (q (w 0x75c02f8b2480eb 0x10c6cf80910c96 0x1b6c00b807501b2 0x24c49e405f81a2) (w 0x98405b40758ce2 0x10c02f893d11c6 0x3b203cc04311a2 0x4021805f18a6))))) (q (q (q (q (w 0x269c33880788087 0x10e06886db0086 0x84a02fc6db01a1 0xd1418580d701c2) (w 0x33a03cc0011956 0x1a3c093409185c6 0x39c109808a812f 0x196c04480a71a8e)) (q (w 0x25c04fc00100e2 0x25c06840b38d1e 0xdac01840b78086 0xfd42d683a28063) (w 0xc2406280eb0062 0xac40538cab00f2 0x77c32c865b0112 0x34405980b70d1e))) (q (q (w 0xe8a018c0010086 0x10041078013028a 0x19640448b2d0586 0x16b403cc68f00f6) (w 0x34402180411062 0x16b46c840b38062 0x77c07980cb1bbe 0xc405980d10d1e)) (q (w 0x77c03b40b78002 0x4ec6ca813e8183 0x2fc18440cb8112 0x32c039828104be) (w 0x22432c82b10cb6 0x109407740bf8002 0x2a455c867b020a 0x242c6a782470156)))) (q (q (q (w 0x20c46ca88d711d2 0x269c06085ad073e 0x22403d80b3016e 0xc412280d10d1e) (w 0x2fc1d1809503be 0x1a3c03d865b014e 0xc606880310166 0x40688071011d)) (q (w 0x1a0433883a88157 0x77c01880ab013e 0xb8c07d409f81a2 0x28fc6cf80910157) (w 0xc4326809f134e 0x1a0450e409f83be 0x42488b63066e 0x20c42d683c88167))) (q (q (w 0x143c0598ddf1a1e 0x1ec0ef830d00e2 0x98405140718002 0x269c338890511c6) (w 0x19f4022407b9b3e 0x230c46888c71a0e 0x1c44d3807b11ae 0x77c021809f01a2)) (q (w 0x164c01940318062 0x23bc02c89248067 0xb8c05a827c808b 0x235c33e8a3b0bda) (w 0x16bc530867b0fea 0x10c02280230b1a 0x782011c0310c9a 0x11c2df8cbb17fa))))))))) (q (q (q (q (q (q (q (q (w 0xb8c50880f701ea 0x23ec454888f0a36 0x17940ab809311ae 0xf8c018864d0046) (w 0x34404b86db0d62 0x242a011c0010086 0x592022c8eb00b2 0x193402180230126)) (q (w 0x34436d86b10062 0x24f404888d08047 0x1b6c011864d0ce2 0xae4463402381a2) (w 0x15c0184071918a 0x17405c802080af 0x108a010c5990b2e 0x10c42298bc10ade))) (q (q (w 0x19f421280210c2a 0x23ec4c4837d0a36 0x15c3fa88d711d2 0x3c018864d0086) (w 0x16447a40218046 0x10c32680310ce2 0x17c0108d9f0042 0xcd40708ca28043)) (q (w 0x4c0cb839f0242 0xb2c16883b50816 0x1c541a280bd0382 0x23c00040138002) (w 0x8601080168047 0xc61d986f51a9d 0x35f2021ccfb0de9 0x1ac44a180910c26)))) (q (q (q (w 0x2aa02bc02111aa 0x24ec4a188d50fe2 0x34436d802100ae 0x48406282188043) (w 0x40ab81c11212 0x166197888480af 0x223a02fc32d1139 0x24ba03dc8a90682)) (q (w 0x142419a85ad0dea 0x1a0c19983b31956 0x8418d800702ae 0xc4a047c001194a) (w 0x34746cc8ae50566 0x162048c0011956 0xd9a02cc021011e 0x2f5c19a408f8732))) (q (q (w 0x55c165808f0026 0x14240c540138002 0x13442078cab0766 0x70402a808f8026) (w 0xc6c57084cd000e 0x16465287150042 0x324480409f8002 0x329404f810502ae)) (q (w 0x1ac405740a38002 0x164010807b013e 0xd400040598146 0x16602c892c806b) (w 0x1ee473833d114d 0xf8204fc32911cd 0xca446f40a3833e 0x223202cc0590042))))) (q (q (q (q (w 0x23fa055c8a70682 0x2be13a801b8036 0x23ac022803d023d 0x1c44d3801104ea) (w 0x158c02b40118d62 0x41068466807b 0x15e197888c808b 0x1c634c84fd0d8d)) (q (w 0x5a059c32d114d 0x205ac0010662 0xaa420640b787f2 0x431a8cd50dca) (w 0x32ac04c83028173 0x18d40b680450002 0x8b4181409985a6 0x2e404c845b0c5e))) (q (q (w 0xb4c31a816d1956 0x5c02b40998002 0x1a3c04c40b98042 0x8418d80070172) (w 0x10a04cc00100b2 0x5a021c9431b02 0x16404c8043012e 0x40bf8022812f)) (q (w 0x10540cd83348133 0xccc65585090d8a 0x18d400681570d06 0x2e6000871505a6) (w 0x25c05c808700ad 0x21e02c80210636 0xd9402f89cb0999 0x23a04bc0870042)))) (q (q (q (w 0x2cc082831b0022 0x70438a8055099a 0x2b84003809702ae 0x21e0008021010e) (w 0x5a047c0210146 0x4437a85ad00f2 0x27c069804f065e 0xf8404784d500d6)) (q (w 0x840438059048a 0x4404280428023 0x15c33883068087 0x4401080d300b3) (w 0x2f3c080406b8086 0x241421d867b0cfa 0x2f3c1c2407991ea 0x19e41e38a830cee))) (q (q (w 0x367c03cc9a700f2 0xc8a042c011147e 0x4b43b587330092 0x172c4a88c73007e) (w 0x356c37a85d70b82 0x3604484893b11f2 0x3404288d51286 0x179410d8011020a)) (q (w 0x164000806b0086 0x291201fc0110042 0xd9402f86710982 0x4401f80210922) (w 0x10e01f80210166 0x10c00081c10ee9 0x8418d803500aa 0xfc0108ae1007e)))))) (q (q (q (q (q (w 0x1c1968078806b 0x4141b284cd0166 0x4401f80350042 0x2b8400080430bca) (w 0xb3201ac03f0042 0xd404f80110ce2 0x24b400480118042 0x4600886db1b56)) (q (w 0x8628a879f1245 0xd6296802904e9 0x18a01fc67101b9 0x8a41d986f50b5a) (w 0x441cd807d12a6 0x5c06a80438002 0x36a2024c011009a 0xe6c4c183d30e16))) (q (q (w 0x3f202cc00105a6 0xccc02680590092 0xd141cd8105001a 0x12600080111a36) (w 0x16613a80af1215 0x10c02c89750fa9 0x59202cc3e3002e 0x102c1d980130176)) (q (w 0x1640e08715017a 0xe6c08280d900aa 0x1240368d1b068a 0x242202cc0010022) (w 0xf4009405f81fa 0x36402a805f017a 0x12403680591286 0x4468d83450736)))) (q (q (q (w 0x434000403d8002 0xf40088d6f0093 0x346c082803f002e 0xfe000803d0022) (w 0x24b202cc70d039d 0x31cc1c2406b8092 0x1b62c88d530cea 0x250c672806b0a2a)) (q (w 0x85c01e893b0fe2 0x134006803f11f2 0x1ae00080111a36 0x77c1e980590041) (w 0x13401f88f900d6 0x4468d839b001a 0x6d400c400d8002 0x4bc185840701c2))) (q (q (w 0x260c1e98c57014e 0x41a2839b03be 0xfc68d805e8033 0x4401e800d0032) (w 0x356c6a940218002 0x17943f88673047e 0x16649d89090cea 0x85c02c80a513a1)) (q (w 0xe6c010800711f2 0xf401f8909068a 0x8600080111a36 0x1c47c821700d9) (w 0x24244a180210a2a 0x6401f87f11276 0x4468d803d001a 0xb1c70940078002))))) (q (q (q (q (w 0x400883791846 0x1c6298564801b 0x52461140198002 0x1fa010c26908be) (w 0x5a01ec395016e 0x446128c23058e 0xf201fc0010692 0x1bcc11a81970d02)) (q (w 0xdcc1d9899d07be 0x4403e800d1bda 0x403e8020801b 0x5c006c011001a) (w 0x841fb8a2a8043 0xa1a010c007007e 0x1f400280830562 0x4400b803d8002))) (q (q (w 0x265a010c021007f 0x250c0038923055e 0x13e027892c80b3 0x356c5078d53075d) (w 0x23e410b86690cd6 0xf44848935009e 0x250c02c85e51bbe 0x4401087f111ce)) (q (w 0xd2010c001000e 0x41400c80358a2a 0x660008c530066 0x13e3fa82751215) (w 0x840828c530032 0xd448040198002 0x16342e08d7280d7 0x1c61283790dd6)))) (q (q (q (w 0x2402036c0010692 0x4400b8035004e 0xcc003828f020a 0x6600c802100da) (w 0xd41bc8c251215 0x64492858d0dd6 0x40108349020a 0x9e4ac88d88033)) (q (w 0x3540008ddf000e 0x646ef804f020a 0x660008021020a 0x8400c80811285) (w 0x314c0004019800e 0xd608388dc8043 0x8aa027c10500d5 0x64003828f01be))) (q (q (w 0x1b60008ddf00d7 0x1d8c37981ad03a9 0x40c02e83bf137e 0x165c3ea867d0b8e) (w 0x4142c98599038e 0x844132405d800e 0x5c1bc804f0d1e 0x4401f805d0dd6)) (q (w 0x6426a806b0bca 0xf201fc06d000e 0x1fd4485883904ea 0x44035806d007e) (w 0x13e02c803f820a 0x19ac1d7405981a6 0x4401e89350cd2 0x53202ec5e50fe2))))))) (q (q (q (q (q (q (w 0x3a450580ad086a 0x1fc40828c4f00ba 0x229c47389ef1212 0x20404a800700f6) (w 0x644a1804f055e 0x6601f8059000e 0x6600c84770012 0x201fc3450001)) (q (w 0x7d4000404f8686 0x1761cd800080b3 0x2035c3050001 0x394000406d92a6) (w 0x1ee073800080f3 0x203fc74b0001 0x308c0004081984e 0x21e6558000810b))) (q (q (w 0x2047c32b0001 0xe8400040979a36 0x28e4e78000813f 0x2052c0d70001) (w 0x2f4000408b8116 0x2be1aa8000815b 0x642059cc570001 0x55c0004095812a)) (q (w 0x2f60c68000816f 0x205fc1b30001 0x31c000401d803a 0x31e4fc80008183) (w 0x40a000c1430001 0x1d6c13d85750956 0x1bac2d7851b02aa 0xd742c689b100d2)))) (q (q (q (w 0x646b740698022 0xe403482d68193 0x33c2019c0330032 0x51c00240398096) (w 0xb5c2c680390562 0xde404286eb19e2 0x32400c80110182 0xa340a380388097)) (q (w 0x4401080790192 0x1a840c940218032 0x1bac1bc80c7014e 0x33c416b84330b1a) (w 0x64064804b0042 0xd2010c011000e 0x64541800707ca 0x77c24882d70042))) (q (q (w 0x8401940358032 0x41406e4021806a 0x6b431640338032 0x19f4005824b0ebe) (w 0x32441668d090152 0x1c08288e30fd2 0x367c01080d30bca 0x32401c817303be)) (q (w 0x2e33880110032 0x2c01980d30041 0x294061400b8ce2 0x22456b8211171a) (w 0x1bcc49686810072 0x77c4a182af19c6 0x64005893b0022 0x1b6c4a14019800e))))) (q (q (q (q (w 0x239c00c8959125a 0x722003c0070016 0x8c039837300f6 0x27c163807d010a) (w 0x2e0088007007a 0x2c200cca9100fd 0x14b413d80290966 0x164c008835d0dd6)) (q (w 0x99c05940218a2a 0x16b40184033879e 0x17403e806300da 0x232018c011000e) (w 0x1e3c3ad8bd9082e 0x79425980610206 0x14b41c8838f0052 0x441ae80210dd6))) (q (q (w 0x23a010c5150b26 0x1f40428375014e 0x6c4854029858e 0x8aa00dc0210faa) (w 0x16a004cd6f0012 0x2b5c15a80bf00f6 0x243478d350002 0x641b940018022)) (q (w 0x1c405e82b50e2a 0x1c31a802305a6 0x5a00cc01100ba 0x8401840018002) (w 0x19340008011009a 0x1b40c782b48047 0x6c155807d0086 0x2400083e30022)))) (q (q (q (w 0x1c01180510c9a 0x84049890a8037 0x193400d803d0047 0x5c00086b10022) (w 0x4400580288003 0x1ac404980408017 0x400580090c9a 0x22c24c80808037)) (q (w 0x196456b80af03f6 0x6c00383150022 0x243478d350002 0xf4006401b8022) (w 0x3600480410022 0x1040068021004d 0x2400d864d0002 0x401e8076801b))) (q (q (w 0x8c00680090022 0x5c358864d0036 0x267415880a28003 0x10cc0a3816f000a) (w 0x42002c0390092 0x4002400d8092 0x1d200dc0110012 0x5c00d864d0002)) (q (w 0x1641068df88003 0x436d80088037 0x44001800a8003 0x26000892c8007) (w 0x3c4a182310005 0xe0038001111a 0x284408d81cb14fd 0x1fc44918cfb075a)))))) (q (q (q (q (q (w 0x250c003888d14fa 0x1d740d7400b8002 0x61c089801f02b2 0x1bc47c8383008e) (w 0x24d453e800b0bca 0x3dc1f181df1286 0xc00c80ab114e 0x4003888d0012)) (q (w 0x23e45fd81668017 0x44434582e505ce 0x271407b886d0632 0x1fc410d82af049a) (w 0xcfc0ef8943126a 0x24001800b11ce 0x660038001111a 0x3fa00fc1df0499))) (q (q (w 0x23e434582e717f6 0x3dc4f7886d1336 0x7c1578015138a 0x239c3208019114e) (w 0x1fc40ef89430016 0xc49a8007111a 0x250a001c0090002 0x1c44686db0462)) (q (w 0xe00180090002 0x24b449d800d19c5 0x92005c0010006 0x250c005800d800e) (w 0x2e00486db0002 0x4415780bb0009 0x250c00480030016 0xabc56a40058002)))) (q (q (q (w 0x2c4a18005126a 0x1b6c00080031276 0x402f80038012 0x8c40198082800b) (w 0x250c003888d000a 0x43a004c0110002 0x78c11f815d019a 0x24243f88d5b09da)) (q (w 0x19a43358007111a 0xc4848057043e 0x411c8935000e 0x4006400b8bca) (w 0x164a180050016 0x772004c0010012 0x365a005c6f3138e 0xecc1b980850562))) (q (q (w 0x1e3403e892d0016 0x250c49181a907ce 0x223400488e7067e 0x40018909000e) (w 0x2e35880110c9a 0x193435880931285 0x40058011007a 0x1bd42d680f08017)) (q (w 0x444a182af0036 0x69462683f0801b 0x175c320812b00ca 0x1fc400688a7057a) (w 0x24b44a1893b0c6e 0x24473833f0016 0x1c44680031212 0xb64032400d8002))))) (q (q (q (q (w 0x171c28a8ca70256 0x2c49d8637001a 0x2447389430fe2 0xc4848007111a) (w 0x11dc00080050002 0xe13880018002 0xa002c0011385 0x41874007802e)) (q (w 0x40f981de8013 0xf1405b83a68017 0x404b818902f6 0x3c1a9800a801b) (w 0x6dc0008097001a 0x2436d80d30002 0x3636d80088017 0x11405a82630131))) (q (q (w 0x460018009009e 0x8f40088a37057d 0x416281890016 0xa9411e40118006) (w 0xbbc0c4817b0016 0x460008011002b 0x2c4c36685090121 0x2431a82d30e2a)) (q (w 0x6410082be8033 0x440c4800b047a 0x4600080150002 0xc00880e30011) (w 0x2c11e87ef002b 0xafa00cc001058a 0x5ec16280191382 0x8c400a40198002)))) (q (q (q (w 0x40bd800b047a 0x4401e802e8017 0x4600180010032 0xd1c00880bb02f5) (w 0x2e00680010016 0x1aa006c0010141 0x2804062800d00ba 0x16740ef817b007e)) (q (w 0xc0058253058a 0x27411e400d8002 0x40058253001a 0xcd41cf809a801b) (w 0x4c05680870a12 0xfc05c803700aa 0x3438a800b0012 0x42420a40118006))) (q (q (w 0x42c1dd81248027 0x3400481bf06a6 0x400582530a26 0x7400986ca802b) (w 0x2c004863505a6 0x41fe40138e2a 0x6401e834c8033 0x54029801305de)) (q (w 0x5ec0068011047a 0x5a006c00103be 0x2c00682bf00ce 0xd82008c0030002) (w 0xafc0c4837d0076 0xf45cc80030002 0x241a380070d1e 0x400881df001a)))))))) (q (q (w 0xb142d88094800f 0x94c00385930a2a 0xd34007817b0016 0x160008003000a) (w 0xb41298bc3000d 0xf8c00287150056 0x2c004834d0d1e 0x5ea002c0010006)) (q (w 0x1415f800712b2 0x1600486db0002 0x60028001052d 0x86710005) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h27 h43 h44 h50 h51 h52 h54 h58 h59 h61 h64 h110 h114 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u118 := (R u54 Z2753 54)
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
  have u191 := (R Z3883 u210 210)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z897 u114 114),Z1627,Z2478⟩,⟨⟨(R u7 Z296 7),Z4023,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1846,Z2806⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4117 u51 51),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1312,Z2043,(R u123 Z3256 123)⟩,⟨(R u7 Z701 7),Z1487,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3641⟩⟩,⟨⟨⟨Z35,Z3964,Z35,Z35⟩,(R (R Z973 u52 52) u148 148),(R u1 Z1658 1),(R u50 Z2551 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4043,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),Z1892,Z2843⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,(R u27 Z1378 27),(R u57 Z2081 57),Z3319⟩,⟨Z745,Z1512,Z2345,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z995,Z1720,Z2693⟩,⟨⟨(R u65 Z405 65),Z4062,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1187,(R u7 Z1965 7),Z2905⟩,⟨⟨Z616,Z4166,Z616,Z616⟩,Z1395,(R (R Z2169 u110 110) u122 122),Z3382⟩,⟨Z784,Z1543,(R u43 Z2394 43),Z3904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4004 u51 51),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,(R Z1797 u107 107),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R u123 Z3083 123)⟩,⟨(R u6 Z651 6),(R (R Z1450 u61 61) u157 157),Z2268,Z3471⟩,⟨Z847,(R Z1586 u91 91),(R Z2433 u107 107),(R Z3927 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3947,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z921 u51 51),Z1635,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z303 71),Z4028,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1105 u118 118),Z1850,Z2820⟩,⟨⟨Z532,(R Z4121 u126 126),Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),Z2051,Z3298⟩,⟨(R u71 Z714 71),Z1492,(R (R Z2328 u105 105) u125 125),Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3970,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z978,(R u65 Z1679 65),(R u123 Z2638 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4047,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),Z1905,Z2853⟩,⟨⟨Z578,(R Z4154 u51 51),Z578,Z578⟩,(R u27 Z1382 27),Z2126,Z3325⟩,⟨Z758,(R Z1529 u126 126),Z2353,Z3825⟩⟩,⟨⟨⟨Z162,Z3988,Z162,Z162⟩,Z999,(R Z1742 u114 114),(R Z2697 u114 114)⟩,⟨⟨Z431,Z4081,Z431,Z431⟩,Z1196,(R u7 Z1974 7),(R Z2909 u118 118)⟩,⟨Z625,Z1415,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3388⟩,⟨Z790,Z1550,(R u43 Z2399 43),Z3908⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4008,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨Z468,Z4101,Z468,Z468⟩,(R u57 Z1234 57),Z2016,(R u54 Z3178 54)⟩,⟨(R u70 Z667 70),Z1456,(R Z2273 u107 107),Z3505⟩,⟨Z856,(R (R Z1609 u64 64) u160 160),Z2450,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1639,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z311 71),Z4032,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R Z1875 u5 5),Z2834⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4135,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u27 Z1339 27),Z2061,Z3308⟩,⟨(R u71 Z723 71),Z1497,Z2334,Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3974,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z982,(R u50 Z1696 50),Z2678⟩,⟨⟨(R u1 Z376 1),Z4052,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u54 (R u6 Z1921 6) 54),Z2859⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,Z1386,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3352⟩,⟨Z768,(R Z1533 u126 126),Z2385,Z3895⟩⟩,⟨⟨⟨Z188,Z3992,Z188,Z188⟩,Z1003,Z1746,(R u54 Z2704 54)⟩,⟨⟨Z440,Z4086,Z440,Z440⟩,Z1204,(R u71 Z1988 71),(R u57 Z2927 57)⟩,⟨(R u6 Z635 6),Z1419,Z2260,Z3415⟩,⟨(R u1 Z804 1),Z1563,Z2412,Z3914⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4012 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,Z1832,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u27 Z477 27),(R Z4107 u51 51),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1277,Z2025,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z682 u110 110),(R (R Z1476 u89 89) u125 125),Z2280,Z3522⟩,⟨Z866,(R (R Z1613 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z950 u91 91),(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨Z315,Z4037,Z315,Z315⟩,(R u7 Z1126 7),Z1884,Z2838⟩,⟨⟨Z560,Z4139,Z560,Z560⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2074 57),(R Z3312 u126 126)⟩,⟨(R u71 Z730 71),Z1505,Z2339,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z986,(R u50 Z1705 50),Z2683⟩,⟨⟨(R u1 Z386 1),Z4058,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1168,(R u70 Z1938 70),Z2895⟩,⟨⟨Z609,Z4162,Z609,Z609⟩,Z1390,(R (R Z2165 u105 105) u110 110),Z3375⟩,⟨Z775,Z1538,(R u43 Z2389 43),Z3900⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3998,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,Z1773,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z451,Z4091,Z451,Z451⟩,Z1214,(R u71 Z1997 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u6 Z644 6),(R Z1423 u91 91),Z2264,Z3445⟩,⟨(R u65 Z824 65),Z1575,Z2424,Z3921⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4016,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1839,(R u54 Z2768 54)⟩,⟨⟨(R u27 Z486 27),(R Z4111 u126 126),(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1293 u58 58) u154 154),Z2035,(R u123 Z3243 123)⟩,⟨(R u7 Z694 7),Z1481,(R (R Z2300 u61 61) u173 173),Z3550⟩,⟨Z882,Z1622,Z2468,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3944,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1628,Z2479⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4024,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),Z1847,Z2808⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4118,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R Z1317 u89 89) u122 122),Z2045,Z3257⟩,⟨(R u7 Z703 7),Z1488,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3642⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3967 u51 51),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z975 u52 52) u148 148),(R Z1661 u161 161),(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4044,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),Z1895,Z2844⟩,⟨⟨Z575,(R Z4145 u126 126),Z575,Z575⟩,(R u27 Z1379 27),(R u57 Z2083 57),Z3320⟩,⟨Z749,Z1513,Z2346,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z996,Z1721,(R Z2694 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4077,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,(R u7 Z1967 7),(R Z2906 u118 118)⟩,⟨⟨Z618,(R Z4167 u126 126),Z618,Z618⟩,Z1412,(R u43 Z2183 43),Z3384⟩,⟨Z786,Z1544,(R u43 Z2395 43),Z3905⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4005,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R Z1798 u107 107),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨Z460,Z4098,Z460,Z460⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2004 71),(R u123 Z3086 123)⟩,⟨(R u6 Z653 6),(R (R Z1451 u61 61) u157 157),Z2269,Z3472⟩,⟨(R u50 Z849 50),Z1587,(R Z2434 u107 107),(R Z3928 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1636,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z308 71),Z4029,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,Z1851,Z2821⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,(R Z1321 u122 122),Z2054,Z3299⟩,⟨(R u71 Z717 71),Z1493,Z2330,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3971,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z979,(R (R Z1687 u105 105) u113 113),Z2639⟩,⟨⟨Z368,Z4049,Z368,Z368⟩,(R u71 Z1150 71),(R u54 (R u6 Z1915 6) 54),Z2854⟩,⟨⟨Z579,(R Z4155 u51 51),Z579,Z579⟩,(R u27 Z1383 27),Z2135,Z3327⟩,⟨Z760,(R Z1530 u126 126),Z2355,Z3854⟩⟩,⟨⟨⟨Z163,Z3989,Z163,Z163⟩,Z1000,(R Z1743 u114 114),(R Z2699 u114 114)⟩,⟨⟨Z433,Z4082,Z433,Z433⟩,Z1198,(R u7 Z1976 7),Z2910⟩,⟨(R Z627 u69 69),Z1416,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3390⟩,⟨(R u1 Z795 1),(R u27 Z1552 27),(R u43 Z2401 43),Z3911⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4009,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,(R u57 Z1235 57),Z2019,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z670 70),Z1457,(R Z2274 u107 107),Z3517⟩,⟨(R u50 Z858 50),(R (R Z1610 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z945 u91 91),Z1640,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),Z1880,Z2835⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4136,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 (R u43 Z2067 43) 57),Z3309⟩,⟨(R u71 Z726 71),Z1499,Z2335,Z3690⟩⟩,⟨⟨⟨Z88,(R Z3975 u126 126),Z88,Z88⟩,Z983,Z1698,Z2679⟩,⟨⟨(R u1 Z377 1),Z4054,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R u54 (R u6 Z1924 6) 54),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,Z1387,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3353⟩,⟨Z769,Z1534,Z2386,Z3896⟩⟩,⟨⟨⟨Z189,Z3993,Z189,Z189⟩,Z1004,(R u43 Z1748 43),(R u54 Z2707 54)⟩,⟨⟨Z442,Z4087,Z442,Z442⟩,Z1207,(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨(R u6 Z638 6),Z1420,Z2261,Z3417⟩,⟨(R u1 Z808 1),Z1564,Z2416,Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4013,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1835,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u27 Z480 27),Z4108,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1286,Z2028,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z686,(R (R Z1477 u89 89) u125 125),Z2283,Z3524⟩,⟨Z872,Z1615,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4039,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),Z1886,Z2839⟩,⟨⟨Z566,(R Z4141 u51 51),Z566,Z566⟩,Z1375,(R u57 (R u43 Z2076 43) 57),(R Z3313 u126 126)⟩,⟨(R u71 Z732 71),Z1508,Z2340,Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z987,(R u50 Z1707 50),Z2690⟩,⟨⟨(R Z391 u137 137),Z4059,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1170,(R u70 Z1944 70),Z2902⟩,⟨⟨Z610,(R Z4163 u126 126),Z610,Z610⟩,Z1391,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3376⟩,⟨Z777,(R u27 Z1539 27),Z2390,Z3901⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3999,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,Z1775,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z453,Z4093,Z453,Z453⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1999 71),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u6 Z647 6),(R Z1426 u91 91),Z2265,Z3446⟩,⟨(R u65 Z830 65),Z1576,(R Z2429 u107 107),Z3922⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4018,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u54 (R u6 Z1077 6) 54),Z1840,(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4112,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R Z1294 u58 58) u154 154),Z2038,Z3247⟩,⟨(R u7 Z695 7),Z1482,(R (R Z2301 u61 61) u173 173),Z3602⟩,⟨(R Z894 u114 114),Z1624,Z2469,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3945,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z900 27),Z1629,Z2480⟩,⟨⟨(R u71 Z301 71),(R Z4026 u51 51),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),Z1848,Z2814⟩,⟨⟨Z527,Z4119,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),Z2048,(R Z3261 u125 125)⟩,⟨(R u7 Z704 7),Z1490,(R (R Z2326 u110 110) u125 125),Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3968 u51 51),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z976 u52 52) u148 148),(R u65 Z1670 65),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4045,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2845⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,(R u27 Z1380 27),Z2117,Z3321⟩,⟨Z751,Z1518,Z2348,Z3823⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,Z997,Z1724,(R Z2695 u114 114)⟩,⟨⟨Z421,Z4078,Z421,Z421⟩,Z1193,(R u7 Z1968 7),(R Z2907 u118 118)⟩,⟨Z619,Z1413,(R u43 Z2185 43),Z3385⟩,⟨Z787,(R u27 Z1547 27),Z2396,Z3906⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4006,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,Z1799,(R u54 Z2755 54)⟩,⟨⟨Z463,Z4099,Z463,Z463⟩,(R u57 (R u27 Z1231 27) 57),Z2005,(R u123 Z3087 123)⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),(R Z2271 u107 107),Z3491⟩,⟨Z850,Z1590,Z2435,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3952,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1637,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z309 71),(R Z4030 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),Z1852,(R Z2829 u51 51)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z4132,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R u27 Z1328 27),Z2059,Z3300⟩,⟨(R u71 Z720 71),Z1494,Z2332,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3972,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z980,Z1693,(R u123 Z2640 123)⟩,⟨⟨(R u1 Z370 1),Z4050,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2857⟩,⟨⟨Z580,(R (R Z4156 u51 51) u126 126),Z580,Z580⟩,(R u27 Z1384 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨Z761,(R Z1531 u126 126),Z2382,Z3866⟩⟩,⟨⟨⟨Z164,Z3990,Z164,Z164⟩,Z1001,(R Z1744 u114 114),Z2700⟩,⟨⟨Z434,(R Z4084 u51 51),Z434,Z434⟩,Z1200,(R u7 Z1977 7),(R Z2911 u118 118)⟩,⟨(R Z628 u69 69),Z1417,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3412⟩,⟨(R u1 Z798 1),(R u27 Z1553 27),Z2410,Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4010,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u54 Z2761 54)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1269,Z2022,Z3211⟩,⟨(R u70 Z673 70),Z1462,Z2276,Z3519⟩,⟨(R u50 Z860 50),(R (R Z1611 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z948 u91 91),(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z313 71),Z4035,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),Z1881,Z2836⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4137,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u57 Z2070 57),Z3310⟩,⟨(R u71 Z727 71),Z1500,Z2336,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3976 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z984,(R u50 Z1701 50),Z2680⟩,⟨⟨(R u1 Z379 1),Z4055,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u54 (R u6 Z1925 6) 54),Z2891⟩,⟨⟨(R Z601 u5 5),(R Z4160 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,Z2158,Z3372⟩,⟨Z771,(R u27 Z1535 27),(R u43 Z2387 43),Z3897⟩⟩,⟨⟨⟨Z190,Z3994,Z190,Z190⟩,Z1019,(R u43 Z1751 43),Z2713⟩,⟨⟨Z443,(R Z4088 u126 126),Z443,Z443⟩,Z1210,(R u71 Z1993 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z641 6),Z1421,Z2262,Z3441⟩,⟨(R u1 Z811 1),Z1569,Z2418,Z3917⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4014,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u54 (R u6 Z1067 6) 54),Z1836,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u43 Z481 43),Z4109,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1291 u58 58) u154 154),Z2033,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z688 7),(R (R Z1479 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3545⟩,⟨Z873,Z1616,Z2466,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,Z957,(R u1 Z1653 1),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4040,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),Z1889,Z2840⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,(R u27 Z1376 27),(R u57 (R u43 Z2078 43) 57),Z3317⟩,⟨Z735,Z1509,Z2341,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z990,(R u50 Z1710 50),Z2691⟩,⟨⟨(R u65 Z396 65),Z4060,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R (R Z1952 u110 110) u118 118),Z2903⟩,⟨⟨Z612,Z4164,Z612,Z612⟩,Z1393,(R (R Z2167 u105 105) u122 122),Z3378⟩,⟨Z778,(R u27 Z1540 27),Z2392,Z3902⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4000,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1778,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z454,Z4094,Z454,Z454⟩,(R u57 Z1223 57),(R u71 Z2000 71),(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨(R u6 Z648 6),Z1428,Z2266,Z3469⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1581 u91 91),(R Z2430 u107 107),Z3923⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4019,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1086 70),Z1841,(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4114,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R Z1295 u58 58) u154 154),Z2040,(R u123 Z3254 123)⟩,⟨(R u7 Z697 7),Z1485,(R (R Z2302 u61 61) u173 173),Z3613⟩,⟨(R Z895 u114 114),Z1625,Z2470,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3946,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z903 27),Z1634,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z302 71),Z4027,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),Z1849,Z2815⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,(R (R Z1319 u89 89) u122 122),Z2049,Z3296⟩,⟨(R u7 Z706 7),Z1491,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3969,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z977 u52 52) u148 148),(R u65 Z1673 65),(R u123 Z2625 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4046 u126 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2847⟩,⟨⟨Z577,(R Z4153 u51 51),Z577,Z577⟩,(R u27 Z1381 27),Z2124,Z3323⟩,⟨Z755,Z1519,Z2351,Z3824⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,Z998,Z1730,(R Z2696 u114 114)⟩,⟨⟨Z424,Z4079,Z424,Z424⟩,Z1194,(R u7 Z1973 7),(R Z2908 u118 118)⟩,⟨Z622,Z1414,(R u43 Z2188 43),Z3386⟩,⟨Z789,Z1549,Z2398,Z3907⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4007,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨Z466,(R Z4100 u126 126),Z466,Z466⟩,(R u57 (R u27 Z1232 27) 57),Z2011,(R Z3104 u122 122)⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),(R Z2272 u107 107),Z3501⟩,⟨(R u50 Z854 50),Z1599,Z2439,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,Z1638,Z2486⟩,⟨⟨(R u71 Z310 71),Z4031,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1863,Z2833⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4134 u51 51),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u27 Z1334 27),Z2060,Z3307⟩,⟨(R u71 Z721 71),Z1496,Z2333,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3973,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z981,Z1695,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z373 1),Z4051,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u6 Z1920 6),Z2858⟩,⟨⟨Z590,(R Z4157 u51 51),Z590,Z590⟩,(R u27 Z1385 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨Z763,(R Z1532 u126 126),(R u43 Z2383 43),Z3868⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,Z1002,(R Z1745 u114 114),(R u54 Z2703 54)⟩,⟨⟨Z437,Z4085,Z437,Z437⟩,Z1202,(R u7 Z1978 7),(R u57 Z2926 57)⟩,⟨Z633,Z1418,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3413⟩,⟨(R u1 Z802 1),Z1562,Z2411,Z3913⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4011 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),Z1830,(R u54 Z2762 54)⟩,⟨⟨Z474,Z4105,Z474,Z474⟩,Z1275,Z2023,Z3231⟩,⟨(R u70 Z676 70),Z1468,Z2278,Z3521⟩,⟨(R u50 Z863 50),(R (R Z1612 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z949 u91 91),(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4036,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),Z1883,Z2837⟩,⟨⟨Z557,(R Z4138 u126 126),Z557,Z557⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2072 57),(R Z3311 u126 126)⟩,⟨(R u71 Z729 71),Z1502,Z2337,Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z985,Z1704,Z2681⟩,⟨⟨(R u1 Z382 1),(R Z4057 u51 51),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,(R u70 Z1935 70),Z2893⟩,⟨⟨(R Z602 u5 5),Z4161,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3373⟩,⟨Z772,Z1537,(R u43 Z2388 43),Z3899⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3997,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1027 u5 5),(R Z1769 u51 51),Z2742⟩,⟨⟨Z450,Z4089,Z450,Z450⟩,Z1212,(R u71 Z1994 71),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u6 Z642 6),(R Z1422 u91 91),Z2263,Z3443⟩,⟨(R u65 Z821 65),Z1570,Z2422,Z3918⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4015,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1837,(R u54 Z2767 54)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4110,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1292 u58 58) u154 154),Z2034,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z691 7),(R (R Z1480 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),Z3546⟩,⟨Z876,Z1621,Z2467,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z963,(R u1 Z1656 1),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4042 u51 51),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),Z1890,Z2841⟩,⟨⟨Z570,Z4143,Z570,Z570⟩,(R u27 Z1377 27),(R u57 (R u43 Z2080 43) 57),Z3318⟩,⟨Z739,Z1510,Z2343,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z994,Z1715,Z2692⟩,⟨⟨(R u65 Z399 65),(R Z4061 u126 126),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1186,Z1958,Z2904⟩,⟨⟨Z613,(R Z4165 u126 126),Z613,Z613⟩,Z1394,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3380⟩,⟨Z781,(R u27 Z1541 27),(R u43 Z2393 43),Z3903⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4003 u51 51),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,(R Z1794 u107 107),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z457,(R Z4096 u51 51),Z457,Z457⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z3052⟩,⟨(R u6 Z650 6),Z1434,Z2267,Z3470⟩,⟨Z845,(R Z1585 u91 91),(R Z2431 u107 107),Z3924⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4021,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1842,(R u54 Z2777 54)⟩,⟨⟨Z501,Z4115,Z501,Z501⟩,Z1307,Z2042,(R u123 Z3255 123)⟩,⟨(R u7 Z700 7),Z1486,Z2317,Z3635⟩,⟨(R Z896 u114 114),Z1626,Z2471,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
