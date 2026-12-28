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
private def s2161020 : Store4 := (node (node (node (node (node (lf 548883) (lf 30789882757140) (lf 1117024664621465800) (lf 139652204838996)) (node (lf 663569) (lf 4228341807) (lf 3187075) (lf 663569)) (node (lf 837756402579759250) (lf 1679437) (lf 10200743941) (lf 837756402579759250)) (node (lf 127005338443943) (lf 1117012018828214424) (lf 15704342545) (lf 127005338443943))) (node (node (lf 1122437) (lf 3825639449) (lf 69826572574799) (lf 136355146301546)) (node (lf 29138736029715) (lf 1581217) (lf 3162383) (lf 29138736029715)) (node (lf 6375612447) (lf 7449862223) (lf 1884165) (lf 6375612447)) (node (lf 129205167038635) (lf 53332555767885) (lf 98967321215016) (lf 129205167038635))) (node (node (lf 110512261243017) (lf 1116998273120764072) (lf 62129789599792) (lf 110512261243017)) (node (lf 1677910035) (lf 97926090784102505085681668) (lf 3244321) (lf 1677910035)) (node (lf 53330676293657) (lf 8855446076609906966672) (lf 12885426183) (lf 53330676293657)) (node (lf 3288719403) (lf 69825364451407) (lf 136351522422836) (lf 3288719403))) (node (node (lf 647199) (lf 1581237) (lf 8523595838) (lf 647199)) (node (lf 6789122479188201341064) (lf 43985364631560) (lf 3211601) (lf 6789122479188201341064)) (node (lf 11476983971) (lf 119311307415701) (lf 17046757502) (lf 11476983971)) (node (lf 106114751783081) (lf 53332622934048) (lf 15436611648) (lf 106114751783081)))) (node (node (node (lf 1597573) (lf 101167217803412) (lf 15973834922) (lf 136354072559706)) (node (lf 1712273) (lf 69823216705567) (lf 3260675) (lf 1712273)) (node (lf 2214830101) (lf 6241755205) (lf 12080685108) (lf 2214830101)) (node (lf 26940786647049) (lf 3468402267056396386330) (lf 16643981329) (lf 26940786647049))) (node (node (lf 1105927) (lf 8120705081) (lf 13503521126143666798638) (lf 139654620758136)) (node (lf 46732801187861) (lf 6644392003) (lf 3293455) (lf 46732801187861)) (node (lf 6375596055) (lf 14966972615) (lf 16107044869) (lf 6375596055)) (node (lf 837765199746654370) (lf 1826911) (lf 15436415016) (lf 837765199746654370))) (node (node (lf 368657) (lf 279255615845777434) (lf 811059) (lf 368657)) (node (lf 253975) (lf 918844288368394372) (lf 3227943) (lf 253975)) (node (lf 106113677893785) (lf 5704933395) (lf 14630469639) (lf 106113677893785)) (node (lf 4228243499) (lf 123710025195727) (lf 116560715481146) (lf 4228243499))) (node (node (lf 1695889) (lf 1482909) (lf 2089201) (lf 1695889)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 3318163) (lf 7969822190145161560200)) (node (lf 29140078338083) (lf 14295793812) (lf 12080783412) (lf 29140078338083)) (node (lf 434227) (lf 876643) (lf 139650862661696) (lf 434227)))) (node (node (node (lf 1335443) (lf 3422871575) (lf 925803) (lf 131956428636256)) (node (lf 3422724115) (lf 1581121) (lf 3178761) (lf 3422724115)) (node (lf 1286299) (lf 14027432133) (lf 12885991488) (lf 1286299)) (node (lf 8560118009301034123400) (lf 14899962058) (lf 98966247473176) (lf 8560118009301034123400))) (node (node (lf 581639) (lf 35737953542169) (lf 132507192090799) (lf 581639)) (node (lf 117108525670547) (lf 46734143692867) (lf 3277077) (lf 117108525670547)) (node (lf 10671579287) (lf 53331750412361) (lf 17046683653) (lf 10671579287)) (node (lf 3288703013) (lf 6510338127) (lf 105565196386356) (lf 3288703013))) (node (node (lf 1417361) (lf 279255615845777434) (lf 2040039) (lf 1417361)) (node (lf 18143619768341) (lf 5302198343) (lf 3309867) (lf 18143619768341)) (node (lf 8265006124671490523280) (lf 6107586627) (lf 1884167) (lf 8265006124671490523280)) (node (lf 11745452199) (lf 1144037465621479630) (lf 128655343566906) (lf 11745452199))) (node (node (lf 1433759) (lf 35738356244527) (lf 2040033) (lf 1433759)) (node (lf 10404224882845128286226) (lf 120410416455883) (lf 3342703) (lf 10404224882845128286226)) (node (lf 3557138469) (lf 6308905030) (lf 13422960712) (lf 3557138469)) (node (lf 483379) (lf 6644342821) (lf 136352864600136) (lf 483379)))) (node (node (node (lf 73733) (lf 34088618868758) (lf 925741) (lf 16108011632)) (node (lf 10403094675) (lf 292768064398032928) (lf 3195149) (lf 10403094675)) (node (lf 1302559) (lf 5302214727) (lf 14630469637) (lf 1302559)) (node (lf 58827831894059) (lf 53332555817037) (lf 15436283928) (lf 58827831894059))) (node (node (lf 1630343) (lf 66524816023593) (lf 9372026984762365821102) (lf 1630343)) (node (lf 117110136316053) (lf 46734412161093) (lf 3244315) (lf 117110136316053)) (node (lf 35736342749209) (lf 62128917192777) (lf 10201653272) (lf 35736342749209)) (node (lf 1417387) (lf 69825498701855) (lf 123157382692916) (lf 1417387))) (node (node (lf 918828892453732484) (lf 1581243) (lf 2089087) (lf 918828892453732484)) (node (lf 252215324504653832) (lf 1035937878814244998) (lf 3195205) (lf 252215324504653832)) (node (lf 2886000675) (lf 50583239802948) (lf 16107233392) (lf 2886000675)) (node (lf 62126769446959) (lf 1843297) (lf 109964048269376) (lf 62126769446959))) (node (node (lf 1187857) (lf 4362592287) (lf 1843393) (lf 1187857)) (node (lf 120409073885339) (lf 129207314784459) (lf 1105925) (lf 120409073885339)) (node (lf 1368103) (lf 123709622493385) (lf 15033171985) (lf 1368103)) (node (lf 3959840787) (lf 132506789404873) (lf 15436775508) (lf 3959840787))))) (node (node (node (node (lf 9518817198302440767492) (lf 252230719546621972) (lf 1117024664621465768) (lf 123159932829786)) (node (lf 1187977) (lf 4228341791) (lf 3195139) (lf 1187977)) (node (lf 1286173) (lf 5436448837) (lf 10201636888) (lf 1286173)) (node (lf 1384489) (lf 1117015867454455960) (lf 15704662122) (lf 1384489))) (node (node (lf 1220741) (lf 8120639541) (lf 69826572574767) (lf 139653681234026)) (node (lf 46732801122323) (lf 4765294659) (lf 3211535) (lf 46732801122323)) (node (lf 2080595991) (lf 14027448523) (lf 1884293) (lf 2080595991)) (node (lf 129204361715875) (lf 53332555767837) (lf 102265856147496) (lf 129204361715875))) (node (node (lf 7379382255801213173892) (lf 1116998273120665752) (lf 16175194345) (lf 7379382255801213173892)) (node (lf 2080579607) (lf 117111478853827) (lf 3277089) (lf 2080579607)) (node (lf 87045020344130017658339344) (lf 696403) (lf 12886007872) (lf 87045020344130017658339344)) (node (lf 3288719399) (lf 69825364451359) (lf 139650057355316) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 1581229) (lf 69826371108926) (lf 9961593105864873607174)) (node (lf 7969714099905612644488) (lf 43985364615176) (lf 3342673) (lf 7969714099905612644488)) (node (lf 93469629776035) (lf 14497259716) (lf 10201735192) (lf 93469629776035)) (node (lf 132503030849705) (lf 53332622835744) (lf 128655746220096) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 3825623063) (lf 130857655943338) (lf 139652607492186)) (node (lf 1204243) (lf 8523341871) (lf 3293443) (lf 1204243)) (node (lf 6241394717) (lf 761933) (lf 12482723845) (lf 6241394717)) (node (lf 252224121671548936) (lf 423388948615282714) (lf 16644186232) (lf 252224121671548936))) (node (node (lf 73735) (lf 8120639529) (lf 13503584176538449985582) (lf 73735)) (node (lf 83417800140907063963435012) (lf 3615931174303144902723) (lf 3326223) (lf 83417800140907063963435012)) (node (lf 6375858207) (lf 16040845519) (lf 16107217008) (lf 6375858207)) (node (lf 1053937981860438178) (lf 6510338139) (lf 136350717116456) (lf 1053937981860438178))) (node (node (lf 630801) (lf 34088820293674) (lf 679987) (lf 630801)) (node (lf 87421443301523) (lf 954875284410613892) (lf 3309863) (lf 87421443301523)) (node (lf 123705863938201) (lf 745555) (lf 14630838362) (lf 123705863938201)) (node (lf 4228243495) (lf 123710025195679) (lf 119859250413626) (lf 4228243495))) (node (node (lf 1302663) (lf 864793395117523100) (lf 2089185) (lf 1302663)) (node (lf 1269787) (lf 8560262142083443753096) (lf 3342701) (lf 1269787)) (node (lf 3557072931) (lf 118761551593620) (lf 12483436602) (lf 3557072931)) (node (lf 3959857203) (lf 811075) (lf 15436677192) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 34088618967078) (lf 876621) (lf 136354475212896)) (node (lf 1812127763) (lf 35738289111088) (lf 3211529) (lf 1812127763)) (node (lf 10805813397) (lf 5436465223) (lf 13422862408) (lf 10805813397)) (node (lf 8560118009301034107016) (lf 14899962010) (lf 102264782405656) (lf 8560118009301034107016))) (node (node (lf 1122439) (lf 66524816023605) (lf 131407411994831) (lf 1122439)) (node (lf 117110136283283) (lf 4899512387) (lf 3326229) (lf 117110136283283)) (node (lf 14966579355) (lf 62128917192783) (lf 17046741118) (lf 14966579355)) (node (lf 401453) (lf 8523620447) (lf 109963242962996) (lf 401453))) (node (node (lf 1679505) (lf 12819325099) (lf 2089191) (lf 1679505)) (node (lf 18143619768329) (lf 5302181955) (lf 3211569) (lf 18143619768329)) (node (lf 1335331) (lf 1744981) (lf 1884295) (lf 1335331)) (node (lf 16040452267) (lf 1008928926708908190) (lf 131953878499386) (lf 16040452267))) (node (node (lf 1695903) (lf 35738356244511) (lf 2040001) (lf 1695903)) (node (lf 10404368998033204142098) (lf 129206509478091) (lf 3252619) (lf 10404368998033204142098)) (node (lf 88253503491431971867082756) (lf 6308904982) (lf 14228267092) (lf 88253503491431971867082756)) (node (lf 417827) (lf 565285) (lf 139651399532616) (lf 417827)))) (node (node (node (lf 172037) (lf 1515577) (lf 1639371844128178220) (lf 16644882552)) (node (lf 10403111059) (lf 35737886392352) (lf 3244301) (lf 10403111059)) (node (lf 2214846491) (lf 7449731147) (lf 14630821978) (lf 2214846491)) (node (lf 10994736874783114616866) (lf 53332555816989) (lf 131951596797976) (lf 10994736874783114616866))) (node (node (lf 79790579942186610048679940) (lf 66524816023577) (lf 1974385) (lf 79790579942186610048679940)) (node (lf 6641530511650192507012) (lf 5167980613) (lf 3277083) (lf 6641530511650192507012)) (node (lf 53330676293663) (lf 101553310987325458780586000) (lf 11275395112) (lf 53330676293663)) (node (lf 1450157) (lf 6376087631) (lf 15436513332) (lf 1450157))) (node (node (lf 253969) (lf 1532085) (lf 69826438225983) (lf 253969)) (node (lf 252219172996677640) (lf 1646665) (lf 3227975) (lf 252219172996677640)) (node (lf 3422871587) (lf 50583239802900) (lf 16643981319) (lf 3422871587)) (node (lf 62126769446957) (lf 53332690051105) (lf 116561118134336) (lf 62126769446957))) (node (node (lf 139273) (lf 8523358271) (lf 16175079617) (lf 139273)) (node (lf 120407194820755) (lf 129207314800843) (lf 1089543) (lf 120407194820755)) (node (lf 2751782947) (lf 123709622493337) (lf 15033573472) (lf 2751782947)) (node (lf 1482805) (lf 132506789404841) (lf 128657088397396) (lf 1482805))))) (node (node (node (node (lf 1204357) (lf 30789882642452) (lf 1925227) (lf 15436824666)) (node (lf 1319057) (lf 8523341883) (lf 3219847) (lf 1319057)) (node (lf 2214830107) (lf 6241787981) (lf 11275378728) (lf 2214830107)) (node (lf 26940786663461) (lf 1794139) (lf 16107044881) (lf 26940786663461))) (node (node (lf 1351813) (lf 4362543145) (lf 69826438324303) (lf 136355548954736)) (node (lf 29139004497941) (lf 5033746499) (lf 3244303) (lf 29139004497941)) (node (lf 4228112411) (lf 14966972619) (lf 15704342533) (lf 4228112411)) (node (lf 129205167055019) (lf 12839366271999406604316) (lf 105564391079976) (lf 129205167055019))) (node (node (lf 7379454313395251101828) (lf 1531963) (lf 1085498367650955440) (lf 7379454313395251101828)) (node (lf 204823) (lf 117111747289283) (lf 3227941) (lf 204823)) (node (lf 87046200935750735069642768) (lf 6107603027) (lf 13422878792) (lf 87046200935750735069642768)) (node (lf 4228259887) (lf 8523604047) (lf 105565599039546) (lf 4228259887))) (node (node (lf 1302673) (lf 1581213) (lf 2089199) (lf 1302673)) (node (lf 7969822186296669536392) (lf 119311039013061) (lf 3277149) (lf 7969822186296669536392)) (node (lf 1351717) (lf 118761551593620) (lf 11275477032) (lf 1351717)) (node (lf 132503030833321) (lf 15101321433) (lf 131954281152576) (lf 132503030833321)))) (node (node (node (lf 1335431) (lf 4228325399) (lf 15772237994) (lf 15436873824)) (node (lf 1543675923) (lf 8523341855) (lf 3326211) (lf 1543675923)) (node (lf 6241361941) (lf 14027432139) (lf 12483338298) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 414381199000682522) (lf 17046683665) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 8120639513) (lf 132507192090855) (lf 188423)) (node (lf 83418980732527781374738436) (lf 13624713411) (lf 3178773) (lf 83418980732527781374738436)) (node (lf 10805829787) (lf 8781650092566125297862) (lf 16643981317) (lf 10805829787)) (node (lf 1053944579064430763) (lf 53332690034767) (lf 139649252048936) (lf 1053944579064430763))) (node (node (lf 630829) (lf 34088820293658) (lf 6577340466) (lf 630829)) (node (lf 86871553228934) (lf 1630279) (lf 3195179) (lf 86871553228934)) (node (lf 123708011454617) (lf 680003) (lf 15033171975) (lf 123708011454617)) (node (lf 7449468967) (lf 140202699612367) (lf 123157785346106) (lf 7449468967))) (node (node (lf 1433735) (lf 1564735) (lf 2089153) (lf 1433735)) (node (lf 50031738724379) (lf 1663051) (lf 3285391) (lf 50031738724379)) (node (lf 29140078370853) (lf 6376022039) (lf 12885426193) (lf 29140078370853)) (node (lf 3557187619) (lf 811043) (lf 128656283091016) (lf 3557187619)))) (node (node (node (lf 873787397950718084) (lf 34088618967062) (lf 876589) (lf 139653010145376)) (node (lf 3422740499) (lf 35738289111072) (lf 3227913) (lf 3422740499)) (node (lf 1319069) (lf 6376005711) (lf 14227767301) (lf 1319069)) (node (lf 1400875) (lf 14698496154) (lf 105563317338136) (lf 1400875))) (node (node (lf 1237127) (lf 66524279119913) (lf 131407411994799) (lf 1237127)) (node (lf 99516339658901) (lf 46734412128323) (lf 3162395) (lf 99516339658901)) (node (lf 8191210140627843104918) (lf 53331750395977) (lf 1187847) (lf 8191210140627843104918)) (node (lf 368677) (lf 6510338079) (lf 116560312827956) (lf 368677))) (node (node (lf 1679517) (lf 12550758555) (lf 17047683302) (lf 1679517)) (node (lf 31338296188949) (lf 12027628456416746422278) (lf 3309873) (lf 31338296188949)) (node (lf 2617548835) (lf 46734814781461) (lf 15704342535) (lf 2617548835)) (node (lf 1450033) (lf 1144037465621479582) (lf 136351925076026) (lf 1450033))) (node (node (lf 1695919) (lf 69823350956091) (lf 1974497) (lf 1695919)) (node (lf 120407194837147) (lf 120410282221763) (lf 3187075) (lf 120407194837147)) (node (lf 99517145063587) (lf 5503500310) (lf 14630469649) (lf 99517145063587)) (node (lf 417811) (lf 6577225764) (lf 119860995244116) (lf 417811)))) (node (node (node (lf 303109) (lf 4362543157) (lf 1957999) (lf 17047535742)) (node (lf 84672462880915) (lf 1581241) (lf 3260685) (lf 84672462880915)) (node (lf 2214846487) (lf 6375989319) (lf 15033171973) (lf 2214846487)) (node (lf 129204361732267) (lf 51133398294605) (lf 136349643374616) (lf 129204361732267))) (node (node (lf 79791760533807327459983364) (lf 101716973658265) (lf 7584210993) (lf 79791760533807327459983364)) (node (lf 1237015) (lf 5704851525) (lf 3178785) (lf 1237015)) (node (lf 35736342732825) (lf 101553901350691461298487312) (lf 12080701492) (lf 35736342732825)) (node (lf 1417381) (lf 8523604059) (lf 128654940913716) (lf 1417381))) (node (node (lf 385041) (lf 1532077) (lf 8523726942) (lf 385041)) (node (lf 119307280490633) (lf 43985364631620) (lf 3342663) (lf 119307280490633)) (node (lf 11208532131) (lf 46734747664404) (lf 16644104312) (lf 11208532131)) (node (lf 62126769446953) (lf 53332555735073) (lf 119859653066816) (lf 62126769446953))) (node (node (lf 270353) (lf 69823350956079) (lf 1144050660901912768) (lf 270353)) (node (lf 120409073901723) (lf 129207314768067) (lf 1187845) (lf 120409073901723)) (node (lf 10846892702916925472774) (lf 119311307448473) (lf 1884177) (lf 10846892702916925472774)) (node (lf 29140480991253) (lf 128108608430249) (lf 131955623329876) (lf 29140480991253))))) (node (node (node (node (lf 1335429) (lf 12148056213) (lf 15973834954) (lf 131956025983066)) (node (lf 1450129) (lf 69823216705583) (lf 3227907) (lf 1450129)) (node (lf 6241361947) (lf 663629) (lf 12080021509) (lf 6241361947)) (node (lf 26940786663433) (lf 423388948615282762) (lf 16107315312) (lf 26940786663433))) (node (node (lf 1613957) (lf 4362543129) (lf 69826438324271) (lf 139654083887216)) (node (lf 46732801155093) (lf 6644359235) (lf 3260687) (lf 46732801155093)) (node (lf 4228112407) (lf 16040714443) (lf 15704563818) (lf 4228112407)) (node (lf 129205167022243) (lf 12839352759550854397980) (lf 123156577386536) (lf 129205167022243))) (node (node (lf 237585) (lf 34638576115739) (lf 811091) (lf 237585)) (node (lf 188435) (lf 117111747322053) (lf 3211559) (lf 188435)) (node (lf 106113677910169) (lf 5704933443) (lf 14228185172) (lf 106113677910169)) (node (lf 7449485359) (lf 8523603999) (lf 109963645616186) (lf 7449485359))) (node (node (lf 1433745) (lf 1482925) (lf 2089183) (lf 1433745)) (node (lf 7969822190145161576584) (lf 128107668906181) (lf 3342685) (lf 7969822190145161576584)) (node (lf 29139809902627) (lf 14497259668) (lf 12080021521) (lf 29139809902627)) (node (lf 132504104607913) (lf 1013431976446263456) (lf 136352327729216) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 4228276247) (lf 130857655943338) (lf 128657893703776)) (node (lf 1812111379) (lf 140200551866543) (lf 3350935) (lf 1812111379)) (node (lf 10537361557) (lf 13758980293) (lf 12885426181) (lf 10537361557)) (node (lf 8560081976655523119240) (lf 423388398255423514) (lf 17046839422) (lf 8560081976655523119240))) (node (node (lf 319495) (lf 35737953542185) (lf 132507192090831) (lf 319495)) (node (lf 117108257235091) (lf 1613893) (lf 3227925) (lf 117108257235091)) (node (lf 10805829783) (lf 53331750412365) (lf 16644087928) (lf 10805829783)) (node (lf 3288703019) (lf 69825498701915) (lf 102266661453876) (lf 3288703019))) (node (node (lf 9887797121271134814212) (lf 32438948806682) (lf 2089209) (lf 9887797121271134814212)) (node (lf 1253401) (lf 4899528771) (lf 3260715) (lf 1253401)) (node (lf 8265006124671624773776) (lf 679955) (lf 15033491552) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 140202699612319) (lf 15436562490) (lf 7449600047))) (node (node (lf 1695879) (lf 4362592315) (lf 2040049) (lf 1695879)) (node (lf 50031738707987) (lf 12175328513094859710530) (lf 3309935) (lf 50031738707987)) (node (lf 3557105701) (lf 6375923735) (lf 12886089792) (lf 3557105701)) (node (lf 3557187603) (lf 7181459523) (lf 131954818023496) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 30789681332246) (lf 925773) (lf 15705358442)) (node (lf 10134659219) (lf 35738289045536) (lf 3178765) (lf 10134659219)) (node (lf 1286293) (lf 7449747535) (lf 14228168788) (lf 1286293)) (node (lf 58827831877675) (lf 53332555817045) (lf 123155503644696) (lf 58827831877675))) (node (node (lf 1368199) (lf 66524279119897) (lf 140203773485231) (lf 1368199)) (node (lf 117108525703317) (lf 5704818755) (lf 3195163) (lf 117108525703317)) (node (lf 1318945) (lf 62128917192781) (lf 1105937) (lf 1318945)) (node (lf 11611234469) (lf 69825498701903) (lf 119858847760436) (lf 11611234469))) (node (node (lf 1679533) (lf 104466155389082) (lf 2039929) (lf 1679533)) (node (lf 252219172996694036) (lf 927851487757353094) (lf 3350935) (lf 252219172996694036)) (node (lf 2885984291) (lf 51132995510293) (lf 15704580202) (lf 2885984291)) (node (lf 35737416622121) (lf 1144037465621381278) (lf 139650460008506) (lf 35737416622121))) (node (node (lf 927837191354318982) (lf 4362592303) (lf 1974465) (lf 927837191354318982)) (node (lf 120407060603027) (lf 129206375243971) (lf 3219847) (lf 120407060603027)) (node (lf 810742502000967812) (lf 6308806678) (lf 14630920282) (lf 810742502000967812)) (node (lf 3959840803) (lf 1071984270166769830) (lf 123159530176596) (lf 3959840803)))) (node (node (node (lf 565253) (lf 3825639465) (lf 69826572574827) (lf 131957099724906)) (node (lf 1220629) (lf 1581233) (lf 3326221) (lf 1220629)) (node (lf 4228128799) (lf 7449731143) (lf 15033475168) (lf 4228128799)) (node (lf 129204227498147) (lf 51133398294557) (lf 139648178307096) (lf 129204227498147))) (node (node (lf 79791760605864921497911300) (lf 106115288604825) (lf 62129856716849) (lf 79791760605864921497911300)) (node (lf 1677910035) (lf 5704884293) (lf 3211553) (lf 1677910035)) (node (lf 53330676293661) (lf 8265082710607389065360) (lf 12483354682) (lf 53330676293661)) (node (lf 1433647) (lf 6376087583) (lf 131953475846196) (lf 1433647))) (node (node (lf 647185) (lf 1532061) (lf 8523726910) (lf 647185)) (node (lf 119309428007061) (lf 40136872591368) (lf 3195211) (lf 119309428007061)) (node (lf 11476967587) (lf 50583239688212) (lf 17046683655) (lf 11476967587)) (node (lf 91882494582086001678942224) (lf 53332622934096) (lf 123158187999296) (lf 91882494582086001678942224))) (node (node (lf 401425) (lf 69823350956063) (lf 3162371) (lf 401425)) (node (lf 120409073868947) (lf 1053955576194228418) (lf 1089553) (lf 120409073868947)) (node (lf 127004935774371) (lf 123709622395033) (lf 1884305) (lf 127004935774371)) (node (lf 30789882757156) (lf 132506789159081) (lf 136353669906516) (lf 30789882757156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c080806500b1 0x16c2315c0230132 0x18a316c2230452 0x13dc251462f8946) (w 0x18c600180630906 0xe42319c28508bd 0x125a31ac2fb079a 0x18de027847f09ea)) (q (w 0x11fc00146398006 0x18ee24080a308ff 0x126602784850931 0x5c431b44a38946) (w 0x31410a46378006 0x120c1f580028c7b 0xaf41fa4485890a 0x12ec27684ce8c7f))) (q (q (w 0x19061a2835c899f 0x80a26dc4f309b5 0x7ac321c01d0036 0x132627984c88c8b) (w 0x1182323c26300b1 0x6c3204649875e 0xd0c1ae4641803e 0x1172325c01f0036)) (q (w 0xc7c22e464d8842 0xecc230464f86e2 0x12de27b84b68ca3 0x194e230832108bd) (w 0xd8a25ac4f50969 0x192c28a4655858e 0x19660f482028caf 0xf8a32dc44b06b9)))) (q (q (q (w 0x123c255465d8672 0x6c32c448f80c6 0x9ec23044ab803a 0x1482330c3b30cbf) (w 0x117a331c52d08a2 0xa14328466584f6 0x19a61d583e08ccf 0x18fa255c2230955)) (q (w 0x994323466b888e 0xab418782ca84cb 0x12a427484ee8597 0x802277c0630852) (w 0x120423f4647814e 0xd0c053835a88ff 0x125e24b804e8903 0x8cc336c1eb03fd))) (q (q (w 0x19c605282008cdf 0x163a339c1e90429 0x128c031467588a6 0x120e27b84828947) (w 0x35a33bc003098e 0x852052c13d014a 0x31406c467984de 0x19ee0f8821481b3)) (q (w 0xd6a33ec3b308b9 0x9d4324467f8686 0x1a0e20f845c8d03 0x7c4342c3430899) (w 0x1a26228857e8d0f 0xd62345c26d08c1 0xaf41ac468d8686 0x1a4606283728d1f))))) (q (q (q (q (w 0x1132349c34306e5 0xb341b8469583d2 0x1a5e0b781fe859b 0x82234cc33907bd) (w 0x7a40ff469b8486 0x1a7e05e82148d3b 0x1a861a583ab06e5 0xdca351c28508c1)) (q (w 0x129403146a58696 0x160e2088582894b 0x117a353c27508bd 0xaf416e46a9883a) (w 0x7a411182148d57 0x8c01383688d5b 0xbfe15682fe8d5f 0x185a250c4f50941))) (q (q (w 0x6ec13544f587d2 0x1ac613782128377 0xc4c1b846b383e2 0xa4a35ac3b107c6) (w 0x18542e681dd04ea 0x118235bc5a70c22 0x1aee14686b9878e 0x1af60f882850499)) (q (w 0x17e22fac34b0be9 0x10407046bf88a6 0x136627b84d88d83 0x1b0e0e281c30425) (w 0xdc2241c4830005 0x1b1e1de86c58696 0xa34364c3b908c1 0x73c0e682128d97)))) (q (q (q (w 0x128625080628d9b 0x18f2367c04101d1 0x5e410946d18442 0x1b5617d83908da7) (w 0xa5236bc41f08bd 0xb2a36cc1410462 0xc3c17f42cb804e 0x5de012817685ff)) (q (w 0x53a164c0270591 0xd4066414f810a 0x10e0198042806b 0x2ea066c08502a1) (w 0x2241a040bb8046 0xcfe044833e82a3 0xb62019c0330089 0xe416b40458072))) (q (q (w 0x2ae00d80aa85af 0xcf201fc019007d 0x6401d42d98102 0xf600c803c8077) (w 0xb0219dc0810675 0xc416a42c1803e 0x5f6017817c85ab 0x2b20b9c01d02e5)) (q (w 0x1f40a240ad8036 0x50e03e8142828b 0x2920efc07f03bd 0x121c00140a58462) (w 0xcf624480028463 0xa1a0c48b0005 0x12740274003891a 0x122624d804e890f)))))) (q (q (q (q (q (w 0x18a027c49f009d 0x12a4031448b894e 0x123627b84cc80c7 0x125224dc4f709bd) (w 0x13cc257449589e6 0x127e27984c4893b 0xcf2118c4f30461 0x13b4243433d89da)) (q (w 0x122e276848a890f 0x18a1a0c4e90681 0x135c259406389d2 0xe26b8002894f) (w 0x52027c4d7009d 0x13e400a406f80de 0xa601480148953 0x5201bc0370029))) (q (q (w 0x1ac00a40398072 0x1b6036801480d7 0x52257c5370029 0x14fc00a44b38a96) (w 0x133629d8014898b 0x5226bc5530029 0x14f400a44df8a72 0x13b62a2801489d3)) (q (w 0x52279c5570029 0x157400a44f78ac2 0x14de2a7801489f3 0x5229cc5430029) (w 0x156400a453b8a8e 0x2e0058076802b 0x1da006c00d00ed 0xac01f400f801e)))) (q (q (q (w 0xee015803a807f 0xfa015c02b0079 0x1ec01d403d80f6 0xae03d802a8077) (w 0xca01fc0210085 0x5c25440338042 0xa627d80288087 0x12ca03bc4ff095d)) (q (w 0x1434262407b8a36 0x12be28284cc8953 0x137a259c52309ad 0x142427444c58a06) (w 0x135e28984ec899b 0x13da26fc52709e5 0x14bc27c44e98a66 0x13ce28f853689db))) (q (q (w 0x14ea27bc5110a71 0x14ac00a44f98a2e 0x9bc1128292802b 0x7ac11786968a37) (w 0xce04180328a4f 0xf461ea807307a1 0xf5601280230411 0x14be351865f0b89)) (q (w 0x111229bc1a70811 0x84a172c2e505ce 0xeac305453983e2 0xef4301453b8c2a) (w 0x168229dc53b0766 0x18ba29ec22b0446 0x12fc0a1453f896e 0x151622986048a87))))) (q (q (q (q (w 0x18322a3c3ab0b6d 0x114c2dd454b88a6 0x154e229861a8a9f 0x155e1d082bf06b1) (w 0xc6416a800309b9 0x121c26140038062 0xfb400145598286 0x14fe29f80f08007)) (q (w 0x3c005800d00f5 0xfa4226455d8aee 0x20403e83e28ac3 0x168618584968aef) (w 0x194236dc0ef0c71 0xcf425846dd84ea 0xd2c22640ad815a 0x1b861f7819a8dbf))) (q (q (w 0xa4a371c2850429 0xd6a372c1dd045e 0x77422046e7872e 0x1bae0b681fe8dd3) (w 0xf7a376c1dd0525 0x113219ac399066a 0x128a1a8c3ef06a2 0x1182377c57d0aa2)) (q (w 0x13c27546f184ea 0x1bc42d8441b8836 0xd1c1a4847e89d7 0x111c1aa83f48de7) (w 0x1baa37ac20306ab 0x1bde11a86eb83d6 0x1be61d183a10931 0xbfa37dc41f0c65)))) (q (q (q (w 0x5bc3364325864a 0x3c00580368dfb 0x1c0605482008dff 0x4ec14a470383d6) (w 0x67e0cf84088e0b 0x133e07984cf0335 0xd62291c4510a45 0xd6a15ac347056a)) (q (w 0x8c4383c3490146 0x18bc24b86f9056a 0xd6237cc4a1094a 0xd72335c2bd0cd6) (w 0x9bc2f44709857a 0x149e29385e88e17 0x120a0b0c1610351 0x183a386c3470692))) (q (q (w 0x1a4a387c611083e 0xfb424247118766 0x125c15a8482890b 0x16f420f85be856b) (w 0x128415a862e8e27 0x1c5618f8370856b 0x1bf2327c3c50c9d 0x47c1f046fd846a)) (q (w 0x6c00c80d88e2f 0x2341a783728033 0x1c6600684ec81b3 0x3ca38dc00d095d) (w 0xb44170471d896e 0x24c07942e18662 0x3426641238246 0xcc62b4800b001e))))))) (q (q (q (q (q (q (w 0xa5238fc2b905c5 0xc3419f47218282 0x170c33385b8867f 0x1b8e0f886e28e47) (w 0x1132338c1eb0ce1 0x27c1004725890a 0x26405d472786ce 0xc141f04729821e)) (q (w 0x122c261472b87c6 0xe2a0a1c1430987 0x11321c5c39b01da 0x5ec24684830dc2) (w 0x94431780c706da 0x18cc36682150426 0xf1c1e286f7050a 0x15e428e854d03d6))) (q (q (w 0xe4c07585a7046a 0x184c351853b0752 0x42c1f142358cce 0x178a246c3390d32) (w 0xa9c16a46e18822 0x1bde386844c854f 0xdc2386c34306e1 0x8bc35b472d869a)) (q (w 0x914239846f0bbe 0x8be33382350b4e 0x18a211ac4c30289 0x11be11785ad0dfa) (w 0xf82261c09f06d1 0x1cb22d3c13f021a 0x11cc29346b7859e 0x8be117846f0b5a)))) (q (q (q (w 0x11be1c9872906d1 0xab6156830f0591 0x8bc391452786c6 0x1c8e211845e8dfb) (w 0x125a393c37b0e4d 0x1bac38182030c76 0xb41ba463b83d6 0xdac28b46eb8062)) (q (w 0xb72397c023004e 0xa1c39147318572 0x1c8e392862e850f 0x2ea399c1d90525) (w 0xf0422e4097812e 0x8c013836a8783 0x2840f78200804f 0x8540e582168143))) (q (q (w 0xfb40f6844c86d7 0x18de0b586368e6b 0x15ec006800b09e5 0x1cde0dc825689e7) (w 0x16239cc4510c39 0x18e239dc26704d2 0x2a431cc2bf056e 0x1cfe1de865e8e7b)) (q (w 0x11fa28dc1dd0a35 0xd723a0c3eb07da 0x1abc27c43f187e2 0x1d0e0d284088d5f) (w 0x1d1614586cd08bd 0x19323a3c17103fd 0x42433f464d878a 0x1a323a4c2950216))))) (q (q (q (q (w 0x38a181c303060a 0x8c010814d06fe 0x10841e284628e97 0x1b2614486c888c7) (w 0x12ca139c2730e09 0x1c002870588a6 0x3241b9474d8012 0x1c5e1da87168e9f)) (q (w 0x1bda3a8c4510965 0x1b3405f862f090a 0x85410981550252 0x80c351845f0ca6) (w 0x7c427f84fb002e 0x14cc053822d050a 0x1c00284ed099a 0x1435782610012))) (q (q (w 0x1cba05fc009000e 0x2400384f906f6 0x194428f46f7800a 0x1bde29982850dee) (w 0x144c31d830b0cd5 0x5ec226874b07d6 0x8541098355017a 0x13ec00b816f0406)) (q (w 0x147c14281f109fe 0x133411186f70cce 0x140c29984ed04c2 0x140038009017e) (w 0x8fc34f80e08c77 0x147c0a6863b0a0a 0x2fc11185030cce 0x148c2768261099a)))) (q (q (q (w 0x1428681f1050a 0x8c0108009000e 0x2fe12c874d0a66 0xa3410a812908c1) (w 0x53621284a08253 0x1a420b6c16d0931 0x1aba212c34b0756 0x2400380050c8e)) (q (w 0x2fc288821d03d2 0x3a40978034899b 0x8c010800501ca 0x140c1bd802681cb) (w 0x1c142994027899a 0x1d3429940e984f6 0x144410e829504f6 0x5f2097c137017e))) (q (q (w 0x7fc25281550992 0xdcc1ba8119063a 0x2f401a836b042e 0x84002812f01c6) (w 0x87427f84fb0046 0x140c0f480bf0a22 0x9c28b8343099a 0x140c07282410306)) (q (w 0x3960fd80bf099a 0x4be24c83030e3d 0x13b61e282d106e1 0xb7c182816d0075) (w 0xac4167868d05ba 0x4ba0b6c4ff002e 0x120c0b381690076 0x13fc27d801702da)))))) (q (q (q (q (q (w 0x4be10081ff0146 0x1224241816903fd 0x31c16e82b90562 0xb441b88375062a) (w 0x4bc24884950942 0xd0c27f84fb002e 0x3941bf87010a26 0x9c28b84cd0a06)) (q (w 0x2fc288821d03d2 0xdc418a86aa82cf 0x13ec0b3862f05a2 0xdfc289834309fe) (w 0x145c266850301ca 0x32410a4167804e 0x7a410e816984f2 0x130424a812e82db))) (q (q (w 0x1b0c14c8145097e 0x1c040b6816704ee 0x874072837f0a26 0x140c0f480bf0a22) (w 0x9c28b83d9099a 0x2400380050ea2 0x6941478256804f 0x4be0d8829281cb)) (q (w 0x19dc0be416783fe 0x198428841b185a6 0x147c3a68533017e 0x3142624027804e) (w 0xa5409b80e304f3 0x840048007000a 0x2f405f85110046 0x86c1ea40e3842a)))) (q (q (q (w 0x38c147c0270a12 0x2fc074851081c7 0x1c00280e301d3 0x31410c40e38012) (w 0x96c25442b1898a 0x2407181f10573 0x9c2848005000e 0x1c00480e881c7)) (q (w 0x8f413c40e9800a 0x85414981dd0a0a 0x96c104850d03e2 0x9c2848023004a) (w 0x2fc28880e9051e 0x7760048007000a 0x122410981550461 0x112c1a4834706aa))) (q (q (w 0xaf41af83590212 0xa5427f84fb002e 0x2fc288828f01d2 0x33c170814484f3) (w 0x77c0c181870486 0x126425084bf09a6 0x13fc27d8017092e 0x8240ee8523017e)) (q (w 0x8c01280270a12 0x147c1bd8502859f 0x2fc288813f027a 0x4ec28f413d81c6) (w 0x60c121837b059e 0x2fc28881c303be 0x8240ee852301c6 0x8c01280270a12))))) (q (q (q (q (w 0x5c09e849909a6 0x14e415c413d89fe 0xa3c07480270a12 0x90e0048007000a) (w 0xa4c13c813d09f1 0x144414780e9052a 0x1c0028243017e 0x34c10a42798012)) (q (w 0x143411e81f1098a 0x61c12d85050412 0x9e415d830705c6 0x142401180250486) (w 0xa4c0d98295004e 0x3a40048007000a 0x34e14780bf0a22 0xb7c1ee831305b1))) (q (q (w 0x145c0c382bd05c6 0x7740e1813d03be 0x42c24c84e109a6 0x3a414981b3052a) (w 0x5c14780bf0a22 0x4f627f80d30616 0xb8c16f83130941 0xfd40b9818903ae)) (q (w 0x7d40f982310566 0x864109811d0892 0x122424b849f027a 0x6cc069810b0616) (w 0x9c27f84fb002e 0xa3c07482950526 0x63a069c0bf0a22 0x4f6010802507fe)))) (q (q (q (w 0x8c012837d0d35 0x38c0138509017e 0x1d2428840238a46 0x5ce14780e9017e) (w 0x7d40c3c0c70429 0xad20c4c0e9051e 0xc740bd84a10b42 0x4e4348821906ea)) (q (w 0x13fc27d8017018a 0x3a414780bf0a22 0x5ec11841398686 0xd741f982b70316) (w 0x125424e802b0156 0xd0c01384fb002e 0x8c28b81730272 0x135c0c484af03ae))) (q (q (w 0xa5414981b301a6 0xa3c05f851101d2 0xae0048007000a 0xec4183830b07bd) (w 0x4ec01584a50912 0x4e4281837f0a3e 0x8c0eb851702e6 0x13fc27d8017095e)) (q (w 0x135c0c482930366 0x14071829501a6 0xa3c0748009000e 0xac200bc0bf0a22) (w 0x4f40c98179047a 0x34c26b801707fe 0x84012829303aa 0x9c28480bf0a22)))))))) (q (q (q (q (q (q (q (w 0x77429580e9051e 0x160048007000a 0x7fa003c1c30525 0x1a004c15b02aa) (w 0x48423040078396 0xd0c1ba4017823e 0x8e1de84608043 0x362012c3bd06e5)) (q (w 0xd2c01240278756 0xd2c1d58370804b 0x2fe0b882048057 0x1d0a069c3bd0d05) (w 0x31406b40e3886a 0x5ac0f6820281af 0xdd418e837281d3 0x4e621683f68243))) (q (q (w 0x4f615f82b70c6d 0x5f20adc3b307bd 0x1a720acc25102b2 0xebc35141738446) (w 0x6261de845c82f7 0x1c820c5c1b70351 0xb241b441c38476 0x16600280588397)) (q (w 0xe20ebc00504c9 0x1401b4039800a 0x1be002806e806f 0x1b2035c00500d5) (w 0x1437f406d800a 0x16002873a83bb 0x128a0f9c2a30e59 0xe8c1f041f583b6)))) (q (q (q (w 0xe840ad4213827e 0x71c317415b866e 0x71e22f8653002e 0xe1c09281070a7d) (w 0x7dc2264107871e 0x42406a8144824b 0xb5206ac293052e 0xecc22e8371063e)) (q (w 0x94624784f08487 0x49c1b8831f09dd 0x73c1d987110686 0xfd4224820284cb) (w 0xa3e05c836684f3 0xe4c315825b0e51 0x1c92028c05100a6 0x14d427e80c7041e))) (q (q (w 0x10f414942978c5e 0x191c053865a8547 0x197c2b742b1846e 0x8d2159c58f08f2) (w 0x116c21182950e92 0xf141e3853500f2 0x1d240ec82348573 0x14d403c8293052a)) (q (w 0xde402881ca8577 0x21404483e700a6 0x158c11d82a280a3 0x35421f82e280a7) (w 0xd7424884bd0076 0xaf41a184a10472 0x15c42b983c70572 0x14c067837f06f6))))) (q (q (q (q (w 0x15bc1ec853500f2 0x2241d483e708f2 0x108c22d8321010a 0x1084093829680a7) (w 0x1e422e84610846 0x3561a183730a6a 0x42c249803d01b5 0xadc09e816f0906)) (q (w 0x12041ae820501d2 0xdfc2b180c1014e 0x14d403c84fd0ae2 0xbf41c8403d8686) (w 0x4f401e80a48183 0x29c15882db040a 0x13f42b183810142 0x8cc1a9853500f2))) (q (q (w 0x1a9c2b5825b0662 0xea41f3858700a6 0xacc2c780850112 0x19c032847508d6) (w 0x15bc238858b00d2 0x9ec15d403d88f2 0xcc4119803d019e 0x14c353856b04b6)) (q (w 0xf1c23c856f07b2 0x1a42c78587078a 0x11d4159806500ce 0xf6238858b08d6) (w 0xdec1c882fd00a1 0x15742c1803d0ae6 0x19c0328069077a 0xea41f3858f0b0e)))) (q (q (q (w 0x22423584750566 0xc8438a403d810a 0x108c145845e80a3 0x2260ec81f480a7) (w 0xdca050c2290431 0x72e23080db824e 0x8020ecc4c30401 0x2e42b441f583d2)) (q (w 0x15ea11dc09f0402 0x197a145c03d0cc2 0x5740bb4297875e 0x125a0aec1930322) (w 0x9fc23042b18832 0x4e00980ba8567 0x15ba15cc1e90da1 0x5ca15dc28b04c2))) (q (q (w 0x8fc2b282c982de 0xaec198828b0ade 0x162c034806700ca 0x8ec07042cf8d12) (w 0x6340bc8217017a 0x5cc0b2816f0aca 0x21c042808303d2 0xaec19886890b16)) (q (w 0xb3c034806700ca 0xcc4344858b0446 0x1a403380650576 0xfa406a82648107) (w 0x1e4328845d089a 0xf42bd83b30a6a 0x1a4c328820f0686 0x15cc01e857b0766)))))) (q (q (q (q (q (w 0x9642b740838106 0x1a8a042c56b0516 0x21e01e857b076e 0x12dc264812302b1) (w 0xebc366862f094a 0x1a8c31982150a72 0x60c29a8079050a 0x8dc33886c903d6)) (q (w 0x19c03282bb0662 0x21c041856300d2 0x15ec344858b010a 0x9642b54079807a) (w 0xf422c8079045e 0x19c03282bb0662 0x19d4145856f00d2 0x196128842a807b))) (q (q (w 0x77a033c1eb03b1 0x1a614a829b038a 0x1b3a01ec03d0afd 0x1e611e837d0172) (w 0xd9a041c26f0cf5 0x8f4104408586fa 0x4600880ba810f 0x77205dc21d0d39)) (q (w 0x3c27b40d5801a 0x48e01e800d0016 0x34005800f0965 0x57c0c54159807a) (w 0x5860e8816082bf 0x1bba001c2a90005 0x1f40a141658a42 0x4f600e813c8287)))) (q (q (q (w 0x64a06ac03d01a9 0xb2c1c841738082 0xc8c18681508317 0x6360b785a282a3) (w 0x16ba0e2c21d0cf1 0xc6c27741d183e2 0x118422e8387039e 0x77e065806a83bb)) (q (w 0x158210bc323067d 0x74c0d4422f83e2 0x1c6a11bc40d080e 0x179211dc03d001e) (w 0x1c62128c62704f6 0x162132c03d001e 0xf401f4059807a 0x75e01e81d6807f))) (q (q (w 0x2a007c03d001d 0xf4006400b807a 0x1601e8004801b 0x17aa01ec0af0109) (w 0x17e42d4859900f2 0x194c27740798b76 0x97402c428b88be 0x3215dc25f0553)) (q (w 0x10841e041a38346 0x6b60dc81ac8597 0xb3e11682290b29 0xe4407c82f900b1) (w 0xd1437342d98726 0xb7e181873085bb 0x11120a6c4270299 0xd9a0f1c43103c6))))) (q (q (q (q (w 0x3c27442e186f6 0xf941b143038016 0x8e611c86ec860b 0x642189c0ed0db5) (w 0xc0a18ac1e707f6 0xa0c3174303801a 0x26c01a42818502 0xbe420340358262)) (q (w 0x562098c0590137 0xc6e181828388a6 0xc762df84110b79 0xc862fd84110bf9) (w 0x184a191c25908f9 0xecc30843378766 0xecc306433f8c4e 0x17f21a4c461068f))) (q (q (w 0xb9c1b343558686 0x43e087810085cf 0xdd630c84110c2d 0xe0631184110c4d) (w 0x174a04cc099021d 0x179a087c5d10822 0x521d1c62d043a 0x88c2e143b78016)) (q (w 0x6360c685ae87ab 0x9321eec6450a15 0x6428043e783d6 0xffe38985c28033) (w 0xe4c156809905cd 0x114c27a42e78722 0x10f606285928857 0xc8221fc6fd0bad)))) (q (q (q (w 0x1cc17f44818d1a 0x62e0c5839105ce 0x124e2e882750bc5 0x26224ac2ad0721) (w 0x7a40e8449f8266 0x67e0cf806a83a3 0x162257c42d080d 0x3d607a80fb033e)) (q (w 0xbfa0cfc27b0b89 0x3ec0354327864e 0x10dc0ce84088967 0x12de1118200833b) (w 0x174a260c6a30b9d 0x74c20644c38d46 0x1a8c08741d3880e 0xd740868358898b))) (q (q (w 0x13362bb85788993 0x141a070c24101c1 0x67402c42418c86 0x66a07bc00b01ee) (w 0x66e127824d0392 0x9220cec1b30881 0x17342ef826f03e2 0x72634885988367)) (q (w 0x134e2e182330bd1 0x1802270c3b30b99 0xcdc31444e98686 0x173c13a85e0866f) (w 0x13de38585d689df 0x178227dc37b051d 0x1cc04c44fd84de 0x13fe32f85e280e7))))))) (q (q (q (q (q (q (w 0x1692280c27b0bc1 0x179a115c2290456 0x1a0c128450384f6 0xaa2282c46109fe) (w 0xcc07042a9858a 0x38614284f68067 0xd8c1b480b90705 0x99600582648a13)) (q (w 0x1182281c5030c51 0x88c2da450d8a02 0x144e11185b28a23 0x102211dc00b0475) (w 0x1fc14c45178342 0xab41b4429980fa 0x148e20e86a68a3f 0xc5e18f83170d55))) (q (q (w 0xa4a275c4eb0b5d 0x3ac1f3452b8466 0x14d637a844c8a67 0xa3a279c00f09e5) (w 0x139c1d2428f86fa 0x52c36744e7809e 0x2d61bf823d016a 0x52e2f082330b75)) (q (w 0xdfe31986650b89 0x1a3229fc37d06c5 0x28c09e4563874a 0x21605b8084827b) (w 0x15961c9809906d1 0x14dc03642e785ce 0x15ae11980668ad3 0xfd206bc14101ad)))) (q (q (q (w 0x11a422a435786ae 0x846108844c8adf 0x1ab22b8c1e903b1 0x12fc0a245738192) (w 0xe4417c8004897f 0x15fe27e85ce8af7 0xe4c07583e70b75 0x15ee2bd85cf0afe)) (q (w 0x120d4c1b90351 0x11b42bd45838136 0x46c267457b88aa 0x70614982950382) (w 0x173c0e8857f0499 0x15fe34285da899f 0xe4c23680eb099d 0x35c03c44cf88aa))) (q (q (w 0x166a03cc60d0bc2 0xb3c03c40d78386 0xda4147812d013e 0xb6c0c1835305ce) (w 0x1e61c9818b03f6 0x173c27a86870bf1 0x13d611485e28317 0x133c23680790315)) (q (w 0x100c2bd840108aa 0x1e622a846b0ade 0xe4a09ec0a90279 0x186a0c5c0c10966) (w 0x87c2e0407980f2 0x180415e85f2843f 0xede00683b68807 0x187414283490c39))))) (q (q (q (q (w 0x113c03c84710b9e 0x89c31e407980f2 0x1872259c26f03e2 0x57c20644cf889e) (w 0x12d4079415f83a6 0x167c25985e883a7 0x3841a4456f8bae 0x133c22784730b9e)) (q (w 0x8fc0b9434988e2 0xca619482d682e7 0x3821d1c1fb0745 0x10dc2b440e1848a) (w 0x7160f481c4899f 0x71a07bc63501ed 0x116428241c780fe 0x3de07d80f68a0b))) (q (q (w 0x15ba07dc0a906b5 0x5ac05645698a5e 0x2b610e80bb0402 0x2c007800d09ad) (w 0x135e348859e8177 0x177a275c4eb0b85 0xd2430d457b8cbe 0x161e0f486848693)) (q (w 0x14da09ec13d03fd 0x19422c5c45d083a 0xbf4207458f8e2e 0x133e21b81a5099e) (w 0x39626780ff01c9 0x18741d9850d0c39 0x1102267c44f0c1a 0x6aa2cdc3390112)))) (q (q (q (w 0x7cc16a41ab8e6e 0x133e23984ce83e7 0x67a10ec21d0ce5 0x128a2d0c2150dc6) (w 0x128e29285550b02 0x167a238c471099d 0x185215cc5c30572 0x114423844cf8e1e)) (q (w 0x6ae0d5825688e3 0x103a12bc435081d 0x1acc2ef440f855a 0x18b40fa85ba886b) (w 0x15ac2f045558c36 0x142430d85cf0b76 0x27c12d85548ad7 0x114c22783690aca))) (q (q (w 0x119c1c882ff00e2 0x5622aac46d00ea 0x114c07e82bb05e2 0x119c2aa83930722) (w 0xbc4156856a85e3 0x113c233839108a6 0x932178c46b08da 0x12542b245558896)) (q (w 0x159612e82d8892b 0x3d22b5c2f108ce 0x125417c80f588ca 0xbc41c980c10722) (w 0xd92060c56b08ce 0x113c2a942f186fa 0x113e29f846e86cb 0x114c1ba44658182)))))) (q (q (q (q (q (w 0x88c116859088df 0xe8c31685c0845b 0x142338464892b 0x119c237839105f2) (w 0x16412e810088cb 0x173c06281c48203 0x7162cc85bb0bc2 0xb1c08080f9010a)) (q (w 0xe4c23284530182 0xe4c07a846708da 0x119c16382c308de 0x712042c0c108ca) (w 0x304236803d08a6 0x2141e7800b01ca 0xe4a01ec46f079a 0x1194163846f01ee))) (q (q (w 0xf601e80850182 0x119401e82c70009 0x63a01ec4690182 0x10d42e640858082) (w 0x3d6234846e8183 0x1c3207bc03d0d7d 0x6c437c41018752 0xc40b386e50012)) (q (w 0x63c2c185ba831f 0x7c429c80c70192 0x10dc0df822904de 0xea410986930c96) (w 0xd2426685cf0c1a 0x18641d480f501ca 0x114c07b85e10202 0xa0a080c46d08d2)))) (q (q (q (w 0x40608083cd079e 0x174c2ab84190931 0xa6404482928363 0x2ac0aa866e838b) (w 0x1341d0835b056a 0x922026c48b0962 0x125a109c293035e 0x14e410984b3009a)) (q (w 0x12ec07981b103e2 0xa64245862f0942 0x8a432586eb0e92 0x1361d883b50686) (w 0xdd20d8c7490389 0xdc2072c45301ca 0x1c0c0c3804d031e 0x16ec13786b102da))) (q (q (w 0xd0c2be860d0b9e 0x192c148862d03a2 0x63e32581b0830f 0x754020823d0321) (w 0x1ba422085eb0b52 0x63c19982d1063e 0x324063804d06e2 0x1ac410a859902f2)) (q (w 0x8a413781f10966 0xd0c37585cf0aae 0x1e41a4860d030e 0x114c07b80e50202) (w 0x114c30c8385037e 0x13423685e0809b 0x1d3a026c45308d2 0x9bc2ef4079876a))))) (q (q (q (q (w 0xaf42f840e58b9a 0xc4016802081ef 0x11fc06381208043 0x3cc12741878942) (w 0x8c424b84b9032e 0x31c1b5418f88fe 0x122424b8231030e 0x65e11185be830f)) (q (w 0x3d20dfc4530691 0x84a11ec1010aca 0xcf40c384bb01e6 0x3ce0f88215018e) (w 0xaac14982d30111 0x155c07983eb056e 0x13f411487490686 0x18342f085cf0c32))) (q (q (w 0x17e4010864b0afa 0x56408c818b02a6 0xe14229839105da 0x11a411e803d009a) (w 0x1b5407a810108da 0xd62010c10101ea 0x840df403d827a 0x137a010c46b047a)) (q (w 0x136007800b001a 0x3ce08d81050469 0x186207ac00f076d 0x89c2ce410188a6) (w 0x46e12d85c28233 0x85209ec28d0ae5 0x1e208fc11f023a 0xb4c1b8415389d2)))) (q (q (q (w 0x120c031834d0762 0x62e0be84c70996 0x6fe1ec853b0d21 0x6060c081e10321) (w 0xf5a0a4c1490d9d 0x101a0c8c3d30042 0x19f418141e185ee 0x5cc0bf81768427)) (q (w 0x9840f3823f062a 0x79c0b981bd0082 0x1804274835c82e7 0x79e20b82b082ef) (w 0x45608a812d029d 0x17d2096c0e10a71 0x9ec2ee414f8686 0x14e421e8218844f))) (q (q (w 0x13dc070819e8433 0x13a4010814e833f 0x8d61a185f6829f 0x177c2cb84b30b99) (w 0x182c1a581be847b 0x6660cc824a837f 0x9262ba80210b19 0x93e1a683ef0899)) (q (w 0x50a155c2c90475 0xb641f1855d084a 0x542108339091a 0xa405d82ab07f6) (w 0x4f4005800d001e 0x7a41d9845d0d9a 0xb02155c2230cc2 0x14d41fa834d082e))))))))) (q (q (q (q (q (q (q (q (w 0x136406c8485089a 0x10840b7862f0406 0xfe41fe80150476 0x117436682ab05b6) (w 0x3c03b80430052 0xecc0f4800b001a 0xfdc03bc223027a 0xe406a84550322)) (q (w 0x13cc005800f001a 0x48a09ec45708b2 0x56211dc3030cbe 0xfec09c42ab88a2) (w 0x6440d080768273 0x3540ac83f70812 0x34007800b0072 0x11e427982ab04ca))) (q (q (w 0x12a420e82830606 0x3c005800d0cce 0x11e427982830606 0x3d41fd83f680ef) (w 0x1dc026841f02b2 0x2c01c80d5083a 0xa0c181800d001e 0x13cc141821280ef)) (q (w 0x984198807708f2 0xfec35483f680ef 0x3c005803901aa 0xb6403d4213801a) (w 0x12a41d483bd04ba 0x107421c86a708ba 0x2c01c80d507ee 0x48c22c800d001e)))) (q (q (q (w 0x35613d86a88073 0xb7c0d842838246 0xb9c37184f906de 0xaec1d483c70952) (w 0x8c03d809b0476 0x8a402180290c9a 0x2c22c812304f6 0xaac132800f001a)) (q (w 0xa436b804c8053 0xe41fe80bb0506 0x340058213002a 0x1dc091827b001e) (w 0xa94177401582b2 0xd2c1de810706e2 0x5600a831a8053 0x13ca01cc0c70315))) (q (q (w 0x107c07a865108ea 0x10e13d804d0cca 0x1ec17c82bb0351 0x9ec0118409080e) (w 0x10c005800d001e 0x145c09e404381aa 0x116423c86fd0952 0x10c09182610662)) (q (w 0x994005800f001a 0x5620e80150556 0x13420f847701e9 0x560218123002a) (w 0x117c14282590951 0x3c00680430246 0x2e18d80150016 0x1182006c4110bd9))))) (q (q (q (q (w 0x1772007c45d039e 0x7fa00ac5e90042 0xdb4371404382d6 0x154002404d8d46) (w 0x1c004803880ef 0xaec2eb812d0106 0x14c403b85c302da 0x18540c1858d0abe)) (q (w 0x2602a85e90452 0x10240dc8131037d 0xba41a582cc8073 0xc3c186860b0a76) (w 0x1ee20380590262 0x67c04281f10da5 0x79428b81b70bae 0xe42cf804100f6))) (q (q (w 0x102430a83fb0012 0x11dc2f48229085a 0x135a004c4750c52 0xa6c09b81350196) (w 0x58401b825504a6 0x2c1a5813902fe 0x182c29d83d105ae 0x16409882f705e6)) (q (w 0x11dc2f482290812 0x7940ea81e30c52 0x101c0048217088a 0xde21683fb08ea) (w 0xaec2f4819f0a55 0xdc02a80770b86 0x2410b844503aa 0x11dc23a83fb0c52)))) (q (q (q (w 0x2a004c42d080e 0xde035806f00da 0x175c311834b045d 0x15605880368073) (w 0x1ae21784310015 0x170a036c32b0321 0x1be2a383b30042 0x1de2eb81eb0b85)) (q (w 0x172a03dc09d006d 0x180a042c5dd04ea 0x108c0ce409b8ca2 0x6f4103826a813b) (w 0x9ec2e140b1822e 0x4fc1f140bb8b62 0x3560f486de8197 0xeac19f80210c0d))) (q (q (w 0xd0c32740f587b2 0xefc06486928247 0x22e0458036825b 0xda07fc0ff006d) (w 0x2cc01b40af815e 0x12941408198806f 0x2ce0f882310906 0x117a098c4cb02f9)) (q (w 0x1ae209bc42304fa 0xbdc045413984fe 0x4f622885ce8117 0x19fc1ac87070e79) (w 0x5861e182b282b3 0x4f42ea81d1096d 0x29c01d417d8b5e 0xc2c183835f05c6)))))) (q (q (q (q (q (w 0x5ac3798491092e 0x111c1fa816f02e2 0xf1c0e5403b857a 0xefc06183728333) (w 0x2ec01140c38696 0xe6419783de8353 0xecc00a41b1875a 0x5341e040158756)) (q (w 0x18ca0dbc1610942 0xaa20dfc615099e 0x72e1b38363016e 0xf7a092c3ed0249) (w 0x2a0eac333075a 0xc38640e381c6 0x842a441e3870e 0x156c296863083cb))) (q (q (w 0x81e32a805883ff 0xd8a109c4510b11 0x9842b342178586 0x8a42b6423b8446) (w 0xecc124423b8476 0x15b2124c5770756 0x99613d825388f2 0x20422084770b09)) (q (w 0x15e41f1845b00fe 0x20413d856d04ca 0x114c0b2407d80fa 0x11c024807d0b1a) (w 0x17c02e805b0096 0x94c11d829880fb 0x1fc124857880ff 0x17c0b2821300fa)))) (q (q (q (w 0x11c025805b00ba 0x1bc2dc40478092 0x3c10787228093 0x1a4c063812308c2) (w 0xd2c375404b808e 0x176228855080b7 0x1a841d981e50abd 0xc6016803106ee)) (q (w 0xbc016827b0141 0x1522016c05d0ab6 0xb42af802100b6 0xc423c854c805b) (w 0x1752016c02d0a82 0x4cc036402f83e2 0x5600a85de8063 0x125a02dc06b080d))) (q (q (w 0x11c24c405d808e 0x1be023848880bf 0x121a027c047009d 0x11c031407d808e) (w 0x11c2454063805a 0x11c247407f805a 0xb42504081805a 0x11c25240a1808e)) (q (w 0x11c3174165805a 0xb423f41e5805a 0x84e0168230841f 0xd02118c02d0679) (w 0xb40a1423b805a 0x92601684848287 0x71a129c02d0de5 0x11c08341c7805a))))) (q (q (q (q (w 0x11c0ee4107805a 0x11c0a641dd805a 0xb43a0414d805a 0xb4023831284cb) (w 0x11c016828a8503 0xa2e02384e68507 0x22601680470111 0x2b214cc0470835)) (q (w 0x11c2cd40ad805a 0xb401e429b805a 0xb40e2403d808e 0xb40238186838b) (w 0xb402380f2830f 0x11c016818e81e7 0xb4023818a831f 0xb402386388317))) (q (q (w 0x11c01680288557 0x11c01680648053 0x79e02381e680cb 0x2ce01680470165) (w 0x566023802d02b1 0x6de0168047036d 0xee01680470075 0x7fa158c0470ab1)) (q (w 0xb40254047808e 0x12e107805c805b 0x1720ffc21302c9 0x74e09f813b03a6) (w 0x87e29e821f0b55 0xcdc1d580210c11 0x1a042d142b38c26 0x136c0b242b58b5a)))) (q (q (q (w 0x1d403881908583 0x64621081e480eb 0x52605b823f0291 0x117421180170285) (w 0x1a6432e810b0c9a 0xa4430685eb068e 0x186430e80cf08f2 0x57200bc46d08ee)) (q (w 0x1004131829f053a 0x5c2e786fd007e 0x11e4236847308ee 0x11b42398322802f) (w 0x98423b8479002e 0xfe11485e4802f 0x12a085c23b0261 0x1842098c0a30152))) (q (q (w 0x50c1f140f581ea 0x13c271415d891a 0x3c0f2404f8676 0xe7434641e582c2) (w 0x44c0664263857e 0x2360468214819b 0x186a031c06309a9 0x17c25f411388e2)) (q (w 0xb1c02a8058853b 0x14ea02ac36306ce 0x2aa14fc3a9089e 0x1a4a161c35d0992) (w 0x32410a82c98256 0x614003818a842b 0x1acc14980d902aa 0x1464139866f0402))))))) (q (q (q (q (q (q (w 0x182413781f10452 0x180a0aac5cb08e2 0x1c720aac15508ea 0xf9c08481c7011e) (w 0x2141e38293052a 0x7ac10082910c16 0x11c430482330b96 0x181c12281550a8a)) (q (w 0x23c20881c0810b 0x19bc12583e702ae 0x804084808502ce 0x1824119829503d6) (w 0x1032042c26f08e2 0x182a047c363061e 0x92422641558a8a 0xa520abc0c706da))) (q (q (w 0x72c0574145828a 0x15610b805482cf 0xa720c2c4750c0d 0x5a418080d10212) (w 0x7a415d82950402 0x21420c85cb043a 0x61411483d90a32 0x1774238860904f6)) (q (w 0x414044408588f2 0x1af40f886530252 0x172c18082950526 0x2142db825b000a) (w 0x1464114827b030a 0x11e42ee84710c12 0x7bc380408582aa 0xc2415b805d0426)))) (q (q (q (w 0x2fe33f80bf06ba 0x132405483f30409 0x41609382c881a3 0xec1ac830b0515) (w 0x1c22084c419057a 0x8cc38080a90896 0x26e042809a824f 0x181404284530a75)) (q (w 0x1a8c12c85ca810b 0x181404284530c16 0x6160f78212810b 0x1bc155849d0585) (w 0x70622383f08317 0xa4c0d7809303a5 0x20c125824d052a 0x26a041c1f104de))) (q (q (w 0x2160428155044e 0x802046c0910119 0x1cac1f0805d021a 0x24e11987468123) (w 0x169204dc16706cd 0x13bc324410d856a 0x6c414041558c3a 0x9cc07783510166)) (q (w 0x242f483e70c46 0x5540cf86490bae 0x5c40b5816f021a 0xf6c1c640b3803a) (w 0x1ce4314410d871e 0x4f609e85d482ab 0x9220b3c32d0015 0xe5c2ef416f818e))))) (q (q (q (q (w 0x10942ca41718bb6 0x2b60f480ac8363 0x17ba010c0210109 0x204278400d801a) (w 0xb3c08c85e6838f 0xfb40c3411988e2 0x114c2f0418787d6 0x74e238859c8397)) (q (w 0x17fa0f7c4710b81 0x11c41c1421788e2 0x89e23885f0843b 0x1882119c4710c49) (w 0x11c423e429d88e2 0xad623885e68557 0x16aa164c4710c25 0x11c419142cd88e2))) (q (q (w 0xb5e23883a2859f 0x140a16cc4710a11 0x11c401942df88e2 0x3de23880f68067) (w 0x11a004c4710011 0x11c4017404788e2 0xace23882b2805f 0x125210fc471043d)) (q (w 0x11c405942e388e2 0xb9e1c880848167 0x552174c4d302a9 0x144410b42ed87aa) (w 0x89e289822685df 0x44a179c4f50539 0x11a4004414b8296 0xfe01f82328013)))) (q (q (q (w 0x52217bc4ab0cc5 0xff40b9414986fa 0x4c600d813082e7 0x802103c379040d) (w 0x7ac0c7403d807a 0x61e2248186831f 0x21217cc2f90109 0xbec04242fd85fa)) (q (w 0xc0e1e4808485f7 0x212183c3cb0109 0x3f404242f585ea 0x3e607c808481fb) (w 0x21207fc0ff0109 0xe5404243098726 0xc361c283d0810b 0x61a021c1ed0085))) (q (q (w 0x8941664187888e 0x3640f142258452 0x77e0ef800a859b 0x1372189c0a103cd) (w 0x2ae16a80ab094e 0xc5603281cf0545 0x116401582d10536 0xce40658021066a)) (q (w 0x165a065c65d0276 0x6b40b1429b8d42 0xa74208823282c7 0xc6e37085e4835b) (w 0x3b61c580ed0aa9 0x1d60d580750611 0x6ea0d5c37d0ca9 0xc2400282e50222)))))) (q (q (q (q (q (w 0xc9418782ad064e 0xbfc039830885cb 0x127c0424073864a 0x8840e942ff85ce) (w 0x6de00781b683a7 0xb02110c0ff0611 0x3c0cc824300a2 0x50a007c34b0312)) (q (w 0x1a4c08e82b1013a 0x123432e86570c9a 0x2760ad83b30672 0x127426d81f30585) (w 0xd0c0b28223018e 0x108c03c870d0d26 0xbbc04e834300a2 0xb8c14880cf032e))) (q (q (w 0x94c1ae409d845a 0x56e17d8406823b 0x11a0f1c1e30899 0x95a023c0c9018e) (w 0x7ba0d1c00b0346 0xb8a0e9c22d03a6 0x199c2d741f388f6 0xb8c0f985b904b2)) (q (w 0x7ce111854f0b86 0x1172116c47905c5 0x170c2dc8049013a 0x7cc11682230a9e) (w 0x18cc12c85ae813b 0x88c2a785c305c6 0x12435d815c83e7 0x33c14885b90672)))) (q (q (q (w 0xff4113847902bb 0x65c2dd84230842 0x153c2e181d305c6 0x94e0f98223043e) (w 0x87c12983fb0b75 0xc3c17542538446 0x101c0d0815100b2 0x5cc20e83ff0812)) (q (w 0x5241be86670b5e 0x153c2e185b90082 0x54623b82e28293 0x65c211842102b9) (w 0xb8c0a4822702a2 0x88c2a785c303a6 0x94c0f9809d043e 0x27611185bb045a))) (q (q (w 0x16620382f900b1 0x11720a4c43302b5 0x14e02986cb0322 0xb8a0a8c4230321) (w 0x5ec09e415b88da 0xbb404e83d9059e 0x1bec09e415d82b6 0x21401882e682e7)) (q (w 0x5cc14e82f9080e 0xf64167815d03ae 0xbb404e823305c6 0x4cc0d1403182b6) (w 0xbe411b808505ce 0x8b4164415b8292 0x101a018c09d0062 0x11dc018409d85fa))))) (q (q (q (q (w 0x14dc07f403185c6 0x1f4272415d813a 0xd940aa407d874e 0x15c12c815a82e7) (w 0xf9418782e682b7 0xc120bdc36706d2 0x1ca40428309061e 0x4ac06d419182f6)) (q (w 0x4ae27d82aa81b7 0x65e112822b0569 0x68615982290029 0x68e22c819f08c2) (w 0x68a0e9c6dd0279 0x7ce08c84fb04b6 0x9241c585430cb9 0x82c36f834b007e))) (q (q (w 0x8423480c9018e 0x143c2ef85d90b8a 0xa3c06782290bd2 0x46427d81a104b6) (w 0x83412640c983e6 0x3ac12d802f027a 0x86c104817500f6 0xda400282c5017a)) (q (w 0x5d608c81970172 0x17a40cbc6a50041 0x96c06481a30452 0x32608c84fb0342) (w 0x46427d81a1032d 0x5520bac0c902ea 0x326064817503e6 0x102a0bac2c705e1)))) (q (q (q (w 0x1984164419780d6 0x8ca0d1c475056a 0xad413d81a30dae 0x74a0b9c173053a) (w 0x11a40aa82c904b6 0xaaa0d1c2b508ea 0xb9a0d1c1a306ca 0xd9c1b483e5055a)) (q (w 0x74e23581550046 0x8c0f9c2f905fd 0x5540e9825b000a 0x5cc0d1846b05be) (w 0x99c134820682e7 0x5d20b9c1a302e6 0xef428241758172 0x124c06985d28347))) (q (q (w 0x74e1de80230de2 0x74c2f180d30bc9 0x1852103c38103a7 0x118430a4209884a) (w 0xe601180388417 0x1ce17f807306c5 0x83604283250611 0x58a10dc4250b25)) (q (w 0x86404c817900e2 0xf9417a8309006e 0x5ec03982ff0162 0x96c0cf80c9040e) (w 0xd9a01bc475000a 0x70c2cf407180e6 0x8f432880738bd2 0x96c0cf8173006e)))))))) (q (q (q (q (q (q (q (w 0xbe417f817a806f 0x15ba04cc00504b6 0x26412d819f0046 0x11840394099806e) (w 0x3ac0cb81950366 0xb9c04283a90266 0x96c0cf817305f2 0x26401b82ab000a)) (q (w 0xf0c00382828163 0x192429780c10bbe 0x1cc30a4007833e 0x5cc06480b1000e) (w 0x10ec202825b033e 0x1e01b80990556 0x9bc10d403788d6 0x26606b861080e7))) (q (q (w 0x61c10c834b0421 0x50409d813f0536 0x64149829503b6 0x177a04cc099047a) (w 0x1cc07240b18362 0x11a401b80b10132 0x5cc06480070042 0x1e002830104b6)) (q (w 0x1b1201bc0230c4d 0xb2c2f982d10776 0x189c13a85d280e7 0x1c40f983668133) (w 0x306123838e8163 0x175a06bc4fb000d 0x82c29785310106 0xb9417383a9033e)))) (q (q (q (w 0x32409580b106d2 0x35c05c830104b6 0x67c01c8005000e 0x4cc02d403984b6) (w 0x16e17c82e7010a 0x3b422681af030d 0x5a4125834b0756 0x14c42eb861503e2)) (q (w 0x16c041c0230526 0x3240cf80390556 0x1406b830104b6 0x185413a85cc8073) (w 0x35c00a852e80b7 0xe612d80390bd2 0x2c62e6822f0c1d 0xd2c0f8842b0899))) (q (q (w 0x171a06bc10f0042 0xeac28585d30196 0x21c2d440eb8042 0xb64156815f08a6) (w 0x35c08082390172 0xe423484fb04b6 0x5cc002800702ea 0x39413780ea810f)) (q (w 0x96c06b8405010e 0x5d401c846909f6 0x21e0648005000e 0x50c15886cd0339) (w 0x19740f8811f05a2 0xd2c01583390716 0x17642f285df002a 0x96c043850f0b8a))))) (q (q (q (q (w 0x13ec01080cf0602 0x1c0ba803908d2 0xaea003c0c9000a 0x1ca428f40398322) (w 0x14bc1d4830905ce 0x21e00380390ade 0x170c31183e901a9 0x2e604380070346)) (q (w 0x126c014808b080d 0x10740e781510b16 0xd2c0c483bd0332 0x1cc1808245080a) (w 0xa615d802304a2 0xa4045c19f0045 0x294180805c8053 0x31413b82bb0142))) (q (q (w 0xae420c80c300e6 0x17a42cf86270ade 0x2e404380290b86 0x11d400380310032) (w 0xea401c85688033 0x1c1b387290612 0x152014c01906f2 0xd9c08b825d0022)) (q (w 0x641bc808b0073 0x15ba014c0070052 0xde400380290072 0xea428240198032) (w 0x68c1b182ad05ce 0xa61c0801906f6 0xdec04d81a7011d 0x149c17340398576)))) (q (q (q (w 0x67c29783a90046 0xa400c837b0072 0x170c0f487268053 0x1c01880290073) (w 0xab420640298032 0xa623a802880ab 0x932043c1ab0575 0x5f40e8813701e6)) (q (w 0x6ac04f82bb052a 0x16fc05d846305c2 0x1c01883d90b62 0x22e00c8029019e) (w 0x22c04381d10e4d 0xa400c80070062 0x6400380310072 0x21200cc46b08ea))) (q (q (w 0x45c0888369055a 0xe61de84ea8053 0x872045c0190555 0x8341b48363016e) (w 0x15c4024408f81f2 0x11840fa80ba8137 0x2de0bf83f6814b 0x27c171809b0149)) (q (w 0xea417180a48137 0x27c04d82ad05ce 0x2da04dc019000e 0xd4019850d07f6) (w 0x3fc19483a900da 0xaa4173811501fa 0xda410e82ad041a 0x22c047809b06ce)))))) (q (q (q (q (q (w 0x292019c0070032 0x8c0c4845b013e 0xd600382e30066 0xfd405281fd0dbd) (w 0x116c0d484ff07d2 0x1c17180230312 0xcc01a8369055e 0x169c06c804a8067)) (q (w 0xb9c02183a90d6e 0x7d404f8369055a 0x17a429882bb0602 0xb8c2f984150c2a) (w 0x188c00385c30032 0x169c0fa40358066 0x25439a821300de 0x1a841a586df0d6e))) (q (q (w 0x105401a83ab066a 0x188c30a85f307d2 0xcc2e185310bd2 0xce00c800705c6) (w 0x2140ae80fd00d5 0x1140b3403585f2 0xc4420784af034a 0x25c1b18135055a)) (q (w 0x87406687290026 0x77a009c537015e 0x954022807b065a 0xc4420784af034a) (w 0xd9c1b4821d055a 0x107429b81e10026 0xd4011818904da 0xab405783688027)))) (q (q (q (w 0x12bc29b81e109ae 0xeac1a5861d085a 0xd418680130c2a 0x1c01982bb04be) (w 0x1382009c08b0032 0xd84297804900ce 0x1c00c82e300e2 0xb9c1d4852e8067)) (q (w 0x4c0198369055a 0x16bc17182048067 0x110c0c986fd031a 0x87406e80df0812) (w 0x1541b48363013e 0x9ac0dd81b9037a 0x22c00c80070052 0x169c0c740298026))) (q (q (w 0xb9c0b584130752 0x93c156834f0cde 0x9cc0ec844d0402 0x175c311861507d2) (w 0x14c42f482e900ee 0xa401985c302aa 0xa60098019000e 0x4c01483bd0a5d)) (q (w 0x10e02d85de8067 0x175c30a80b30cd9 0xcc2e182e900ee 0x6404580130052) (w 0x1cac03e4013800e 0xb1c14f402987c2 0xaea019c0070576 0x1d201ac2ab006a))))) (q (q (q (q (w 0x6ac1b487290022 0x1c15d825f058e 0xcc3458011806a 0x15ea019c0190026) (w 0x41a01ac18908b6 0x90c000c001054a 0x36c327816509b6 0x73c22d834b0d8e)) (q (w 0x8c0c48035048a 0xcc00c801305b6 0x4413686d88067 0x1c2e180870b3e) (w 0x4600c86150bd2 0xeac1a5808709ad 0xcc30a80130022 0x9d429940118032))) (q (q (w 0x12400a84e10612 0x64003852f0752 0x400740338022 0x1bc4015834b00a2) (w 0xa9a000c1cf08b6 0x144226816509b6 0x7ac144802b0696 0x10c0e780010b8a)) (q (w 0xcc01c80230312 0x64008801305b6 0xec40314001800e 0x19c4014806904e2) (w 0xdf42cf81410db2 0x9cc298835306ce 0x10fc0c186150166 0x24c33782ab0876)))) (q (q (q (w 0x64100809f02aa 0xba42e185d70bd2 0x44000800700ee 0x3e22980018026) (w 0x841d580190c1a 0xe6c33440118002 0x32c2f54013827e 0xd2c30c81e90ac2)) (q (w 0x153c00785210042 0x11a417180110a96 0x72c00380190002 0x21c0e440298002) (w 0xa400880210696 0x2b2008c001001e 0x178c34880c70716 0xfac1d586a10ba2))) (q (q (w 0xd2c22680b10ac2 0x3c4086402987ba 0x5b416d80910006 0x3ac1d5802b0026) (w 0x24c23484050042 0x1cd411884bb04ca 0xe22683eb05ee 0xc0cd84170501)) (q (w 0x1014010823b09a2 0xfac39a809305ee 0xd4c0144003889a 0x74400c82e30042) (w 0x1c000854f0022 0x8401380028053 0x183430c834b0402 0x153c010802908d2))))))) (q (q (q (q (q (q (w 0x3c00c82e30002 0x1784008800703a2 0x9c43994001801e 0x400781128007) (w 0x1e0f681848003 0x3e2fd80d30bf9 0xd0c18580d10515 0xaf400e81b50902)) (q (w 0x4600683210c7e 0x187c2fd81270211 0xfa412085e30bda 0xc7417180110892) (w 0x18fc0fe87088023 0x17a006c44d001a 0x178c0f280930e02 0xfa413183bd0246))) (q (q (w 0x19041a2800d0892 0xb8c1c08011001e 0x412d81ad063a 0x1324145400d87b2) (w 0x14a40e983550902 0x104c20a800f8bfa 0x189c2f785fd057a 0x104400683d90002)) (q (w 0x6626483128023 0x194c09b83430272 0x124c2f18525057a 0x188c2f6861f0bf6) (w 0x36000800d0022 0x1b34008c1c70851 0x4bc14c4027842a 0x17bc294863f0616)))) (q (q (q (w 0x1124013845e8053 0x13b43a4868d0052 0x17bc2fe82bd06aa 0x34000803f080a) (w 0x101418b80108053 0xaea019c5fd0bde 0x1fc27283a50602 0x13b434681890992)) (q (w 0xf6415e85fd06aa 0x9f401985ef0bfa 0x4006802904fe 0xcc04c80288067) (w 0xce17c82ba8053 0xc0c071403585ce 0x54201cc035060e 0x4e422680c70492))) (q (q (w 0x17240f886e3009a 0x17e428a80230072 0x1d240f3403f8452 0x108411480a10cae) (w 0xfc00081390846 0xa600680290002 0x22420c804f0881 0xa6014845e807f)) (q (w 0xaf41a1864d0031 0xa613d80288033 0x117c0cc84230625 0x143c1a1864d0992) (w 0x42ed82bd0bca 0xb61a1802c808b 0x42ed850f08b6 0x62401a4049851a))))) (q (q (q (q (w 0x114024845d0752 0xa241438018806b 0x143c02280350b8a 0x176400085db0bca) (w 0x71200cc00d0052 0x98c1148073025a 0x53c264861d0072 0x100c30085e90a62)) (q (w 0x1cc18940298002 0x1324082803904ee 0x18042f48531029e 0x187401480010806) (w 0xa600c8627001a 0x7c4366821500c9 0x99425640358452 0x1324084844d0586))) (q (q (w 0x14ac20c818a808b 0x98c0398089024a 0x12cc0468215008a 0x5dc264822903e2) (w 0x17cc2f48531029e 0x420186010c4e 0x6401483d90bae 0x11611486b28033)) (q (w 0x66014819f0031 0x162014c0230071 0xad413482670a46 0xd62014c029027a) (w 0xf641ae80a90516 0x85c0f783430cc6 0xa420b84190002 0x554119821701ee)))) (q (q (q (w 0x8c00c8001001a 0x64089801902aa 0x6da006c01905be 0x34402e828b077a) (w 0x1054209873502b2 0x6632583430c3e 0x48c09b81390945 0x104420c841701a2)) (q (w 0xc8418d80190686 0x41ec831d05c6 0x7fa00cc38104b6 0x1a9c00782b7084e) (w 0xf1c1e281f703f2 0x14a41a18461089a 0x104c30f83e90ba6 0xf6430f8099082a))) (q (q (w 0x4190831b0032 0x124c1798748801f 0x4e4050841103ce 0xc6c32b8123026e) (w 0x6400780010642 0x9f401b400f8702 0x186420280390022 0x186200cc0510272)) (q (w 0xd5400c81890072 0xe200cc00f0002 0x42fc80298e7e 0x28406881e6806f) (w 0x16ec0a583430272 0x108c21080290a42 0x64007825b006e 0x66401640198cca)))))) (q (q (q (q (w 0x143c2f08039077a 0x6400085db0686 0x7340224019801e 0x10142e980990506) (w 0x67c15140298272 0x1201bc00f0052 0xc4024c05900ae 0x107401b83130206)) (q (w 0xa421184210cae 0x1cfc09c8001001e 0x5bc2bf40298032 0xde28781f10dc6) (w 0xb542bf82a50181 0xef401186c7054e 0x122025c5db0686 0xb8c1158119016a))) (q (q (w 0x20426e804b006e 0x1084211819902a2 0x176c2f285c50686 0x3416d80010052) (w 0xdfc20e8019001e 0xfac02340298032 0x4f4092844d0b42 0x410b8343005e)) (q (w 0xbe11984230842 0x12408c80b50449 0x8c01782d703de 0xad409e8275001a) (w 0xa400c800f083a 0xa415a813d0d4e 0x4b418a40198032 0x14430e84050072)))) (q (q (w 0x170a011c601029e 0xe7c33f825b0152 0xa601c80010c02 0x5ac07483570711) (w 0x12d410785c301e2 0xc64169825b030e 0x1c3420c81e7018e 0xa401f83bb0242)) (q (w 0xf6401c812d04c6 0x17a4298800d05b6 0x91400086270c02 0x189c011814f0c3a) (w 0x400780190bd2 0x8c12d82e88047 0x238032 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1745088),(1,508942495980650543),(2,1671349),(3,1787965339506991108),(4,1085496718316085374),(5,13825851550),(6,1144046261848572096),(7,1144046262452756672),(8,4132570630348928827422),(9,53332421386269),(10,123158187991104),(11,15436677313),(12,1144046261848506495),(16,2089050),(17,1144046261848506555),(18,8523571222),(19,33854018603822275392634930),(21,6510305350),(22,572008835427057668),(24,1474617),(25,129206240895066),(26,311997464001613784465615102011),(29,3136320331435426938884),(30,3394583760614619258930),(31,18777576743226402789017801086803869700),(33,9371954901326582513727),(34,66524816039974),(40,7449755727),(41,1765480880501694558),(46,1747438439814627332),(50,4649079464412796272670),(57,1144024264098930767),(60,6510231583),(63,220457316237342),(65,628941246665470263654387007544),(73,544971292596912173),(78,130857655885914),(80,213860246470686),(85,1582206233911355890407443982884882),(95,8053077279812897798470057282666500),(108,6308405267),(112,139650862145595),(114,1008911882130292799),(116,30789882634260),(122,131956428636255),(125,414377900465627165),(133,19948973304261590514810884),(137,1884280),(141,139650527117364),(142,14351949732700034859012),(148,69822746869791),(150,6107602975),(152,25692477869176789232009237),(156,8523358239),(162,713082479246405772989566255128),(164,129208120107098),(166,1751970081485447198),(167,14228111443),(168,1765480880501809182),(169,1144030862041161759),(170,17046683768),(171,1769966883714555908),(173,1058472919783972954),(176,69825095802911),(178,217708537167902),(184,8265096213702239805504),(192,70126220802706440843501704),(195,29923718192787046327877636),(206,62129789599789),(207,139650863153215),(208,123158187991097),(213,117111747322009),(223,9372026982012914761787),(224,54431530131476),(232,12483723315),(234,508960090381574223),(235,1671361),(238,314470623812568932016309551134),(241,1906774311216684241881722626654212),(243,213312839319556),(260,1144037459110879257),(266,46733002686495),(272,999905782454829146),(282,123159530176595),(292,216060678782980),(305,6107603021),(306,213861655527428),(316,306275564543836180),(321,4685977456158769004574),(331,69825498669121),(341,139654084690112),(344,188186230407953749620159610884),(345,15033368671),(346,12885884992),(356,15033368672),(358,2008191311297552564871398204547076),(366,53332421550100),(367,139650862612543),(369,12886376505),(380,129206375243866),(410,436900847008981065),(419,126458870620255),(437,30789681405974),(447,105565599555694),(448,139654084771966),(530,6510305305),(543,9371954898027645567102),(582,508960090515644445),(608,126456320483422),(609,1080966173674045534),(610,1080992565912658014),(624,1008908579635978298),(640,126456723136575),(653,62126769528873),(663,105565599555678),(667,130857655820451),(679,17114234932),(683,53332018872397),(689,105180088486705591241703452),(701,1008911878170869854),(707,6577365045),(711,69825498677279),(793,8523726907),(800,6107602949),(804,69825498669118),(808,8523620414),(809,8523472958),(812,30789882642452),(814,508960090515644448),(815,8523595841),(819,8523620411),(832,572010485097439291),(834,6577365042),(835,6577365051),(839,50583239802953),(842,6577340469),(843,30789882757161),(848,6510305302),(849,8523595835),(858,53331817521184),(863,17114497108),(864,60755311598650549368701076),(869,8523620383),(870,61026653847599),(879,6577414194),(881,69822948245526),(897,382838407678042141),(900,46734747705364),(922,5503361059),(930,69822746869807),(932,382841706615603229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2161020,get4 s2161020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2161020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x175c0aa80350bd1 0x18040a7840500a2 0x105c01f40298002 0x67c3a481f1042a) (w 0xf642eb85e90a62 0x189c300800d05b6 0x6401180290002 0x61c342400d801e)) (q (w 0x14c40cf874903e2 0x106420b85d70bd2 0x189c300800d00c2 0x8a401180190002) (w 0x11d400c81550bd2 0x3e34385d6801b 0xc409c87450021 0x9c2ed401183a2))) (q (q (w 0xc41bf86530022 0x1d14141401183a2 0x3ea011c1610033 0x172013c345073e) (w 0x9e42834029882a 0x6e00f801b003a 0xaca00ec00d0555 0x104c014401f801a)) (q (w 0x29c0a240298a3a 0x1a140f680bf0e92 0x12f412d82e30b72 0x109c0a6845b02ca) (w 0xfa42fb85df0a3a 0xf1c1e28001046a 0x2a42b1402f801a 0x139400380bf056e)))) (q (q (q (w 0x104c03f81650142 0x1a140f6845f04fa 0xbc12d82e30b72 0xfa42fb85df0a3a) (w 0xf1c1e28001046a 0x340144007801a 0x177c0a681a10e92 0x341e380010bee)) (q (w 0x34003804308be 0xef41d9800d0c1e 0xb2014c65f000f 0x42ed850f0d96) (w 0xa4003800d0bbe 0x161c08d800e800f 0x1c300862307d2 0xa5c2ed40078002))) (q (q (w 0xbe4002400f8bee 0x74003842d080e 0x1a8c1dc8018800b 0x662e7822903e2) (w 0x14bc0068005068d 0xcc203402984b6 0xb6003801d085a 0x10ec016819f0021)) (q (w 0xa400e8007080a 0x14dc11040118002 0x118420e83a9013a 0x1c008850108be) (w 0x178400c860c8053 0x340088029033e 0x1c202801d0876 0x14016843e8023))))) (q (q (q (q (w 0x1c00e800d0012 0x7c002c0110c3a 0x140aa82df08c2 0x175c32485cc800b) (w 0x14006825b033e 0x4613d80228013 0xebc2ef85b903d2 0x6601884050876)) (q (w 0xd141cb858f03b9 0x64007c00f0af6 0xf200cc4050876 0x170c1a2839703d2) (w 0xc400c86010c2a 0x177c0f880108033 0x101421d800f075e 0x8a432485de801f))) (q (q (w 0xafc041400f801e 0xd141cb822906b2 0x3c2f486010c2a 0x552007c0e1048a) (w 0x3c15a82c90d02 0x3400080190012 0x16002801d000e 0x3bc085400788d6)) (q (w 0x7c4001851b049a 0x2622980048007 0xfac001c0030089 0x8a40f8844d07da) (w 0x147430885cd01ca 0x5c435f8345072e 0x1423480210002 0xa006c25b000e)))) (q (q (q (w 0xd6422682b707da 0x1734072822903e2 0xe1a2851d0c22 0x3d40f880d903c5) (w 0x2aa007c3450ba6 0xac3508013018e 0x1a3c00781d5084a 0xd6415b835b0c82)) (q (w 0x842348003068a 0x541664003800a 0xb74226850f068a 0xc2ef85c503e2) (w 0x3435f83450d1e 0x140fd80210002 0x24089825b000e 0x1e00481128007))) (q (q (w 0xfac09881c10405 0x112413180930e6a 0x1b3403240098d2a 0x17841a28008801b) (w 0x153c01084530bf2 0xc002800105c6 0xe23c8001800e 0x542002c0c70049)) (q (w 0x1a8c31986e302ae 0x10640c340078252 0x9c13181e9089a 0x28c1324009825a) (w 0x1732007c70903ce 0x9640004011837e 0x5607a84c28027 0x138200cc2610001)))))) (q (q (q (q (w 0xc26280110cce 0x184400385cc8023 0x1412486de800f 0x6c0e883af00a6) (w 0x56c0eb40058062 0x1427084c1003b 0x194414280010006 0x6c00981d1000e)) (q (w 0x4c00880310006 0xc00a40058032 0x822002c0050026 0x1e002859f0006) (w 0x1c30e801d0001 0x6741584007800a 0x123432e8335001a 0x14c42f980730672))) (q (q (w 0x361a580790756 0xdf402082a101cd 0xa4435080bd001a 0x7a401886150c4e) (w 0x101400285c30006 0x36000823f019e 0x3430083450011 0x189c2e180310a62)) (q (w 0x1a5c2d64009800a 0x7a40188009001b 0x5a004c0050b86 0x75a008c001003a) (w 0x2400080110356 0xec007844c8023 0x3a41f9811c801f 0x2f41b540158cb2)))) (q (q (q (w 0x27c0a380a10d82 0xac400a800b0d6a 0x60420c81e70292 0x54c2ab861d07fa) (w 0x3c2f98041029e 0x8fc00985d70e06 0x185429880010522 0x189c2e181e90062)) (q (w 0x443008009019e 0x340018005000e 0x142e181e90062 0x413080050702) (w 0xc23680008007 0xc23b80008007 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125) 126)
  have u94 := (R u126 (R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125) 126)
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
  have u30 := (R u94 Z1481 94)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have good : Claims4 f s2161020 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1292 u30 30) u58 58) u154 154),(R Z2694 u114 114),Z4122⟩,⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1545 27),Z3318,(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z627 u69 69),Z1905,Z3903,(R Z627 u69 69)⟩,⟨Z931,(R Z2273 u107 107),Z4005,Z931⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u27 Z1378 27),Z2814,Z4159⟩,⟨Z424,(R u128 (R u94 Z1629 94) 128),Z3382,Z424⟩,⟨(R u7 Z695 7),(R u7 Z1978 7),(R Z3927 u51 51),(R u7 Z695 7)⟩,⟨Z1039,Z2340,Z4032,Z1039⟩⟩,⟨⟨Z187,(R Z1423 u91 91),(R (R (R Z2884 u52 52) u64 64) u184 184),Z187⟩,⟨(R u43 Z478 43),Z1715,Z3471,(R u43 Z478 43)⟩,⟨Z758,Z2061,Z3953,Z758⟩,⟨(R u7 Z1113 7),Z2396,Z4060,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 Z296 7),(R u126 (R u94 Z1520 94) 126),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z296 7)⟩,⟨Z574,(R (R (R Z1824 u44 44) u52 52) u164 164),Z3690,Z574⟩,⟨(R u65 Z830 65),Z2158,Z3978,(R u65 Z830 65)⟩,⟨Z1194,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4096 u51 51),Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1319 u89 89) u122 122),(R (R (R Z2748 u113 113) u118 118) u125 125),Z4137⟩,⟨(R u71 (R u70 Z345 70) 71),Z1550,Z3323,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z644 6),(R u6 Z1923 6),Z3908,(R u6 Z644 6)⟩,⟨Z963,(R Z2298 u173 173),Z4009,Z963⟩⟩,⟨⟨Z88,(R u27 Z1382 27),(R Z2829 u51 51),Z4166⟩,⟨Z440,(R u1 Z1659 1),Z3388,Z440⟩,⟨(R u7 Z704 7),(R u71 Z2002 71),Z3931,(R u7 Z704 7)⟩,⟨(R Z1051 u69 69),Z2382,(R Z4042 u51 51),(R Z1051 u69 69)⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1449 u30 30) u157 157),(R u57 Z2927 57),(R u6 Z256 6)⟩,⟨(R u43 (R u27 Z493 27) 43),(R Z1742 u114 114),Z3501,(R u43 (R u27 Z493 27) 43)⟩,⟨Z777,(R u57 Z2074 57),Z3961,Z777⟩,⟨(R u7 Z1124 7),Z2410,Z4079,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z303 71),(R u126 (R u94 Z1526 94) 126),(R u128 (R u126 Z3292 126) 128),(R u71 Z303 71)⟩,⟨Z579,Z1848,Z3756,Z579⟩,⟨Z850,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3984,Z850⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u57 (R u50 Z2493 50) 57),Z4101,(R u57 (R u27 Z1220 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1336 27),(R u54 (R u50 Z2754 50) 54),Z4143⟩,⟨(R u1 Z376 1),Z1587,Z3351,(R u1 Z376 1)⟩,⟨(R u94 (R u70 Z667 70) 94),(R u70 Z1944 70),Z3914,(R u94 (R u70 Z667 70) 94)⟩,⟨Z1002,(R (R (R Z2323 u105 105) u110 110) u125 125),Z4016,Z1002⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1387,Z2836,(R u7 (R u1 Z101 1) 7)⟩,⟨Z454,Z1695,Z3417,Z454⟩,⟨(R u71 Z723 71),Z2016,Z3937,(R u71 Z723 71)⟩,⟨(R u6 Z1069 6),(R u43 Z2387 43),Z4050,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1454 u61 61) u157 157),(R u123 (R u121 Z3027 121) 123),(R u70 Z272 70)⟩,⟨Z528,(R u43 Z1751 43),Z3524,Z528⟩,⟨Z791,(R u57 Z2081 57),(R Z3967 u51 51),Z791⟩,⟨(R u71 Z1148 71),(R Z2429 u107 107),Z4085,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1536,(R u128 (R u126 Z3302 126) 128),(R u71 Z311 71)⟩,⟨(R Z601 u5 5),Z1880,Z3825,(R Z601 u5 5)⟩,⟨(R u50 Z863 50),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3992,(R u50 Z863 50)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u50 Z2551 50),Z4110,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u27 Z1347 27) u59 59) u155 155),(R u54 (R u50 Z2766 50) 54),(R Z4154 u51 51)⟩,⟨(R u65 Z399 65),(R (R Z1612 u64 64) u160 160),Z3373,(R u65 Z399 65)⟩,⟨Z686,(R u7 Z1971 7),Z3921,Z686⟩,⟨Z1019,Z2331,(R Z4026 u51 51),Z1019⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1393,Z2856,(R u71 (R u65 Z127 65) 71)⟩,⟨Z463,Z1704,Z3445,Z463⟩,⟨Z745,Z2028,Z3944,Z745⟩,⟨(R u94 (R u70 Z1091 70) 94),Z2392,Z4055,(R u94 (R u70 Z1091 70) 94)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u126 (R u94 Z1511 94) 126),Z3211,(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z551 u44 44) u140 140),(R Z1796 u107 107),Z3633,(R (R Z551 u44 44) u140 140)⟩,⟨(R u1 Z804 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3972,(R u1 Z804 1)⟩,⟨Z1172,Z2435,Z4090,Z1172⟩⟩,⟨⟨Z315,(R u27 Z1540 27),(R u128 (R u126 Z3306 126) 128),Z315⟩,⟨Z616,Z1886,Z3896,Z616⟩,⟨Z898,Z2260,Z3999,Z898⟩,⟨(R u57 Z1235 57),Z2679,(R Z4117 u51 51),(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1293 u58 58) u154 154),(R Z2695 u114 114),Z4132⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1546 27),Z3319,(R u71 (R u70 Z342 70) 71)⟩,⟨Z633,(R u6 Z1918 6),Z3904,Z633⟩,⟨Z951,(R Z2274 u107 107),Z4006,Z951⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u27 Z1379 27),Z2815,Z4161⟩,⟨Z431,(R u1 Z1644 1),Z3384,Z431⟩,⟨(R u7 Z697 7),(R u71 Z1988 71),(R Z3928 u51 51),(R u7 Z697 7)⟩,⟨Z1043,Z2342,Z4034,Z1043⟩⟩,⟨⟨Z189,(R Z1426 u91 91),(R u128 Z2890 128),Z189⟩,⟨(R u43 Z481 43),Z1721,Z3472,(R u43 Z481 43)⟩,⟨Z760,(R u57 (R u43 Z2067 43) 57),Z3954,Z760⟩,⟨(R u7 Z1116 7),Z2398,Z4062,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 (R u94 Z1522 94) 126),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R Z298 u5 5) 7)⟩,⟨Z575,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3696,Z575⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3980,(R (R Z840 u89 89) u113 113)⟩,⟨Z1196,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4097,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1325 27),(R (R Z2750 u118 118) u125 125),Z4139⟩,⟨Z368,(R u27 Z1552 27),Z3325,Z368⟩,⟨(R u6 Z648 6),(R u54 (R u6 Z1925 6) 54),Z3911,(R u6 Z648 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R (R Z2299 u61 61) u173 173),Z4010,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u27 Z1384 27),(R Z2832 u51 51),(R u7 (R u1 Z89 1) 7)⟩,⟨Z442,(R Z1661 u161 161),Z3390,Z442⟩,⟨(R u7 Z706 7),(R u71 Z2004 71),Z3932,(R u7 Z706 7)⟩,⟨(R Z1053 u69 69),(R u43 Z2383 43),Z4045,(R Z1053 u69 69)⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1450 u30 30) u61 61) u157 157),(R u57 Z2928 57),(R u6 Z257 6)⟩,⟨Z501,(R Z1744 u114 114),Z3505,Z501⟩,⟨Z778,(R u57 (R u43 Z2076 43) 57),Z3962,Z778⟩,⟨(R u7 Z1127 7),Z2412,Z4081,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z308 71),(R u94 Z1528 94),(R u128 (R u126 Z3293 126) 128),(R u71 Z308 71)⟩,⟨Z580,Z1851,Z3817,Z580⟩,⟨(R u50 Z854 50),(R (R Z2169 u110 110) u122 122),Z3988,(R u50 Z854 50)⟩,⟨(R u57 Z1223 57),(R u57 (R u50 Z2496 50) 57),(R Z4107 u51 51),(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 Z1344 27) u59 59) u155 155),(R u54 (R u50 Z2759 50) 54),Z4144⟩,⟨(R u1 Z379 1),(R (R (R Z1609 u30 30) u64 64) u160 160),Z3352,(R u1 Z379 1)⟩,⟨(R u70 Z670 70),(R u7 Z1965 7),Z3916,(R u70 Z670 70)⟩,⟨Z1003,(R (R (R Z2325 u105 105) u110 110) u125 125),Z4018,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1388,Z2844,(R u71 (R u65 Z115 65) 71)⟩,⟨Z457,(R u50 Z1696 50),Z3420,Z457⟩,⟨(R u71 Z727 71),Z2019,Z3938,(R u71 Z727 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u43 Z2388 43),Z4051,(R u54 (R u6 Z1073 6) 54)⟩⟩,⟨⟨(R u70 Z273 70),(R u94 Z1456 94),(R u123 (R u121 Z3036 121) 123),(R u70 Z273 70)⟩,⟨Z532,(R u43 Z1757 43),Z3546,Z532⟩,⟨Z792,Z2117,(R Z3968 u51 51),Z792⟩,⟨(R u71 Z1152 71),(R Z2430 u107 107),Z4086,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1537,(R u128 (R u126 Z3303 126) 128),(R u71 Z312 71)⟩,⟨(R Z602 u5 5),Z1881,Z3854,(R Z602 u5 5)⟩,⟨Z866,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3994,Z866⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u54 (R u50 Z2560 50) 54),Z4112,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1375,(R (R u54 Z2777 54) u62 62),(R Z4155 u51 51)⟩,⟨(R u65 Z405 65),(R (R (R Z1613 u30 30) u64 64) u160 160),Z3375,(R u65 Z405 65)⟩,⟨(R u7 Z688 7),(R u7 Z1974 7),Z3922,(R u7 Z688 7)⟩,⟨(R Z1027 u5 5),Z2333,Z4028,(R Z1027 u5 5)⟩⟩,⟨⟨Z162,Z1394,Z2859,Z162⟩,⟨Z468,(R u50 Z1705 50),Z3446,Z468⟩,⟨Z749,Z2033,Z3946,Z749⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u43 Z2393 43),(R Z4057 u51 51),(R u94 (R u70 Z1097 70) 94)⟩⟩,⟨⟨(R u7 Z285 7),(R u126 (R u94 Z1514 94) 126),Z3231,(R u7 Z285 7)⟩,⟨(R (R Z553 u44 44) u140 140),Z1799,Z3645,(R (R Z553 u44 44) u140 140)⟩,⟨(R u1 Z806 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3973,(R u1 Z806 1)⟩,⟨Z1178,Z2439,Z4091,Z1178⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u27 Z1541 27),(R u128 Z3310 128),(R u7 (R u6 Z316 6) 7)⟩,⟨Z619,Z1892,Z3897,Z619⟩,⟨(R u27 Z900 27),Z2262,Z4000,(R u27 Z900 27)⟩,⟨Z1269,Z2680,Z4118,Z1269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1295 u30 30) u58 58) u154 154),Z2700,(R Z4134 u51 51)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1547 27),Z3320,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z635 6),(R u6 Z1920 6),Z3906,(R u6 Z635 6)⟩,⟨Z952,Z2276,Z4007,Z952⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u27 Z1380 27),Z2820,Z4162⟩,⟨Z433,(R u1 Z1653 1),Z3385,Z433⟩,⟨(R u7 Z700 7),(R u71 Z1999 71),Z3929,(R u7 Z700 7)⟩,⟨Z1045,(R Z2353 u62 62),Z4035,Z1045⟩⟩,⟨⟨Z190,Z1428,(R Z2908 u118 118),Z190⟩,⟨(R u43 (R u27 Z484 27) 43),Z1724,Z3491,(R u43 (R u27 Z484 27) 43)⟩,⟨Z761,(R u57 Z2070 57),Z3956,Z761⟩,⟨(R u7 Z1118 7),(R u43 Z2399 43),Z4077,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z301 71),(R u126 (R u94 Z1523 94) 126),(R u128 (R u123 Z3242 123) 128),(R u71 Z301 71)⟩,⟨Z577,Z1836,Z3746,Z577⟩,⟨Z845,(R (R Z2165 u105 105) u110 110),Z3982,Z845⟩,⟨Z1202,(R u128 Z2467 128),Z4098,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1328 27),(R (R (R Z2751 u113 113) u118 118) u125 125),(R Z4141 u51 51)⟩,⟨(R u1 Z370 1),(R u27 Z1553 27),Z3327,(R u1 Z370 1)⟩,⟨(R u6 Z651 6),(R u70 Z1935 70),Z3912,(R u6 Z651 6)⟩,⟨Z998,(R (R Z2301 u61 61) u173 173),Z4013,Z998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1385 27),Z2833,(R u7 (R u1 Z99 1) 7)⟩,⟨Z443,(R u65 Z1673 65),Z3412,Z443⟩,⟨(R u71 Z714 71),Z2005,Z3933,(R u71 Z714 71)⟩,⟨(R Z1054 u69 69),Z2384,Z4047,(R Z1054 u69 69)⟩⟩,⟨⟨(R u6 Z263 6),(R (R (R Z1451 u30 30) u61 61) u157 157),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6)⟩,⟨(R (R Z526 u91 91) u107 107),Z1746,Z3519,(R (R Z526 u91 91) u107 107)⟩,⟨Z784,(R u57 (R u43 Z2078 43) 57),Z3963,Z784⟩,⟨(R u7 Z1129 7),Z2422,Z4082,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z309 71),Z1534,(R u128 (R u126 Z3294 126) 128),(R u71 Z309 71)⟩,⟨Z590,Z1852,Z3823,Z590⟩,⟨Z856,(R u43 Z2183 43),Z3989,Z856⟩,⟨(R u57 Z1225 57),(R u57 (R u50 Z2497 50) 57),Z4108,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u27 Z1345 27) u59 59) u155 155),(R u54 (R u50 Z2760 50) 54),Z4146⟩,⟨(R u1 Z382 1),(R (R (R Z1610 u30 30) u64 64) u160 160),Z3353,(R u1 Z382 1)⟩,⟨(R u94 (R u70 Z673 70) 94),(R u7 Z1967 7),Z3917,(R u94 (R u70 Z673 70) 94)⟩,⟨Z1004,(R (R (R Z2327 u105 105) u110 110) u125 125),Z4019,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1390,Z2845,(R u71 (R u65 Z125 65) 71)⟩,⟨Z459,Z1698,Z3441,Z459⟩,⟨Z735,Z2022,Z3940,Z735⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u43 Z2389 43),Z4052,(R u54 (R u6 Z1076 6) 54)⟩⟩,⟨⟨(R u70 Z278 70),(R u94 Z1462 94),(R u123 (R (R Z3050 u91 91) u107 107) 123),(R u70 Z278 70)⟩,⟨Z539,(R Z1769 u51 51),Z3550,Z539⟩,⟨(R u1 Z795 1),Z2126,Z3969,(R u1 Z795 1)⟩,⟨Z1163,(R Z2431 u107 107),Z4087,Z1163⟩⟩,⟨⟨(R u71 Z313 71),Z1538,(R u128 (R u126 Z3304 126) 128),(R u71 Z313 71)⟩,⟨Z610,Z1883,Z3866,Z610⟩,⟨Z873,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3997,Z873⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4114,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u27 Z1376 27),Z2806,(R Z4157 u51 51)⟩,⟨(R (R Z417 u89 89) u105 105),(R u128 (R u94 Z1626 94) 128),Z3376,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z691 7),(R u7 Z1976 7),Z3923,(R u7 Z691 7)⟩,⟨Z1034,Z2334,Z4029,Z1034⟩⟩,⟨⟨Z163,Z1415,(R u54 Z2863 54),Z163⟩,⟨Z474,(R u50 Z1707 50),Z3469,Z474⟩,⟨Z751,Z2035,Z3948,Z751⟩,⟨(R u94 (R u70 Z1100 70) 94),(R u43 Z2394 43),Z4058,(R u94 (R u70 Z1100 70) 94)⟩⟩,⟨⟨(R u7 Z286 7),(R u126 (R u94 Z1516 94) 126),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z286 7)⟩,⟨Z568,(R (R (R Z1820 u44 44) u52 52) u164 164),Z3651,Z568⟩,⟨(R u65 Z821 65),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3974,(R u65 Z821 65)⟩,⟨Z1181,Z2450,Z4093,Z1181⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1543,(R u128 Z3315 128),(R u7 (R u6 Z317 6) 7)⟩,⟨Z622,Z1895,Z3900,Z622⟩,⟨(R Z921 u51 51),Z2264,(R Z4003 u51 51),(R Z921 u51 51)⟩,⟨Z1277,Z2683,Z4119,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1312 94),(R (R (R Z2747 u113 113) u118 118) u125 125),Z4136⟩,⟨(R u71 (R u70 Z344 70) 71),Z1549,Z3321,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z642 6),(R u54 (R u6 Z1921 6) 54),Z3907,(R u6 Z642 6)⟩,⟨Z957,(R (R Z2297 u61 61) u173 173),Z4008,Z957⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u27 Z1381 27),Z2821,Z4164⟩,⟨Z437,(R u1 Z1656 1),Z3386,Z437⟩,⟨(R u7 Z703 7),(R u71 Z2000 71),Z3930,(R u7 Z703 7)⟩,⟨Z1048,(R Z2354 u62 62),Z4040,Z1048⟩⟩,⟨⟨(R u6 Z255 6),Z1440,(R u57 Z2926 57),(R u6 Z255 6)⟩,⟨(R u43 (R u27 Z490 27) 43),Z1730,Z3500,(R u43 (R u27 Z490 27) 43)⟩,⟨Z771,(R u57 Z2072 57),Z3958,Z771⟩,⟨(R u7 Z1120 7),(R u43 Z2401 43),Z4078,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z302 71),(R u126 (R u94 Z1525 94) 126),(R u128 (R u123 Z3243 123) 128),(R u71 Z302 71)⟩,⟨Z578,Z1839,Z3749,Z578⟩,⟨Z847,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3983,Z847⟩,⟨Z1207,(R Z2483 u110 110),Z4099,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1334 27),(R (R Z2752 u113 113) u125 125),Z4142⟩,⟨(R u1 Z373 1),Z1575,Z3328,(R u1 Z373 1)⟩,⟨(R u70 Z664 70),(R u70 Z1938 70),Z3913,(R u70 Z664 70)⟩,⟨Z1000,(R (R Z2302 u61 61) u173 173),Z4014,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1386,Z2835,(R u7 (R u1 Z100 1) 7)⟩,⟨Z451,Z1693,Z3415,Z451⟩,⟨(R u71 Z717 71),Z2013,Z3934,(R u71 Z717 71)⟩,⟨(R u6 Z1060 6),Z2385,Z4049,(R u6 Z1060 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1453 u30 30) u61 61) u157 157),(R u123 (R u121 Z3026 121) 123),(R u6 (R Z264 u5 5) 6)⟩,⟨Z527,(R u43 Z1748 43),Z3522,Z527⟩,⟨Z789,(R u57 (R u43 Z2080 43) 57),Z3964,Z789⟩,⟨(R u7 Z1130 7),Z2424,(R Z4084 u51 51),(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z310 71),(R u27 Z1535 27),(R u128 (R u126 Z3301 126) 128),(R u71 Z310 71)⟩,⟨Z599,(R Z1875 u5 5),Z3824,Z599⟩,⟨(R u50 Z860 50),(R u43 Z2188 43),Z3990,(R u50 Z860 50)⟩,⟨(R u57 Z1226 57),(R u57 Z2505 57),Z4109,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u54 (R u50 Z2765 50) 54),(R Z4153 u51 51)⟩,⟨(R u65 Z396 65),(R (R (R Z1611 u30 30) u64 64) u160 160),Z3372,(R u65 Z396 65)⟩,⟨(R u94 (R u70 Z676 70) 94),(R u7 Z1968 7),Z3918,(R u94 (R u70 Z676 70) 94)⟩,⟨Z1013,Z2330,Z4024,Z1013⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1391,Z2847,(R u71 (R u65 Z126 65) 71)⟩,⟨Z460,(R u50 Z1701 50),Z3443,Z460⟩,⟨Z739,Z2025,Z3941,Z739⟩,⟨(R u70 Z1089 70),Z2390,Z4054,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1480 u89 89) u125 125),Z3052,(R u70 Z279 70)⟩,⟨(R (R Z550 u44 44) u140 140),(R Z1794 u107 107),Z3613,(R (R Z550 u44 44) u140 140)⟩,⟨(R u1 Z798 1),Z2135,Z3970,(R u1 Z798 1)⟩,⟨Z1168,(R Z2433 u107 107),Z4089,Z1168⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u27 Z1539 27),(R u128 (R u126 Z3305 126) 128),(R u71 (R Z314 u69 69) 71)⟩,⟨Z613,Z1884,Z3868,Z613⟩,⟨(R Z896 u114 114),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3998,(R Z896 u114 114)⟩,⟨(R u57 Z1234 57),(R Z2643 u113 113),Z4115,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u27 Z1377 27),Z2808,Z4158⟩,⟨Z421,(R u128 (R u94 Z1628 94) 128),Z3380,Z421⟩,⟨(R u7 Z694 7),(R u7 Z1977 7),Z3924,(R u7 Z694 7)⟩,⟨Z1037,Z2336,Z4031,Z1037⟩⟩,⟨⟨Z164,Z1418,Z2869,Z164⟩,⟨(R u27 Z477 27),(R u50 Z1710 50),Z3470,(R u27 Z477 27)⟩,⟨Z755,Z2059,Z3952,Z755⟩,⟨Z1110,(R u43 Z2395 43),Z4059,Z1110⟩⟩,⟨⟨(R u7 Z287 7),(R u126 (R u94 Z1517 94) 126),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7)⟩,⟨Z569,(R (R (R Z1823 u44 44) u52 52) u164 164),Z3663,Z569⟩,⟨(R u65 Z824 65),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3977,(R u65 Z824 65)⟩,⟨Z1186,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4094,Z1186⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1544,Z3317,(R u7 (R u6 Z318 6) 7)⟩,⟨Z625,(R Z1901 u69 69),Z3901,Z625⟩,⟨Z928,Z2267,(R Z4004 u51 51),Z928⟩,⟨(R (R (R Z1291 u30 30) u58 58) u154 154),Z2692,Z4120,(R (R (R Z1291 u30 30) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
