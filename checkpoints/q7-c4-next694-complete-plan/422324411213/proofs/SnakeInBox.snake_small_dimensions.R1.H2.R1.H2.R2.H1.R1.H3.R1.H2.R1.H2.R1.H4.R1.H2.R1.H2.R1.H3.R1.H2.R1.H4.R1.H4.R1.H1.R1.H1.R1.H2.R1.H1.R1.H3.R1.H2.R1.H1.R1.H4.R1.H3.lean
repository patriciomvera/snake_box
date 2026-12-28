import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2475983 : Store4 := (node (node (node (node (node (lf 548883) (lf 16376103060) (lf 14832853149) (lf 3309887)) (node (lf 14161240211) (lf 17114325179) (lf 1071984270166999238) (lf 3473789)) (node (lf 12953329821) (lf 114912455614601) (lf 69826572574823) (lf 105565599039546)) (node (lf 1417261) (lf 14027448525) (lf 208915598770236) (lf 1417261))) (node (node (lf 565253) (lf 11584834533905444192282) (lf 14967070927) (lf 3244369)) (node (lf 10067542152) (lf 869299194305052832) (lf 1117024664621465768) (lf 15435874309)) (node (lf 2751766563) (lf 120410416455883) (lf 132507192058031) (lf 136352327729216)) (node (lf 15906349229) (lf 14430134467) (lf 17114579134) (lf 15906349229))) (node (node (lf 368645) (lf 139101174472891) (lf 14966988961) (lf 3359079)) (node (lf 6241394717) (lf 1613893) (lf 1071985919098699946) (lf 13422878792)) (node (lf 11745419427) (lf 13758980293) (lf 1657386792662171728) (lf 138552827412566)) (node (lf 12819226795) (lf 118211594469526) (lf 3178765) (lf 12819226795))) (node (node (lf 1695919) (lf 69823350956091) (lf 15772475619) (lf 3391859)) (node (lf 6375858207) (lf 118210990497987) (lf 132507057873101) (lf 14362484822)) (node (lf 1400875) (lf 7449731147) (lf 811059) (lf 139653681234026)) (node (lf 132503030849705) (lf 120410684874907) (lf 3326245) (lf 132503030849705)))) (node (node (node (lf 1335429) (lf 1556630) (lf 16980353181) (lf 3391811)) (node (lf 1243008891726479364) (lf 17114325151) (lf 1071983720075411622) (lf 3408255)) (node (lf 2885984291) (lf 936859236700815496) (lf 69826572574767) (lf 126456320278586)) (node (lf 7315267629) (lf 16174948559) (lf 139104597409980) (lf 7315267629))) (node (node (lf 1613957) (lf 104466222637210) (lf 17114587351) (lf 3424599)) (node (lf 50031738724379) (lf 5033730115) (lf 61030211084363) (lf 16107217008)) (node (lf 11611218085) (lf 129206509461699) (lf 131407411994831) (lf 119860189937736)) (node (lf 3288719399) (lf 981902380672499858) (lf 3187075) (lf 3288719399))) (node (node (lf 9887797121271134814212) (lf 139100906021037) (lf 14899970208) (lf 3359083)) (node (lf 12684861595) (lf 630853) (lf 62129722712109) (lf 15704342535)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1657386792661942320) (lf 131956025983066)) (node (lf 16040583343) (lf 991319) (lf 3326221) (lf 16040583343))) (node (node (lf 401425) (lf 69823216705567) (lf 15772442787) (lf 3375481)) (node (lf 12819095707) (lf 127008023060679) (lf 139104396091597) (lf 16912449553)) (node (lf 10994520702001000833058) (lf 16040730831) (lf 2007251) (lf 138555109113976)) (node (lf 132504104607913) (lf 990912328639266970) (lf 3457321) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 66524816023593) (lf 69825364451415) (lf 3227975)) (node (lf 1237139) (lf 11806208975238779568160) (lf 136904835915977) (lf 11274616837)) (node (lf 3422904355) (lf 1044949476249731208) (lf 69826438291535) (lf 138550948364346)) (node (lf 11611234469) (lf 16174948553) (lf 69826438225983) (lf 11611234469))) (node (node (lf 1122439) (lf 35738222026797) (lf 122610245099727) (lf 3473755)) (node (lf 120409073885339) (lf 97322144410151951708749891) (lf 131407546245323) (lf 16912523388)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 140203773452495) (lf 136352864600136)) (node (lf 4228243499) (lf 1761367) (lf 3293443) (lf 4228243499))) (node (node (lf 918828892453732484) (lf 16980123837) (lf 1859683) (lf 3178861)) (node (lf 14832345237) (lf 112163408068740) (lf 8389533805) (lf 16644104312)) (node (lf 31339370061861) (lf 8707854109071898132676) (lf 132507057856721) (lf 128658296356966)) (node (lf 62125695688745) (lf 12765570287955625001034) (lf 3260687) (lf 62125695688745))) (node (node (lf 1450129) (lf 106115691405471) (lf 195720318058532) (lf 3473785)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 1080994218401956012) (lf 117659019165736)) (node (lf 129204227498147) (lf 14966972615) (lf 2072821) (lf 129204227498147)) (node (lf 8855301943827497287824) (lf 8389369947) (lf 3309867) (lf 8855301943827497287824)))) (node (node (node (lf 873787397950718084) (lf 34638576115755) (lf 69825364418639) (lf 3244363)) (node (lf 14429642899) (lf 106115691421873) (lf 136905372803241) (lf 13422862408)) (node (lf 15235080355) (lf 58829979607107) (lf 132507192090831) (lf 119859653066816)) (node (lf 12685025453) (lf 680003) (lf 1720444884026638398) (lf 12685025453))) (node (node (lf 9740205138888510980100) (lf 68723570860061) (lf 140202699579599) (lf 3375461)) (node (lf 981871590655615122) (lf 13624729795) (lf 1071986469458690250) (lf 11275395112)) (node (lf 127004935774371) (lf 7315529805) (lf 8855513644349823500462) (lf 126458199326806)) (node (lf 11879702695) (lf 118211661586583) (lf 3482023) (lf 11879702695))) (node (node (lf 1433735) (lf 16980091037) (lf 811043) (lf 3441009)) (node (lf 6375612447) (lf 56630687883331) (lf 68727060930605) (lf 12482723857)) (node (lf 792726454291169416) (lf 6376005711) (lf 1085498367919390896) (lf 139653412798566)) (node (lf 62126769446953) (lf 122610379350171) (lf 3211553) (lf 62126769446953))) (node (node (lf 3422773267) (lf 140200686117039) (lf 1612345298024710182) (lf 3375485)) (node (lf 1319071) (lf 5436416071) (lf 62129856929895) (lf 131952670539816)) (node (lf 129205167055019) (lf 1712209) (lf 2040040) (lf 129205167055019)) (node (lf 1378133375235407890) (lf 8389369933) (lf 3178809) (lf 1378133375235407890))))) (node (node (node (node (lf 548899) (lf 16375906452) (lf 139103053766861) (lf 3350935)) (node (lf 945840594210685075) (lf 140200551866543) (lf 1071984270166999206) (lf 3539325)) (node (lf 1581217) (lf 128107132035269) (lf 62129856897103) (lf 109963645616186)) (node (lf 3288703019) (lf 132505178595533) (lf 208915598639164) (lf 3288703019))) (node (node (lf 1122437) (lf 105016045559963) (lf 17114587355) (lf 3342673)) (node (lf 10738647176) (lf 106115624206496) (lf 1117020816129196200) (lf 15436128358)) (node (lf 3020234789) (lf 129206509478091) (lf 140203907735759) (lf 138551351017536)) (node (lf 8707709976289488486564) (lf 14430134419) (lf 140203706269886) (lf 8707709976289488486564))) (node (node (lf 368669) (lf 12685107373) (lf 14832771233) (lf 3408231)) (node (lf 6241624093) (lf 565315) (lf 1941613) (lf 14362001415)) (node (lf 127005338427555) (lf 14832738507) (lf 1657386792662171696) (lf 139652339056726)) (node (lf 16040452267) (lf 122060220711062) (lf 3195149) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 69823350956079) (lf 15504007363) (lf 3424627)) (node (lf 10805829787) (lf 127007083520195) (lf 132507057873069) (lf 15704342545)) (node (lf 58827831877675) (lf 6375989319) (lf 679987) (lf 136355548954736)) (node (lf 132504104607919) (lf 999920078253867210) (lf 3162407) (lf 132504104607919)))) (node (node (node (lf 1597573) (lf 1360022) (lf 1135028616763637916) (lf 3424579)) (node (lf 1220755) (lf 9371810785588751483038) (lf 136905372803303) (lf 3441023)) (node (lf 3422855203) (lf 8560226109437932765320) (lf 69826438324327) (lf 128655343566906)) (node (lf 4094009381) (lf 14027432137) (lf 139104597278908) (lf 4094009381))) (node (node (lf 73735) (lf 103366643761306) (lf 14967038111) (lf 3359067)) (node (lf 50031738707987) (lf 5033746499) (lf 13355938164705535475786) (lf 16643981317)) (node (lf 774711505958748292) (lf 129207314800843) (lf 131407411994799) (lf 126457259802696)) (node (lf 4228259887) (lf 6241804357) (lf 3195139) (lf 4228259887))) (node (node (lf 1417373) (lf 139100906021021) (lf 122060556337312) (lf 3391851)) (node (lf 14832345243) (lf 112713432342723) (lf 8389501035) (lf 15704580202)) (node (lf 1384489) (lf 14832738501) (lf 1657386792527724592) (lf 136354072559706)) (node (lf 8781505959783715651750) (lf 8120885321) (lf 3162383) (lf 8781505959783715651750))) (node (node (lf 663569) (lf 11732417495893935505438) (lf 195720318304324) (lf 3408249)) (node (lf 14966579355) (lf 127007486173379) (lf 139104396091565) (lf 102265856147496)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 1859795) (lf 139654620758136)) (node (lf 7084346957107568115856) (lf 999919527894007962) (lf 3162411) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 171531867463720) (lf 52232909938719) (lf 3293511)) (node (lf 14429642899) (lf 11806208975238779502624) (lf 136904835915945) (lf 11275378728)) (node (lf 11208532131) (lf 1663051) (lf 69826438291503) (lf 139650460008506)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 210015244632158) (lf 12684992683))) (node (node (lf 1237127) (lf 35738222026781) (lf 140202699612375) (lf 3277151)) (node (lf 120409073901723) (lf 13356277955) (lf 131407546245291) (lf 17046683653)) (node (lf 10846892702916925472774) (lf 5167996997) (lf 140203773452463) (lf 138551887888456)) (node (lf 4228243495) (lf 6376054855) (lf 3350935) (lf 4228243495))) (node (node (lf 647199) (lf 139101174472877) (lf 843875) (lf 3285391)) (node (lf 14832607389) (lf 112163609419908) (lf 7584194637) (lf 16912539772)) (node (lf 10920724719606218145800) (lf 1695823) (lf 1085498367919587536) (lf 131956831289446)) (node (lf 62126769446959) (lf 12765570287955625000986) (lf 3293455) (lf 62126769446959))) (node (node (lf 1712273) (lf 12953575599) (lf 1892455) (lf 3539321)) (node (lf 1318945) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 119858042454056)) (node (lf 129205167038635) (lf 16040714439) (lf 2039929) (lf 129205167038635)) (node (lf 8855301943827363070096) (lf 6241869853) (lf 3326257) (lf 8855301943827363070096)))) (node (node (node (lf 73733) (lf 34638576115739) (lf 69825364418591) (lf 3342667)) (node (lf 14429708439) (lf 869299194305052832) (lf 132506789159081) (lf 14362001413)) (node (lf 15235113123) (lf 12175256455500821782594) (lf 132507192090799) (lf 126456722931776)) (node (lf 15906250925) (lf 679955) (lf 140203773386943) (lf 15906250925))) (node (node (lf 13490266249) (lf 68723839311917) (lf 9371950412022486253726) (lf 3391845)) (node (lf 1286173) (lf 14161600707) (lf 1071986469458690218) (lf 12483354682)) (node (lf 11745435815) (lf 6241755205) (lf 9372026984762097385646) (lf 128657222615126)) (node (lf 12819243183) (lf 122609976533143) (lf 3547567) (lf 12819243183))) (node (node (lf 1695879) (lf 9298023808194401632412) (lf 7181492323) (lf 3457393)) (node (lf 2080595991) (lf 56630687948871) (lf 8389501005) (lf 12885426193)) (node (lf 1044931881915957412) (lf 7449747535) (lf 1085498367650955440) (lf 131957099724906)) (node (lf 91880723694654925561987088) (lf 121510733439179) (lf 3277089) (lf 91880723694654925561987088))) (node (node (lf 10134659219) (lf 140200686117023) (lf 128108608643271) (lf 3391869)) (node (lf 12953329823) (lf 5436416069) (lf 69826572574827) (lf 136350717116456)) (node (lf 129205167022243) (lf 62127843418185) (lf 2072701) (lf 129205167022243)) (node (lf 16443220133) (lf 8389369885) (lf 3359035) (lf 16443220133))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819161239) (lf 139103053766813) (lf 3440961)) (node (lf 1220629) (lf 140200551866527) (lf 1044962122311188646) (lf 3359103)) (node (lf 1335331) (lf 128106595131529) (lf 62129856897071) (lf 117660227125306)) (node (lf 3020251173) (lf 14027448521) (lf 1711436585126035516) (lf 3020251173))) (node (node (lf 1220741) (lf 105015911211163) (lf 14967070879) (lf 3391829)) (node (lf 10738630792) (lf 106115489988768) (lf 1117024664621220008) (lf 15704342533)) (node (lf 10773096719422698307588) (lf 120410282221763) (lf 140203907735727) (lf 139650862661696)) (node (lf 1433647) (lf 14698569923) (lf 140203706269886) (lf 1433647))) (node (node (lf 630813) (lf 12685107357) (lf 14899970256) (lf 3424615)) (node (lf 10805813403) (lf 5167980613) (lf 7584194667) (lf 14362402902)) (node (lf 15503515811) (lf 15906480331) (lf 13577312605488510795824) (lf 126458467762266)) (node (lf 12819226791) (lf 999917328870719638) (lf 3244301) (lf 12819226791))) (node (node (lf 139273) (lf 69823350956063) (lf 15504007331) (lf 3473779)) (node (lf 12819112095) (lf 118211393167559) (lf 139104127639757) (lf 16643981329)) (node (lf 58827831894059) (lf 7449862223) (lf 203416228479026) (lf 138554572243056)) (node (lf 106114751766697) (lf 999920078253867162) (lf 3227943) (lf 106114751766697)))) (node (node (node (lf 1204359) (lf 12752044182) (lf 1826911) (lf 3457347)) (node (lf 1286293) (lf 1581121) (lf 132506789404873) (lf 3473791)) (node (lf 2886000675) (lf 1044945627757707400) (lf 69826438324303) (lf 131953878499386)) (node (lf 7315365933) (lf 132505178579145) (lf 139104060407996) (lf 7315365933))) (node (node (lf 319495) (lf 104466155389082) (lf 17114587343) (lf 3391835)) (node (lf 102815008792731) (lf 5570617411) (lf 13355938164705535475754) (lf 16644087928)) (node (lf 1368103) (lf 129207314768067) (lf 140203773485263) (lf 128656283091016)) (node (lf 7449485359) (lf 761925) (lf 3219847) (lf 7449485359))) (node (node (lf 1679517) (lf 12953559213) (lf 14899871904) (lf 3441003)) (node (lf 12684894365) (lf 918844288368394372) (lf 7315742797) (lf 16107233392)) (node (lf 26940786663461) (lf 15906480325) (lf 132507192107241) (lf 138553095848026)) (node (lf 1450033) (lf 991305) (lf 3211535) (lf 1450033))) (node (node (lf 1187977) (lf 12953575611) (lf 195720318304292) (lf 3424633)) (node (lf 12819095703) (lf 127008023044291) (lf 1135039063399416012) (lf 105564391079976)) (node (lf 102816082665643) (lf 14966972619) (lf 16376414418) (lf 139654889193596)) (node (lf 8855234388183685070992) (lf 1810525) (lf 3195179) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 1531963) (lf 69825364451407) (lf 3162443)) (node (lf 1302679) (lf 11806208975238511067168) (lf 128108608430249) (lf 12483338298)) (node (lf 11476967587) (lf 58829979623499) (lf 132507192090855) (lf 109964048269376)) (node (lf 15906218155) (lf 712787) (lf 210015244632126) (lf 15906218155))) (node (node (lf 1368199) (lf 68723839311931) (lf 140202699612367) (lf 3318163)) (node (lf 120409073868947) (lf 13624713411) (lf 130307900137643) (lf 17046741118)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 9372026984762366017742) (lf 139651399532616)) (node (lf 7449600047) (lf 52232641470535) (lf 3416479) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 139101174472861) (lf 876643) (lf 3375473)) (node (lf 1302559) (lf 1630279) (lf 7584194605) (lf 17046757502)) (node (lf 10920724719606218129416) (lf 5436465227) (lf 1085498367919587504) (lf 136354877866086)) (node (lf 62125695672361) (lf 12765570287955624935450) (lf 3326223) (lf 62125695672361))) (node (node (lf 1204243) (lf 12953575583) (lf 1612349146651181126) (lf 3187075)) (node (lf 1297054836638056464) (lf 1646665) (lf 1135039063399170220) (lf 126455112319016)) (node (lf 102816082649251) (lf 16040845519) (lf 25233924152) (lf 102816082649251)) (node (lf 3959840803) (lf 68725718605901) (lf 3162419) (lf 3959840803)))) (node (node (node (lf 172037) (lf 11584834534455804051482) (lf 12913148743045081579550) (lf 3178833)) (node (lf 10805764245) (lf 106115624304816) (lf 136904835670185) (lf 14362386518)) (node (lf 1017906985415508131) (lf 12175328513094859710530) (lf 140203907735783) (lf 128655746220096)) (node (lf 12684992677) (lf 6107619411) (lf 17114710238) (lf 12684992677))) (node (node (lf 7379454313395251101828) (lf 68723839311901) (lf 14967087313) (lf 3424613)) (node (lf 4093878299) (lf 14161633475) (lf 1071986469458493610) (lf 12886007872)) (node (lf 127005338443943) (lf 7315628109) (lf 1974385) (lf 131955757547606)) (node (lf 16040468655) (lf 122060220809414) (lf 3383707) (lf 16040468655))) (node (node (lf 1433759) (lf 1564735) (lf 6913024067) (lf 3482023)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 8389500973) (lf 13422362641)) (node (lf 1044928033423917192) (lf 5302214727) (lf 1085497268139327664) (lf 136355146301546)) (node (lf 132503030849709) (lf 121510733373595) (lf 3178789) (lf 132503030849709))) (node (node (lf 10403094675) (lf 12819325103) (lf 131407143526599) (lf 3416479)) (node (lf 12953329821) (lf 5436416009) (lf 62129856929871) (lf 138549740404776)) (node (lf 837765199746654370) (lf 12396576851988690042896) (lf 68726792364093) (lf 837765199746654370)) (node (lf 12617810068) (lf 14832853197) (lf 3391803) (lf 12617810068))))) (node (node (node (node (lf 1204357) (lf 1556646) (lf 16980353229) (lf 3522881)) (node (lf 1946329107) (lf 17114325167) (lf 1071984270166769830) (lf 3383707)) (node (lf 2617548835) (lf 1044949476249747652) (lf 69826572574799) (lf 119859250413626)) (node (lf 3288703013) (lf 132505178595529) (lf 139104597410012) (lf 3288703013))) (node (node (lf 1351813) (lf 104466222637226) (lf 14967038159) (lf 3424597)) (node (lf 1269787) (lf 4765294659) (lf 1925227) (lf 15704563818)) (node (lf 11342749859) (lf 129207314784459) (lf 140203773485287) (lf 117661166649416)) (node (lf 3288719403) (lf 14698569875) (lf 3162371) (lf 3288719403))) (node (node (lf 630829) (lf 16980091067) (lf 122060556337312) (lf 3457383)) (node (lf 10537361557) (lf 598085) (lf 68727060930667) (lf 15436144742)) (node (lf 15503581351) (lf 14027432133) (lf 13577312605488510795824) (lf 128657491050586)) (node (lf 16040452263) (lf 712777) (lf 3293453) (lf 16040452263))) (node (node (lf 270353) (lf 69823216705583) (lf 15772442819) (lf 3252619)) (node (lf 10671579287) (lf 127007486189767) (lf 139104127639725) (lf 16644186232)) (node (lf 58827831861283) (lf 14966989007) (lf 2007267) (lf 139654083887216)) (node (lf 132504104607917) (lf 999920078253801626) (lf 3309863) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 12752044182) (lf 52232909938767) (lf 3211591)) (node (lf 10671546515) (lf 11806208975238779568176) (lf 132506789404841) (lf 1089553)) (node (lf 3422871587) (lf 1044949476249747592) (lf 69826438324271) (lf 136351925076026)) (node (lf 11879686315) (lf 16174948557) (lf 1139544861982818492) (lf 11879686315))) (node (node (lf 581639) (lf 1548349) (lf 17114587295) (lf 3440987)) (node (lf 102814874558611) (lf 5570650179) (lf 13355938164155175485482) (lf 16912449541)) (node (lf 56627600613411) (lf 981897982156300482) (lf 140203773485231) (lf 131954818023496)) (node (lf 3154468903) (lf 1531274456344330260) (lf 3227907) (lf 3154468903))) (node (node (lf 1679533) (lf 12953559197) (lf 14765654176) (lf 3457387)) (node (lf 14832378013) (lf 109964384813188) (lf 68726792478797) (lf 16643981319)) (node (lf 31338833174565) (lf 15906611405) (lf 132507192074417) (lf 139652607492186)) (node (lf 35737416622121) (lf 1794139) (lf 3244303) (lf 35737416622121))) (node (node (lf 1319057) (lf 106115691405487) (lf 195719646969892) (lf 3449251)) (node (lf 14966579351) (lf 127008023109831) (lf 1135039063399415980) (lf 109962437656616)) (node (lf 129204361732267) (lf 16040714443) (lf 2040053) (lf 129204361732267)) (node (lf 8855301943827497320592) (lf 6241869901) (lf 3244331) (lf 8855301943827497320592)))) (node (node (node (lf 1597603) (lf 33539064487979) (lf 69825364451359) (lf 3195211)) (node (lf 1761431) (lf 11806208974138999439392) (lf 136905372803273) (lf 12885991488)) (node (lf 11476983971) (lf 58829979639883) (lf 140203907735787) (lf 117660629778496)) (node (lf 11879686309) (lf 745555) (lf 210015244501054) (lf 11879686309))) (node (node (lf 1630343) (lf 68723570860077) (lf 140202699612319) (lf 3342687)) (node (lf 837756402579759250) (lf 15235326147) (lf 131407411962027) (lf 1105937)) (node (lf 11342766243) (lf 6241787981) (lf 9372026984762366017710) (lf 119861129461846)) (node (lf 11879702699) (lf 12617996332616565440534) (lf 3449251) (lf 11879702699))) (node (node (lf 1302663) (lf 16980091053) (lf 811075) (lf 3408241)) (node (lf 4228128799) (lf 56630687899719) (lf 68727060930637) (lf 11274616849)) (node (lf 128104984289445) (lf 5436465223) (lf 8892402629997261095088) (lf 138553901154406)) (node (lf 62126769446957) (lf 122610379350219) (lf 3178773) (lf 62126769446957))) (node (node (lf 1812111379) (lf 17114341567) (lf 1612349146651181094) (lf 3219847)) (node (lf 12953329823) (lf 44535120453701) (lf 1957999) (lf 128654135607336)) (node (lf 129204361715875) (lf 8781650092566125297862) (lf 2040052) (lf 129204361715875)) (node (lf 3959840787) (lf 68725718605853) (lf 3227955) (lf 3959840787)))) (node (node (node (lf 303109) (lf 11584834534455803985946) (lf 14967070935) (lf 3211601)) (node (lf 10738647188) (lf 106115624304800) (lf 1117024664621465800) (lf 14630469637)) (node (lf 1351717) (lf 12175328519692063703115) (lf 132507192058063) (lf 131954281152576)) (node (lf 15906218149) (lf 14698602707) (lf 17114710206) (lf 15906218149))) (node (node (lf 237585) (lf 12953559227) (lf 14967087265) (lf 3457381)) (node (lf 4093911069) (lf 8338874188302428700867) (lf 1062978719843958954) (lf 13422362631)) (node (lf 15503532199) (lf 14027432139) (lf 62129856946257) (lf 136353804124246)) (node (lf 11745452199) (lf 122060220809366) (lf 3227913) (lf 11745452199))) (node (node (lf 1695903) (lf 35738356244527) (lf 6913024035) (lf 3359091)) (node (lf 6375596059) (lf 113812943986883) (lf 110016824881924623630434348) (lf 14362001425)) (node (lf 1044931881915957384) (lf 6375989323) (lf 811091) (lf 138554169589866)) (node (lf 106114751783081) (lf 122610245066907) (lf 3309861) (lf 106114751783081))) (node (node (lf 10403111059) (lf 12819325087) (lf 131407143297191) (lf 3441021)) (node (lf 1319069) (lf 128106595147973) (lf 62129856929839) (lf 139649252048936)) (node (lf 1053937981860438178) (lf 114912858317001) (lf 208915598770268) (lf 1053937981860438178)) (node (lf 16376103076) (lf 16980353243) (lf 3473723) (lf 16376103076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12e23b7c1390909 0x19fa3b8c2b7056a 0x1dd62bf87738b6e 0x17323bbc5cd00a9) (w 0x1402a85ab0cee 0x1dee17483bc8ef3 0x1df627384e500a1 0x1242d386750b81)) (q (w 0xcb425f477f800a 0x169c002478188ce 0x1e0e27c84768b4f 0x170e02485ad0b85) (w 0xd1402845cd8b9a 0x1e1625d84c10342 0x1423c3c24b0ef9 0x11842b647898806))) (q (q (w 0x1e362dc863e8f17 0x191a3c7c0b507c9 0x19f433546478cba 0x148c2ce47918c76) (w 0x1e561a285868f27 0x18a3cbc455095d 0x1a1c32447998392 0x12aa3cdc6790c93)) (q (w 0x15b23cec4550996 0x1314256479f8ade 0x5ec26047a188aa 0x1e661b987988f47) (w 0x120d3c1a702d1 0x16b62d685ab08ae 0x11b23cac3430f29 0x1a1c32047a588a6)))) (q (q (q (w 0x184633386108f4f 0x17ea3d4c66f0d15 0x199c2f245fb8b7a 0x1eae229846e8bcb) (w 0x19623d6c4330789 0x19a23d7c66d0cde 0x1a1c34247b18f4e 0x16543dac6690f67)) (q (w 0x189633e86248f6f 0x11323dcc1e90549 0x10ac1df47bb8722 0x1efe33e867a8f7b) (w 0x167a3e0c2ed0789 0x16e42f447c38a3a 0x1f1611a85828bd3 0x1a142de86550a85))) (q (q (w 0x1f2612382288f8f 0x1e923e5c5070b25 0xd942ca47cd89a2 0x19b42ba47cf8b2e) (w 0x19a42ba47d18b6e 0x1f5634285bd0fa7 0x16dc33647d78b2e 0x1f6e17483c28fb3)) (q (w 0x16523eec5010b29 0x14043db47a98f52 0x13ac02847df8aea 0x1f8e33e863a8fc3) (w 0x164a3f2c41f077d 0x15bc2bb47d58faa 0x1f9e1ad85928aef 0x18a3f4c2d508e9))))) (q (q (q (q (w 0x14c42ce47eb838a 0x1fbe14082288fdb 0x11da3f8c13f0905 0x11e23f9c4530a02) (w 0x114c23a47f588a6 0x1f823fcc5010fef 0x7c3d547e189d2 0x10a42d047fb8042)) (q (w 0x1ffe3d986388ffb 0x162a400c5110b25 0x19043fa480384a2 0x1a823e9c7d30b7a) (w 0xe7c3f247f58ff6 0x1542d985d48fcb 0x7fa2eac6370b67 0xd643f34637847e))) (q (q (w 0x8d426885808fcf 0x116c16b8474900b 0x16542dc868c900f 0x1e9c31c45b98c7e) (w 0x18a633786288c7f 0x1662404c7b30cf1 0x18e428085bd0d0a 0x203633585749017)) (q (w 0x1a92407c3c90d35 0x51410548118996 0x205617283c29027 0x4dc1054817884e) (w 0x206e17283c09033 0x28a40ec2e70901 0x9dc2d0481f8206 0x1e2620287889043)))) (q (q (q (w 0x94e2c3858904a6 0x1e2402882550b15 0x94e12984eb09d2 0xb4212ac5210ab5) (w 0x102427948238696 0x120a279c34f00a2 0x102a412c5210286 0x4fc0af4827873e)) (q (w 0xad41a082d09053 0x185633a86149057 0x2ac18c83150efd 0x59c1e983d10152) (w 0x1dd431e482d82c6 0x15fa418c46b105f 0x16a42d348338996 0x16a6163846a8b4f))) (q (q (w 0x122336c7750cd9 0x173402a45c18b82 0x16ae33b85aa8b9b 0x11543bac4c508d5) (w 0x20de2658580906b 0x115426682c908d5 0x20ee28584769073 0x150a3b9c7730c79)) (q (w 0x1dcc41b483d829a 0x21062858474907f 0x11b22ddc5bb0c0d 0x18ec236460788aa) (w 0x162a31dc66b0b6a 0x514242484387fe 0x211e0a28488908b 0x164a424c3a7016d)))))) (q (q (q (q (q (w 0x7642a1484b89f6 0x15dc1e486e6909b 0x7640a946e18dc2 0x213e11785828dcf) (w 0x197e2de865f0ac9 0x1b4428c0970145 0x1912037c6e100de 0x214e34586e18cde)) (q (w 0x164a42ac4c308d5 0x16de32285b70d16 0x11d23d1c4690f45 0x19fa42bc4f908b6) (w 0x21662c187d18fa2 0x164a42dc66d0ae9 0x20242c1485d9012 0x2186343865490bf))) (q (q (w 0x134433646858d0a 0x19ec2bf466d8aea 0x19e42bf45b58b6a 0x11aa2dec6410b7a) (w 0x1e6c256467b89a2 0x218e263857e8f37 0xea22e7c5cf00a9 0x16521d4c013002e)) (q (w 0x197432d486584c2 0x219e12e82068cb7 0x16a2434c51d0b39 0x21622d4c45309a2) (w 0x16f43fc486b845e 0x76414a45bd89a2 0x18f6337863c90db 0x16d62a085b50cad)))) (q (q (q (w 0x19ea313c66f0c4d 0x7642a5467b88a6 0x21c6140820e90df 0x18fe23a863f08d5) (w 0x172a439c2b50661 0x11543a845cb8cea 0xaf4198487588a6 0x167a43bc3e507ce)) (q (w 0xa242d048798502 0x21f621c879290f7 0x21fe29282830b3d 0xefa3f5c0350fd5) (w 0x19842b2488181da 0x1c2c11a871c8cc3 0x221604a82089107 0x3c4145488784ea))) (q (q (w 0x101c20480509113 0x223613f87989117 0x2112322c7a90c89 0x106c2cb47a988ca) (w 0x13402584f0908b 0x22460a2820e911f 0x13ba449c13f040d 0x1e12276c4ed009e)) (q (w 0x13be11682270192 0x150c2c087bf0cad 0x225e2298476912b 0x190244cc3910ab5) (w 0x134444a464190c2 0x226e0b087a090c3 0x15b240fc03b103d 0x4b40ac489d873e))))) (q (q (q (q (w 0x150c23b811f039a 0x5ec113489f88da 0x228e28585929143 0x56a452c8090b01) (w 0x45c113415b825a 0x16ae2d58004914f 0x22660f4849b1131 0x22a6425880910c5)) (q (w 0x171a455c4c70b01 0x1522e3c0490c6a 0xbbc1bb45cb8b96 0x22be2b88588915b) (w 0x142458c173044d 0x192a459c4e109c6 0xdcc1e2464b8cfa 0xec05248b586ea))) (q (q (w 0x22e61748306916f 0xef2327c65d0c9d 0xec18748bb873e 0x118429484b8917b) (w 0xbdc2a048bf8656 0x23062b483e285ef 0x15562aa83690ab9 0x113a2aec6850b29)) (q (w 0xbbc24446858206 0xdfe1bf83089187 0x20aa462c18f03dd 0xd04439482b8052) (w 0x4ae013812a90e7 0xb32169c02905a5 0xa416842cd8052 0x52601a814885a3)))) (q (q (q (w 0x1e620f7c07103dd 0x60c0d34799806e 0x69e03881f28307 0x7aa0f8c07103e1) (w 0x1c40f641eb80e2 0x1ce039839283db 0xb3a01ec0310079 0xdc17841f38052)) (q (w 0xbc601b82f2859f 0x2312014c0291045 0x74044407180e2 0xe600d8038803b) (w 0xb72044c06b06f9 0xb409a42dd805e 0x4ce0168132826b 0x76a092c01f0249))) (q (q (w 0x19c07a41db80d2 0xbce232882481eb 0x200a1bec0371119 0x13e440343938ae2) (w 0x18fe229863e9007 0x122d7c5af0009 0x171402440058b62 0x1262e480488b63)) (q (w 0x1522e2c5d100a9 0x17dc0fc40558ba6 0x7e62fa81f88b93 0xac22e8c60b0561) (w 0x183415845d38c12 0x17d633285648563 0xac22b2c6630ac9 0x1a1c31542b18cba))))))) (q (q (q (q (q (q (w 0x17f633e85fc8bef 0x174a304c67d0c59 0x19f433045d38cfa 0x174633785d08c17) (w 0x178a2b2c66f0ac9 0x19d42f545e38cea 0x7e633a81f88bd7 0x185a2f6c6770bd9)) (q (w 0x199c2df460d8cee 0x16be33385ae8b7f 0x17122e4c6670b91 0x18d430945c58ca6) (w 0x1631a80048c27 0x178202ac63500a9 0x180c2f945e18c06 0x12630180488be7))) (q (q (w 0x62019c0330031 0xc400c405b80b6 0xd601a80188063 0x6201bc0370031) (w 0x16400c405780ae 0x180e35b801880b3 0x6230bc6bb0031 0x1b1c00c462b8d72)) (q (w 0x18d636080188c5b 0x62329c6cb0031 0x1b4400c465d8daa 0x198e36980188cc3) (w 0x62332c6bd0031 0x1b3400c46678d8a 0x3600680628033 0x18a007c00f00c5)))) (q (q (q (w 0xac01c40118022 0x8c01e402b80ca 0xf60db80708073 0x180a018c0230061) (w 0x1a5430b40638d1e 0x180e349862a80e3 0x18d230bc6a30c59 0x1a9c329462b8d32)) (q (w 0x18d635a865c8c5b 0x198a329c6ad0cc1 0x1a5c332465d8d62 0x198e34e86668cc3) (w 0x1e9200cc6a90031 0x65426046658246 0x67409546678972 0x12220cec2030402))) (q (q (w 0x2da337c037006a 0x2641044675809a 0xe603680388cef 0x1d6a036c4630901) (w 0x11aa33ec4d10996 0x132c235468788aa 0x1d82349c8750d1f 0x3ac05b46958d0e)) (q (w 0x1a6627c84aa8d2f 0x1a5434ec4cb0ec1 0x1a8e22d883a8d2b 0xf02353c37105e1) (w 0x1202354c0370066 0x199c0be46ad891a 0x1ac6030836d0982 0x1ad60bd88b30975))))) (q (q (q (q (w 0x13ba35bc1430911 0x5bc25e46b982f6 0x1aee2d7861882df 0x17dc324882d0959) (w 0x2ae055877e8d7b 0x1b0613482670b99 0x1522362c6150b81 0x41c09a46c783b2)) (q (w 0x822365c15502a6 0x25c1df46cd812e 0x1b4e13485968da3 0x98436ac2110fad) (w 0xe641cd85a68faf 0xe6e16a87f88733 0x1622403c5150901 0x133425648238efa))) (q (q (w 0x440068034899b 0x20ee1ca8564904b 0x223623481710975 0x1c7a462c4550e75) (w 0x11c2463c71d09f6 0x11543ae48c9858e 0x51417788249197 0x25c17483c0919b)) (q (w 0x234608b817c919f 0x1dda2d6c4590b59 0xe7c36848d38c1a 0x235e04b80a091ab) (w 0x194a46cc50b0ea9 0x3c30148db801e 0x237e404859691bb 0x238611b84dd0b01)))) (q (q (q (w 0x1222471c4dd0cc9 0x3ac1f448e5828e 0xbfc16648e787c6 0x1a5c1f442cd8566) (w 0x23ae130859691d3 0x150a476c4c50e39 0x11da0eac1d509b2 0x1e9222fc45f025e)) (q (w 0x20f63f984d1107a 0x8dc477c4d90b01 0x23c611c8582846f 0x1cca479c4c30b1d) (w 0xf3438a48f5879a 0x224024862291ef 0x23ee22d860a91f3 0xef247ec4fb0b29))) (q (q (w 0x40c22448ff8ad2 0x214608188509203 0x1cc2481c3cd0e5d 0xe44284905878e) (w 0x24261638834920f 0x242e13385090b29 0x243603580690a91 0x243e41a87ff1095)) (q (w 0x244621584271049 0xf422eac5d50839 0x1b02489c6790bee 0x1cfa48ac3f507ee) (w 0x187c04449178832 0x187e2e187e7058e 0x5aa3f3c3c90de1 0x15620c2c109030a)))))) (q (q (q (q (q (w 0xe5c1e9491983ce 0x247608180a49237 0x164a48fc38f089d 0x14542414921882a) (w 0x249620a88009247 0x249e00780110065 0x1dda3c1c45b0f05 0x24ae1b1892981c2)) (q (w 0x6ac3f986410a85 0x6ae28084d10366 0x243432c863d0b51 0x6ac2e1892a8c83) (w 0x16540c582c50186 0x11ac3fd857f0b02 0x18f43df87b30f4a 0x134432c86570caa))) (q (q (w 0xb16017850108a6 0x134416282f90a81 0xb1628086410a02 0x18f432d82f708d5) (w 0xb142c9868b0d1a 0xb16280845309a2 0xbde2e385df0249 0x62c083833b0186)) (q (w 0x20f42bf8581121a 0x1e9423587fb0fe6 0x18f437087bf0cb6 0x134434586890d1a) (w 0x22217cc50108a6 0x222320c363066a 0x1e34340857f066e 0x172c30e864108d6)))) (q (q (q (w 0x114c268890d0a82 0xbc2ca81ab01c2 0xbe42c98363058a 0xeb42bf41ab8a02) (w 0x195c31e87bf08d6 0x114c26881ab0cb2 0x30c0c5861e8357 0x1e942c0890d0a82)) (q (w 0xcec3f187bf0cb2 0x16f432186e10042 0xbe40d584750c7e 0x6ae26884530a02) (w 0x219a162c461100d 0xa0411342f9825a 0x8ec19b88f88b7b 0x187e2c0857f047a))) (q (q (w 0x11ac42687e30cad 0x5a2320c45509f6 0x15d2086c1af021a 0x8b20b4c5410f5e) (w 0x11aa0d7c2290326 0x113a32ac67f0c7a 0x96402848078722 0xb6c3bc483d84ae)) (q (w 0x197c33c486785b2 0x24ae268801891f3 0x24b616482c30efd 0x24be00c81ab0c2d) (w 0x1072498c5011129 0x10762e286330792 0x15d2319c42d0f25 0x40c152463b8c76))))) (q (q (q (q (w 0x24d60bc84ba9267 0x24de09d82730419 0xa3a49cc4230b41 0x7b205fc295017e) (w 0x8fc113493b837a 0x9ec21785a0927b 0xaa6154831a84f7 0x15fa49fc3f90afd)) (q (w 0x14342e549418676 0x8bc1f685828a1b 0x251627d87a09287 0x24ba4a3c4970af1) (w 0x1f3c2ea492f8922 0x3e422649498b2e 0x25360df84ba9297 0x8b24a7c36308e9))) (q (q (w 0xfc42c1495182f2 0x7600e83ae92a7 0x18aa4aac42d0b39 0x40c14d462b8612) (w 0x25660e2814892af 0x7ba4adc0970fc9 0x3642cb41ef8376 0xdd425c40d981ae)) (q (w 0x15bc101495d87c6 0x165a013c025004e 0x9942e6456f8822 0x1f4e16a87d292bf) (w 0x16524b0c1cd0aad 0x71c4a649638a16 0x6ac00c494d8292 0x259e04d820e92cb)))) (q (q (q (w 0x160a4b4c4170b2d 0x212a4b5c23d07ee 0x8ec2c0496d8822 0x14ac49a496f89ba) (w 0x235c331497188c2 0x1c01386530792 0x94011800b0012 0x2613b87fc800f)) (q (w 0x224a005c09b0411 0x4843bf402384da 0x118424440258246 0xc417d862a804f) (w 0x1c1608379006e 0xbee1ac89288063 0x5f2315c12b03fd 0x32405b477f8322))) (q (q (w 0x24a6208859291af 0x1df23c3c0070f0d 0x1c3c2477d800e 0x14600380508f0b) (w 0x94a3c4c0070f11 0x1c3f04253800e 0x13ce00384f28fc3 0x13ba459c0071165)) (q (w 0x1c44544ef800e 0x19be003866e9117 0x1aa201bc007006d 0x1c01a46a9800e) (w 0x16e003805a806b 0x15a019c0070065 0x1c02c4057800e 0x1ae600386b880b3)))))))) (q (q (q (q (q (q (q (w 0x209235ac0070d69 0x1c4664825800e 0x208e0038822919b 0x2442493c007124d) (w 0x1c41e4911800e 0x20f60eb85cc800f 0x25ce2ba87911069 0x25d6010801f08e1)) (q (w 0x162a4bbc3910889 0x1f824bcc77d04b2 0x92e2c585870496 0x222c3f082490b11) (w 0x142125c24b0812 0x1702069c34f01a6 0x15fc2c184d70472 0x90c122805092f7))) (q (q (w 0x25f60bd84be848b 0x25fe10589590411 0x89a4c0c4c50955 0x179c0994983848e) (w 0x261e05a83e8930b 0x15fa4c4c2b705a1 0x1344418498b87e2 0x263e265846c931b)) (q (w 0xa3a4c8c0b50455 0x15c447941898312 0xcb41f148f3848e 0x265627d88649327) (w 0x265e1ac83650a81 0x262a4ccc2350b01 0xe9c3c7499b89a2 0x267608b822c8f1f)))) (q (q (q (w 0x23ba41ec1d31079 0xfec2c148ef8476 0x4c05b499f847a 0xfdc1fa85c29343) (w 0x268e060829087eb 0x21324d2c2b9059d 0x17022aec4fb0aba 0x8442ba49a789aa)) (q (w 0x26ae089812a9353 0x8bc4d6c11f03fd 0x132c22a883708da 0x26c61328596935f) (w 0x225a4d9c85f0b29 0x6ce28985950366 0x26d622c810708d9 0x163a3d6c39f0f59))) (q (q (w 0x4aa4dbc571048e 0x25c10549b9822a 0x26f613b82069377 0x1faa412c00f1049) (w 0x3c33747eb80de 0x19be037800d0022 0x44330481d903a 0x26fe037800f001a)) (q (w 0x3c00680110c2d 0x4543bf49c180de 0x26961b589a48eff 0x25f2468c1bf11a1) (w 0x119435b497d88d2 0xbee03582fa8d6f 0x1ac2420c45b1081 0x11544c046b186ea))))) (q (q (q (q (w 0x219e01788669303 0x14da012c01f0049 0x14229ac53500c2 0x1a4a29bc06f018e) (w 0x13143204693894e 0xd4019820e8c83 0x209603788249387 0x20924e2c09b077d)) (q (w 0x3b43cc41c7838e 0xc3c1a382d0938f 0x3432e49c9861a 0x272e037800f0022) (w 0x167a4e6c1c90a71 0x14b42ce49cf8a5e 0x274e14389ce93a3 0x11aa4eac13b040d))) (q (q (w 0x3449349d788a6 0x1fc05b49d980de 0x2776268870c93b7 0xfac1f180cb016d) (w 0x23e42bf49df8ad2 0x278e1a1833093c3 0xb5e16382d70c7d 0x23aa347c4550d1d)) (q (w 0x279e4cc89e59012 0x20ca088c11102d5 0x1a242cc416b90ba 0x4e40ae45998c16) (w 0x219440489988273 0x404459855890bb 0x7aa4f4c06f0882 0x23c02b49eb831e)))) (q (q (q (w 0x27be01d830893db 0x26624f8c1030899 0x25c40d47d18fa2 0x3a41f2481b8ad2) (w 0x39c4ed49f381e2 0x27d629985a493b7 0x25e603789790b0d 0x100c20280071045)) (q (w 0x7040be440380de 0x101625c84bd08d2 0x3c006801100e1 0x70c0be407180de) (w 0x276a4fbc4bf0972 0xfac3d683e30196 0x120a4fcc36f073e 0x1bc1058485138e))) (q (q (w 0x1bc00888dc938f 0x1bc3be84ba91bb 0x27f6046820093f7 0x83a122c06f0489) (w 0x236a4ffc59f038e 0x263a46dc06f0022 0xdc243498f88aa 0x20940068011001e)) (q (w 0xb9c2434a0180de 0x2816246851f1407 0x8a40b980b100a1 0x1e1a503c06f044e) (w 0x1bc3be478780de 0x1e1603787848efb 0x1e62028c06f00a1 0x1bc3c4479980de)))))) (q (q (q (q (q (w 0x94e03782528f13 0x13ca3f0c06f0fc1 0x1bc45944f380de 0x13be03784ee9167) (w 0xdf2445c06f1115 0x1bc008437d80de 0x36037800c8023 0x1ae2007c06f001d)) (q (w 0x1bc35a46b980de 0x233603788cc8d6b 0x249a411c06f1045 0x1bc488492780de) (w 0x1e03780069223 0x34a125c06f0495 0x1ed4432406f80de 0x16e627d85b881a7))) (q (q (w 0x1c5a0c4c18d0311 0x1732504c6f10422 0x14cc2cf4a0b862a 0x5de0bb800e8a67) (w 0x172c3bb83f512f5 0x8dc2cb87cf082e 0x1ecc485866b0f7e 0x172c4bd43f58cd2)) (q (w 0x24561348237122a 0xfd448a85071241 0x19a43df87b31216 0x85c25643f58cd6) (w 0x1a2c344864b0aca 0x161c2748006842f 0x131439d49158b16 0x1cf428087389243)))) (q (q (q (w 0x142c2db86a2941b 0x27d614389f48b6f 0x185a458c2491161 0x14230bc3a5074e) (w 0x9340284a0f869a 0x205c3f5424f849e 0x26ec04b86cd110e 0x284e09f820a9423)) (q (w 0x5f2286c50f0a19 0x46e25e84b90236 0x66c02880cb0451 0x654113450f869e) (w 0x143c15080cf00a2 0x143e14085a4832b 0xc2250ac12b03f9 0x285e1c283771056))) (q (q (w 0x286623284630065 0x286e39988370e59 0x28760a388cd0789 0x19bc23d856b0789) (w 0x3c331447b9402 0x230a337c011001a 0x514232800f0a62 0xbbc00680369403)) (q (w 0x76444a4a1f85da 0x154c0cd81ea9443 0x14a44ec4a238ab6 0x3c50f4a258a56) (w 0x9cc4ec820a943f 0x3a513c2750fd6 0x28a61ba80f10392 0x28ae00680110c69))))) (q (q (q (q (w 0x28b607883750392 0x224a517c1bb0ab1 0x1cc2274a31938e 0x9d41398a1e80e7) (w 0x28a45164a1f85de 0x9f413f847a9453 0x259a23dc2ef06fa 0x14c450149678512)) (q (w 0xa1c14480109407 0x28ce292859e945b 0x1e62106c0970419 0xf0c3fe859d0512) (w 0x10a44344a35812e 0x2a605480aa90d3 0x197a055c5270b49 0x49c09c452783ee))) (q (q (w 0x14412789fc8273 0x146428d89d8946f 0x95c27588ae9473 0x28f613982a29477) (w 0x1562515c00f1455 0x28ac0f182a31452 0x1134037842b084e 0x93c126838f123e)) (q (w 0x109c515424d8206 0x344052491f8856 0x1eec1c7803900a2 0x79c48f8449089a) (w 0x93415287b903c6 0xe944c940a58206 0xf2420f874281a3 0x225c3d88574849b)))) (q (q (q (w 0x1d5c1f887448f63 0x264e1818444923f 0x1d943b6890f0ebd 0x28fe21083e29453) (w 0x5c16883470889 0x18f42384a418842 0x16dc3ab44718d16 0x1d72521c76d0ebe)) (q (w 0x1e4434a48d991b2 0x258c3ff86928f23 0x1ffe3ae87550ed2 0x1a3e3ae868f0ed1) (w 0x2da522c43507cd 0x6ac38640c7818e 0xa24143800e948f 0x1fac0e0811c9493))) (q (q (w 0x3a41f34a4b801e 0x292e5258a4d81e2 0xf9a527c01703e5 0x294600980b70846) (w 0x19c42cb85750ed5 0x294e31c878d0f66 0x1daa52ac3c90ffd 0x165c12647ff8ffe)) (q (w 0x103423786390f66 0x97443a87ff14af 0x218252cc587023e 0x1d9c0ec84f9046a) (w 0x1d6438987610e4a 0x296252dc6ff0eda 0xfa42b486b70aee 0x7241f384b914a2))))))) (q (q (q (q (q (q (w 0x292c009800f016e 0xb444158a4d009a 0x293c17f80170582 0x70425d46b79482) (w 0x23a41f14a4b8392 0x15ac168882b009a 0x1ade00b80130d6e 0x23a637f89a90e49)) (q (w 0x293e37889a90e2d 0x1e3433888e914aa 0x1ffe3ff887508de 0x1d4c3a886410e35) (w 0x1e444744a518dea 0x88c1f447918eda 0x1d7c262876494ab 0x9f40074a598cfa))) (q (q (w 0xb441a3844501e2 0x1ade35b8a41002e 0x296a520c1750239 0xf2c3a04a5b84e6) (w 0xbfc15981f294bb 0x134027825a85ff 0x29861a3855894bf 0x298e181834705a5)) (q (w 0x7cc16980150ce9 0x1a5634a876c94cb 0x1d02533c3cd0e59 0x6ac3b14a698792) (w 0x29b633e858094d7 0x1dd63af87750ec9 0x29be1d283a700b1 0x2dc4ed807d0141)))) (q (q (q (w 0xc14531844f018a 0x17441583e914ca 0x1f40634a6594de 0x31e35b8a6480fb) (w 0x1daa532c5710b0d 0xb42537c7430792 0x19d6008800d0cea 0x29c61d283a700b5)) (q (w 0xd601980350415 0xfa4539c3a5074e 0x29c451f4a759056 0x20ac5268a750cea) (w 0x1a3a063c6b7018e 0x165c34587d90aea 0x1c9a33aca530d2a 0x31a347c3c9079a))) (q (q (w 0xf24337472784fa 0x29c4529c653147f 0x1e3c1f183a5073e 0x84446e4a759056) (w 0x236c0f9849b0cea 0x1084008800d137e 0x23761608a75081a 0x1e3c1f183a50069)) (q (w 0x18b4487801894eb 0x10845158011001a 0x9b446e8a75081a 0x20ac526825d0582) (w 0x9b40f548dd8502 0x13c1f183750ab2 0x7cc16983a50022 0x293453184970932))))) (q (q (q (q (w 0x31c39388dd1056 0x24bc31a44998d6e 0xf8c1d281f30cba 0x25fa497c82b0f1e) (w 0x29d61f480b50066 0x185c32e89650c69 0x124424e8a75074e 0x4230bc82b03e6)) (q (w 0x293430b865d8842 0xa0446e892f1056 0x1c9c06386b70932 0x16342b48a548933) (w 0x20ac06384990b0e 0x1d7c28587568933 0x1c9e1d389868c2f 0x237632983c90cc5))) (q (q (w 0x1012497c85312c5 0x1d520b7c1c902de 0x10163b5876914d6 0xf9c2b58225097d) (w 0x1dc402c498787c6 0x8941f44a558392 0x29ae25c84bd0ad6 0x29d624b84910a75)) (q (w 0x16c53a841f11b9 0x166c1ba801103e6 0x1c9c4c38a5514d6 0x126435b882b149a) (w 0x3a405b40c7818e 0x15fc3ba44998196 0xfaa2cdc7e30f7e 0x5424c83a50846)))) (q (q (q (w 0x5424c83ea8d6f 0x20ac0638029074a 0x1d041e487688933 0x20c643a883094ab) (w 0xf2439d4a6b94b2 0x15fc46f8a6e94eb 0x97420f855914b2 0x6ec0e4840d07da)) (q (w 0x19d40a78a5691bf 0x126c3ab86fd0b6e 0x1da45148455091a 0x97446f875f0eda) (w 0x202c3ab4675881a 0x21d453587650eea 0x125c24e849114b6 0x10341f6825d0cea))) (q (q (w 0x1adc24c80f10cba 0xa4531882b0582 0xffc063834b05a6 0x26343b146b7818e) (w 0x21cc1f5480b8ed2 0x166a439c05f01d2 0x724517459b94b2 0x3a4041805691bf)) (q (w 0x1ac4008408381da 0xd2c0148989002e 0x12641eb816f01e2 0x420b7c6b7018e) (w 0x7242ce449986ea 0x1ade20080508d63 0x22ea514c029018d 0x1e642ce4a2f8866)))))) (q (q (q (q (q (w 0x21ca52bc433145e 0x148c1bb487381e2 0xa0c1428011086a 0x108433a801094b7) (w 0x1464008467581e2 0x3c433a8a4b0ee2 0xd2c16982b70582 0xacc5318a5b018e)) (q (w 0x29ae0b78a29056a 0x237c2a783770021 0x27c43ff4a778346 0x15b447f8a77023e) (w 0x89411180510f02 0x29ac1f584010166 0xadc1d2825d0582 0xacc5318a5b0936))) (q (q (w 0x12340b78a29056a 0x1ffe063834b05a6 0x1ffe3ff83ff018d 0x4252dc173097d) (w 0x19d633a8283086a 0x150c3b288330eb5 0x1e343f186810cae 0x73452c8a6b88d6)) (q (w 0x128443a81290346 0x441bb84f70a62 0xfac11182250506 0x11c42ca4283874a) (w 0x157439044718f22 0x1dac3ae86fb0ec6 0x68c27b811f08e2 0x9b400881f1142e)))) (q (q (q (w 0x7c652c825d04fa 0x202a238c3c9149d 0x7c2405c75d08aa 0xfac1118225092a) (w 0x1f720f8c283074a 0x1d5c3b2876d0d12 0x7c443a88310b36 0x19d420080510506)) (q (w 0xfb412e82c114b2 0x298c3ff82b3056a 0x31c1a582d3060a 0x5bc51483a510e6) (w 0x1262063c0c707fe 0x1dc411283eb01e2 0xad41d284bf1496 0x5bc51480c7056e))) (q (q (w 0x5be1d2879e818f 0x31a0f8c42106ed 0x31e51482b702de 0x5be3a9850b0eb5) (w 0x5bc28084fb0ea1 0x160c419888282df 0xa0e00680b6844b 0x1c7224cc1e30ab1)) (q (w 0x1c8a33ac70b04c2 0x20ca3b8c71104c2 0x1d843b686950ee6 0x249c412820e8d2b) (w 0x148424c479f801a 0x1ffe08188068fbb 0x1daa03ec0eb00f9 0x5044ec40eb849a))))) (q (q (q (q (w 0x93610482070066 0x1f41f448738842 0x11a4019492787c6 0x285e1e0856d0132) (w 0x12fa514c0910065 0x12ea0b8c46902e2 0x1c7a53bc46902ee 0x29e638d87230356)) (q (w 0x6229dc05d0a75 0x272c4e0800f0cf6 0x2594515467b801a 0x344e589c1001e) (w 0x12e40e184be92cb 0x1ee03d80329383 0xf9a4aec32b12b9 0x1c6a53dc0ef01ce))) (q (q (w 0xca53ec70904c2 0xf2438b407f80fe 0x306060829694ff 0x2a0638182610e29) (w 0x2a0e1cf841f07c5 0x2a162ba82110fcd 0x2192543c3c90e09 0x20244324a898a02)) (q (w 0x27943e24a8b8f8a 0x10841d3824c93cb 0x29ec4ed83e707d2 0x20ac01480c70412) (w 0x81a53dc2d1009a 0x18f43434a8d828e 0x16c02b8964951f 0x108c222405b80b2)))) (q (q (q (w 0x2906520800e9523 0xf9a549c3c90e71 0x93254ac0b3084a 0x16c4be853503e2) (w 0xbfc53187271522 0x31c4158a95136e 0x26741034a9794f6 0x1daa4cec44507be)) (q (w 0x6cc2e647918f22 0x1c9c4ce89c29533 0x3c0a08a40933b 0x26741f1842111ba) (w 0x298c54a8a830e4e 0x267653d80c71056 0x1d7438e89a90ded 0x26ae4d582069387))) (q (q (w 0x26742b5887307c5 0x2a5454b849b1356 0x7cc063882b0e4e 0x21ce168804f14f6) (w 0x294a41fc83f0d25 0x1c9c45f897d12e2 0x29ec4158a951506 0x7ec1ef856c917f)) (q (w 0x5d4520822d044e 0x50e232800f0286 0x18b400c86410cc1 0x264c21081430c06) (w 0x125424682c10f22 0x18dc21088c08033 0x119445381151482 0x50e11f8227152a))))))))) (q (q (q (q (q (q (q (q (w 0x89c0a1805902fd 0x22fc5488019047e 0x31c4158727152a 0x13c53d89b714c6) (w 0x660f9887305a2 0x72a02cc7bf14d9 0x89c11f81a70282 0x14d40f8896502ea)) (q (w 0x24e454a805b12fa 0x213202dc727136e 0x124402d414189f2 0x13c00c8497093a) (w 0xb440f98a6305fe 0xa453d80c71056 0x16e265871c8033 0x22aa0a1c64b0959))) (q (q (w 0x1f1a0bac4c70f36 0x1da20d3c84b09f6 0x12620f8c75d107e 0x5bc2c941f38a4a) (w 0x1d8441f876c83f7 0xf7e080880685ff 0x18f43df8a6d0ee9 0x5bc2c9868b0d12)) (q (w 0x42301c87505fe 0xe94473895d1382 0x70c53080508c5b 0xdd42ac463782da) (w 0xf3450d436786ce 0x13dc2c986890f7e 0x7c417f83470ab2 0x18dc113822f048a)))) (q (q (q (w 0x128c210801103c2 0xbfe20680c70582 0x5b40c783670021 0xb2c0288245044e) (w 0x18b405880c705fe 0xe941f488e7056e 0x89a17fc019056a 0x19860088367031e)) (q (w 0x14842ac81b90911 0x5c330817e8eeb 0x19840db86368cc3 0x7ac1b34637844e) (w 0xd1c0f5c7750022 0x18dc1228243047e 0xacc06382ff091e 0xe941f480b111ce))) (q (q (w 0x6415a82b70c5a 0x89c0b6865c85ff 0xb2c3018051045e 0x103406382c1093e) (w 0xe941f480b111ce 0x6415a82b70c5a 0x914113460385fe 0x44063805102da)) (q (w 0x224c252462d8842 0xbfc301862d0596 0xfa405888e7018e 0xbfe00c82b5074a) (w 0xbfa0d1c1b90345 0x9242c642ff8846 0xfa405882ff00a2 0x180e00c82b5074a))))) (q (q (q (q (w 0x18b621089d50021 0x31c30182cb0946 0x6415a83a511ce 0x163412081ea8c6f) (w 0x239c1598637091e 0xe9417f8a63056e 0x64301804f056a 0x1294473862c83d7)) (q (w 0x180c1d282cb03d6 0x7ae0638019056a 0x108415081e30021 0x1a5c02682d28483) (w 0xe9415a83e9002a 0x285217fc01903d6 0x249c00b82ff0936 0x1a5c02588e711ae))) (q (q (w 0xad41d283e9002a 0x1ca17fc01903d6 0xc0c22740738842 0x31402682ff00e6) (w 0xfa40f580150d2e 0xf8c00c82b5074a 0x1ce00c82b5074a 0x1ca0f5c4550ebd)) (q (w 0x6dc14e40738aee 0x4217fc23f044e 0x2704181c421084a 0x6415b807307ae) (w 0xf6406381ae889f 0x1cc1a5840100a2 0x160c1178240835f 0x164c34487bf044a)))) (q (q (q (w 0x10942068a550d2a 0x13dc0d78423083e 0x31c16081dd0ab2 0x64181844f07da) (w 0x1004028843f087a 0x1cf200cc0730696 0x1a541e4873b121e 0x108c20f80191016)) (q (w 0x103403983ed0582 0xf343954019889e 0x1cc1ff8018835f 0x68e0df81a28033) (w 0xd2c0eec49705a5 0x1a22120c01900e6 0x1a5443a81fb0b36 0xc0c16989c10922))) (q (q (w 0xfb41608029056e 0x1cc1eb840d0696 0x1cc1ff82410032 0xb4a00cc0c71272) (w 0xcc1e140298922 0x148c2d14241806e 0x1cec1e4875c8607 0x5260d1814887af)) (q (w 0x6416688ff1139 0x68e039834b1312 0x89c0c88149040d 0x14400b80c7048a) (w 0xb4c24d82d10802 0x29a20a4c0730696 0x5242028a591062 0xfb41608a5b0346)))))) (q (q (q (q (q (w 0x1004028882b1312 0x11320a4c0730696 0x5240d1c0b701c6 0x20ac1f5801514c6) (w 0xb441d280190802 0x168a0a4c0730696 0xc0e18180110a4a 0x1a0444b88330ea1)) (q (w 0x11ac31c878d0f4e 0x16940ac84f7025a 0x9140948227031e 0x296443a805114aa) (w 0x2cc52d83030942 0xc144c483ed0582 0x14441583eb05a6 0xb340a48a2f0802))) (q (q (w 0xd2c16883a50032 0x10040d180c700e6 0x298c415801907d6 0xd2c16883a5002a) (w 0x734535414980e6 0x190c23b812d0396 0x1a542cd816f14a2 0xbfc29a8a5910ea)) (q (w 0x14d41bb801102da 0x1004059805114b6 0xfb406382c107d6 0x262441582cd0032) (w 0x77416883a514c6 0xd2c1698149093a 0x10040d1414980e6 0x298c415801907d6)))) (q (q (q (w 0xd2c16883a5002a 0x31c49c814900e6 0x19fa063c07307fe 0xf5c52c857f151e) (w 0x2954200805114b6 0xb4424683a5077a 0xb04415898905a6 0xb34063801907da)) (q (w 0x11320a4c0730696 0x5405b80e314c6 0xe9415a83eb0196 0x64039814914f6) (w 0xfaa00cc07307fe 0x32e1d280110166 0x64039834b0051 0x21043ae4019818e))) (q (q (w 0x146425c40298eaa 0xff435b40738656 0x5b628d89348293 0x22aa0d1c00d11b5) (w 0x52422441cb8f7e 0xad618983e283bb 0x40c22342cd87da 0xb3616684aa85a3)) (q (w 0xb4e52580f10345 0x165217fc4350f25 0x12d4115430382de 0x5ec46e430587ce) (w 0xfa41d2839f0456 0xf5e11584b50e4e 0xd8c32c86e11081 0x117423a43d9932e))))) (q (q (q (q (w 0x10fe1e4873c887b 0x1702227c2351441 0x1a3222ec3fb07f2 0x109443b44778c9e) (w 0xf34381449780be 0x166e5138208896b 0x29a2301ca270539 0x107c53a462d9422)) (q (w 0x1a2410b81ca8c6f 0x85e09682068397 0x258a32cc39113e1 0x1a24351865d85f2) (w 0xffc4bb46618c86 0x1ade1a680c68d2f 0xd8c1da82ad05b9 0x142c32e87b0855b))) (q (q (w 0xed62ba86690f66 0x1e741f685690569 0x1efc3258833135e 0x197633082b58fc6) (w 0x1986206850b0e46 0x1a8c0a7898f0c59 0xaac10c84ae8d47 0x9ac15682dd0bea)) (q (w 0x1542e786010c22 0x9ae1b1802f01c2 0xb7418d860d0c1d 0x6c43cb84cd0556) (w 0x6c61b183b304d6 0x9ae34983ad1065 0x19843f187bf0c5a 0x19240d842ad8422)))) (q (q (q (w 0x258c35186390f1a 0xab432186891082 0x21d417a83cf0cc2 0x1c8a0d8c2110a16) (w 0x53c31e898f0c5a 0x142c2c985b70d16 0x1974374414f8422 0x142c0a7840d0362)) (q (w 0x103446a8a7e829f 0x4b44dd8a7e8363 0x15c412981b10b6e 0x53e1da8211029e) (w 0xb541d988bb0de1 0x1bf415a86431082 0x1baa0d8c40d0a16 0x19a43d988650496))) (q (q (w 0x2a12125c5710a16 0x94c376824b11aa 0x6c620681b10ae2 0x30c1ae86c50551) (w 0x20dc3ce833b0316 0x18f40b5898f0d26 0x1a2432587bf0d16 0x26ec54240c38b26)) (q (w 0x1bf42b882530dda 0x1b843ec88410186 0x164c2db868b025a 0x53c34886d70362) (w 0x53e25183cf0a16 0x2a4a0d8c35f0551 0x7fa125c40d11aa 0x1f844db87890322))))))) (q (q (q (q (q (q (w 0x91c4c187c90162 0x15c4129825d14fa 0x15c41ff8914855b 0x1f8c3df826a856b) (w 0x9743668a9284d7 0x26a218dc6890b2e 0x165c38d868b0fb2 0x1d5c2b882ad04a6)) (q (w 0x1bd4125831b04d6 0x136c235414f829e 0xb7423c424b8592 0x1cea097c003025e) (w 0x1992129c3c911aa 0x267c4af426b8312 0x94e31b8252855b 0x31a18dc1911371))) (q (q (w 0x94a063c2c110aa 0x138c0a4414f829e 0xd8c20e4253888a 0x38444b8475005a) (w 0x19c432381b30b22 0xd7e22986690f66 0xb6017802d08f1 0x1f8c26d894113ad)) (q (w 0x268c2c1402f8f7e 0x16ec33587bf047a 0x34403143638ce6 0x8a40b980b50292) (w 0x1b6411782271142 0x19c12e8261052e 0xff41a8406380d2 0xda1dac4e1064e)))) (q (q (q (w 0x22ec17282e114ee 0x22343c08662806f 0x3fc22444af82e6 0x1c14257814900a2) (w 0x53423684c3006e 0x1d400082dd08f2 0x4bc1cc860b03f2 0x170c2e082350c1e)) (q (w 0xbd44cf82950522 0x114c01687fb0f7e 0x142000c7e311c6 0x4040ee403782e6) (w 0x138c48c407580a2 0x1c5a097c39100ea 0x16ec00081dd92b6 0x19ac33886470ce6))) (q (q (w 0x6206812f01aa 0x4bc000821103b9 0x13dc1e4841d01b2 0xf3c1af85950f9e) (w 0x6cc229802d081a 0x19a43d986710c8e 0xa52000c66b005e 0x18e034806700c6)) (q (w 0x4bc2a785190c05 0x18e03186db049e 0x18c10889f10db5 0xed400040678722) (w 0xcf423540018722 0x19ac3f1826a81ab 0x29a20eec6730b76 0x91450341f992b6))))) (q (q (q (q (w 0xd7e12e877104d7 0x4c60988513112d 0x7e220ec0fb0549 0x31c1da80670002) (w 0x19ac33987e30b76 0xe44229840d029e 0x256c23840018946 0x4063c65900cf)) (q (w 0x902000c40d0946 0xb94170809914ee 0x2661cf88bb077e 0xb8451386770499) (w 0x94c04c424185ca 0xe443f2809b1472 0x420687e70133 0x2a4a000c14f0946))) (q (q (w 0xed2126c40d0132 0x932129c4e10032 0x1a5c0a784a30002 0xab2000c4a3081a) (w 0x165c1af87bf005e 0x1fec33487b31002 0x114c016866b0fc6 0xa3433886470262)) (q (w 0x15d41c88253049b 0x238c1af81dc876b 0x1f8c1c88253076a 0x77614685750cd6) (w 0x18e1c8825300c5 0x13dc097809914fd 0xe4412987d5076b 0x128c000806303ba)))) (q (q (q (w 0x15d433985bb029e 0x934471835e80c7 0x1f8c33487b30b2e 0x7762ba828d0cd6) (w 0xa82126c3c90dbd 0x19bc0f189e9049e 0x13dc12e83c90e2e 0x19a43d987d50b2e)) (q (w 0x108412681dd0aea 0x4031841f084a 0x53c251839104a6 0x94c1da859280c7) (w 0x31c33487b30722 0x9cc127829e818f 0x29fc1e4866f0206 0x31c20f84250842))) (q (q (w 0xe4412980630422 0x18e000814f0946 0x1f9a063c3fb11e1 0x107c32c41dd92b6) (w 0x18e03181dc851b 0x7762b880070b1d 0x18a150c35708e9 0x9741354063856a)) (q (w 0x19a438487b30b2e 0x2a4a1abc9a90fae 0xa361ab871b051a 0xa341abc38d04a5) (w 0x128c00080630dea 0xf744be4001829e 0x1e044c8822b0ca6 0x236a031c14902e6)))))) (q (q (q (q (q (w 0x5ec0b6822b0166 0x261c329832b08d2 0x9ac031878f01a2 0xb0c2e84063848a) (w 0x7d418f85ab10ce 0x1ddc32f860d03ee 0x26439f841b072a 0xd94289863d0496)) (q (w 0x160c545867f0cf2 0x1b9436786ab079e 0x8d420684a708a6 0x44410e414f8e1e) (w 0x17c43bb80df043e 0x17f447185c70b86 0x1dcc4b740df8fc6 0x26439f411191c6))) (q (q (w 0x165428987770836 0x103437286cf0f9e 0x26448b421d84c2 0x1a24370813101be) (w 0xfe42e1821d0d16 0x98411a814f07f6 0x1b3c35580630e1e 0x103408884a70dca)) (q (w 0x194a06fc3570ed2 0x5e423484671322 0x109421081a305a6 0x94c122826b00c6) (w 0x9f40d140638722 0xb642e8426b84fe 0x7dc0fa85af0586 0xa3622983950c16)))) (q (q (q (w 0x11d2169c41f0131 0xa3418f835d0a22 0x16c430d82d30e7e 0x1a241fd86e10092) (w 0x23ac4f284db0d16 0x37c031870f13ce 0x1aac1e787210222 0x114c37d86e50d9e)) (q (w 0x68a031c4a70ed2 0x79c28c851b083a 0x94c1278075025e 0x146c24c40758722) (w 0x1d421284210346 0x85c44b40758722 0x128c03a806281bf 0x11d2031c0010eaa))) (q (q (w 0xab203ac51105b6 0x11a435c421784c6 0xa3616a802884a7 0x1d543ae850b0cb9) (w 0xa2156c769081a 0x1aac061859310a6 0x1d543ae850b0dca 0x1da40318029855a)) (q (w 0x18e15a8001079e 0x2c40a4824507ad 0x18c27188b309c2 0x43b483cf0052) (w 0x1ecc2e1821c8187 0x26640a7867907f2 0x1aac09787210222 0x1da4206870f0dca))))) (q (q (q (q (w 0xf7a05dc0bb0df6 0x1c3c4f387210292 0x138c45984e10176 0x153426187550946) (w 0x4061876900c6 0x41e787690052 0x15c4003858a8003 0x13ac27487890053)) (q (w 0x1a3a000c0630002 0x4031c49b12b6 0x1cc0b680ca8177 0x112a061c467065a) (w 0x2c40a48305019a 0x146c53b40cb9166 0x11a403980cd801e 0x4be2658a6680e7))) (q (q (w 0x1cc41e3895b0e7d 0x605d80010936 0xf9a05dc57112f1 0x8a20a7c3e31092) (w 0x264431a416d8382 0x30e0b980c3111a 0x1cd43ec849b11d1 0x1a542bf82c70cfe)) (q (w 0x8aa0e0c76d0d3a 0x146428d8a2b0166 0x52445980c302e6 0x7043b540c38802) (w 0x8761e687348383 0x1dac3ec88e90936 0x30c38942ad8002 0x1c941f681c10f8a)))) (q (q (q (w 0x22cc03940c38eda 0x228411580e90162 0x1e3c068863502f6 0xb4e1d68790856b) (w 0x70416980630ed5 0x19fc06182b50002 0x174a031c001055a 0xf243a140c385b2)) (q (w 0x1dac10e80990383 0x19fc38989990d3a 0x43b68725055a 0x1db2031c0630133) (w 0xe7c0e042b59286 0x1dac03980b307ca 0x1d84068878f0c6a 0x1ce3b6822f106e))) (q (q (w 0x1cc2a881a10195 0x8bc41b8761056a 0x19fc03180990eda 0x872031c001055a) (w 0x18c000876b0d2e 0xf24052874280c7 0x18e03180010ed6 0x1ce12781e71265)) (q (w 0x2661cc85270b4d 0x163415280fd0fc1 0x40758062814b 0x1cf40d587408003) (w 0xff41c5844480c7 0x1c8c54487108197 0x11a408e40d18eca 0x10144ad843e81d7)))))))) (q (q (q (q (q (q (q (w 0x101207ec0010356 0x3f600080fd03f2 0x3f4202895b1525 0x256c0e040fd8002) (w 0x420280fd023b 0x7e6094805081fb 0xab62b8840312f1 0xad604680ff116d)) (q (w 0xc2421f839b1525 0x14431c838b0f4e 0xb4e08f812908da 0x130c0ff8129141e) (w 0xb6e1ff85710b1e 0xbc6190832505e1 0x1a9c1d289270405 0xd4426182d30196))) (q (q (w 0xffc2b8830905e2 0xe2c12382b50076 0xb6c00386b7000e 0xec15a82ad10ea) (w 0x256c000849f0942 0x94442140cb81fa 0xb4e1ff80fc856b 0xd343d3828d0611)) (q (w 0x11b402886390716 0x1d54229811f0252 0x15c42c7888f03fe 0x1d8c3ae84c50076) (w 0x1b8432d889e851b 0x2194345868d0c7a 0xb4c14682470e1e 0x1c84156875d098a)))) (q (q (q (w 0x1d8c280845301fa 0x128401d80cb0eaa 0x15c415a8001093e 0x4743b5400181fa) (w 0x6a42a140018002 0x191c32d8505112e 0x3f6211859c8197 0xca08ec0010a2e)) (q (w 0x10cc2ce41a98126 0xab62198880851b 0xa244e542b594ae 0xb4e2ce85a10a4a) (w 0x1ff216dc2870b3d 0x1a3c15ac39f056a 0xe4454842f18002 0x19fc3ec8066860b))) (q (q (w 0xbfc1694067844a 0x126c18283ed00ce 0x474000842305e2 0x16742a68a6480cf) (w 0x4033842307fe 0x47614085a080cf 0x403382d38846 0xad432c868e80cf)) (q (w 0x19e00080670846 0xa2414382ff0345 0x19c00084230b42 0x38c062828280cf) (w 0xa0e0f2829a81c7 0xad6006800f1255 0x277426882350e3d 0x2662178c57f0b06))))) (q (q (q (q (w 0x1c603889bf056a 0xc1607280ed0145 0x64e3c2819304b5 0x276212dc8850f3d) (w 0xab41df879913f2 0xab62d081c9073e 0x53a190c59d0001 0x644f740c5818a)) (q (w 0x14b41b4837309da 0x28b414480708033 0x1c641085a10392 0x15020a7c2cd0afd) (w 0x3415a867b0062 0x2924144863d0cb6 0x19fc34081c9145a 0x10fc27b80710b42))) (q (q (w 0x128419082ad0032 0x660008067093e 0x29a2018c28d14d1 0x400c8031055a) (w 0xc622d86988033 0x14e2038c37313f1 0x7fa0e4c05f00ba 0xcec06a428d8252)) (q (w 0xab601983be81ab 0x12c41f380c90b15 0x161a15ac5870efa 0xf941f385690962) (w 0x1674296852f01c6 0x6400083ff0892 0xb3614385a481c7 0xc9639c84f90e79)))) (q (q (q (w 0xf8c1b789cd0b41 0xd461b783e68677 0xcee2ce83ff0675 0x168446b83511399) (w 0xcec2b483a71086 0xcee1ff859d0392 0xcea198c36f0661 0x19c000801901c6)) (q (w 0x74c28288608033 0xd4641d873e81c7 0xaa430d85e10249 0x1504018833506aa) (w 0x196c32781670f9a 0x7c40ba81d70c7a 0x8d4430867f0d02 0x13e422987691332))) (q (q (w 0x59e3ae84c50eaa 0x1d5437084f701bd 0x14bc29681a30512 0x13444cc867f0002) (w 0x19c38787630ed2 0x37e00c83210e42 0x39c104417587fe 0x68c0ba83e513e6)) (q (w 0xc84000852f0a5a 0x139c0b841758032 0x194c15a878907b6 0x5d42b483a5074e) (w 0x37e00c832101be 0x1c8406f833b02cd 0x1c3c3b18001079e 0x19c250814b0032)))))) (q (q (q (q (q (w 0x6441080008033 0x291c38940198aee 0x5bc27c876080cf 0x59e1a784f481bf) (w 0x1db20b8c05f0a75 0x15720bac7650a02 0x131442641f1898a 0xd0c05b83e4856b)) (q (w 0x444ef8331009a 0xc1a05bc569001a 0xc8616082d506f2 0xcc64e0877f097d) (w 0x13c21abc6890b29 0x684037435f868a 0x68619982a880df 0x1ad20d8c3330361))) (q (q (w 0x51c46642a988d2 0xe362148a3486e7 0x37a1ccc465108d 0x1ac30f40df88e6) (w 0x28ec445891480d7 0x14f406f43a58ae2 0xe9e4ea825a81bf 0x72a1dac23712f5)) (q (w 0xe4445e41cb898e 0xf6e13c89ce87af 0x28ca033c0670e21 0x134c04443dd850e) (w 0xa142d043df8a92 0x10f2201c437050b 0x2764438441d85b2 0x1fac1054433904a)))) (q (q (q (w 0x112604b8818887b 0x2722238c92f1081 0xf92239c30d056e 0xf0224cc3eb13c6) (w 0x8aa049c6a90126 0x4ec0af416d82da 0x1b320f0c1e1093f 0x173221ec097087a)) (q (w 0x12be35286c90dc6 0x136026804b09e9 0x1ce2148c0d90521 0x131c0d3406380c6) (w 0x19e03387088963 0x133611788a50b2d 0x1202274c45b0959 0xab2275c485038e))) (q (q (w 0x1652008c011001e 0x1154156c4ab08ee 0xe6223bc4fb098a 0x120a27ac36f06d6) (w 0x1cd20dfc1bf0386 0x14163b387611212 0x6e60de81b90905 0x6f61b883750901)) (q (w 0x3a1b8c85f0b25 0x14ac260400f85e6 0x149609f8a3085e7 0x121a21ac4350fd9) (w 0x132c3b44527827a 0xae424c45398eba 0xec0f042b986d6 0xae615c83ea86d7))))) (q (q (q (q (w 0x149a1f5c13f1405 0xb1c3984499892a 0x75c26485428a4f 0x14ee30985de8993) (w 0x6720bfc19102fd 0x22120c8c56708ca 0x11741da454d8512 0x340084237846e)) (q (w 0x3a415c87ac8023 0x21ea15cc39f01da 0x16433543b5886e 0x17cc31140598aea) (w 0x1ac43fe41db83b6 0x108c14385a0886f 0x1174201843288bb 0x1e5424b4403886a))) (q (q (w 0x27cc0748a4d0ad2 0x10ce21185a107fe 0x235c1f3879510ed 0x100c00680b71086) (w 0x3f422e8423086a 0x210a006c43307fe 0xf8c52285690446 0x16841ff80fd06de)) (q (w 0x117451f80b78846 0x18cc51f44038866 0x108c00684030676 0x2762006c43308ba) (w 0x343d68a8306de 0xffc2d084330f32 0x29a422e842301fa 0x1ff415c8a56801b)))) (q (q (q (w 0x21ba006c423001a 0x135c49f40fd80d6 0x53e211814e8807 0x19ba219ca570ff9) (w 0x125e22e83c9076a 0xe7c3fe82b90021 0xae622e8423092e 0x108c52280c50895)) (q (w 0x3161b4836f00be 0x1b84094815b0f05 0x225433f86f1039a 0x131c4558149089e) (w 0x167439e8325018a 0x3438b823505fe 0xb4c38284230032 0xae421a83c90e72))) (q (q (w 0x3653a84231042 0xae400680710b39 0x68a006c42305a6 0x3400cc45d076a) (w 0x4142f5818280e3 0x8ec53885470b82 0x22ac4cc814f00d6 0xfec1fc880309d2)) (q (w 0x190c32b864d0cfe 0xd4c47d856513c2 0x13e422d8395098e 0x107435d81a080d7) (w 0x1b84327803113ae 0x31633f86810c7a 0x10d421180b70675 0x7dc0fa80c4816f))))))) (q (q (q (q (q (q (w 0x1c84387806b1332 0xf3c39f8821023a 0x1b9436786ab0846 0x10d43aa84f906a6) (w 0x14f405b8769098e 0x10cc006875d00e2 0x1d8a035c07100be 0x1c4006806b05fe)) (q (w 0x1ae29782cc801b 0x1ac1e4854d0cdd 0x3b43f240718846 0xe7c3fe84370022) (w 0x274400680710846 0x274400c800d0846 0x362bb8423001a 0x22409285e10c45))) (q (q (w 0x6627d89808023 0x11ba038c407000d 0x2de08f833108a2 0x316093813702b9) (w 0x18c3a140338066 0x57c102829a80c7 0x4f40ef815e820b 0x93c1418050826f)) (q (w 0xc3c1868347027b 0x15c45b82e3011a 0x4e404780ed01ee 0x1fc202bc4950076) (w 0xb9c187836908e6 0x125409b805713b2 0x79408240578076 0x1ec165824f00a2)))) (q (q (q (w 0xce00b8032811f 0xb7c4ec81df093d 0xcc03d808f061a 0xec045808d013a) (w 0x23e08188b68067 0x7fa019c0950066 0x49c12880ed8ae2 0x10141e4806281ef)) (q (w 0x60068000820b 0xb2c51382df06fd 0x4a40ab80510536 0x15c407b81ff00f6) (w 0x10b41d340f784a2 0x15c08289f104ee 0x27407b849d0936 0xec019808f011a))) (q (q (w 0x2764139813c8067 0x27401983850716 0xce04a808f011a 0x1d8c3aa87830eb9) (w 0x207c04b803280af 0x161c124888a8067 0x109c3f5408f8b12 0x1b4410582090856)) (q (w 0x53417b409d8ad2 0x1e942a189b5030e 0x41615382dc81ef 0x4de2c584e71115) (w 0x269a09ec4930af1 0x6e412a414989a6 0x53e1638732829b 0x55e3a684cb0e8d))))) (q (q (q (q (w 0x27620adc69d0ed9 0x3bc1e04187940a 0x82a077c1bd09d6 0x4da0d0c9d9104a) (w 0x1df42c741378f0e 0x4de09b808e8347 0x6e62c380710b11 0x7361fc84cf0afd)) (q (w 0x22ba0efc4c50e59 0x10a421b424984ae 0x1cec0f886f084e7 0xa6e14481a08507) (w 0xa9e0d0842d13a1 0x165a15cc27b07b6 0x262a166c593036a 0xfac0d042d39226))) (q (q (w 0x278217bc2870512 0xd344fb42ff872e 0xade15b8017009e 0x248a0c7c18f03d9) (w 0xcdc437430d88c2 0xc9617386ac861f 0x68219bc9110789 0x1d3a19dc5210a3e)) (q (w 0x123c186434787e2 0xcfc25c430d827e 0xda627d8762867f 0x223c02881e51265) (w 0x7961288393069e 0x1f843dc80cf0149 0x28da052c25103d2 0x2940f284e509ce)))) (q (q (q (w 0x9c40d040a58ae2 0x14a429581a083cb 0x6f60de84ea84e3 0x13c2095c19f0255) (w 0x111405d85870692 0x13140b4437f9116 0xbb407783bc8727 0x2a2c38740ef88c6)) (q (w 0xed63b4876b0e42 0x99e28982670b29 0x1caa1edc17b0455 0xfae39787330356) (w 0x60a07bc4d501ed 0x13140d387a1105a 0x16bc2f78619063a 0xf44486807906ba))) (q (q (w 0x1824325865b1236 0x164c08786890d1a 0x14043fc8565005a 0x8437083970fe6) (w 0x60e22982c30592 0x69e02f80610515 0xd2211c27d12a1 0xcba1d1c3a30742)) (q (w 0xe7c25d84c1068a 0x230a197c56b0742 0xdbc25f43458a52 0x10d62b584338976) (w 0xa8628182a10a81 0x10de28c851b0341 0x284c4e380911431 0x24609f848f1126)))))) (q (q (q (q (q (w 0x27da217c42f0341 0x7b2228c017057a 0x117614f82a50376 0x682217c42d085d) (w 0x2a0447e446f885a 0x11ba239c72f0e5a 0x28f213dc82104f6 0x1bc0ca446f83c6)) (q (w 0x132c37b4195869e 0x78c13c82a28927 0x9ee1ee827a84f3 0x28cc24bc42f0b41) (w 0x1c641308706893b 0x12741ee829a893f 0x10dc2ac43dd8c66 0x133e18b8a0a893b))) (q (q (w 0x682269c09b0785 0xcba273c52d0a5e 0x24c2197c3a302ee 0x1b226cc4d90476) (w 0xcec24344e985da 0x6f41028a1c890f 0x6f650f8275090a 0x802242c4910af1)) (q (w 0xfc44f2449184b2 0xdd40e344eb8822 0x81c2d0859f110e 0x25c04e44f184ee) (w 0x82c08c897e813b 0x94405288ae8233 0x33c0cd8050814b 0xd3e1a7829f053a)))) (q (q (q (w 0x157c2bf83ab08d5 0x133612e84cc8757 0x74648581d10f8d 0x16842cf852f085d) (w 0x274c14482a68a33 0xa1614281a0854f 0x2e2009c0130171 0x20401a4015802a)) (q (w 0x2d605a80348103 0xd2045c08b0069 0xe840774035815e 0x2e61d18336815f) (w 0x3da077c4530541 0x119403d4047808e 0xa9c28c407b88c6 0x1424131859481ef))) (q (q (w 0xa9e13288448543 0x165219bc02f1531 0x7342e082170a1a 0x4ec48841cd933e) (w 0x4ee1d189bb0da2 0xe8626a81231191 0x6b61b281ad0b95 0x167c2ce8287085d)) (q (w 0x135608182a286cb 0x2072286c4190f95 0x5361c8814d0676 0x26c228cc40d0899) (w 0x271c103451b882e 0x2004288894e8a43 0x27c40f9842e8a5b 0x1fc07380148a5f))))) (q (q (q (q (w 0x1fc073801280ff 0x12341c3855280ff 0xe1e21785a281cf 0xa7408081e700a1) (w 0x14e2080c24f053e 0x151e108829d8aee 0x153624984cb0e3a 0x153437e85470e45)) (q (w 0x1ccc52e85388a8f 0xe42a388510aee 0x153e1e585388a9b 0x168c13c844103e5) (w 0xe1a0f9c1c71396 0x81c0f980610a46 0x151c2618277110e 0xf2429c41f394b2))) (q (q (w 0xe1e3a082798aee 0x39c5214441812e 0x2054096840d06ea 0x130c22083871376) (w 0x7ce0f9854d14b2 0x11ba1baca270d99 0x166c04a89cb0206 0x7ce52c854703e6)) (q (w 0x1cea1c3c4cb0e59 0xcdc3a844418996 0x153626584dd0dc6 0x9e60f982790881) (w 0x15541b388150945 0xe0c45a855286cf 0x15a440d80510946 0xa640fe81ff011a)))) (q (q (q (w 0xdd404b836703ce 0x26ec36689590226 0x151c52c84c304f2 0xe8c1e042798aee) (w 0x289c073812e86cf 0x151c443833b0986 0x9e40f985770a72 0xf2c1c340e794b2)) (q (w 0x5145148463064a 0x2a3410384410342 0xcec07386cd0412 0x15dc29c8279110e) (w 0x39e52c854703e6 0x7ce26584dd095d 0x9e62b5876f0745 0xbbc04d800f0351))) (q (q (w 0x13a40d4400f85da 0x132c3a843758676 0xba43d483668707 0xdd21e0c67d091a) (w 0xba43d483c10136 0x11021bac67d091a 0x14e41ba83c18792 0xdd61c384850af6)) (q (w 0xf2e2bd85390796 0x121604a80f90145 0xdd409e82f50072 0x4f633e83cb0676) (w 0x110404d847f0415 0xf2e33e833b027a 0x4f4220842b09a5 0x4f61e5867d0676)))))))))) (q (q (q (q (w 0x25c09e839906cd 0x109c21581a08677 0x814231848886cf 0x82a102c3990352) (w 0xeee19d81470776 0x3c1e5c56b077d 0xa440f9400f8906 0x8943e7857d067a)) (q (w 0xd8c3df87b30b76 0x15d433586690ce6 0xcf62bd80e700b6 0x123c19e848b0a71) (w 0x3c19ec67d0af6 0xa1c13e815b0776 0x19f42bd81a5028e 0xcec50f825d027a))) (q (q (w 0x4f41e58482801f 0x3c0d080f10136 0x271209ec33b05de 0x3c409e81450746) (w 0xcec177800f0342 0x8942be828e827b 0x19ac33987bf0b76 0x39c19e8575039e)) (q (w 0x122c24785390926 0xa2413f815b027a 0x287c02d800f0342 0xbbc33e857b04ba) (w 0xe8c3de400f8676 0x4f6007809b1122 0xcec09e83730419 0x15dc2a7400f801e)))) (q (q (q (w 0x3c220857b06ea 0xc7436488d2801f 0xf4c15783610952 0xfdc42c80bd07aa) (w 0x39c2ba403f807e 0x21fc217859c817b 0x19f432c812e827b 0x73e20f83c0834b)) (q (w 0x22640f980e7007d 0xf4427b80dd06c2 0x164c2cb82cd1236 0x19f42bd87b30bee) (w 0xfe1cb83f109b6 0x15d411787b901cd 0xfc33c866912a6 0x4bc1c8852f02b6))) (q (q (w 0x130c2bd81cf02ae 0x69420681030cfa 0x4be0078382807f 0x4bc01688110a99) (w 0xa72016c00f10ea 0xa4201fc57b007e 0xf3429c41a584ca 0x27120e7c57b0aee)) (q (w 0x28a405041f38856 0xf5c18882b30116 0x28601d80c50722 0x3160e783870cfa) (w 0x19f42bd80bd0936 0x5ec1cf070e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136355080093915),(2,14942159955973048942596),(3,16980213949),(4,17114521793),(5,14429962399),(6,2089179),(7,128658363621485),(8,200569863221943472371527884834),(9,981874339568910491),(10,981891931754954907),(12,1630372891680661578),(14,102768877684348417780973586),(17,127006546550953),(18,188186834760201105790816354310),(19,1071985919434211494),(20,16980345036),(21,17717329929),(22,69293758047193129788028628105863348252),(23,229256563843149),(24,13355951675504417628234),(25,13490462889),(26,873801142919995547),(27,1058458075168858268),(28,13423149193),(30,131954281685163),(31,128655813484653),(35,61151708623732728287013357033615392772),(36,15089778950057228369924),(38,138554573168797),(40,13691617436),(42,14942214005766452543494),(43,108208011521562439939194918),(44,8855491066420986871864),(45,1053947874310463552),(49,9372081028507381710934),(51,9372081028507381481530),(53,140203504943279),(54,1071984270166769859),(55,15906611389),(56,16980353213),(57,132504842936493),(58,13208440770560141221967),(61,127008827957397),(62,122608030015637),(63,119857237680279),(64,116011497177243),(65,7748506314299954946196),(68,1513254010252525640),(69,13020446869),(71,139104597409979),(72,16175128745),(73,968389381894717602),(76,1022656044101540738214270124036),(78,2007255),(80,132506722050217),(82,16980123817),(84,15121510078609214046209153087049875460),(85,1148547113099706558),(87,127558852731075),(90,986394983572717723),(91,107603105867361763047284804),(92,7932991760090046677142),(93,16980467932),(94,1693482111141355629),(95,11806208975238511067165),(96,96717496956335008839499805),(97,1032473126219815922666714988611),(98,1053969867495940205),(99,208915598368797),(101,1914091971288031279),(102,8892393622246505341086),(104,945862361195968200433082531943),(105,1697926885889548347),(106,195719647174733),(108,210015244001311),(111,1144042955796766823),(113,4612194981814492168239),(115,1135035760232996921),(117,1058439382061842595),(118,16980082852),(119,13578415989046484197455),(122,158331889238044),(123,2089195),(126,63145794036036813738244070229735186436),(128,132504842936510),(130,12027664488512367419461),(134,1342104577746755623),(136,563006582632587305),(140,126459072282774),(141,71939794188730202393526444),(142,17114579131),(146,1315075283132653602),(149,130303403532450),(151,128651249950822),(152,1612358492499599401),(153,1324083581899038754),(154,1324114368627269666),(155,139104597401787),(156,1044962118485696648),(157,14429790370),(158,140203907727547),(160,111225344855154132972478505),(161,15385080012813586153514),(164,14315182367881767813124),(166,8892375605650315092126),(167,138551887888453),(171,1135035763588440154),(173,1144052859521712237),(179,1135039063399309484),(180,4464621033075992297528),(181,4686036005155968368732),(182,103366643802266),(183,1080992568865448047),(184,1144046262788341919),(186,9372081028500267327591),(187,1058459173606678686),(191,1053937981793280162),(193,1042383900642491039044558610501),(194,1342130966160039973),(195,72846303932862655343345815),(196,11806407135271785529389),(199,1080961229026320552),(200,127008828096660),(201,623993719557086362710129983644),(202,1067474620675244219),(206,134151694205076),(208,13825851550),(209,9335151508813493272732),(210,115464222261397151128420383),(211,1144028117692047546),(212,118210520432791),(213,69827377897575),(214,117572131562575955409108998),(215,126457259958374),(216,1486240109874995269),(217,1720571878760570927),(220,16980541676),(222,70126220951342273325965503),(223,1044962122311000235),(224,139652339056761),(227,131405465313438),(228,1080995317913796767),(229,948299853193923863182257569851),(230,4259959583221098845726527319458832380598468612),(231,128651249950793),(232,38387564232380471254048809),(234,13577366650333440614441),(237,12433393762997511749672),(238,139104060408012),(239,1053952271551668296),(240,1085495065290547336),(242,927847638929727662),(245,138554169589859),(246,1080961229026328744),(247,1080969476504428716),(248,4685981960308353646633),(249,14430126239),(252,112161528783004),(253,14094393464882962882654),(258,8781690628810458259607),(267,517250301749753892078388006708163721084932),(270,139651399532665),(283,117279824591127128993562628),(288,968384434159493278),(290,13691756731),(292,16980476077),(293,195721459155021),(294,14362288145),(295,13691789501),(297,1071985916682657955),(298,8892375605649106927791),(301,13825982638),(307,1720444883556589615),(309,1117005970104868984),(312,131407411994782),(313,17114521775),(316,8560329699926816112809),(317,17114734785),(321,579420622115585379360901177406),(322,1148539964596117678),(326,134153036472489),(333,140201558532270),(334,138554169557101),(336,1720444884227727407),(339,1720444882482896927),(340,8892402629444485013660),(342,38387453542908282603651134),(344,128451984265228652957433923),(346,13577312605488443564073),(347,8670893063630996660410),(348,17114685633),(354,1085496718383702214),(358,210015244501039),(359,1035941177416278210),(360,122060556337345),(361,37782916783066031587999818),(363,495455339551580233),(365,17114710191),(366,12027664488512367419458),(376,14020606465495427686492),(377,8671010170415783207082),(379,9408884439712504733865),(380,516135),(381,14462675240287337824262),(383,4612172461069388439602),(385,14094393464882962882622),(386,12819095688),(390,132506923622569),(391,111225344855146434646253609),(397,11476992165),(400,1044945619904946245),(402,8892402627248079364297),(407,8781708643209840279710),(408,8707921672961711882405),(411,38094646352575030115476774174121510233378448785412),(415,8781713157805590585549),(418,8671010170416655884454),(419,1144034160576274525),(423,1067474620675244220),(424,15533275520426828382258),(427,228706942304318),(431,1080994218401947820),(433,13909408017268712341533),(434,2089198),(435,14967038126),(436,9150665994297548857451),(437,1085495067035426985),(440,4686036005155095937084),(441,1040449724778602654),(446,131404995748027),(447,1139544862251270316),(451,1053952272356974664),(454,2089175),(457,4464621033075925188664),(460,130857387475107),(461,1612398076529352807),(464,1603343594650181673),(465,14430134434),(466,2072817),(467,13825982633),(468,119861130453155),(469,1711563579860025427),(474,628949711434058755237789679708),(492,38387564223372725196677199),(493,1058449279075770522),(494,2089201),(495,911225422852347127722418962480),(501,9298240003517442941000),(506,7646782895129759473395760938139652),(513,208915598811213),(514,9372081032906099441784),(526,1612349146651091011),(529,129205167055002),(535,17114587310),(537,1062978719843999914),(538,1062978718837366954),(539,132507192090782),(542,14430093470),(543,131955757621360),(544,1053959968938369110),(548,14429790371),(551,37783101322573157069447209),(552,71335294344907292147138732),(558,8855306453474304393376),(559,1612349146650714147),(567,132504104591520),(568,572015983460925502),(569,945858734197184459760557088840),(571,572019282264277054),(573,69823657405496895991144598),(578,1302664),(579,8892375605648435757214),(584,139104596762772),(587,17114316974),(588,8781690621113876734121),(590,8892393622246639665310),(591,8043645209528924586047),(600,4686036006805235810352),(602,109963646017594),(612,13577312605488443564077),(614,7047507486313999597662),(615,17780270328602092265278209970992627716),(618,12953567408),(620,38388006967746290788991021),(627,140203773485214),(628,1071984270166909123),(629,4686035994709265489979),(630,138554573168874),(631,8781708649255744790698),(632,2089153),(633,130307833176236),(634,127007486206115),(642,13135225826743653302398),(646,1720444884227907663),(647,140203706269883),(652,13959954527),(653,1720444882751332383),(656,127558852821158),(658,127558852821161),(659,136352864600133),(662,14094924830806597451855),(665,140203236245679),(666,1144046262788374758),(667,112161730027669),(668,1135043461243666541),(669,2679077),(690,231453774987314),(695,1720444882751512638),(699,249),(716,38387453497865138430525490),(717,13826007190),(723,14351864145614343290884),(724,1603350194404778057),(725,14499438098204019703812),(726,1769969080590188548),(727,14647012050793696116740),(729,15089787958356128956422),(730,4612194985665668808784),(731,572015983461122086),(732,1607854893543809086),(733,3547457),(734,140200350539946),(735,3252489),(736,14315015698961427202052),(737,14499483139698522718212),(738,14794640053176776130566),(739,14942204997467551956996),(740,1787960941326123026),(741,14351918195407746891782),(743,14610172612439680614406),(746,235235811468354868127023104006),(753,3186983),(754,3252519),(756,3481897),(758,3219755),(762,233103042428978),(763,3383643),(765,3383611),(771,195720318378020),(772,3416411),(773,229254751731762),(774,3219787),(776,3252551),(778,3187019),(779,9298212981914779746415),(786,3416405),(787,3449173),(788,3449175),(789,1098981674715512994),(797,544994935116857380),(798,3449189),(799,495455339551440964),(800,4685981960308554997801),(802,197370860912702),(803,3481959),(804,3383659),(805,3416427),(807,3481963),(810,209464213651524),(812,132506050961601),(813,3481969),(815,227055728476210),(818,1603340847884378153),(819,1071985919098699949),(822,563016481458847800),(826,8633941019887630368831),(830,131957099831405),(834,14765654209),(835,195720318378052),(839,14362935417),(841,1603407919570575428),(862,37726237701609613682603340368872850858710633857028),(864,21103076649220553042591711637287256068),(867,13577312605486631624745),(869,732949363068074816991870132232),(870,1761470),(872,14899929298),(873,1720444882952609823),(874,4686017981958547030057),(880,3449191),(883,89464679908407982143356936),(952,9298023806541174374463),(955,14462598659850004201478),(956,1582191371073917402547305542893572),(957,1040453574143393993),(958,139104127639708),(961,1612350796187099174),(962,8781708649255677542556),(963,1139541013624758459),(965,134156191064274),(966,3481957),(971,1630363545428901930),(972,131404995747998),(976,1630365194897940522),(977,1071985917487964323),(978,195720318345252),(979,3383655),(980,127558852591779),(981,195719982514212),(983,3088753),(984,544996034964029478),(985,3383679),(986,3137913),(987,207266465562686),(989,132506050961568),(991,3416445),(992,8523395679382683541654),(993,140203907670206),(994,1711436584052072507),(998,1603350194404778020),(999,210015244378174),(1000,4612231013360290193464),(1001,896282853212880934),(1002,572023680512278584),(1004,3449209),(1005,1040453574143320214),(1006,8892393620047616549039),(1007,4686017992406457630776),(1009,3416421),(1011,117659019452456),(1012,1612398075388420194),(1013,113262516822174),(1014,140203236507855),(1015,140200350539930),(1016,1071984270166999209),(1017,1612358493171146790),(1018,23892639749),(1019,196819964190790),(1020,1612358493171146822),(1023,132505916743873),(1026,1711436585461358651),(1027,132505916743840),(1028,3137917),(1030,27918278712),(1031,14362288133),(1033,15503483030),(1034,999917328669417622),(1035,118211393167510),(1041,1139544861915447452),(1043,9298154426878924521628),(1044,1044962118955507848),(1045,1663173),(1046,470968576149796767899684002923542193684484),(1047,196271215050844),(1050,195720653922372),(1052,23891632205),(1054,18776927656597554358921924727409786884),(1056,1612358492768493638),(1061,1720444884228071518),(1062,13577312605488510672937),(1063,208919893876828),(1064,14429986952),(1067,1612350796187099206),(1068,563016480049299512),(1069,563016481123303480),(1070,4686036005156035239995),(1072,563012083210747952),(1073,1711436585461702748),(1074,1720444884026400827),(1075,2089303612203088261587729672962052),(1076,140203907670231),(1077,851249057170686008),(1078,96718234826099056733134880),(1079,13577312604387119996969),(1082,15705358435),(1084,17114710203),(1086,140203907539151),(1087,140203907309743),(1089,8633941019887496151101),(1090,1556639),(1091,1581215),(1092,9371950397727291424942),(1093,16980353196),(1095,131957302050973),(1096,127006345027734),(1097,15503704233),(1099,196819964190758),(1100,1085498365570457769),(1101,1630397080936497259),(1104,1058450378654703779),(1105,1720444883825385566),(1108,4686036006805235810396),(1110,71939609662749818444439754),(1111,16980476092),(1112,1139539911093215405),(1113,132507057873052),(1116,8560329699926614810820),(1122,128657222557782),(1123,8855491103255029473344),(1124,195720318099492),(1125,136355146301539),(1127,127008023134409),(1128,102266125508775),(1132,9150639029325103300719),(1135,1085497266528575663),(1136,208915598368813),(1137,1603350193733214249),(1138,1071983720075411631),(1141,1720444882952659003),(1142,1053947873505157184),(1143,1711436585461358637),(1145,139102986395757),(1146,138551887888505),(1147,109964048670784),(1148,209463542431794),(1149,1878059875398467634),(1150,1720444884228071486),(1152,14899970241),(1153,131954818097264),(1154,136352864600151),(1155,118210923339944),(1156,195720653922377),(1157,1720444884227678255),(1159,572019282264440900),(1164,8892402629995650359469),(1165,1558297154291458074),(1166,12953223304),(1167,1135033564565127261),(1168,1053959968133062742),(1170,1720444883556851791),(1172,1720444884026613847),(1174,170849024859902946555495235588),(1177,12953551024),(1179,106114617516182),(1181,1080995314088116392),(1182,106115624296618),(1186,1630372891680661546),(1187,16712081609),(1188,7748194932568920649095976520384518),(1189,14899871903),(1190,71335294362929935181734050),(1194,17114710223),(1195,106115624304816),(1196,1035932928931324066),(1200,8892402629997261094961),(1201,1720444883825385534),(1203,140202162307231),(1204,1720444882751307807),(1205,1711436583984963613),(1206,14093884491596361850967),(1207,208915598417965),(1208,1062978720179380399),(1209,544997684500004920),(1210,23891640325),(1211,132506051117257),(1216,1630365194897940554),(1217,139100973129898),(1218,1819479540909793314),(1221,208915598770267),(1222,563012082405703748),(1223,195721459228708),(1226,14093884491596361637947),(1228,1711436585125814331),(1229,208915598811227),(1231,208915598417949),(1232,837759151493054619),(1234,126457461932231),(1236,206716306726953),(1238,16376102949),(1241,4686036005154961473596),(1243,139104060407995),(1245,1761446),(1246,17114341542),(1249,13873068564792917426282),(1251,1044962122311131302),(1258,12752117929),(1259,195720318345284),(1261,102265051635863),(1266,4686035996358868475963),(1267,4686036004055584088123),(1269,864788446912536744),(1270,106663500832919),(1271,936859236700815529),(1272,14899871937),(1274,140203236507823),(1275,71335294344902343740719266),(1277,9335124487216131555484),(1278,16376103069),(1279,1148531167429116054),(1280,9408879927314972172446),(1284,7896071247043240837177),(1286,8855473100951147896918),(1288,14430052545),(1289,15503532182),(1290,846771299221258388),(1291,9003069572094287724738),(1297,72846562326909969168187560),(1298,1076489519061254295),(1299,13826007231),(1300,13020446871),(1317,1062978719843868847),(1319,13872915419314231648342),(1324,138554573144173),(1327,1135019818925662394),(1331,128656283213930),(1332,138552827412601),(1335,139654621479038),(1337,14698569890),(1338,128657222738026),(1339,8781713157804248031390),(1340,9298240003516906070080),(1342,8486367067297953923135),(1343,117660630065216),(1347,117660227412026),(1350,15503704239),(1353,126458199482470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475983,get4 s2475983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc01f899f00b5 0x2582106c0bd0cd6 0x3642ca829509ee 0x834296802d04ca) (w 0x130c2bd80c501ce 0x16c097800f10ea 0x19c4323866b007e 0x19cc2dd86690f66)) (q (w 0xe1c33e8391017a 0x25ac01640c5839e 0x429681570a36 0x1efc32387b3018a) (w 0x2f433586710cd2 0x4bc00788750af6 0x601f805b0ae6 0x73c1c383911295))) (q (q (w 0x9cc43e81a10cfa 0x19f41e484410852 0x62bd800102b6 0x73c1c389470cf9) (w 0x62bd80010a72 0x4ea016c533092d 0xfc44c6403f8892 0x1d944a2875e80b7)) (q (w 0x3162178284817b 0x4be0df89eb0aad 0x173a09dc4950fe1 0xb6a0abc40f0826) (w 0xa7c0cc81ed1276 0x56e13b810309aa 0x1a1a0ccc4951051 0x5d43ab41bf858e)))) (q (q (q (w 0x37e06f875882eb 0x2161d780851239 0x73e3a484fb0e8d 0x6820f6c2f71125) (w 0x836113827f04fa 0x12ea036c4f700d9 0x21b4378412f825e 0x9ce1f88746844b)) (q (w 0x1a2a13bc8091315 0x16b20c1c90f0306 0xa164c683af00ee 0xa1419982c30639) (w 0x141c06e87770c1a 0x189c2c98597059a 0x15fc33c87b30cfe 0x92a06ec3d309a2))) (q (q (w 0x1912142c4db105e 0x4c6098851304c6 0x96a144c3a303e5 0xa240d0425b951a) (w 0x25c1078891028e 0x83e0fa865e828f 0x8d442c428988b2 0x26ec4ac86cc8523)) (q (w 0xace1d188ce855f 0x24cc151806f11bd 0x21620f1c1e30206 0x1aac3bc42c787ee) (w 0x145c1b242db8d9e 0xcce1e4873685ef 0x127219dc57714dd 0x1b7a19ec0fb0886))))) (q (q (q (q (w 0x26c51243619376 0xe0e000885a86eb 0x54c09683c906c1 0x1942ba86710bd2) (w 0x284436e406580d2 0x1b6c1e483cd0dbe 0x1b92032c0650422 0x19603280698aee)) (q (w 0x44e15781131375 0x19436b803f0499 0x21fc29180c480cb 0x19403440c5827a) (w 0x1a602f820c80cb 0x142c23882ab0559 0x271c03d8200827b 0x1ee09f88931426))) (q (q (w 0x123412a81bb0f85 0xf242bb86ce82a7 0x1e140bd81928377 0x6ec21e86c28327) (w 0x113418083c2849b 0x93407c842b0146 0x6ec3618097102e 0x6ec1e686be8377)) (q (w 0x56a0ddc5770d9e 0x9e43bd415b84f6 0x2802126c2e9092a 0x1f6c4fa83a30136) (w 0x53212ac4290ef6 0x78c1b34279910e 0x11720f1c39113e2 0x37213dc2a50336)))) (q (q (q (w 0x19e43d985f71096 0xe5c26882d30afe 0x37603281bb07e2 0x63a155c3f10cd9) (w 0x22c50a418f836e 0x117413d8248836f 0x78c403424984a2 0x3c42d41e38206)) (q (w 0x1bd40d586f8801f 0x6ec032882c84a3 0xd8603285c084f7 0x1221c3c0650b85) (w 0x1942e3404980ca 0x6ec03280548777 0x6ec03285c480ab 0x6ec03285b28783))) (q (q (w 0x1940dd85ca8797 0x6ec03285ce87ab 0x6ec032877687af 0x104e0dd85a6881f) (w 0x16aa21ec1bb0b5d 0x6ec00244418376 0x1940dd86c0800b 0x117603288668887)) (q (w 0x9217dc1bb05f5 0x1af2012c1bb00ca 0xfd223fc1bb00ca 0x2a21fac0650376) (w 0x85a054c1bb00ca 0x175210bc1bb00ca 0x262244c0650376 0x19441e40998376)))))) (q (q (q (q (q (w 0x19411b448b8376 0x6ec032892c846f 0x5260328148891f 0x732023c065008d) (w 0xcda0e6c1bb00ca 0x6b219bc0650376 0x133a0d6c0650376 0x2522249c0650376)) (q (w 0x55a24bc1bb00ca 0xb6a0abc1bb00ca 0xf541b0406580ca 0xb6e20983608377) (w 0x1d72251c43d07ad 0x1ec43ac436986d2 0x42bf44a98ed6 0x32411189a0895f))) (q (q (w 0xfc39d422381d2 0x15dc1b444cb8792 0x11d41ae803086d3 0x1a2c34486e10c96) (w 0x116c28083d90b26 0x133e23484be87b3 0x1c5a14dc2870535 0x14a426042838506)) (q (w 0xc6c26044d388c2 0x5940b184928983 0x6b60d683608a27 0x1c605d80711045) (w 0x74217dc38705f5 0x11a40c941d18a12 0x14740a98a228327 0x126c0504517891a)))) (q (q (q (w 0x5740cb815e8143 0x65e514820a82bf 0x148e3b089730ecd 0x1fa297c29b0b41) (w 0xf042ed40c98192 0xb3420743c181ea 0x58c16d42cd8a36 0x7d416dc319062a)) (q (w 0x192432f84ab095a 0x14e648584968a67 0x3722a3c0990c39 0x9dc2b7454d8822) (w 0x13660eb84d884ef 0x1194231808b0321 0x146c49283d48323 0xe2451381008a9f))) (q (q (w 0x11241d14389871e 0xc541f783d0871f 0x2bc1d18092862b 0x2be174848d0f52) (w 0x40c11f826d053d 0xf5411d836087df 0x14fe29f835b0b02 0xfc434f83cd01f9)) (q (w 0x21bc1ad866b0f7e 0x764147857d109a 0x19c432d86730b76 0x1cda1adc2110aea) (w 0xf2413980ab0852 0x141c27e891f068e 0xd82055c57b0a06 0xfc405583d511de))))) (q (q (q (q (w 0x8442ba866b0f7e 0x552055c1b504ba 0xc3a00dc01b003e 0x16a4365401f89ae) (w 0x17a433587e303b2 0xbf410885750ce2 0x21bc07e83610bc6 0x35c14b857d0476)) (q (w 0x19ac3df80ab00a6 0x17a400d86730b76 0x19c432d801f03b2 0x14e0da82110aea) (w 0x3d2055c23d0181 0x15f42ec829701ae 0x14c0ea884d070e 0x196c00f85e90036))) (q (q (w 0x19cc2dd80ab0ce2 0xd6c10881d90aea 0xa3c06b82968037 0x5c41b781c6803f) (w 0x2162029c4bf0976 0x15dc3a582110036 0xfc19940ab846a 0x1bca060c5770e96)) (q (w 0x15dc3a58211007e 0x15dc1e4874a81af 0xd9c36840f58e6e 0x112404b83a3126e) (w 0x114c296833681fb 0x1c6406b833282ab 0x1ca206bc5770e96 0xf241e687371422)))) (q (q (q (w 0x8da0b8c5770e96 0x35a0dac90b07aa 0x81405c40d782e2 0x136c1c341c78732) (w 0x79613781e483ab 0x255a102c349067d 0x8e0118227031e 0x63e2bb83cd0e95)) (q (w 0x1bca11bc25d11f9 0x10bc3a780c10daa 0x5c438c85770e96 0x26ea139c25d081a) (w 0x184078843b038a 0x1b34139828704e6 0x834064822c81e3 0x1d2c07883328193))) (q (q (w 0xe4428b40f18aee 0x9ce3f6852e845b 0x1d1203dc24700f5 0x2bc09683c30fa6) (w 0x1cdc39489bb012e 0x3c43a583c9079a 0x35e06b85770e92 0x10f214bc38f0da1)) (q (w 0xa2430583d703ee 0x63e0c7872885fb 0x4a4236888b11e5 0x5cc4454129823e) (w 0x130c26289b70e8e 0x36414a430f81ae 0x1d3c24f85390667 0x1ecc0ec80f50762))))))) (q (q (q (q (q (q (w 0x15d433985bb0cd2 0x5c438c821101ae 0xcfe38385770e96 0x1d1c3a284c50281) (w 0x196c07880f704e6 0x84406b85750ce2 0x5c438c80c10de6 0x285a139c5770e96)) (q (w 0x10d40348409002a 0x26dc3a3820d0456 0xb5426184c5061e 0x3d428087f9109a) (w 0x15d433886470cb6 0x5c438c821101ae 0x1d3c2b885770e96 0x1bcc139833f048e))) (q (q (w 0xd1410640158182 0x1e2c1d1814502f6 0x73c15a420d88c2 0x543a2820d0e8e) (w 0x19c432d80f50a7a 0x1c6410880d70aea 0x15c42bb874b02e2 0x9cc19f82470e9e)) (q (w 0x1b1a00ac0c10de6 0x16542c982a105f6 0x13642808403133e 0x19c432d866b0f7e) (w 0x8442ba86690f66 0x228425b894c839f 0x21ac14085bd0966 0x1d3c28784e712ce)))) (q (q (q (w 0x3c434f8745039e 0x1d1c055870701ea 0x19ac3df801b10c6 0x1c6437982110aea) (w 0x15dc3a580d702e2 0x836427820c839f 0x8342b4877b031d 0x1c1c4318747039e)) (q (w 0x543a680ab0036 0x19ac3df80f501e2 0x1bcc10880d70aea 0x1d2c0b887190182) (w 0x15c409b40158aee 0xd1451388928037 0x822055c461027e 0xa044fe87ef00fe))) (q (q (w 0x25c21c881480ff 0x22a060c6cd0536 0x5140ce83a30f82 0x27f40fc81fe81af) (w 0xe62078c571000e 0x1b441d1889108f6 0x15dc3b540f5812e 0x5c62bb870e826f)) (q (w 0x5fa0c7c9250599 0x23e44024115822a 0x146c1e0417f88a6 0x1a2c05f82950f9e) (w 0x144c25540bf8c0a 0x23424841cf895a 0x836006801483f3 0x102a0efc1df0e5d))))) (q (q (q (q (w 0x111418880cf0696 0x341c8842f089a 0x216a067c03b0936 0xe2c185427387e2) (w 0x476217811c852b 0x21e44ff81c30191 0x1740308281001a 0x241439f40c9823a)) (q (w 0x26c409411d8aee 0xb362bb84a08387 0x1d5217dc5770949 0x15dc39f430b8aee) (w 0xc462bb8730861f 0x1d8a19fc5770ed1 0x15dc3ae43478aee 0xd6e2bb87208697))) (q (q (w 0x1bea1b7c5770d55 0x15dc4e1438f8aee 0x100e2bb84048783 0x9aa1a8c57706a1) (w 0x15dc293426b8aee 0x15e2bb8056880b 0x232a1dac5770769 0x15dc03244298aee)) (q (w 0x10d62bb84a880cb 0x33a21cc57711b1 0x224a067c49b06d6 0x4fc0cc815f03de) (w 0x57c0f0818682bf 0x520c3c4951426 0x12540af419987ce 0x25c509415f8076)))) (q (q (q (w 0x4fc01d818683c3 0x26120c3c03b090a 0x299c1a541ef800a 0xf9e25a817086d7) (w 0xd6a21dca69067d 0x1184179444994fe 0xade1a082b685e7 0xc921a0c4610689)) (q (w 0x1bc1a743258a3e 0xd3e24a8524868b 0x1c20f6c49503d9 0x293c18740718ae2) (w 0x86010848e889b 0xc52228c56b08a1 0x3403f4315872e 0x1fe407836e801b))) (q (q (w 0xdfa13cc48d04f1 0x104023437f8ae2 0x11e1cf80148083 0x521cfca730029) (w 0xcb400a4327864e 0x10c62188014865b 0x52195c32b0029 0xffc00a43fd87fa)) (q (w 0x1006200801487ff 0x5220fc41f0029 0x109400a44218842 0xf861f08014884b) (w 0x52059c0b30029 0x2d400a40b18162 0xf961f28014816b 0x521f1c3e30029)))))) (q (q (q (q (q (w 0xf3c1d4401587d2 0x4e1e780128753 0xdfa1e7c3cf0815 0x10c020437f874a) (w 0xa5e1b382968083 0x7164dd81c50d99 0xce62a183390a91 0xfa623281450a41)) (q (w 0x102e14d853112a9 0x11ee1a584c7068d 0x118c5148a130321 0x13141a3446588ca) (w 0x102c016448f8696 0x102e476871e805b 0x29640dcc5710371 0x7d405444918986))) (q (q (w 0x127e304860b1236 0x182424f831907a1 0xf8c03e8014893f 0x25c44480d6802b) (w 0x1f636681c51376 0x1a602e811500d1 0x35e115816d0229 0xf8a08ac31307c5)) (q (w 0xf1c188416d873e 0x12961ff89b68943 0xa72254c0b30451 0x1004028429d874a) (w 0xaec16744b587fa 0xe8c15f42bb8786 0x5e00b846305da 0x12e027804b079d)))) (q (q (q (w 0x205a04cc20f0131 0x29c115420f812e 0x182424f891b02e2 0xc3a053c39706de) (w 0x10ac22342bf878e 0x5b61ff816c859f 0x123a176c43d0c41 0x10841f1429d853a)) (q (w 0x12d41cf84638656 0x127e19584b8891f 0xbca25bc39f07c9 0x127a0bbc1a102ee) (w 0x12e2179c4610a52 0x2d2233c32d08ce 0x2d605884670552 0x25c40f284a90341))) (q (q (w 0xbfa154c23f05e6 0xc9c25f42ff87e2 0x138c19e82a488cf 0xff425a824f03ce) (w 0x159c234862a83cf 0x73c1f9827a854b 0x193c3178269095a 0xdbc2fa85650b32)) (q (w 0x73e1cb84a7053a 0xdbc25582db0959 0xf4a13dc4a7053a 0x179a10dc5630436) (w 0x84437f42db800a 0x126c01e433d8e4a 0x260a01ec15d02b2 0x195c12e864b1136))))) (q (q (q (q (w 0x19d44b6870c82b3 0x576208856f11d6 0x1cec39e89950e09 0x25b438f415d82ba) (w 0x5760ae871d0e2e 0xf4e47588c70b25 0x128a24dc4f509a5 0x8643cb8319062e)) (q (w 0x45c029431783ee 0x2d4059843680a7 0x45e347811c816b 0x18ea244c0e10911) (w 0x11541238571135a 0x128e01f86ee893f 0x77c24f84bf8422 0x299c08b83cd0e2a))) (q (q (w 0x1ecc11b8982822f 0x18e432487a102c2 0xda414e84050d0e 0x45c1a58347026e) (w 0xffc02383e2822f 0x240c1a341df883e 0x1f8c4848472846f 0x141433487b30cd6)) (q (w 0x1c52239c66b0fc6 0x1a3c2ba83cd097e 0x16e4343447388e6 0x4dc0b8840504c2) (w 0x8dc239835b053a 0x10340b64117822e 0x8de1ff858e82db 0x3d208bc11706d5)))) (q (q (q (w 0x152a239c597081a 0x5260a480890916 0x11ce1e684730e55 0xfc01586e70ddd) (w 0x125c1cb8289026a 0x19c433487030bd2 0x16fc1d88575079a 0x128a015c3d70bca)) (q (w 0x11cc0158211079a 0x1424283850109ee 0xf344d484a28057 0x107c02386d0826b) (w 0x1ecc015851b08e7 0x240c34781350cd2 0x1a3c3db81348057 0x10940d0402b8056))) (q (q (w 0x108e21181a0826b 0x15c412389fd0345 0x122e29481468347 0x1a3c251c25d0d99) (w 0xae10e88f70056 0xbac240889305f5 0xd425981790342 0x22841148227015a)) (q (w 0xd6230877d0f0e 0xd02056c02b0239 0x9ac29482ef038e 0xd9c07a411d84fa) (w 0x47401a848b12e2 0xd608b80ad0056 0x15b419780f9059d 0x1df207ac461040a)))))))) (q (q (q (q (q (q (q (w 0x22b20e3c57103f2 0x109c29483230702 0x14ac14b807c840b 0x1c203820501ea) (w 0x45c2b881c7115e 0x26ea003c035015a 0x1a2c3708897025a 0x4dc28080ad0b2a)) (q (w 0xac003830b068e 0x22c444581a2800f 0x1c12e826102e2 0xac09b835b022e) (w 0x276c1118890800f 0x27dc0bb84250332 0x77412c8257064e 0xae1ff82f3046e))) (q (q (w 0x14dc17182cb0529 0x4e406b819f0116 0x1254100803b03fe 0x15c424a807a806b) (w 0x2b630e814880f7 0x1ec07ac3c90505 0x7fa08bc007087e 0x9744c181398636)) (q (w 0x1c03d81170293 0x1ee0e082470ae2 0x15c40f88035071d 0x4e201ac34b048e) (w 0xd412e89831126 0x1ec1ad8137068e 0xd61238571000e 0x1ee12385710519)))) (q (q (q (w 0x1ec0a480f5087d 0x1ee0e082470ae2 0xc543d08161014d 0x104434486090c96) (w 0xda4214830f12da 0x1ec1a58137068e 0x12941f6888b0302 0xd61238035136e)) (q (w 0xd344f787a70735 0x4a407886390716 0x127c10881ff0de2 0x10fc1e4873b0e72) (w 0x130c43a82470ae2 0x70401a80070892 0x26dc03d888a814f 0x67c0ff407b814e))) (q (q (w 0x3b2053c2470ae2 0x24a40b640ed848e 0x1e9431c87b303f6 0xd7c076811f024e) (w 0x5640a040a7814e 0x60c49440f583e2 0x26dc25283ed0822 0xc2c07a838f014e)) (q (w 0x4dc1a38369061e 0x1ec1ad829d0696 0x57c1c74035806a 0x29e490873c80f7) (w 0x5c00980810125 0x1441af834d03be 0x91c06b819f00d2 0x3b4009c88f05d2))))) (q (q (q (q (w 0x23a00bc035000e 0x5e00b80518ae2 0xc4c16a838506ed 0xab423883670342) (w 0x1b3412e827d04fe 0x5c29a816f0ea6 0x1d6c22a8035000e 0x1a6261808e802f)) (q (w 0x14200bc571002e 0x91c2b881ff0026 0x18f44d6846c8027 0x15c425188fd0d16) (w 0x132c1e04051848e 0x22430886208103 0x1fe407782c9020a 0x196c323846b0a82))) (q (q (w 0x20433586710fc6 0xec417a80510ea2 0x17b4086405190ea 0x183c02b84ad0992) (w 0xb74370864b0cb6 0x4f434586890d1a 0xf6425188fd08e2 0x1441ad834b0616)) (q (w 0x5c1d8821505ea 0xd4009816f10ea 0x5e2b88069000e 0x3bc092853b0209) (w 0x191c02082b508ea 0x19c408387e30cb6 0x18ec29184350cd6 0x115426281370aea)))) (q (q (q (w 0x1d643b380df0ec2 0x1a601f833c80a3 0x1c17a801300a2 0x1c9409b80350762) (w 0x18540d84013802e 0x1ecc30e801902ba 0xd6419a80890c96 0x25cc0b4866b0cd2)) (q (w 0x5e27d85750faa 0x1124108815f0fcd 0x10fc53a82f5002e 0x29a01ac013000e) (w 0x1ea01ac0350792 0xd1c0b8826103e2 0x1c01a835b0696 0x219454340358026))) (q (q (w 0x1fa44f7407b82de 0xb04378873906f2 0x196c41a83c90a82 0x1a2c346863d0dc2) (w 0x131400b821100f6 0x5bc21f887505ea 0x1c2c0698080802f 0x5e224816f002e)) (q (w 0x15c0fa81f703dd 0x1a3437083510196 0x21940f8813d0d16 0xd1c185817104c2) (w 0xdbc1ad829d0696 0xd443a816f002e 0x5e19d8013000e 0xd63bd83990745)))))) (q (q (q (q (q (w 0x13dc38683d3081a 0x1be203dc16f05d2 0x1a2c3ec89a9030e 0x1be203dc16f00f6) (w 0x1a2c3ec89a9007e 0x1ee386807b10ca 0x42047c4a311f9 0x150426483550212)) (q (w 0x26a400c80118f42 0x192c32d88390c0e 0x1a24346863d0fb2 0x13ec262808f0d16) (w 0x103417480348127 0x21941e9830309ee 0x19d404086690f66 0xbd403d80930e16))) (q (q (w 0x2240a881da806b 0x150c1aa816502c6 0x15d400c87a10a82 0x192c32d88390c0e) (w 0x1a24346863d0fb2 0x102c380808f0d16 0xd4463871d0e3e 0xd9c126401985ea)) (q (w 0x151c04440358932 0xd6174803480f7 0x196c090807b10dd 0xb0c16486710cd2) (w 0x1acc29185750c76 0x1d9c3b08455098a 0x13f401a86ff067a 0x1c9417a84f701be)))) (q (q (q (w 0x1bfa01ac7670ec2 0x196c45c82b5092a 0xe4c160867106f2 0xbd429180510aea) (w 0x1a43b387610762 0x6438980350e4a 0x20e4008846c8033 0x1a3431e864b0cb6)) (q (w 0x11dc0f8868b0d12 0x1dea008c26110ca 0xbd40084035808e 0xda41a3834b053a) (w 0x4dc1ad81710852 0x1c00980170032 0x4ca009c01b0023 0x4ec1124017821e))) (q (q (w 0x66382826101b2 0x76400dc13b0de1 0x16ec00c8497017e 0x13dc2ba86730fb2) (w 0x6638282610a12 0x6200dc2110035 0x1cf400d85750f6a 0x4400384610792)) (q (w 0x283200cc4f70026 0x6622480190792 0x1a2c3ec81870899 0x6e1e4870510ca) (w 0x80c01e84cf0115 0xb0441582b7016e 0x4b41c584e513de 0x15c401d80f105aa))))) (q (q (q (q (w 0x1b8437887f70fe6 0x1f7c34582110c7a 0x1c1439c826110ca 0x112400d843f0792) (w 0x4c00880070032 0xea404582028033 0x12e4015831b057a 0x1e2c0fc877d13f6)) (q (w 0xc2c23085710276 0x4400384f70a02 0x6e00c83470026 0xf7a028c461069d) (w 0x49409987a503a6 0x142ee861d0bce 0x182c0fa81f70826 0x1fcc20e804100ea))) (q (q (w 0x52c028830b08a6 0x18f4344836f05ea 0x1a3432d868b0dc2 0x7fa002c34710ca) (w 0x114415e82570662 0xac1d4819d0116 0xae2b884610f16 0x182c04481f705d9)) (q (w 0x114c20e845f00ea 0xce4261802b0616 0xe3c0ec884d0a92 0x1a34370865b000a) (w 0x6c432868b0d12 0xd1c1878171072a 0x4c00c836f06b6 0xcec008800705ea)))) (q (q (q (w 0xe8c1b3877a800b 0x4e174839911ca 0x9fc13e820f0341 0x118400940198d9a) (w 0x4c1ba87da8027 0x9e17480268037 0x4c00d852b06cd 0x11c20f83bc8027)) (q (w 0x10541ae83d08037 0x4643be80528057 0x25c0fc89bb055e 0x142b88013007e) (w 0x161d280070022 0x1e059842507c9 0x4601f80a10d1d 0x2a41f981571235))) (q (q (w 0x1061618021087a 0xbea029c5330c71 0x9c24183b91426 0x11841d181450732) (w 0xba41cc82b2804f 0x1c420480ba80d3 0x10b43cc83a680e3 0x91c006407b8612)) (q (w 0x2b2006c571000a 0x104c0eb8231003e 0xdfa00fc2c30042 0x13c1a4834d00f6) (w 0x7240dc803b01e2 0x1c401683a506ca 0x15d43d78140809f 0x1cf439c8a090de2))))))) (q (q (q (q (q (q (w 0x124402783c90e76 0x1a3c1d28071005a 0x1203dc0050892 0x1ee03d8081871a) (w 0x10b4217829b13a9 0x13e02780048113 0xc1a047c02d0009 0x18fc1c5834d05aa)) (q (w 0xb341f683ad0052 0x13dc16b8311009e 0x6e4261830b06ca 0xe9403d8081061e) (w 0x215a014c08f000a 0x191c34385450642 0x87a049c78d0cb6 0xd8405481650466))) (q (q (w 0xb0c20982c90082 0x1992053c1f703ea 0x14e229804300a6 0xb24020825f014d) (w 0x11fa053c1f503ee 0x275c31f86390766 0x7dc02940a988a6 0x18c405485f5014e)) (q (w 0x76401480930bfe 0xc44027838f059a 0xd2c27b830f05ae 0xd9404083470986) (w 0xdbc1d281b900e2 0x340b8839706b6 0xc2c2298005041a 0x294002c07b011e)))) (q (q (q (w 0xa60818248801b 0xe8c01381c304e1 0x10cc24d812a804f 0x96a027c4610636) (w 0x13e0278053944e 0x1c607d82750545 0xc2c21c845b039d 0x34014407b8696)) (q (w 0x121a002c3a5000a 0xd3c44c807108fa 0x3624681e9027e 0x61a014c41f0069) (w 0x11c1df400d801a 0x13cc2224035883e 0x156c2a9842f0336 0xbdc246839102a6))) (q (q (w 0x1447a40818a3a 0x24e002843a811f 0x2d2052c41f12ed 0xa12053c0b11166) (w 0xa5c01c40a987f2 0x2b6081885108de 0xf3421d82550e65 0x78415f40b3800a)) (q (w 0x123409740b58622 0x2de28a84610722 0x153c1b0823d058d 0x2ee2ba86690f66) (w 0xbc19b844312d1 0x1efc47084530a5a 0x2fc11c82c6817f 0x1ecc33886470cd6))))) (q (q (q (q (w 0x11b205fc5750cd2 0x32e26e85810316 0x50a069c4dd03a9 0x228c2db8689021a) (w 0x366002871081af 0x13b206fc0050df9 0x143a040ed800a 0x3c6002876c81df)) (q (w 0x1d9207ac0050ead 0x1439140fb800a 0x41e002833e820b 0x1aba084c0050ebd) (w 0x14413410d800a 0x45e0028a5e821f 0x100a08cc0050ee1 0x1430b4121800a))) (q (q (w 0x34600280d0824b 0x7aa093c00502cd 0x140314129800a 0x4ae002814e80c7) (w 0xed2097c00507d5 0x1453c4133800a 0x4ee00281748273 0x2f2073c00501cd)) (q (w 0x140c940bd800a 0x136002804c827b 0xf3a033c00500cd 0x14067413f800a) (w 0x16002804a819f 0x1c05384630845 0x26c06681a88097 0xf8c4d2832d078a)))) (q (q (q (w 0x336023841f08c6 0x15fc25583ed0229 0xaea08ac7bf0c96 0x17c21581f30136) (w 0x2e13f800a8137 0x1b4a056c1e30159 0x118c0d041418836 0x5cc25a4007800e)) (q (w 0x52613489688287 0x53e210838505a1 0x54626b837b0b69 0xdda0a9c39f000d) (w 0xeac04c41578656 0x275c11c82c306c2 0x1efc06586690b02 0x15d433587e308a6))) (q (q (w 0x19e056806682b3 0x11c0f982410035 0x58605f847282bb 0x19ac3f187f500ce) (w 0x127400040678aea 0x92c0ac41638986 0x114c2ba866b0fc6 0xe24038816282cb)) (q (w 0x1344056876680e3 0x1fd4033871302ca 0x19e2ba866b0fc6 0x1d4c1fa815d035d) (w 0x1d643508575015a 0x11ca033c0670e12 0x1fd401787010176 0x19ac3f187bf0196)))))) (q (q (q (q (q (w 0x191c33487b30366 0x19c22985750ce2 0xb8453b81a88177 0x6c01a843705ca) (w 0x2ea00dc04703e6 0x19ac3f187f502c2 0x6b414740358aea 0x23844758865034a)) (q (w 0xfe43df87b30b76 0x19ac334867306c6 0x29f411a85750522 0x2ee35087090e36) (w 0x33201ac067006a 0xfb41f88767014a 0xa44261800109a2 0x1acc389872502ca))) (q (q (w 0xd603380350eb2 0x4ec3d882f90b29 0x19a43d980f1015a 0x72033c0f50aea) (w 0x137c161804501aa 0x175c32881f70882 0x153c144860b081e 0x62423983970292)) (q (w 0x19ac31287e3021a 0x14b413386730b76 0x1f7c22986710c8e 0x15d433487b312c6) (w 0x1004459401d81ea 0xbf200dc01b014a 0x4ac00d83970292 0x49400e89d70586)))) (q (q (q (w 0x41408c80d110ca 0x1ecc133852d00ce 0x19c433487e30c8e 0x36408685750cd6) (w 0xd407a845301e2 0x1a1200eca870037 0x564000838903ce 0x15d4335802f017e)) (q (w 0x7400d81ab087e 0x15d433587e30fea 0x6c549801b0382 0x7400d8092803b) (w 0x9840d28496803b 0x552017c717046a 0x2fc0178141018e 0x1fd406581b3150e))) (q (q (w 0x1efc32387b30b76 0x19c433486730fc6 0x6c22985750cd6 0x70400e80bb003a) (w 0x6e00d80930036 0x7650880fd120d 0x17c21089a10331 0xd611c8584805f)) (q (w 0x6a022c1bf0e05 0xcc0ad405f87ba 0xaac48140678036 0x19c02f801b041a) (w 0x1efc1f882f080cf 0x19c052c5750cd6 0x17e02f801b041a 0x17c04780c10035))))) (q (q (q (q (w 0x9e200dc05f0126 0x27b42cd405f88ca 0xb14192814d05c6 0x19e24683e908c2) (w 0xe0a05dc05f0035 0x22c1f682e3058a 0x254444809f088e 0xfa402e80f9110a)) (q (w 0xe442468465029a 0x2a1a02ec01b0176 0x8b205fc4490fa2 0x6c05d805d03da) (w 0xbcc155843e80bb 0x2ee00d805d0026 0x442d83ed029d 0x4139801b00a6))) (q (q (w 0x2ee00d80530176 0x7f419585690029 0x8bc027805303fe 0x19ac1f687bf0b02) (w 0x130c1a7857510b6 0x3b405d801b08c2 0x9ca00ac0bb00ba 0x2ec00a804f8986)) (q (w 0x2ee014801a802b 0x82c1f68145096d 0x1efc04a80e905e2 0x292c444866b0516) (w 0x17400a825b0aea 0x130c00d82f308c2 0x25400a80be812b 0x8d402c40958176)))) (q (q (q (w 0x25405d8449150e 0x29202cc05d002a 0x16400ac05d002a 0x16400a820c80b3) (w 0x1661798052802b 0x5143f5808b0105 0x1a3a02ec6cd1376 0x25600a808388e6)) (q (w 0x5f40e184f514ed 0x1f7423084b90976 0x6c28a83891232 0x1a3a027c095009e) (w 0x13e02780a5802a 0x13a2055c0ab0035 0x8240a381a90a52 0x11841f48027037a))) (q (q (w 0x5405582fb004f 0x25d2027c01b009e 0x13c05240ab89a2 0xfc43e288f6809f) (w 0x15d433587bf07ce 0x13e04a804f002a 0xfc41f6841f1201 0x1a3c027801b001e)) (q (w 0x6fc38a400f802a 0x16044418045046a 0x203400087e30f7e 0x3e0278015001e) (w 0x24a00ac3f70069 0xd6007801b0052 0x6c1e480af01dd 0x116007808f001e))))))))) (q (q (q (q (q (q (q (w 0x2f447e82190c15 0x192c07d81090252 0x13c0098092809f 0x3c406c801b072e) (w 0x15d433487b30cd6 0x23c01a800f008a 0x3c00d80b3001e 0x74019868e801f)) (q (w 0xce21081348037 0x112c1fe80730969 0xe24081846f0066 0x24cc03884cc806b) (w 0xc6c0fe404589aa 0xa94513808d0866 0x141278101027e 0x12f44688206809f))) (q (q (w 0x8bc14c837109ee 0x9d421b811a80e3 0x13c1a18071053e 0x40c23784c301ce) (w 0x21d2039c00507da 0xa7c1a2856500e2 0x17dc2cb825d0436 0x19fc33c83130f66)) (q (w 0x1cc2bf82d3150e 0x10340078397008a 0x141f681030f76 0x7400d81c10ffe) (w 0x11600e868f006a 0x1140478a110125 0x41410880de808b 0xc0408782ce80e3)))) (q (q (q (w 0xf0c04681170136 0xa2c0728305077e 0x27410181ff06ce 0x44c0e286cd012e) (w 0x2561e48a0880e7 0x114007801100e6 0x2b402f868e808b 0x1f0402e409b808a)) (q (w 0x5141d1805d812e 0x7144dd81a71112 0x26c02280a58d9a 0x2bc0488094815f) (w 0x116007809b008a 0x22e04589ed013d 0x2461e6812f0e69 0x1141e4801d00c5))) (q (q (w 0x15fc26180588137 0xcc22383ed095e 0x10fc03081031336 0x743478385008a) (w 0x199a04fc09b00a6 0x23f2057c5290656 0x29d41e488a90912 0x111c1f684b5015e)) (q (w 0x10fc1a980610066 0x6da030c68f070a 0xddc1948323049e 0x2ce02985290732) (w 0x23f427d831705fd 0x140598a75118a 0x374144840d088e 0xe5c0a483c909a2))))) (q (q (q (q (w 0x1ecc055890b00c2 0x1a0433c863d0c9e 0xe14173809f0cfe 0x114347843f150e) (w 0x7400d81910206 0x123a00dc09b00a6 0x2bc0268127005e 0x24a017c0590656)) (q (w 0x740e0801d0036 0x1361e480628037 0x1a3a02cc045007e 0x11402c81e102be) (w 0x84412840598036 0x252030c0710272 0x18e007801b00b2 0x15a40d3888900b9))) (q (q (w 0x18c03e86cd038a 0x16419e804500c2 0x13c400dc00f0036 0x65c01e80ea808b) (w 0xb5416f8479025a 0x1ac0d0838513de 0xf601d84850112 0xc400b831905b5)) (q (w 0xb0401e8a750f06 0x275c07181f7023e 0x5fc26884530f9a 0x8341cb814b0512) (w 0x7b454980cf087e 0x11422482350036 0x193c3fa803f150e 0x1a0433c863d0dc2)))) (q (q (q (w 0x10fc54388050cfe 0x7b401f80450892 0xfc049801b019e 0x1bba00bc03f0d1e) (w 0x25406088f70422 0x6c0078017079a 0x5e1f7800f808a 0x11a412284e108cd)) (q (w 0x6e053817b07b6 0x11940a6827f1109 0xe7c0254031891a 0x9940e6401b8036) (w 0x160429689630476 0x6c000887514ea 0x1fd4549800f07da 0x6c0a1822a807b))) (q (q (w 0x12bc1178045814e 0x191c3d9803d0b06 0x19c433487e30f7e 0x70400785750cd6) (w 0x11cc04a84490062 0xf60078011002e 0x626180b70001 0x191c3d9851b02a9)) (q (w 0x19ac3388669031a 0x15d442d8859047a 0x2542248a9300fe 0x704025c01707e2) (w 0x4400780310032 0x166041803d807a 0x1760a283730171 0x1e8c0d7850b06d5)))))) (q (q (q (q (q (w 0x8bc4d287991366 0x9741b381ff0786 0x714089800b013a 0x12c15786cd012e) (w 0x71402e404b801e 0x1a3c24289bb012e 0x87401c83f10096 0x4601e801100b2)) (q (w 0x4400780190125 0x6a008c011011e 0x314007401b896a 0xbbc04840118022) (w 0xa043f583670786 0x1b3404b81c50016 0x4400780191376 0x2c008843e8017))) (q (q (w 0x132025c4d1007b 0x3c064800b0022 0x1360c3868e8023 0x141c29f82170665) (w 0x25bc426886f0542 0x1efc32d87b30b76 0x19a433983f907f6 0x19b40ec866b0ce2)) (q (w 0x1a6c2268a090de2 0x13400580170e2e 0x12c008800b002e 0x3240e083c9007a) (w 0x24a007c00b001e 0x24f2005c00f0016 0x792007c26f02f2 0xf6c45083e109a6)))) (q (q (q (w 0x4611f839f02f6 0x65425a80af03c9 0x3c00882a9000e 0x90c022400788c2) (w 0x2c401b400f8036 0x461228229044e 0xdba00bc00b020d 0x10e40b5401b8016)) (q (w 0x2c00b81370696 0xf60508310806f 0x74022c30f078e 0xd0c08d404b8016) (w 0x136081846f009e 0xa940fe836d0981 0xd14037808d144e 0x10da026c04d1166))) (q (q (w 0x82026c04d110e 0x19e44718693002a 0x11fc0fb81f50c72 0xd2c14e807b0872) (w 0xe5c1f88453026e 0x2c00d80170616 0x1964002804c8043 0xc4401083910d0a)) (q (w 0x741878411078e 0x4dc0b8804b071e 0x161f7800b006a 0x4dc14e843910b9) (w 0x112010c00b002e 0x30a025c00b007e 0x1d40fb8025063e 0x18f437083510f56))))) (q (q (q (q (w 0x23ac3458689075a 0xc3c1ca8021094e 0x4441fd83610c2a 0xc2c22981370152) (w 0x9600d80170016 0x13620d8419081d 0x4441fd8387004a 0x4dc054830f0262)) (q (w 0x5c00d830b08a6 0xb0c15840258016 0x7dc22e8065063e 0xf2c1a882890c36) (w 0x106c33f86810cf2 0x4cc4f287c50a22 0x5c401084a7004a 0x4dc054835b0262))) (q (q (w 0xc3c1ca830b08a6 0x13ac00b801b0016 0xd6c09b8073061e 0x12c1c78171000a) (w 0x2662010c00b002e 0xd2a012c0170caa 0x3fc16a813d08e2 0xf0c12e837d03fe)) (q (w 0xe404e83670146 0x25c36682af0226 0x2c1858019038a 0x840028137007e) (w 0xac23a40198016 0x1a2c34486e10c12 0xf2015c9250a22 0xc3c09b843905ae)))) (q (q (q (w 0x84007829d0032 0xe1a01ec00b0616 0x5c00d83f907f6 0x17c402680d6807f) (w 0x6c1fd803f0776 0xecc420403f802e 0xdc257867f0dc2 0x44409880a9007e)) (q (w 0xa7421c803d071e 0x114c09b800f0696 0x854002835b0616 0x5c00c830f0042) (w 0x64022400f8016 0xc2e4403d8016 0x246c1e88079063a 0x19fc33c83510bee))) (q (q (w 0x63c1eb82170c1a 0xe7418582a70ade 0x2c1f8830f0822 0xeda001c0170036) (w 0x186c06d831d05b2 0xf440698049081e 0x18244c5899f1236 0x1a2c34486290f7e)) (q (w 0x4c4054802b0006 0x129c01e838f0222 0xe7420883f1006e 0x85400c830f001e) (w 0x114c002835b0042 0x5c00d81370616 0x1b2001c3dd0016 0x3e4045885d05c6))))))) (q (q (q (q (q (q (w 0xc41f4814d02e2 0x5c001848d08ca 0x3400080058016 0xd41ad81370006) (w 0x128400b800b041a 0x360058473061e 0x19c18880ad057d 0x3e0058003053a)) (q (w 0x19c01c84050109 0xfc41cb8003061a 0x6600b800b001a 0x6fa010c05f0005) (w 0x641a5863d001e 0xc4200cc00b0c4e 0x15fc33f80190042 0x2c007800d07e2))) (q (q (w 0x474052400f802e 0xafc00cc00b0d9a 0xb418680010622 0x2c0078003053a) (w 0x1409b4001802e 0x3c1ad80030102 0xd2a002c00b0002 0x19fc31e81bf0032)) (q (w 0xfc400188690afe 0x3c00080050622 0xafc00b800b001a 0x600580050622) (w 0xe000800b068d 0x16000800b0241 0x24002400d8572 0x7dc0fa827a8013)))) (q (q (q (w 0x1efc32588fb002a 0x5c409680570c86 0x116c23d80c9137a 0xc2c006834b09f2) (w 0x834004830f073a 0x400b800b000a 0xa1c4ea40058006 0x10c109801e8013)) (q (w 0x16ec1a980410bf2 0x7d432d85f70132 0x38c16182c903ee 0x1a0433c86830342) (w 0x121411a802502fe 0x32401d81711316 0x114c268800506b6 0x240a582f50616))) (q (q (w 0x834060830f073a 0x2c001801b0242 0x482004c001002e 0x36000800b0182) (w 0x238c43783350081 0x7d431e865b0bee 0x1a0433c80e303ee 0x8d4012817f0cfe)) (q (w 0xd6c0648171100a 0xc2c22984d1000a 0xc3c1ce8009071e 0x2c090820d001a) (w 0x400b80030036 0xc202805a800b 0x14004c00b002e 0xc2c0908453041a))))) (q (q (q (q (w 0x5a002c0010016 0x224a006c00309a2 0x3e002800b04d6 0x2d200ac1e1061d) (w 0x7e005800500a2 0x14230802f00a5 0x14644f340218002 0x21bc149837901e6)) (q (w 0x1a04341865b0b76 0x984402823503b2 0x134400f838f06b6 0x2c00b8171026e) (w 0x4c00240258006 0xb62a6830e8057 0x4dc01280210056 0x2c001801b002e))) (q (q (w 0x11c04e856c8043 0xc4415f800508c2 0x882012c00b0042 0x17c40a881850b22) (w 0x19403b808706c2 0x23241d783d500aa 0x17ec20a84170742 0x3740e8863d0c4e)) (q (w 0x19e42b0845708b2 0xfc44c580090cfe 0xc442028025072e 0xe3c25381710042) (w 0xc09b84d1003e 0x86005801b002e 0x54a003c005000e 0x1184277825302f2)))) (q (q (q (w 0x46002801107fa 0x9c4430822f0951 0xe3c0ec801109ee 0x140018017003e) (w 0xe140ab40118016 0x9ac01982e70a52 0x44005800504fa 0x2c010800706b6)) (q (w 0x1c0168136800f 0x2c001801b002e 0x62003c0050026 0xc441e3830f004e) (w 0x1400f800705f6 0x1e07b800b0002 0x46003800b0695 0x12b2009c85d06b5))) (q (q (w 0x1a042b2864f0432 0x50447e81b50cfe 0xc3c1ca81cb0a1a 0x44006813706d2) (w 0x2c00180170036 0x4a00cc001000e 0xda42148019003a 0x40058171026e)) (q (w 0x4e003800d002e 0x4c136823f0045 0x101200cc0050002 0x2c09b86410052) (w 0x7600280030022 0x974218811506ad 0x741c78893001e 0x10a409b8369008e)))))) (q (q (q (q (w 0x5c009801906b6 0x3400280110016 0xc42007c001000e 0x1a2c31e890902be) (w 0x64449825d11fa 0x4002800b026e 0x6ea009c0030022 0x38411d823d0832)) (q (w 0x2a443084b104c6 0x4c1c781d903e2 0x4dc1b4800f061e 0x6c00c835b0852) (w 0x40088003002e 0x2602007c0070016 0x8ec11e864b0926 0x218432b826304ca))) (q (q (w 0xe3c0ec82b503e2 0x44001813706d2 0x2c00080170036 0x9dc00a4001800e) (w 0x3c000889304ba 0x2c09b801906b6 0x60068017000a 0x13c4000400f841a)) (q (w 0x13dc03480048027 0x19fc31e89090622 0x2c00183f1095e 0x3c00b8011000e) (w 0x104091838e802b 0x42c0b881f703da 0x1400d800f0016 0x5418780c90002)))) (q (q (w 0x19e42fb84ff05fe 0x263c41c89090622 0x2634257867f0c7a 0x2c007842907e2) (w 0x3400b80070002 0xe3a008c0110006 0x4c1ad844f03da 0x4002801102e2)) (q (w 0x3400180170016 0x22000c0010192 0x2c00780010852 0xe) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h76 h90 h91 h106 h112 h114 h123 h125 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u92 := (R u91 (R u90 (R u76 Z1404 76) 90) 91)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2475983 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u90 (R Z1318 u89 89) 90) u92 92),(R u112 Z2359 112),Z3611⟩,⟨(R u65 Z412 65),(R u91 Z1573 91),(R Z2641 u123 123),Z3877⟩,⟨(R u112 Z781 112),Z1832,Z2811,Z4077⟩,⟨Z1057,(R u112 Z2039 112),(R (R (R Z3180 u58 58) u61 61) u64 64),Z1057⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1454 u61 61),(R u112 Z2410 112),Z3691⟩,⟨(R (R (R u76 Z577 76) u92 92) u108 108),(R Z1637 u128 128),(R Z2695 u114 114),Z3927⟩,⟨(R u50 Z849 50),Z1880,Z2839,Z4099⟩,⟨(R u70 Z1103 70),(R u121 Z2104 121),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z259 6),Z1511,(R u112 Z2470 112),Z3784⟩,⟨(R u6 Z648 6),Z1693,(R Z2752 u125 125),Z3956⟩,⟨(R u91 Z935 91),(R u70 Z1938 70),(R (R Z2880 u52 52) u64 64),Z4130⟩,⟨(R u71 Z1150 71),(R (R Z2220 u108 108) u123 123),Z3372,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1538,(R u121 Z2525 121),Z3835⟩,⟨(R u7 Z706 7),Z1774,Z2782,Z3996⟩,⟨Z1004,(R u7 Z1974 7),(R u57 Z2927 57),Z4161⟩,⟨Z1196,Z2320,Z3496,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),(R u112 Z2371 112),Z3623⟩,⟨(R (R Z442 u12 12) u26 26),(R u91 Z1579 91),(R Z2646 u123 123),Z3882⟩,⟨(R u1 Z798 1),(R Z1847 u108 108),Z2815,Z4084⟩,⟨(R u6 Z1073 6),(R u112 Z2045 112),(R (R Z3206 u125 125) u128 128),(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1477 u89 89) u125 125),(R u112 Z2414 112),Z3719⟩,⟨Z590,(R u1 Z1647 1),Z2703,Z3932⟩,⟨(R u90 Z882 90),Z1890,Z2844,Z4104⟩,⟨(R u7 Z1116 7),(R Z2112 u106 106),Z3318,(R u7 Z1116 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1516,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3801⟩,⟨(R u70 Z667 70),(R u50 (R u42 Z1710 42) 50),Z2757,Z3969⟩,⟨Z947,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64),Z4136⟩,⟨(R u71 Z1156 71),(R u44 (R u42 Z2226 42) 44),Z3380,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1550,(R u121 Z2532 121),Z3858⟩,⟨(R u71 Z726 71),Z1780,Z2793,Z4011⟩,⟨(R Z1025 u5 5),(R u71 Z1994 71),(R u121 Z2933 121),Z4165⟩,⟨Z1207,(R Z2327 u125 125),Z3512,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1393,Z2394,Z3645⟩,⟨(R u91 (R u76 Z503 76) 91),(R Z1610 u64 64),Z2681,Z3905⟩,⟨(R u1 Z809 1),(R Z1851 u108 108),Z2823,Z4088⟩,⟨(R u70 Z1089 70),(R u112 Z2054 112),Z3231,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1483,Z2419,Z3738⟩,⟨Z616,Z1661,Z2729,Z3936⟩,⟨Z905,(R Z1901 u69 69),Z2849,Z4110⟩,⟨(R u7 Z1124 7),Z2170,Z3325,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u90 Z1520 90),Z2488,Z3810⟩,⟨(R u70 Z677 70),(R (R Z1744 u106 106) u114 114),(R u50 Z2764 50),Z3974⟩,⟨Z962,Z1952,Z2897,Z4153⟩,⟨Z1170,(R Z2297 u61 61),Z3386,Z1170⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1563,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3862⟩,⟨(R u71 Z732 71),Z1795,(R Z2802 u114 114),Z4038⟩,⟨Z1037,(R u71 Z2002 71),(R u121 (R u90 Z2979 90) 121),Z1037⟩,⟨Z1214,(R u42 Z2335 42),Z3524,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1439,Z2399,Z3665⟩,⟨(R u91 Z516 91),Z1615,Z2691,Z3916⟩,⟨(R u65 Z834 65),Z1869,Z2835,Z4093⟩,⟨(R u70 Z1097 70),(R u57 (R u42 Z2072 42) 57),(R (R Z3237 u59 59) u61 61),(R u70 Z1097 70)⟩⟩,⟨⟨(R Z163 u12 12),Z1491,Z2425,Z3775⟩,⟨(R Z628 u69 69),(R u65 Z1679 65),(R Z2747 u125 125),Z3946⟩,⟨Z928,(R u6 Z1921 6),Z2855,Z4126⟩,⟨(R u71 Z1142 71),Z2211,Z3335,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1526 90),(R u57 (R u50 Z2497 50) 57),Z3828⟩,⟨(R u7 Z695 7),Z1760,Z2768,Z3987⟩,⟨(R Z998 u92 92),(R u7 Z1967 7),(R Z2909 u128 128),Z4157⟩,⟨Z1181,Z2306,Z3470,Z1181⟩⟩,⟨⟨(R u1 Z385 1),Z1569,(R (R Z2618 u52 52) u59 59),Z3873⟩,⟨(R u112 (R u76 Z772 76) 112),(R u44 Z1804 44),Z2807,Z4044⟩,⟨Z1045,Z2011,(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128),Z1045⟩,⟨(R (R Z1237 u26 26) u27 27),(R u42 Z2346 42),Z3581,(R (R Z1237 u26 26) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u90 (R Z1319 u89 89) 90) u92 92),Z2363,Z3613⟩,⟨(R Z417 u89 89),Z1575,(R Z2642 u123 123),Z3879⟩,⟨(R u112 (R u76 Z784 76) 112),Z1837,Z2812,Z4078⟩,⟨(R u6 Z1060 6),Z2040,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1457,(R u112 Z2411 112),Z3696⟩,⟨(R (R (R u76 Z578 76) u92 92) u108 108),(R (R Z1638 u92 92) u128 128),(R Z2697 u114 114),Z3928⟩,⟨(R u50 Z858 50),Z1881,Z2840,Z4100⟩,⟨Z1105,(R u121 Z2106 121),(R (R Z3262 u123 123) u128 128),Z1105⟩⟩,⟨⟨(R u6 Z261 6),(R u90 Z1512 90),(R u112 Z2476 112),Z3786⟩,⟨(R u6 Z653 6),(R u50 (R u42 Z1701 42) 50),Z2753,Z3959⟩,⟨Z937,(R u70 Z1940 70),(R (R Z2881 u52 52) u64 64),Z4131⟩,⟨(R u71 Z1152 71),(R (R Z2221 u108 108) u123 123),Z3373,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1543,(R u121 Z2528 121),Z3837⟩,⟨(R u71 Z714 71),Z1775,Z2783,Z4005⟩,⟨Z1013,(R u7 Z1976 7),(R u57 Z2928 57),Z4162⟩,⟨Z1198,(R Z2323 u125 125),Z3498,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),(R Z2380 u106 106),Z3625⟩,⟨(R u90 (R u76 Z450 76) 90),Z1584,Z2678,Z3883⟩,⟨(R u1 Z800 1),Z1848,Z2817,Z4085⟩,⟨(R u6 Z1074 6),(R u112 Z2048 112),(R (R Z3207 u125 125) u128 128),(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1479 u89 89) u125 125),(R u112 Z2415 112),Z3733⟩,⟨Z599,(R u1 Z1653 1),(R Z2721 u61 61),Z3933⟩,⟨(R Z894 u114 114),Z1892,Z2845,Z4107⟩,⟨(R u7 Z1118 7),(R u42 Z2122 42),Z3319,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1517,(R (R u112 Z2485 112) u128 128),Z3803⟩,⟨(R u70 Z668 70),Z1720,(R u50 Z2758 50),Z3970⟩,⟨Z951,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64),Z4137⟩,⟨Z1158,(R u44 Z2231 44),Z3382,Z1158⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1555 u27 27),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3859⟩,⟨(R u71 Z727 71),Z1784,Z2794,Z4034⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),(R u121 Z2942 121),Z4166⟩,⟨Z1210,(R Z2328 u125 125),Z3517,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1399 u12 12) u26 26) u27 27),Z2395,Z3649⟩,⟨(R u76 Z504 76),(R Z1611 u64 64),Z2682,Z3906⟩,⟨(R u65 Z821 65),Z1852,Z2824,Z4089⟩,⟨(R u70 Z1091 70),Z2060,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1484,Z2420,Z3754⟩,⟨Z622,(R u65 Z1670 65),Z2730,Z3937⟩,⟨(R Z919 u27 27),(R u6 Z1912 6),Z2850,Z4111⟩,⟨(R u7 Z1127 7),(R u44 Z2175 44),Z3328,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 Z296 7),Z1522,(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R u70 Z679 70),(R (R Z1745 u106 106) u114 114),(R u50 Z2765 50),Z3976⟩,⟨(R Z976 u52 52),Z1958,(R Z2906 u128 128),Z4154⟩,⟨Z1172,(R Z2299 u61 61),Z3388,Z1172⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u91 Z1565 91),Z2594,Z3864⟩,⟨Z739,Z1798,(R Z2804 u114 114),Z4039⟩,⟨Z1039,(R u71 Z2003 71),Z3052,Z1039⟩,⟨Z1215,(R u42 Z2336 42),Z3551,Z1215⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1440,Z2401,Z3670⟩,⟨(R u91 Z519 91),(R Z1634 u92 92),Z2692,Z3919⟩,⟨(R u65 Z837 65),(R Z1874 u5 5),Z2836,Z4096⟩,⟨(R u70 Z1099 70),(R u57 (R u42 Z2074 42) 57),Z3257,(R u70 Z1099 70)⟩⟩,⟨⟨(R u76 Z187 76),Z1496,Z2434,Z3776⟩,⟨Z633,(R u65 Z1681 65),(R Z2748 u125 125),Z3952⟩,⟨(R u91 Z929 91),(R u6 Z1923 6),Z2857,Z4127⟩,⟨(R u71 Z1144 71),Z2214,Z3339,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1531,(R u57 Z2499 57),Z3829⟩,⟨(R u7 Z697 7),Z1763,(R u50 Z2770 50),Z3989⟩,⟨(R Z999 u92 92),(R u7 Z1968 7),(R Z2910 u128 128),Z4158⟩,⟨Z1184,Z2307,Z3472,Z1184⟩⟩,⟨⟨(R u65 Z396 65),Z1570,Z2623,Z3874⟩,⟨(R u112 Z775 112),(R u44 Z1810 44),Z2808,Z4045⟩,⟨Z1048,Z2023,Z3158,Z1048⟩,⟨(R u90 Z1313 90),(R u42 Z2348 42),Z3589,(R u90 Z1313 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1365 91),Z2365,Z3616⟩,⟨Z421,Z1576,(R Z2644 u123 123),Z3880⟩,⟨Z792,Z1841,Z2813,Z4080⟩,⟨(R u6 Z1063 6),(R u112 Z2042 112),(R (R Z3183 u58 58) u61 61),(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1468,(R u112 Z2412 112),Z3708⟩,⟨(R (R (R u76 Z579 76) u92 92) u108 108),(R (R Z1639 u92 92) u128 128),(R Z2699 u114 114),Z3929⟩,⟨(R Z866 u26 26),Z1883,Z2841,Z4101⟩,⟨Z1110,(R u121 Z2107 121),(R (R Z3263 u123 123) u125 125),Z1110⟩⟩,⟨⟨(R u6 Z262 6),(R u90 Z1513 90),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3787⟩,⟨(R u70 Z661 70),(R u50 Z1705 50),(R u50 Z2754 50),Z3960⟩,⟨(R u91 Z939 91),(R u70 Z1941 70),(R Z2882 u52 52),Z4134⟩,⟨(R u71 Z1153 71),(R Z2222 u123 123),Z3375,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1544,(R u121 Z2529 121),Z3839⟩,⟨(R u71 Z720 71),Z1777,Z2787,Z4009⟩,⟨Z1019,(R u7 Z1978 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4163⟩,⟨Z1200,(R Z2325 u125 125),Z3501,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u91 Z1373 91) u92 92) u123 123),Z2382,Z3627⟩,⟨(R u90 (R u76 Z459 76) 90),Z1587,Z2679,Z3884⟩,⟨(R u1 Z804 1),(R Z1849 u108 108),Z2820,Z4086⟩,⟨(R u6 Z1077 6),Z2049,(R (R Z3208 u125 125) u128 128),(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1480 u89 89) u125 125),(R u112 Z2416 112),Z3735⟩,⟨Z609,(R u1 Z1655 1),(R Z2722 u61 61),Z3934⟩,⟨Z898,Z1895,Z2846,Z4108⟩,⟨(R u7 Z1120 7),(R u44 (R u42 Z2128 42) 44),Z3320,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1518 90),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3805⟩,⟨(R u70 Z673 70),(R Z1742 u114 114),(R u50 Z2759 50),Z3972⟩,⟨Z952,(R u70 Z1950 70),Z2886,Z4138⟩,⟨Z1163,(R u44 (R u42 Z2237 42) 44),Z3384,Z1163⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u91 Z1561 91),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3860⟩,⟨(R u71 Z729 71),Z1786,(R Z2800 u114 114),Z4035⟩,⟨Z1032,(R u71 Z1999 71),(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125),Z4167⟩,⟨Z1212,Z2329,Z3519,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,Z2396,Z3661⟩,⟨(R u91 (R u76 Z506 76) 91),(R Z1612 u64 64),Z2683,Z3912⟩,⟨(R u65 Z824 65),Z1860,Z2833,Z4090⟩,⟨(R u70 Z1093 70),(R u57 (R u42 Z2067 42) 57),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1485,Z2422,Z3756⟩,⟨Z625,(R u65 Z1673 65),Z2736,Z3938⟩,⟨(R Z924 u27 27),(R u6 Z1918 6),Z2853,Z4112⟩,⟨(R u7 Z1130 7),Z2181,Z3331,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1523,(R u57 (R u50 Z2493 50) 57),Z3826⟩,⟨Z686,Z1746,(R u50 Z2766 50),Z3978⟩,⟨(R Z977 u52 52),(R u7 Z1962 7),(R Z2907 u128 128),Z4155⟩,⟨Z1176,(R Z2300 u61 61),Z3390,Z1176⟩⟩,⟨⟨Z368,(R u91 Z1566 91),(R (R Z2615 u52 52) u59 59),Z3866⟩,⟨(R (R Z761 u12 12) u48 48),Z1799,(R Z2805 u114 114),Z4042⟩,⟨Z1041,(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z1041⟩,⟨(R u57 Z1234 57),Z2337,Z3553,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1451 u61 61),(R Z2404 u48 48),Z3689⟩,⟨(R u76 Z554 76),(R (R Z1635 u92 92) u128 128),Z2693,Z3920⟩,⟨(R Z840 u89 89),(R Z1875 u5 5),Z2837,Z4097⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z1100 70)⟩⟩,⟨⟨Z190,Z1497,(R u112 Z2463 112),Z3778⟩,⟨(R u6 Z641 6),(R u65 Z1684 65),(R Z2750 u125 125),Z3954⟩,⟨Z931,(R u6 Z1925 6),Z2859,Z4128⟩,⟨(R u71 Z1146 71),(R (R Z2217 u108 108) u123 123),Z3341,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1534,(R u57 Z2502 57),Z3830⟩,⟨(R u7 Z700 7),Z1768,(R u50 Z2771 50),Z3991⟩,⟨(R Z1001 u92 92),(R u7 Z1971 7),(R Z2911 u128 128),Z4159⟩,⟨Z1193,Z2311,Z3488,Z1193⟩⟩,⟨⟨(R u65 Z399 65),(R u91 Z1571 91),Z2632,Z3875⟩,⟨(R u76 Z777 76),(R u44 Z1817 44),Z2809,Z4046⟩,⟨(R Z1051 u69 69),(R Z2033 u48 48),Z3178,(R Z1051 u69 69)⟩,⟨(R (R u90 (R Z1316 u89 89) 90) u92 92),(R u112 Z2357 112),Z3591,(R (R u90 (R Z1316 u89 89) 90) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),(R u112 Z2369 112),Z3619⟩,⟨(R u42 Z428 42),(R u91 Z1578 91),(R Z2645 u123 123),Z3881⟩,⟨(R u1 Z795 1),(R Z1846 u108 108),Z2814,Z4081⟩,⟨(R u6 Z1069 6),Z2043,(R (R Z3205 u125 125) u128 128),(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1476 u89 89) u125 125),(R u112 Z2413 112),Z3710⟩,⟨Z580,(R u1 Z1644 1),Z2700,Z3930⟩,⟨(R u90 Z873 90),Z1886,Z2843,Z4103⟩,⟨(R u7 Z1113 7),(R u121 Z2109 121),Z3317,(R u7 Z1113 7)⟩⟩,⟨⟨(R u6 Z263 6),(R u90 Z1514 90),(R u112 (R Z2483 u108 108) 112),Z3789⟩,⟨(R u70 Z664 70),(R u50 (R u42 Z1707 42) 50),Z2755,Z3968⟩,⟨(R u91 Z942 91),(R u70 Z1944 70),(R Z2883 u64 64),Z4135⟩,⟨(R u71 Z1155 71),(R u44 (R u42 Z2225 42) 44),Z3378,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1549,(R u121 Z2531 121),Z3854⟩,⟨(R u71 Z723 71),Z1778,Z2788,Z4010⟩,⟨Z1022,(R u71 Z1993 71),(R u121 Z2932 121),Z4164⟩,⟨Z1204,(R Z2326 u125 125),Z3505,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2393,Z3644⟩,⟨(R u76 Z501 76),(R Z1609 u64 64),Z2680,Z3901⟩,⟨(R u1 Z806 1),(R Z1850 u108 108),Z2821,Z4087⟩,⟨(R u70 Z1086 70),(R u112 Z2051 112),(R Z3209 u125 125),(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1481,(R u112 Z2418 112),Z3737⟩,⟨Z612,(R u1 Z1658 1),(R Z2726 u61 61),Z3935⟩,⟨Z902,(R Z1900 u69 69),Z2847,Z4109⟩,⟨(R u7 Z1122 7),(R (R u42 Z2142 42) u58 58),Z3321,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u90 Z1519 90),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3806⟩,⟨(R u70 Z674 70),(R (R Z1743 u106 106) u114 114),Z2761,Z3973⟩,⟨Z953,(R u70 Z1951 70),Z2892,Z4139⟩,⟨Z1168,Z2276,Z3385,Z1168⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1562,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3861⟩,⟨(R u71 Z730 71),Z1789,(R Z2801 u114 114),Z4036⟩,⟨Z1034,(R u71 Z2000 71),(R u121 (R u90 Z2976 90) 121),Z1034⟩,⟨Z1213,(R u42 Z2334 42),Z3521,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1433,Z2398,Z3663⟩,⟨(R u91 (R u76 Z510 76) 91),(R Z1613 u64 64),Z2690,Z3914⟩,⟨(R u65 Z830 65),Z1866,Z2834,Z4092⟩,⟨(R u70 Z1095 70),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1490,Z2424,Z3757⟩,⟨(R Z627 u69 69),(R u65 Z1676 65),Z2739,Z3941⟩,⟨(R u91 Z926 91),(R u6 Z1920 6),Z2854,Z4123⟩,⟨(R u71 Z1139 71),(R Z2196 u59 59),Z3333,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u90 Z1525 90),(R u57 (R u50 Z2496 50) 57),Z3827⟩,⟨(R u7 Z694 7),Z1754,Z2767,Z3981⟩,⟨Z990,(R u7 Z1965 7),Z2908,Z4156⟩,⟨Z1178,Z2304,Z3412,Z1178⟩⟩,⟨⟨(R u1 Z373 1),(R u91 Z1567 91),(R (R Z2616 u52 52) u59 59),Z3868⟩,⟨(R u76 Z771 76),Z1800,Z2806,Z4043⟩,⟨Z1043,Z2005,(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128),Z1043⟩,⟨(R u57 Z1235 57),Z2339,Z3557,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1452 u61 61),(R u112 Z2409 112),Z3690⟩,⟨(R (R (R u76 Z576 76) u92 92) u108 108),(R (R Z1636 u92 92) u128 128),(R Z2694 u114 114),Z3921⟩,⟨Z845,(R Z1876 u5 5),Z2838,Z4098⟩,⟨(R u70 Z1102 70),(R u121 Z2102 121),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 Z255 6),(R u90 Z1508 90),(R u112 Z2465 112),Z3780⟩,⟨(R u6 Z647 6),Z1687,(R Z2751 u125 125),Z3955⟩,⟨(R u91 Z933 91),(R u70 Z1935 70),Z2862,Z4129⟩,⟨(R u71 Z1148 71),(R (R Z2219 u108 108) u123 123),Z3353,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1536,(R u57 Z2503 57),Z3833⟩,⟨(R u7 Z701 7),Z1773,Z2777,Z3995⟩,⟨(R Z1002 u92 92),(R u7 Z1973 7),(R u57 Z2926 57),Z4160⟩,⟨Z1194,Z2315,Z3495,Z1194⟩⟩,⟨⟨(R u65 Z405 65),(R u91 Z1572 91),Z2639,Z3876⟩,⟨(R u112 (R u76 Z778 76) 112),Z1828,Z2810,Z4047⟩,⟨(R Z1053 u69 69),Z2038,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1053 u69 69)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u92 92),(R u112 Z2358 112),Z3594,(R (R u90 (R Z1317 u89 89) 90) u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
