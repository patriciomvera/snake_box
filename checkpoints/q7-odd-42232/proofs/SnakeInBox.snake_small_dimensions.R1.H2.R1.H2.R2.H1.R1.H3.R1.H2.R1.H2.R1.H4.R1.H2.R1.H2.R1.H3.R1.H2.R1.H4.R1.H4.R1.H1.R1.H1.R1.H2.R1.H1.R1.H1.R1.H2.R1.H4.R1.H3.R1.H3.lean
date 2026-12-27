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
private def s2466443 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126458065109076) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 128106595147913) (lf 17114685647)) (node (lf 1695889) (lf 7583703087) (lf 1080978823360118928) (lf 3260685)) (node (lf 7895918115861830975622) (lf 101716973658265) (lf 120960977551514) (lf 14227767301)) (node (lf 14966579351) (lf 4228325409) (lf 7248314404) (lf 15704342545))) (node (node (node (lf 73733) (lf 128658296356966) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 129206509461699) (lf 17248952529)) (node (lf 1543675923) (lf 1482805) (lf 50583239802900) (lf 3277083)) (node (lf 7969822190145161576584) (lf 855787295844155546) (lf 121510733455517) (lf 139271)) (node (lf 2886000675) (lf 13624729795) (lf 136905372803273) (lf 139648178307096))) (node (node (lf 1630343) (lf 4094009387) (lf 13758980293) (lf 16711884985)) (node (lf 46731190509587) (lf 252231819058266134) (lf 122610110881991) (lf 3342661)) (node (lf 4093878299) (lf 4094074925) (lf 69825364418639) (lf 14228185172)) (node (lf 95119098552483) (lf 1630279) (lf 129758144315562) (lf 119858847760436))) (node (node (lf 1417361) (lf 3288719399) (lf 1712335) (lf 141304358969585)) (node (lf 7822230220957885309060) (lf 3825639465) (lf 1117012018962530504) (lf 1089543)) (node (lf 2214846491) (lf 8523341871) (lf 51683221176352) (lf 10201735192)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 132507057873069) (lf 116560715481146)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163589128) (lf 8560226109437932765320) (lf 1080992568866095278)) (node (lf 1433759) (lf 97318524526761) (lf 5704933395) (lf 3211535)) (node (lf 1253401) (lf 1116994424628641944) (lf 761947) (lf 14630469637)) (node (lf 2214846489) (lf 34088887451696) (lf 56631426072614) (lf 16643981329))) (node (node (node (lf 1122437) (lf 131957099724906) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 1679437) (lf 679987)) (node (lf 1812127763) (lf 270246767524986916) (lf 121510599237781) (lf 3162407)) (node (lf 10404368998033204142098) (lf 4094124085) (lf 6376087631) (lf 10201653272)) (node (lf 11476967587) (lf 46734412128323) (lf 1117024664621465800) (lf 117659019165736))) (node (node (lf 79791760533807327459983364) (lf 7315267629) (lf 15906513101) (lf 884796)) (node (lf 46732801155093) (lf 104465954168998) (lf 122060287959190) (lf 3162443)) (node (lf 6241394717) (lf 851282596235411612) (lf 140202699612367) (lf 14630838362)) (node (lf 810742502000967812) (lf 56630151028807) (lf 893035) (lf 136351522422836))) (node (node (lf 1417373) (lf 4228243495) (lf 14966972615) (lf 3187075)) (node (lf 47832446984211) (lf 66524279119913) (lf 1794139) (lf 1187973)) (node (lf 2080595991) (lf 69823216705567) (lf 876643) (lf 12214255633)) (node (lf 100617059377319) (lf 127008023109831) (lf 16175161575) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 1663051) (lf 1974385)) (node (lf 139273) (lf 3691421747) (lf 6107586627) (lf 3178773)) (node (lf 252219172996677640) (lf 2287666513556575436826) (lf 6241820749) (lf 15704342533)) (node (lf 270361) (lf 32989107322912) (lf 15503777959) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 139654083887216) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 7315497035) (lf 1745077)) (node (lf 3025491222364862709779) (lf 270246767524872212) (lf 990910679573102740) (lf 3260715)) (node (lf 120409073885339) (lf 4094124085) (lf 8523604055) (lf 12080701492)) (node (lf 2751766563) (lf 5704884293) (lf 1925227) (lf 131952670539816))) (node (node (lf 7379382255801213173892) (lf 11611234469) (lf 8707854109071898132676) (lf 2089087)) (node (lf 83418980840616371454885892) (lf 1515577) (lf 136903762043093) (lf 3211601)) (node (lf 10537361557) (lf 103915929829532) (lf 1004422578034032798) (lf 15704580202)) (node (lf 56627600613411) (lf 56630687948871) (lf 925805) (lf 116560447045686))) (node (node (lf 253969) (lf 11745452199) (lf 5436465225) (lf 3350935)) (node (lf 118207768879251) (lf 8120639513) (lf 423388948615282714) (lf 11275378728)) (node (lf 10805829787) (lf 140200551866551) (lf 6913024067) (lf 13422362641)) (node (lf 127005875298467) (lf 44535120453701) (lf 17114734823) (lf 119860189937736)))) (node (node (node (node (lf 1597587) (lf 128657491050586) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 120410416455883) (lf 62129655382064)) (node (lf 1187977) (lf 3959873587) (lf 51132995624981) (lf 3211543)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 761885) (lf 16643981317)) (node (lf 1335331) (lf 6644342851) (lf 132506789404841) (lf 119856968712216))) (node (node (lf 581639) (lf 1053944579064422562) (lf 6241755205) (lf 17249018073)) (node (lf 84672462880915) (lf 1499191) (lf 51682885648454) (lf 3309873)) (node (lf 837756402579759250) (lf 4094074909) (lf 52232909938767) (lf 12483354682)) (node (lf 3020234789) (lf 918844288368394372) (lf 59380809154602) (lf 102266661453876))) (node (node (lf 630801) (lf 15906349229) (lf 5302214727) (lf 8523595838)) (node (lf 99516339626131) (lf 3825655833) (lf 136903762043033) (lf 3252619)) (node (lf 12684861589) (lf 8523341883) (lf 6376103969) (lf 16644104312)) (node (lf 56628003266595) (lf 118210990497987) (lf 7584194605) (lf 131953610063926))) (node (node (lf 647199) (lf 1433767) (lf 7583965257) (lf 3260681)) (node (lf 118208171532435) (lf 136901614297269) (lf 122610245001371) (lf 12482723845)) (node (lf 10671579287) (lf 140200551833759) (lf 7315431461) (lf 14630469649)) (node (lf 8486322024707362447494) (lf 43985364631560) (lf 17114734767) (lf 136352864600136))))) (node (node (node (node (node (lf 286739) (lf 128657088397396) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 128107668906181) (lf 17114685615)) (node (lf 1302663) (lf 7583703085) (lf 5839167571) (lf 3293453)) (node (lf 7896026202252887867526) (lf 136901614182553) (lf 122060489179290) (lf 14228168788)) (node (lf 14966841503) (lf 4228259873) (lf 1892455) (lf 15704662122))) (node (node (node (lf 172037) (lf 131956831289446) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 129207314800843) (lf 17248952497)) (node (lf 1812111379) (lf 33538661834789) (lf 46734747664404) (lf 3195173)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 121510263619740) (lf 1105937)) (node (lf 3422871587) (lf 111063963566275) (lf 136905372803241) (lf 98967321215016))) (node (node (lf 1122313) (lf 7315234859) (lf 14832738507) (lf 1153058409375531192)) (node (lf 46732801122323) (lf 279253966913847318) (lf 122610110881943) (lf 3227975)) (node (lf 6241361947) (lf 4094074909) (lf 122610245099727) (lf 14362001415)) (node (lf 99517145063587) (lf 47833655337027) (lf 1941613) (lf 126455917625396))) (node (node (lf 1679505) (lf 4228259887) (lf 13893198023) (lf 17249059056)) (node (lf 1237015) (lf 3825639449) (lf 1117012018962530456) (lf 1106053)) (node (lf 2214846487) (lf 8523341855) (lf 6308888608) (lf 11274616849)) (node (lf 96218610196643) (lf 118211393151171) (lf 131957302051020) (lf 117660227125306)))) (node (node (node (node (lf 1204357) (lf 119861129461846) (lf 1204357) (lf 1204357)) (lf 252227970163572744) (lf 8560262138234951729288) (lf 1144046262452601006)) (node (lf 1695903) (lf 132503030849705) (lf 6107619411) (lf 3244303)) (node (lf 252219172996694036) (lf 1116994424494424216) (lf 6241869909) (lf 14630821978)) (node (lf 270367) (lf 34088887451680) (lf 6912786470) (lf 17046683665))) (node (node (node (lf 1220741) (lf 136355146301546) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 5436448843) (lf 6577340466)) (node (lf 3422740499) (lf 270246767524986900) (lf 14832804037) (lf 3211559)) (node (lf 10404369013426501156891) (lf 4094124077) (lf 8523604059) (lf 11274616839)) (node (lf 11476983971) (lf 5704818755) (lf 1117024664621465768) (lf 119858042454056))) (node (node (lf 79791760605864921497911300) (lf 4094009381) (lf 14832738501) (lf 753724)) (node (lf 46732801187861) (lf 104465954168982) (lf 118761685827734) (lf 3195211)) (node (lf 4093878293) (lf 103916332548268) (lf 140202699612319) (lf 15435874311)) (node (lf 810742502202318980) (lf 56630687899719) (lf 7315742797) (lf 139650057355316))) (node (node (lf 1679517) (lf 11879702695) (lf 1695943) (lf 3195139)) (node (lf 47832447049751) (lf 66524279119897) (lf 52233044189259) (lf 10200743941)) (node (lf 4228112411) (lf 69823216672815) (lf 811075) (lf 12215001142)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 17114734827) (lf 136351925076026)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 7584186448)) (node (lf 270353) (lf 3959857203) (lf 6107586579) (lf 3195157)) (node (lf 119307280507029) (lf 279256166205636650) (lf 761941) (lf 15704563818)) (node (lf 88521290514576) (lf 4765294659) (lf 127558852591782) (lf 100065759117336))) (node (node (node (lf 73735) (lf 139654620758136) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 5436448837) (lf 16644735156)) (node (lf 10134659219) (lf 12685090997) (lf 1761367) (lf 3309867)) (node (lf 120407194820755) (lf 4094124077) (lf 6376054815) (lf 12214255623)) (node (lf 3020202019) (lf 97926090784102505085681668) (lf 59930565173291) (lf 136350717116456))) (node (node (lf 7379454313395251101828) (lf 12684992683) (lf 1695823) (lf 1040478)) (node (lf 86321931657363) (lf 3825655861) (lf 119311441764505) (lf 3342673)) (node (lf 14832345243) (lf 1564735) (lf 1144036915530023070) (lf 16107044871)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 7584194637) (lf 117659958689846))) (node (node (lf 385041) (lf 12819226795) (lf 7583965263) (lf 3178761)) (node (lf 100615985504407) (lf 66524279021593) (lf 414381199000682522) (lf 12080021509)) (node (lf 10805829783) (lf 140200551866543) (lf 6913024035) (lf 14227767313)) (node (lf 127005875364007) (lf 44535120453641) (lf 16175128783) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 131956025983066) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 120410282221763) (lf 17248952557)) (node (lf 1319057) (lf 3691405347) (lf 46734814781461) (lf 3277079)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 6241820749) (lf 16644087928)) (node (lf 2617548835) (lf 3615931174303144902723) (lf 136904835915977) (lf 126454038577176))) (node (node (lf 1122439) (lf 1417261) (lf 7315497029) (lf 17249018041)) (node (lf 1220629) (lf 34638307581975) (lf 51682885648406) (lf 3350935)) (node (lf 981871590655615122) (lf 499765) (lf 69825364451415) (lf 13422362631)) (node (lf 3557105701) (lf 954873085387358340) (lf 58830449360938) (lf 109963242962996))) (node (node (lf 368669) (lf 8707709976289488486564) (lf 6375989323) (lf 17249067199)) (node (lf 117108525703317) (lf 8120639543) (lf 119311307448473) (lf 3187075)) (node (lf 14832345237) (lf 4228309039) (lf 6241787937) (lf 17046683655)) (node (lf 56628540137507) (lf 127007083520195) (lf 893005) (lf 136351656640566))) (node (node (lf 9961593105864873607174) (lf 1564847) (lf 101553901283135817486237712) (lf 3178765)) (node (lf 118209782145171) (lf 101717107875993) (lf 122060556427466) (lf 12483338298)) (node (lf 12819095707) (lf 1144019321196232862) (lf 7248560196) (lf 14630920282)) (node (lf 8486322024707295297670) (lf 43985364615176) (lf 17114685671) (lf 139651399532616))))) (node (node (node (node (node (lf 548883) (lf 131955623329876) (lf 548883) (lf 548883)) (lf 252227970163589156) (lf 8560262142083443769540) (lf 17114652879)) (node (lf 1433735) (lf 7583703081) (lf 6107603027) (lf 3326221)) (node (lf 7896026205551489900678) (lf 1116994424628740264) (lf 1810525) (lf 14362001413)) (node (lf 8191210140627843104918) (lf 4094107681) (lf 6913015878) (lf 16107044881))) (node (node (node (lf 303109) (lf 136354877866086) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 129207314768067) (lf 811091)) (node (lf 3422724115) (lf 33538661834773) (lf 50583239688212) (lf 3227941)) (node (lf 1269787) (lf 104466155389082) (lf 1826911) (lf 1187975)) (node (lf 6644129827) (lf 1613893) (lf 132506789159081) (lf 102265856147496))) (node (node (lf 40134926082057) (lf 3288703013) (lf 14027432133) (lf 7315628093)) (node (lf 29139004497941) (lf 105015777091735) (lf 122609976533143) (lf 3260743)) (node (lf 2214830101) (lf 103916399665325) (lf 140202699612375) (lf 14362402902)) (node (lf 99517413531813) (lf 56629748359235) (lf 7584194667) (lf 128654940913716))) (node (node (lf 1286277) (lf 3154468903) (lf 14966972619) (lf 17249009904)) (node (lf 30238247673875) (lf 8120639541) (lf 1117012018962432152) (lf 139269)) (node (lf 4228128799) (lf 69823216705591) (lf 6174670880) (lf 12080021521)) (node (lf 100616656707747) (lf 127007486173379) (lf 131957302050988) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 8560262142083443769480) (lf 1144046262184165550)) (node (lf 1695919) (lf 132503030833321) (lf 5839151171) (lf 3293455)) (node (lf 252215324504653832) (lf 1531963) (lf 6241869901) (lf 15435874309)) (node (lf 2214830105) (lf 34088887386144) (lf 56631426072614) (lf 17046839422))) (node (node (node (lf 1351813) (lf 139653681234026) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 5167996997) (lf 2040021)) (node (lf 3422773267) (lf 252230719546621972) (lf 14832803989) (lf 3227943)) (node (lf 120407194837147) (lf 499771) (lf 6376087583) (lf 11275395112)) (node (lf 93469629776035) (lf 5167980613) (lf 1117020816129196200) (lf 126455112319016))) (node (node (lf 110512261243017) (lf 7315234853) (lf 15906480325) (lf 7248511036)) (node (lf 83417800140907063963435012) (lf 101167352037526) (lf 122060220711062) (lf 3342667)) (node (lf 6241361941) (lf 103916332548252) (lf 140202699579599) (lf 15436144742)) (node (lf 1368103) (lf 47834057990211) (lf 7315742765) (lf 102266795671606))) (node (node (lf 1679533) (lf 12819243183) (lf 1827023) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 3825541145) (lf 51133398278171) (lf 10201636888)) (node (lf 6375596059) (lf 105015911309487) (lf 811043) (lf 12482723857)) (node (lf 100617059360931) (lf 8486466157489704943750) (lf 16175161551) (lf 139650460008506)))) (node (node (node (node (lf 1597575) (lf 139652339056726) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 12175328513094859710530) (lf 7584186416)) (node (lf 401425) (lf 3557187619) (lf 1744981) (lf 3227925)) (node (lf 119307817394327) (lf 279256166205636634) (lf 6241820701) (lf 16107044869)) (node (lf 88521290481808) (lf 5033730115) (lf 136905372803303) (lf 102264782405656))) (node (node (lf 188423) (lf 837765199746654370) (lf 6241787981) (lf 2039929)) (node (lf 10403094675) (lf 12685058213) (lf 52232641470535) (lf 3178801)) (node (lf 120409073901723) (lf 4094124061) (lf 8523604047) (lf 12214919222)) (node (lf 3557072931) (lf 117111478853827) (lf 59380809351242) (lf 139649252048936))) (node (node (lf 237585) (lf 12684992677) (lf 5436465223) (lf 1040446)) (node (lf 99516071190675) (lf 31339772813353) (lf 136903762043081) (lf 3318163)) (node (lf 10805813397) (lf 4228341815) (lf 1144036915261587614) (lf 16107233392)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 7584194605) (lf 126456051843126))) (node (node (lf 647185) (lf 1433771) (lf 5436448841) (lf 3211529)) (node (lf 118208171548823) (lf 101717107974313) (lf 122610379350219) (lf 12080685108)) (node (lf 12819112095) (lf 140200551866527) (lf 7315677253) (lf 14228267092)) (node (lf 6715398561535624495238) (lf 43985364631620) (lf 16175128751) (lf 128656283091016)))) (node (node (node (node (lf 873787397950718084) (lf 136354072559706) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 129207314784459) (lf 17248952553)) (node (lf 1450129) (lf 3691405331) (lf 51132995510293) (lf 3162395)) (node (lf 7969822190145161576596) (lf 104466222637226) (lf 6241820701) (lf 17046683653)) (node (lf 2885984291) (lf 13356277955) (lf 136904835915945) (lf 131951596797976))) (node (node (lf 1237127) (lf 3288703019) (lf 7315628109) (lf 16712016089)) (node (lf 29138736029715) (lf 279253966913945638) (lf 47834259308566) (lf 3178821)) (node (lf 1286173) (lf 499757) (lf 69825364451407) (lf 13422878792)) (node (lf 3557138469) (lf 954875284410613892) (lf 15906726091) (lf 116560312827956))) (node (node (lf 9887797121271134814212) (lf 1433647) (lf 6375989319) (lf 17114587327)) (node (lf 6641530511650192507012) (lf 66524279136297) (lf 136903762026649) (lf 3219847)) (node (lf 14832607389) (lf 4228309023) (lf 6308986960) (lf 17046757502)) (node (lf 56628540203047) (lf 118211393167559) (lf 892973) (lf 139650191573046))) (node (node (lf 1302673) (lf 1450033) (lf 132505178595529) (lf 3195149)) (node (lf 118209782210711) (lf 136901614297257) (lf 122060556427418) (lf 13422362629)) (node (lf 14966579355) (lf 1144019320927797406) (lf 7248560164) (lf 15435874321)) (node (lf 1384489) (lf 128106595147973) (lf 15772475599) (lf 117661971955796))))) (node (node (node (node (node (lf 548899) (lf 136353669906516) (lf 548899) (lf 548899)) (lf 252224121671548936) (lf 7969930299079227113608) (lf 17114652847)) (node (lf 1695879) (lf 91882494582086001678942224) (lf 5704933443) (lf 3162383)) (node (lf 7896026205551422750854) (lf 1116994424628740248) (lf 6241869909) (lf 14362386518)) (node (lf 1318945) (lf 4094042145) (lf 6913015846) (lf 16107315312))) (node (node (node (lf 565253) (lf 139653412798566) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 1053955576194228418) (lf 811059)) (node (lf 5570207763) (lf 33538661720085) (lf 14832836821) (lf 3326245)) (node (lf 10404224882845128286226) (lf 1548349) (lf 6376087639) (lf 10200743943)) (node (lf 11208532131) (lf 4899512387) (lf 136904835670185) (lf 116559507521576))) (node (node (lf 79790579942186610048679940) (lf 4094042157) (lf 14832771277) (lf 884828)) (node (lf 46731190542357) (lf 105015642742935) (lf 122060287959238) (lf 3342663)) (node (lf 4093911069) (lf 103916399665309) (lf 122610245099679) (lf 14630469639)) (node (lf 774711505958748292) (lf 47834058006599) (lf 7584194667) (lf 131953475846196))) (node (node (lf 1417349) (lf 4228243499) (lf 1695947) (lf 3162371)) (node (lf 47832447000599) (lf 31339638497305) (lf 1117012018828214424) (lf 1089553)) (node (lf 6375612447) (lf 69823216705583) (lf 843875) (lf 12080783412)) (node (lf 127004935774371) (lf 127008023044291) (lf 131957301805228) (lf 128655343566906)))) (node (node (node (node (lf 1597573) (lf 128657222615126) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 8560262142083443753096) (lf 1144042963649282222)) (node (lf 927837191354318982) (lf 1080961229026328720) (lf 5839151123) (lf 3326223)) (node (lf 252219172996694024) (lf 33539064487963) (lf 6241869853) (lf 15436128358)) (node (lf 270365) (lf 34088618950688) (lf 15638257863) (lf 92369177608216))) (node (node (node (lf 1613957) (lf 136355548954736) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 6241755211) (lf 2039989)) (node (lf 5570256915) (lf 270245118056103956) (lf 14295802005) (lf 3162411)) (node (lf 120407060603027) (lf 33539064504349) (lf 6376054863) (lf 12080021511)) (node (lf 1351717) (lf 5704851525) (lf 1117024664621220008) (lf 128654135607336))) (node (node (lf 6198790635083801870468) (lf 7315365933) (lf 15906611405) (lf 7248511036)) (node (lf 83418980732527781374738436) (lf 104465886920854) (lf 119311441764553) (lf 3178833)) (node (lf 6241624093) (lf 103916332482716) (lf 140202699579551) (lf 15704342535)) (node (lf 30239321546787) (lf 56630687883331) (lf 7315742797) (lf 109963377180726))) (node (node (lf 918828892453732484) (lf 1450159) (lf 1712209) (lf 3227907)) (node (lf 84023517546408279781031942) (lf 8120639529) (lf 423388948615282762) (lf 11274616837)) (node (lf 6375858207) (lf 105015911309471) (lf 7181492323) (lf 12483436602)) (node (lf 127005338427555) (lf 1646665) (lf 16175161519) (lf 116561655005256)))) (node (node (node (node (lf 1335443) (lf 126458467762266) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 12175328519692063703115) (lf 7583957040)) (node (lf 663569) (lf 3557187603) (lf 51132995625029) (lf 3277077)) (node (lf 119309428007063) (lf 270248416591036442) (lf 761933) (lf 16107217008)) (node (lf 88521156264080) (lf 5570601027) (lf 132506789404873) (lf 116558433779736))) (node (node (lf 319495) (lf 1053937981860438178) (lf 7315529805) (lf 17249018089)) (node (lf 10403111059) (lf 846777897163456660) (lf 52232641372183) (lf 3211569)) (node (lf 120409073868947) (lf 4094074925) (lf 8523603999) (lf 12482723847)) (node (lf 29140078370853) (lf 117111747322053) (lf 59380809351210) (lf 100067638165556))) (node (node (lf 368657) (lf 15906218149) (lf 6376005711) (lf 8523595838)) (node (lf 117108257235091) (lf 66524279136309) (lf 119311441666201) (lf 3285391)) (node (lf 12684894365) (lf 4228341791) (lf 6376104017) (lf 16643981319)) (node (lf 56628540153895) (lf 113812943986883) (lf 7584194637) (lf 128655075131446))) (node (node (lf 385055) (lf 12819226791) (lf 7583965261) (lf 3227913)) (node (lf 118209782161559) (lf 101717107974297) (lf 122610379350171) (lf 12214902838)) (node (lf 14966595743) (lf 140200551833775) (lf 7315677221) (lf 14362001425)) (node (lf 8486285992611741450374) (lf 40136872591368) (lf 17114734799) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 139652607492186) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 120410416439491) (lf 16175145169)) (node (lf 1712273) (lf 3959840803) (lf 50583239802948) (lf 3195163)) (node (lf 7969822186296669536392) (lf 104466222637210) (lf 121510733455565) (lf 17046741118)) (node (lf 3422855203) (lf 13624713411) (lf 128108608430249) (lf 136349643374616))) (node (node (lf 1368199) (lf 3020251173) (lf 14027432139) (lf 16712016057)) (node (lf 46730922074131) (lf 279253966913945622) (lf 51682885550102) (lf 3227973)) (node (lf 2214830107) (lf 499741) (lf 69825364451359) (lf 14227767303)) (node (lf 88253503491431971867082756) (lf 954875284611965060) (lf 15772246187) (lf 117659824472116))) (node (node (lf 1286289) (lf 3288719403) (lf 14027448523) (lf 140754602934462)) (node (lf 7822230220957683957892) (lf 66524279136281) (lf 136903761928345) (lf 1105925)) (node (lf 1302559) (lf 8523341879) (lf 6308986912) (lf 10200743953)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 132507057873101) (lf 109963645616186))) (node (node (lf 1433745) (lf 3288719401) (lf 132505178579145) (lf 3244301)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 999920078253801626) (lf 13422862408)) (node (lf 12819095703) (lf 4228358177) (lf 6577225764) (lf 15436226662)) (node (lf 26940786663461) (lf 128107668906183) (lf 15772475567) (lf 119860995244116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d616d82e50f6d 0x1ea41bc0f70995 0x1b7434448398d12 0x20ee004807b0cd6) (w 0xe8a41ec1db03ba 0xf5e1eb883f883e 0x1922420c3e1098d 0x21162e888438676)) (q (w 0x13ea423c3650ca9 0x212e21188498a92 0x19ea426c1af0af9 0x174333884f8db6) (w 0x10942e048518012 0x199e333800890a7 0x19f242ac6690186 0x1a2442bc05d0cda))) (q (q (w 0x21660eb82bc8d13 0x13f242dc0e7057d 0x3a441e485d826e 0x15a42dd485f81d6) (w 0x218613d808e8b77 0x16d2431c5c91085 0x164a432c5690b92 0x23a433c1e70b3a)) (q (w 0x2182434c60708d6 0x1b6c35e486188d6 0x15ac004486b8d92 0x15f2336c66d0cd6) (w 0xebc2bf486d8ace 0xa4c19882a890df 0x1a8436b86b090e3 0xf842cd85928d63)))) (q (q (q (w 0x21d617c82cc90e7 0x122c29c83d10971 0x1b0e36c86c28a73 0x161243bc3e10b25) (w 0x8c156487987a2 0x1b64356487b804a 0x21f62b3857e8d5b 0x161243fc027004a)) (q (w 0x142432548818792 0x22162a284cc9107 0x1332443c2f50599 0x14ac32b48898a8e) (w 0x22362a284fc9117 0x1292447c5250cad 0x108c28148918a26 0xcb432548938a86))) (q (q (w 0x8c24184a2912b 0x17444364897804e 0x1a7e36e869e9133 0x1a7244dc18306f9) (w 0x14d4329469d8db6 0x227e1e08584913b 0x2286171862f0de5 0x442451c277011d)) (q (w 0x221a452c0230042 0xbc445248a783d6 0x14c432b48a58322 0x22ae2b385869153) (w 0x1612456c5670b11 0x21fc38648af8ace 0x22ce09b83249163 0xab245ac1910221))))) (q (q (q (q (w 0x174432348b78522 0x8c01088b49173 0x156e2ad83fa9177 0x140a450c8a11175) (w 0x149c27848bb826e 0x11e42b148bd8916 0x23061988314917f 0x19c603d86710d1d)) (q (w 0x1a3e01380231121 0x1c62448c4570ca5 0x22da450c8a1114a 0x1922452c0250046) (w 0x230e19688b78ba2 0x15bc462c3cb0b09 0x23261af8656918f 0x2322465c33b1105))) (q (q (w 0x225c38048cd8a62 0x23460e682cc919f 0x157a469c35f0ca9 0x172438848d58a4a) (w 0x2366293855e91af 0x229246dc1e50599 0x7ac16648a585ae 0x237e1f084ca91bb)) (q (w 0x132a470c1750595 0x189443748e389a6 0x239e22583bc91cb 0xf9c2c985f503e9) (w 0x3f404741f58036 0x7d426685f50be6 0x1a41a541f587ce 0x11041de434b869a)))) (q (q (q (w 0x1b6c364434d873e 0x23a61d7857a8d93 0xaaa475c5c70c8d 0xcec32548ed8192) (w 0x23c62e4864691df 0x199a479c3cb0971 0x144c32346678cd2 0x1e0c47ac5c90cd3)) (q (w 0x120c06484a091ef 0x18c4431876691f3 0x23de3c188f70eea 0x23a233dc67b00b9) (w 0x64408548fb8b8a 0xb94438410b8192 0x23fe0c8810e91fb 0x184a480c3290715))) (q (q (w 0x9141c8490388f2 0x213c35449058496 0x9141c4484f80ba 0x1a26344807a920f) (w 0x1b743354909831e 0x1aae00486ab0cd7 0x15ea485c353059d 0xb0a486c5690b8a)) (q (w 0x1724324490f86be 0x172c1d8857a9223 0x122442845cb8ad2 0x17243264913890e) (w 0xeb61d6857a8c9b 0x194a48ac3cb0b11 0x109c28049178a62 0x246e0c8838a9233)))))) (q (q (q (q (q (w 0x109c281491d86b2 0x248621384fa923f 0x164a491c5690af9 0x120c315492583e2) (w 0x24a624184a0924f 0x1572495c2fd0599 0x120c24f492d8a4e 0x24c6289849e925f)) (q (w 0x1852499c3af093d 0x39c25d4935850a 0x23ee2b488fa926f 0x157a49cc4830975) (w 0x6ec156493b8322 0x24fe1428208927b 0x192a4a0c1bb10f9 0x120c4794943864e))) (q (q (w 0x159c0ed8586928b 0x252607b8120928f 0x161a4a5c1bb0551 0x170c2bd494d83ae) (w 0x25460dd886c929f 0x238a4a9c37f0abd 0xa44154495581ee 0x25662b7858492af)) (q (w 0x1e0a4adc3310c95 0x170c323495d8bd6 0x258607184ba92bf 0x15ea4b1c5d10c9d) (w 0x38c15f49658ba2 0x6409b891e92cf 0x25ae295893a92d3 0x11e44b6c1910ac9)))) (q (q (q (w 0x25c61e584bc92df 0xaf2345c68b00f5 0x162a4b9c2bf10be 0x1714491458b8576) (w 0x25de1e588ae92eb 0x19524bcc3590ca9 0xebc1fa497b86a6 0x159c2e888e887eb)) (q (w 0x25fe2e8861292fb 0x247e00c80b7123d 0x260614882d7057d 0x148a4c1c1470abd) (w 0x141447787670c62 0x24ca031c05f00c6 0x159c4b249858906 0x26261b882ce930f))) (q (q (w 0x109a4c5c2930551 0x1b6c343498d873e 0x159c2b488208d0f 0x26460bf84cc931f) (w 0x1f324c9c759011d 0x197a4cac2930522 0x1214499499786f2 0x228e01f88a29333)) (q (w 0x23a24cdc3550579 0xcb43f3499d8ace 0x26862e38612933f 0x115425c49a388f2) (w 0x103a4d2c52f0ac6 0x192a107c211041e 0x260e28c82119306 0xb3a4d3c3cb097d))))) (q (q (q (q (w 0x7ac16449a983e2 0x1ec34386b49357 0x178c03685e48d6b 0x179631284bc8bc7) (w 0x20124d6c48b0ffd 0x10841d149af8ba2 0x26c619386488843 0x194a2f2c5e50b09)) (q (w 0x8cc18e49b38a4a 0x26de2958652936b 0x26e62d384d50c85 0x4824ddc5090c8d) (w 0xc724dec04d09be 0x17444d849bf846e 0x270602681189363 0x37a4e1c1a90391))) (q (q (w 0x190a4e2c0b502a2 0x24da4e3c5a709be 0xc9c18e49c98c52 0x2736118831c9397) (w 0x273e13182610579 0x19fc35fc6d90d7d 0x224e8c05d0766 0x145c323466b8cd6)) (q (w 0x275628487fe93a7 0x1a0a4ebc5c70c91 0xaaa341c05d0daa 0xd0c15549d9829a) (w 0x14dc32b40c5818a 0x27761a1864a93b7 0x177402e49df8a32 0x19f636e867d0bb6)))) (q (q (q (w 0x1ea2f2c3cb0bc9 0x53432546878d0e 0x177c2f0806e93c3 0x279624587fc93c7) (w 0x48a4f3c17d063d 0x108c27d49e9809a 0x27b6036835093d7 0xe2a4f7c15d0a46)) (q (w 0xd324f8c19105c6 0x11044c6434d805e 0x271601589c4931b 0x7220e3c02d038d) (w 0xbc1df41c9805a 0xee601783b8877f 0x7da1dec02f0779 0xfc0fd41f7807e))) (q (q (w 0x64e04d819283f7 0xa3a0e5c02d0395 0xac070409d813a 0x41e01e810681c3) (w 0x40a0fcc03f03f1 0xf40824103807a 0x40601e8100820b 0x218207fc03d01fd)) (q (w 0xec028428f8082 0x65e04d819680a3 0x652027c03b009d 0xac06f409b8136) (w 0x37601580dc81bf 0x14a04fc09f0901 0xbc1dd40538076 0xeee02083ea832b))))))) (q (q (q (q (q (q (w 0x239a1f5c04107d9 0x9444e143ed805e 0x33601180cc8903 0x11ea025c0210095) (w 0x84023447b812e 0x860108048808f 0xf52024c0270765 0xe41e943b38072)) (q (w 0x77e01b81de87a7 0x3ba0f0c03703c1 0x940df40ef806a 0x34601180d0837f) (w 0xa1a067c023019d 0xd40764287812a 0xf56020886881db 0x271a430c3031379))) (q (q (w 0xdc41e48698606 0x217e01a885e907b 0x220fac01503e9 0x1a0402e40098cde) (w 0x19fe33f805c8cdf 0x1ea02ec68500b9 0x1b6c354407b8d1a 0x1a1636d86ae8d03)) (q (w 0x1a8a346c6dd0d25 0x1b7436546938dba 0x19de36c86768d47 0x1a9234ac6d90d29) (w 0x1b6400446a58db2 0x19e636b86788013 0x19ba354c6d70d89 0x1b5403d466f8dae)))) (q (q (q (w 0x1a9e35d86a680f7 0x7202ec6bb00b9 0x21c00e403d807a 0x1abe36f801c810f) (w 0x72018c0310039 0xfc00e403b8076 0x106020801c807f 0x72041c0830039)) (q (w 0x1c8c00e4085810a 0x1b16392801c8d77 0x72365c7490039 0x1cb400e46d58e72) (w 0x1b663a6801c8daf 0x7236dc7290039 0x1cf400e46dd8e62 0x1c8e3a8801c8dbf))) (q (q (w 0x72392c75d0039 0x1cd400e47298eb2 0x1cc63a0801c8e5b 0x7239ac7450039) (w 0x44047401d8eaa 0x4e009808e8023 0x23a00ac015011d 0xcc025408f8dc6)) (q (w 0x11e01980468097 0x12a010c0330041 0x244023404b8122 0x860488020808f) (w 0x13a028c02900a1 0xa4029404f8052 0x1206016848080a7 0xc2357c01f0d5d))))) (q (q (q (q (w 0xa401d40318dc2 0x1aee37386ba8077 0x23a362c6e90d89 0x1c2c365408f8dd2) (w 0x1b5637d86d48d97 0x1b6236bc6f10dad 0x1bb436d46d98e1e 0x1b7637a86dc8db7)) (q (w 0x1c8a36fc6ff0dbd 0x1c7c39246e38e26 0x1c2e38d87288dd3 0x1cc2389c6f70e59) (w 0x1c1c39a47238e06 0x7638b801c8e4b 0xe42394c1b910d9 0xe8a396c19105da))) (q (q (w 0xb844a54731884a 0x6ec43847358526 0x1cf603581388e73 0xb2a3a0c5090d95) (w 0x264029474581f6 0x2661db840680a7 0x15523a4c1810201 0x1724414474d8112)) (q (w 0x15a42bd47518ba2 0x24423acc6e30eab 0x17242bd475d865a 0x20b2473c98f10e3) (w 0x5f409c494b8eaa 0x270e2e4882c937b 0xd6432b494b9296 0x27ce07f84ca938f)))) (q (q (q (w 0xfaa4fac56f0b0d 0xf426549f788d2 0x9e40d649f98082 0x17243eb49fb84ea) (w 0x27fe07384be93fb 0xc52500c9110dc5 0xaf2501c7e706aa 0xca439a4a058532)) (q (w 0xbbc17287a28e6b 0x1f0429387be940f 0x282e2b3862a9413 0x127a506c5671001) (w 0x1ca2507c5110762 0x4fc0934a118b9a 0x1b2a09fc1630152 0x1dec00a80110026))) (q (q (w 0x25c04985628ef7 0x28561aa87dc9427 0x19fa50bc43d0cf5 0xd9c3444a198d2a) (w 0x15bc3154a1b86d2 0x287e28384a0943b 0x288641484790fe9 0x27d2511c2850c2d)) (q (w 0x6dc1544a2583ae 0x289e07b82ca836f 0x20ea23ac4750ab9 0x1322514c1d503a2) (w 0x28b62698a2b81ee 0x28be3be874b0d11 0x24ca249c4930011 0x199a518c4850a0e)))))) (q (q (q (q (q (w 0x15fa519c4870912 0x215a24dc6250936 0x2632288c5150a22 0x6ec2c04a3588ca) (w 0x28e60dd898a946f 0x11de2e984770c25 0x28ee00a8011007d 0x84251ec0cb0555)) (q (w 0x1ac411042118a2a 0xea424f45158252 0x30c25043a9890e 0xea400486b18912) (w 0x1a2c41c867b0a22 0x49418a4a3f8d0e 0xebc472849e9483 0x24404a820a91cb))) (q (q (w 0x7c41f48a3a9487 0x237e26b88de948b 0x120c40a4a4781ee 0x292e19489f09493) (w 0x19dc0e88021040d 0x30c33d867f0cce 0x14441d44a4d8196 0x20e434580090cf6)) (q (w 0x12243354a4f8d0e 0x14c449c4a51890e 0x19b62b6866c94a7 0x295633d83a90cd5) (w 0x295e1d78a51093d 0x1eda52cc3af07ed 0x3043354a5b83ae 0x127c1d883ab0cf6)))) (q (q (q (w 0x20e42888a510942 0x15a43e24a518d0e 0x1a1c52a883894bb 0x297e289895a94ab) (w 0x190a2a0c5410ca5 0x28e2530c4df0b36 0x177433d4a3985d2 0x123c05484ba94c7)) (q (w 0x16ce2d9822094cb 0x33a533c4710ac5 0x123c25d4a698006 0x145c23a4a6b8142) (w 0x29b650c80ce88eb 0x1b5a537c0130e15 0x14bc41c4a718026 0xf1c1fc4a7382de))) (q (q (w 0x18b4419447188e2 0x25e439c87b494eb 0x5a405481288e73 0x1ce41748a748153) (w 0x297c4bc87b51012 0x1ce6284895a82d3 0x215a4eac51313a9 0x29d61b388390bb6)) (q (w 0x1b7253bc5131129 0x1d9c00880150026 0x246e196891a8ecf 0xccc53cc5dd0c91) (w 0x1bcc53a4a7b90ae 0x14d429b87650e5e 0x191c19983350caa 0x29ec41c4a758c96))))) (q (q (q (q (w 0x1d9439786f306ce 0x29d428b85190caa 0x1a221b3c5370a6a 0xd9c4e34a75886e) (w 0x1ef20b4c1690f96 0x177439443678c5a 0x1924121831294f7 0x24c2b24a7d8666)) (q (w 0xcbc4ec4a7f812e 0x2d406e432f8526 0x6ec10340dd82a2 0x157a4ecc033006e) (w 0x1402540c563086a 0x1a141104a8382fa 0x2a1e34a80ce950b 0x2102541ca8309f5))) (q (q (w 0x120c25c484189aa 0x4840aa81929513 0xcc445b4a8b823e 0x2a3624684b8916f) (w 0x2a3e3b9851314fd 0x209a0d2c1a50b65 0x5342af45b38ace 0xf0c5464a91831e)) (q (w 0x2a56242849e9527 0xee254bc3311471 0x161a54cc39f0882 0x28aa0e8c57303a2) (w 0x144c45c4a9b89ae 0xccc2ec8648953b 0x260c23a867a953f 0x146419a864a88eb)))) (q (q (q (w 0x2a8423b867a9543 0x144c1b34aa3953e 0x161431284b886cf 0x215433d4aa58796) (w 0x2a9e02e86d290ab 0x2aa601c80350979 0x185a521c1bb1485 0x25d2555c097012a)) (q (w 0x11452c4aad8376 0x2ac607682be955f 0x2a2559c2e311d9 0x174430c4ab58d3a) (w 0x67411f82208c33 0x2ade17180ce847f 0x194a55cc48509e1 0xfec3b8453d8a7a))) (q (q (w 0xf255dc0970122 0x85a55ec013002a 0x12f255fc1eb05fa 0x20e21e1c48d0786) (w 0x3fa246c45d02de 0xcc41554ac182f2 0x2b1613488aa9587 0x174430983f10af5)) (q (w 0x215c24643f18ace 0xe4c29883d2958f 0x19c4363857b08ba 0x5bc2b385d11556) (w 0xfc401c8655158a 0x2b1a1f8c65308ba 0xfc42c246c78072 0xa5431543f18ace)))))))) (q (q (q (q (q (q (q (w 0xd0453c4aab8ada 0x574221806e8683 0x12253cc4fd0a06 0xdc418e4ac5885a) (w 0x2b2631382a8958f 0x2b2e19f818d0721 0x99613281a1043d 0x2b3618f82530649)) (q (w 0x20ea4ffc52f13fd 0x248a41dc3cf07a2 0xcf43274923837a 0x5dc0c94acf8bba) (w 0x2b4e232850095a3 0x7256ac5130c95 0xeac4284ad78ba2 0x5cc0c94ad98762))) (q (q (w 0x1b6a0b9c123023e 0x9ac04e4adb85c6 0xa401682170436 0x15b43334add80ce) (w 0x17dc0474adf8ad6 0x61c08c4ae18bf2 0x5ca572c0e315c7 0x2b9e032802b0052)) (q (w 0x1c3a574c1bb0af9 0x15d424f4aeb87c2 0x12741564aed8c56 0x2bc6576864695df) (w 0x1b6a579c11b0dd9 0xdac32a4af58322 0x2bde23c856486d7 0x23a57cc3310c91)))) (q (q (q (w 0xcb43244afb8c0e 0x53c0a5892895fb 0x5240a2892895ff 0x24ba580caff0716) (w 0x276a21ac433086a 0x13ec3a0436986d2 0x3c006800b0a0a 0x2b0e0648ac293b7)) (q (w 0x12ea581c54b09f5 0x15cc3154b0581d6 0x8c40474b079076 0x2c2e1ca84129613) (w 0x2c22586c51b0c8d 0x28c0934b0988a6 0x2c4621c8646961f 0x122589c5db146e))) (q (q (w 0x1af433980210192 0xc9c282864a962b 0x2c66064893c962f 0x23b2533c52f14cd) (w 0x115c53a48ed8676 0x7c49d864f0aca 0x29d60c886e70dc2 0x4d441c8b091401)) (q (w 0x29d428b874110ae 0xd7436a831d063e 0x24141a9835506b6 0x3141a882a913e2) (w 0x19c032801f0676 0xb4c15086e70dc2 0x2c37b81910522 0x24da062c00f001a))))) (q (q (q (q (w 0xac2584a758a4e 0xc7c36a4b09805e 0xafc0bf83551637 0x2c071810702f2) (w 0xa44169800f001a 0x8da083c6f70966 0x2c7613a808f0c02 0x240616983551201)) (q (w 0xafa51ec3391479 0xa44169835d01d6 0x2c8611b8322963f 0xc92591c33b0711) (w 0xdf2592c23106e6 0x1ab40f04b2784f6 0x1b5458e831c8d5b 0x34005835306aa))) (q (q (w 0x2ca637b8067001e 0x23ba57dc60515f5 0x2cb63818b2b8a26 0xac01489670235) (w 0x1bb437b829105a6 0x134c5964967818a 0x19c1a88b2912ce 0x64c06286ed0542)) (q (w 0x66c52b496780ca 0x3b434c82a9057a 0x134c37f87030d62 0x7c071811b09ae) (w 0xa44370802b0052 0x62c25980c50dda 0x1ac637b82d30716 0x62c288869901d9)))) (q (q (q (w 0xe2435882450142 0x1c0c15482ab0716 0xafc071811b09a6 0x1b9c0158029003e) (w 0x1bb437b829105a6 0x1612076c4b3018a 0x8c4192424588ba 0x295e1a8831e8d63)) (q (w 0x1bda594c50711dd 0x259c597c71f11a6 0x2cc628288ee92cf 0x2b442644b338962) (w 0xa42698b358236 0x2cd259bc0650056 0x3d403280290056 0x2cd606286ed12ce))) (q (q (w 0xe2c48083271635 0xb4c007800d0016 0x19452b4b1b8dee 0x2cba59cc2a100ce) (w 0x2cbe4b38b3906ea 0x1b2a59cc5eb0cc9 0x1bfc59781351462 0x3d459b870309ae)) (q (w 0x3143768b3512ce 0x259e007800d0016 0xca4480818701d9 0x1bdc4b386fb06aa) (w 0x61c083811a81db 0xb4c01580290716 0x3b438380c50dda 0xd2419486f706aa)))))) (q (q (q (q (q (w 0xa840338065061a 0x11c602384708693 0x1a4434b86870cf2 0x7fc33cc9cf019e) (w 0x281415f83890142 0x63c0c5898b0556 0xd2426d86ff0716 0xd541948a5f0e46)) (q (w 0x1b84007800d0016 0x1bb414882d30dce 0x1bdc0768707018a 0xaac33c838883ff) (w 0x2c7c06286e70dc2 0xa4416982bf01d2 0xcec07687070dee 0x63c1c54349892a))) (q (q (w 0x2c6a348c3390cf3 0x61c0c9817502e2 0x7f418281191203 0xafc07186910692) (w 0xa84032802b0052 0xb4c06286ed0522 0x17c433243498dee 0x12ec29286918cbe)) (q (w 0x73c387866b091e 0x7c16083c303ae 0x1c1c16982910dc2 0xd241a986f701da) (w 0x259e0b88a568787 0x38c08c8a578326 0x19401580290786 0xd4c06286ed00ce)))) (q (q (q (w 0x340ff86d50692 0x7f4182800b001e 0x2b9425f43c38542 0x29cc41c83c714ce) (w 0xa40fe83050786 0xa8437386e10056 0x1c1c58f80c50dda 0x1bdc1a4835b01da)) (q (w 0x53457b82868787 0x16c19c82ab0722 0x33c19d82aa80b7 0x16e346849500b6) (w 0x63c1bf80cf0555 0x299c35a805a878f 0x1b9c370868d078e 0x11c441c405b892a))) (q (q (w 0x1b9c370805b0cea 0xf2c356868a80b7 0xb0425d84bd0a5e 0x16c001848f01d2) (w 0x1bfc1a4835b0786 0xa4437386e109b6 0xb4c58f80c50dda 0x16e37b80ed0e0e)) (q (w 0xaa2058c0c30161 0x15642888337120a 0xeca1a4c6e7003e 0xd244978393107a) (w 0x1a2c09586c30162 0x149c539852f0d3e 0x7c1608939097a 0x120c58f86e70dc2))))) (q (q (q (q (w 0xa440768707147a 0x19aa058c6f705a6 0x7c2c485730732 0x8dc192412b8dc2) (w 0x2bec30385fb026a 0xd24497812b0e1e 0x149c25b8a730d96 0x19c007800d0016)) (q (w 0x4ae1a986e70dc2 0x102423785130ab9 0xd2601780290b3e 0xf041a48b070db1) (w 0x3a415d812b0972 0x1b9c370801f0162 0x120c58f81ff0daa 0x3c006800b0e06))) (q (q (w 0x1bdc16982910e0e 0x3b402d84e107de 0xcdc48382a88163 0xf3435581e08577) (w 0x28fc29784b91076 0x120c37386e1003e 0x66c19d82a883c3 0xaf407482bb03c2)) (q (w 0x28f458f80b1057e 0x3b4383805b0e06 0x1bc437b82d30522 0xd6c4e78b228163) (w 0x1bdc16982910162 0x6de19b81b68163 0x14bc4d28ae51271 0x786241802b0052)))) (q (q (q (w 0xaf4160812b0ab9 0x215c00181cf086a 0x7c41c8a3f0a22 0x7fc36a86e70dc2) (w 0x2c7c005800f001a 0x3b438381b7147a 0x4ae37b82d30522 0x4ac1ad81d30579)) (q (w 0x2c40fe830503c2 0xa44150805b0e06 0x1c1c16980c50dda 0x46a02dc6f701da) (w 0xa415f80e31202 0xa4416980650056 0x2c637b80c50dda 0x19c0328351020d))) (q (q (w 0x41e07687070542 0xd4c0838a570235 0xac014805b0162 0x1bb4150806700ca) (w 0x340ff86d5018a 0x259a02dc00b001e 0x19c032819302ea 0x46c32081188163)) (q (w 0x1bb40158029020e 0x1b5402d80b1018a 0x2c007800d03fe 0x233437b405b8542) (w 0x3b4383805b0e3e 0x2c62428a1e80b7 0x24a41d88a190199 0x39c0748b01125e))))))) (q (q (q (q (q (q (w 0x16c37b86e7003e 0x2b4449d8af2818b 0x31439284c90a4a 0x18c43818513159e) (w 0xa4007800d0016 0x16c37a80650056 0x31637b82bf01c6 0x192a076c62f0e35)) (q (w 0xb6c07641078a16 0x3b602d86f50dee 0xdfc46a40c5818a 0x7433289630cbe) (w 0x2c006800f06a6 0x280411b89ca8237 0x144c08d85f90bd6 0x19c31786310e06))) (q (q (w 0x1c7c1a9805b0dea 0x46e1aa86d506be 0x3c00686f7018a 0xeac24f40c58016) (w 0x176c33f80090257 0x192c323833f067a 0x18a437386e1003e 0x1bdc062829b053a)) (q (w 0x1b6c07382c2818b 0x314318872283a7 0x1bd4007800d0016 0x144c38140c580b6) (w 0x3142828b0903c3 0x2c08d86f6818b 0x1c0a08dc00f001a 0x16c37a8631153a)))) (q (q (q (w 0x78631881e083ff 0xc16323805b0dea 0xd262b2845708f5 0x3321bfc1911276) (w 0x120c4948aed053a 0xdfc37684d70e0e 0x1bdc06281ff0dbe 0x1a5432286310e06)) (q (w 0x176c42b86d10cfe 0xcfc00f833d060a 0x34007805b0dea 0xaf21bfc6e70016) (w 0x18a424d8a330336 0xdfc1d784a5093e 0xc1432285db0cf6 0x18c4381833f067a))) (q (q (w 0x1bd437386e1003e 0x1bdc076811b00b6 0x16c31886f486ff 0xece1bf864a8733) (w 0x1c0c10083af0ab5 0x7fc1308399050e 0xe2c0a488570d6e 0x46c1bf83890492)) (q (w 0xecc21e801f01da 0x115434343c38dce 0x80c13f83fb07ee 0x241d3857f037e) (w 0x58c313829d0536 0x1a941e182c3057a 0x52421e867f0cf6 0x1b8400f82490766))))) (q (q (q (q (w 0xe2c1c4805b0dce 0x3b408d86f706fe 0x8520a4c37f0c92 0x80e014802d0b4a) (w 0x85614e84890c55 0x3a437684d70e49 0x3b414e82bf01ca 0x3c006800b018a)) (q (w 0x2bd2072c11b0dee 0x3c006800b09ae 0x285c52a40c5818a 0x12f422e81cf0d0e) (w 0x39c0c489370586 0x3b437386e1003e 0x626241811b0dee 0xeac10381cf0011))) (q (q (w 0x8406684a30af2 0x1b8400f86770d2a 0x63c0c4848300b6 0x1b5c13f83990e06) (w 0x1b7c07280c50e0e 0xc141c482490292 0x3b408d837f0716 0x3c006800b0dee)) (q (w 0x10dc21e855c81cb 0x394345867f0a5e 0x1b5c13f818f0316 0x92437386e1003e) (w 0x3143838389060a 0xdfc1c581490dbe 0x46c007800d0016 0xc040e940e581da)))) (q (q (q (w 0x1694101821b039a 0x1b7c062870701ca 0xe241c5827d0292 0x1bd4014802d06fe) (w 0x46c37b80ed00b6 0x3400581ff0e2e 0x9841c4405b801e 0x39642781de818b)) (q (w 0x3b60d1819b0551 0xb3a062c2690189 0x734167411b83ee 0x62613c81f68293) (w 0x197a0e7c27703ed 0x9b404e41d38c3a 0x5940b38656813b 0x59e23684fa82cb))) (q (q (w 0x7fe211864b0a0a 0x7ac4d5809d0425 0x9b624184bc8407 0xd4c1638ae30719) (w 0x9fe02d802b0052 0xadc182c32715a9 0xac01682e50dea 0x167455f437f85a2)) (q (w 0xe3602d8029005a 0x169c00e897d0dfd 0x341c686d90b46 0x1b8a1c6c00f0016) (w 0x23c42185c90bda 0x16c17186ed01e6 0x2c007862f0dba 0xe340f48add001a)))))) (q (q (q (q (q (w 0x1c6c16882c90596 0x1b5a1ccc05b06fe 0x18bc36e839905c2 0x2c007837f0e36) (w 0x5d40c94399801a 0xe3410b82c70232 0xb8417186f10dda 0xac014802d0732)) (q (w 0x18bc36e805b00ca 0x3c168837f0e36 0x24ba1bfc00d0016 0x2bec0c4438d8a26) (w 0x120c4b84399801a 0xb2c07180f70e0e 0x13740b943a780b6 0x2b6c032802b0052))) (q (q (w 0x34005862f0dba 0x1b721d9c2d1001e 0xecc385863105ca 0x34005837f0e46) (w 0x2314383437f801e 0x159c26d84d30dfe 0x194015802902e6 0x454470819282e7)) (q (w 0x12ea08ac05b00ca 0x1c7a1d9c48b0a4e 0x1cd436a88a906e2 0xe2413e82130dae) (w 0x2c0168353058e 0x16c014800f001a 0x7fc04743c386fe 0x1b8c1e182c903e6)))) (q (q (q (w 0xecc365833b1222 0x45408c80e301e6 0x1c3c57384d30e0e 0x16c015802902e6) (w 0x2c00786310dba 0x256c37d4173801a 0xd4427e831f0a0a 0x5fc0bc83b30d96)) (q (w 0x19425981010e92 0x2c00786dd00ce 0x22320ffc0e3001a 0x225409c871f0a0a) (w 0x194005830d06b2 0x150c4ed88ee8787 0xc74118808f0846 0x27c437183c30daa))) (q (q (w 0x3c006800b1222 0x1d0447743c38676 0x1941a883c3078f 0x2c00786dd00ce) (w 0x3f436d83c3801a 0x18c40b981ff0e4a 0x16c005800f001a 0xd4c19d89f0879b)) (q (w 0x1b6c31886dd079a 0x3c005800d02e6 0xe2c1a982ca879b 0xf341bf805b0676) (w 0x1b6c31886dd0322 0x3c005800d02e6 0xf361b1868882e7 0x18bc36e81731659))))) (q (q (q (q (w 0x10d6006800b001e 0x19c014802d0405 0x734455420380b6 0xb404e821308e3) (w 0x80c36c80670052 0x3c005800d0c22 0x134e0e68586813b 0x1b6404e84710591)) (q (w 0x34005805b0406 0x23a04ec611001e 0xb241b7836d0bfa 0x81437186d5039a) (w 0x6ec1428aad0e6a 0x184404e86d70b56 0x34005843500b6 0x215204ec37f001e))) (q (q (w 0x10f42518a3d036e 0x1894313856d0ad6 0xebc43788e5146e 0x6ec37386e1003e) (w 0x6dc0648a4c8407 0x1b9c370801f055a 0x92410541b78376 0x7c0648b15149a)) (q (w 0xec40dd86e70dc2 0xce433f44dd8756 0x2426e82b1066e 0x6dc14b82950cce) (w 0x254443e83b10756 0x80c36f85970db2 0x3400f800b0376 0x138637386e1001e)))) (q (q (q (w 0x28cc21e8a3d0cf5 0x7c25184a50c52 0xfda2adc6e70dc2 0x19d43338047078a) (w 0x1b8400f88570cf6 0x19cc02343f78dce 0x10f41d483fb0cce 0x32406583f7086e)) (q (w 0x9340da855b0186 0xebc2b3857b10de 0x16942cc86ff0db2 0x27438b84e10de2) (w 0x5cc38186e1003e 0xdfc007800d0016 0x5cc1828702808f 0x11c37a82b7013b))) (q (q (w 0x23a023c02d0056 0x42c36d40cb81e6 0x3400580e301ee 0x12ea085c05b001e) (w 0x38c46843058a76 0xea602d84bd115a 0x294c04785f90e3d 0x45408c80e301e6)) (q (w 0x1024205847d09c6 0x16c017802b0052 0x23a08ac4b30e06 0xb340f983df06de) (w 0xea4071870f0596 0x16c08a83c1097a 0x1c0c21a8483008e 0xf2c1d4411582e6))))))))) (q (q (q (q (q (q (q (q (w 0x1bc410b81eb0db2 0x120c08a86ff0406 0x1c0c1bf805b0052 0xadc36e804702e6) (w 0x2c007802d0056 0xe9a08ac09d001a 0x32415386ed04fe 0x21bc0da81bd0ab6)) (q (w 0x1b6413e856711d2 0x1bc410b81eb0436 0xa401683af0406 0x5cc381837f00b6) (w 0x11c007800d0016 0xdbc1b6808e8407 0x42c165427f80b6 0x5cc381837f00b6))) (q (q (w 0x11f41ee84088217 0x80c36f810b04fe 0xadc36e81150e4a 0x34005802d013a) (w 0xbc0158029001e 0x120c1d4409d808e 0xf741ef87070db2 0xa423e84090782)) (q (w 0x2c0b98703005e 0x42e023800f001a 0xac016834f056d 0xe22032c06700ca) (w 0x28e4378821b04fa 0xdfc014802d06a6 0xca402384350e16 0x2c00780650dba)))) (q (q (q (w 0x1bb208ac6fb001a 0x1bc406481e90196 0xb2c16487350556 0x80c36f810b022a) (w 0x5cc381837f00b6 0x19436e83290526 0x1bec006800b001e 0x9fc08a4065813a)) (q (w 0x1c3c07183df0596 0x16c1e088af097a 0x2760b987030906 0xa4204846f1445) (w 0x2bac39240cb805e 0x32c1e0809d115e 0x19400e8add0dae 0x3c006800b008e))) (q (q (w 0x1bd44d882b6808f 0x7402386ff0406 0x34005802d00ca 0x199a015c02b001e) (w 0x1b8400f8297052a 0x24f4313886e805b 0x122c18240478376 0x27609c84fc80cb)) (q (w 0xb3a065c3f10039 0x3f408d410b81fa 0x45602d800d0112 0x10ec1d5802d0cf5) (w 0x215a0b9c6e7003e 0x15ec323833f0872 0x1b9c00f86490e52 0x143c32542038ace))))) (q (q (q (q (w 0x1bea13fc33f04fb 0x45457043058e6a 0xe2c14283530e2e 0x2c36b81910e5a) (w 0x160c142c00f001a 0xc1437a82f70db6 0x2c015805b0dae 0x1bec196800f001a)) (q (w 0xcb448e434f86fe 0xe9c1a7871e874f 0xc1437a82f70db6 0x1b5c015837f0df6) (w 0x16c007800d0016 0xc9c58e8ac6860b 0xb3c07b86db050a 0x19c1b881150732))) (q (q (w 0x34005858306fe 0x19e182805b001e 0xab4127833902e5 0x6ec4a8887d0562) (w 0xeea142c0c902e7 0x3dc51584cd09ae 0x2b2a182c05b001e 0x176c08788570402)) (q (w 0xb3c10180e30bba 0x195432981cd091a 0x1b6c0c885870b0a 0x7c047825d060a) (w 0x159c1bf86e70dc2 0x3c006800b0dae 0x454033871f00b6 0x2b2c33e408f8b06)))) (q (q (q (w 0x75424682010406 0x161432a8653021e 0x3dc36d81910b0e 0x2340fb82cf01c6) (w 0x1b9c370801f011e 0x1b5c2b3858306fe 0x16c007800d0016 0x1332047c0670e3e)) (q (w 0xac04782c5113e 0x1c7c4d9805b0ace 0xb40db406780ce 0x5cc21d83ab09ba) (w 0x4561e58aae811f 0x6ec43e886f011d 0x16c17b86dd15d2 0x1b5c2b3802b06fe))) (q (q (w 0x23e007800d0016 0x5ce01586310615 0xaa44ef829714d9 0xcec2ed85dd0562) (w 0xbdc36e81bb12a2 0x1b9c00f81730212 0x1b5c015837f00b6 0x2c007800d0e46)) (q (w 0x3400587230c5a 0xa1436d4173801e 0x16c17c82ff0dba 0x2c36b802b06fe) (w 0x6de0b9800f001a 0x101c205861f0b55 0xbc01488af0782 0x1b7c24a84e30b06)))))) (q (q (q (q (q (w 0x6dc04786db022a 0x1b5c033870702e6 0xa6007800b001a 0x7fc1e581491159) (w 0xcec4f883530e0e 0xbd436e82fb0db6 0x3c02d802b0052 0xbe37f800d0016)) (q (w 0x151c033c3bb0999 0xf0c04580fd011f 0x27c41a98583005e 0x1b7417d86db0676) (w 0x16c015802905ea 0xbe006800b001e 0x133c07e85470991 0x27c41a9805b0786))) (q (q (w 0x2c00786dd0676 0x134c1674115801a 0x7fc02d85670293 0xd4c01781150e0e) (w 0xbec36d833b13e2 0xac01482f50dba 0x3c006800b00b6 0xbd446586dc805f)) (q (w 0x1b2c015805b0052 0x2c007800d005e 0xcdc0de82b0805f 0x12c0c68110822b) (w 0xeac01686730cf6 0x18a425183b1075e 0xb606486e7003e 0x215c33a804b1169)))) (q (q (q (w 0x1b9c00f83b1075e 0x7c2ad857a803f 0xb451e8567036a 0xdfc0fe80c9022a) (w 0xbec36d802f0e06 0xac01482f50dba 0x2c007800d00b6 0x32408a802d055a)) (q (w 0x1b6c36e802f0e06 0xa40fe82fb05ea 0x16c007800d0016 0x1b8a00fc02b06fe) (w 0x17442e487170bd2 0x210c007800d0016 0x402014c01f0e1e 0xcf4324402b82f2))) (q (q (w 0x17a438b402d8bba 0x1b8c00f870f0ba2 0x2c006800f0b92 0xa437a81e10c8e) (w 0x15a42e48ae88017 0x3e07e82ca801b 0xa4c38989890da9 0x2c01f803d0522)) (q (w 0xa60d88850803f 0x7542c3402f8372 0x81412488568097 0xa202dca291072) (w 0x16a014c86d0e52 0x159c01780290096 0x16e19d864e8053 0x96a08ac2d712ad))))) (q (q (q (q (w 0x14ec32941738472 0x145c28989d0831b 0x18ac32389df072e 0x5740a98320836f) (w 0x1be005806e837b 0x1020f0c00b13c5 0x2c4fc40418016 0xfe005803e83ff)) (q (w 0xf2043c00b010d 0x2c041403d8016 0x21600580848107 0x2912100c00b1475) (w 0x2c55e42038016 0x2e0058a788473 0x1a22142c3931519 0xa4450542ad8506))) (q (q (w 0x5400886da85f3 0x13f2182c7610026 0x15dc564433795a6 0x85414d80088673) (w 0xdfe1ed8040869f 0xe5e01380250b01 0x192c1ccc5590715 0x4400a8712874f)) (q (w 0xeb21d4c76b0026 0x124424943ad8bb6 0xd141a3806e8787 0x10d611985c087ef) (w 0x73e16681cf0595 0x1dd2246c5c50b69 0x17244ae44918c62 0x128e09b85008927)))) (q (q (q (w 0x11ea269c51311d5 0x2a9c23d44dd8da2 0xd0c4f082b089c3 0x156628686468a77) (w 0x3322adc5db0c8d 0x17242be456b8d2a 0x187609b83228b07 0x13ea30fc2490711)) (q (w 0xd7c42d464f884a 0x19ce22b86128cd7 0x185233ec3610ca9 0xab2355c5d90506) (w 0x147432542ad8502 0x1daa35ac33f0d5b 0x66c2be46cb91a6 0x1b6e1d083ba8337))) (q (q (w 0x8d2370c52b1191 0x1fc03086c5026e 0x5c11981388dcf 0x1b9e03e805f0dce) (w 0x23c2376c5671299 0x72c0d646f18a12 0x1b1421288f68deb 0x734455877f03e2)) (q (w 0x17c15983508d8b 0x1094373405f80c2 0xc7410e85bb0f06 0x104436282c900be) (w 0x1dec27e84fb026e 0x1f404085250a56 0x1dbc1a9806300fe 0x194c365865506b2))))))) (q (q (q (q (q (q (w 0x1861b1865680bf 0x91c14340638a6e 0x10f421b85648567 0x92412783908b77) (w 0x1b160c888be8493 0x66a365c5670af5 0xa44160419b8ada 0xe4413182868dcf)) (q (w 0xf444ff46f78716 0x1bfe27c831e8df7 0x1e1a381c5d112a1 0x17c3c685d10926) (w 0x124e0f282c880bf 0x204383c8430ecd 0x1f602f807f00fa 0x17c32385130921))) (q (q (w 0x144c4c2405f80fa 0x3dc17b82cc80fb 0x2060c5890880ff 0x802248c2d312ad) (w 0x17c45142018026 0xae05b802a8e1f 0x4c00880150db1 0x2dc560471780be)) (q (w 0x1b6e23186da8e37 0x2b120d2c2430349 0xb8c4764243872a 0x12362b4848c8e3f) (w 0x2b0a394c70d145d 0x19440b4472d8526 0x1d8601c883a8e93 0xd3a017c025005d)))) (q (q (q (w 0x1734491434f8c4e 0x1dae2d888e68c4f 0x1d22335c2d90cd5 0xb9c58c47498542) (w 0x203c2f5881085cf 0x8023b7c5c90ba2 0x1dd613c820180be 0xa3a3bfc04d0431)) (q (w 0x11141de478382fe 0x131a3c3c40b081a 0x9ec304478d87ba 0x213e0ac83509077) (w 0x26c0aa804d023d 0x7a4164409b8326 0x21b6225852290ab 0xd3428184fb02a6))) (q (q (w 0x117c21f809e911b 0x54c2238522887f 0x111e21f850309f6 0xdcc22fc22d0639) (w 0x16c3dd48a38076 0x25f402d87bc916b 0x1f0a45ac5d1116a 0x22d62e888b500b6)) (q (w 0x180c235801503fd 0x22fe02f8751086a 0x208c402899d0fed 0x22d6316862f116a) (w 0xf741ec88a30471 0x113c45f88b5081e 0x14144f785230272 0x13ec0bc80b702a6))))) (q (q (q (q (w 0x18bc44684470a06 0x17c26486370c5a 0x17c00882389147 0x174447787c6916b) (w 0x275431788bf8c8e 0x1e0c32f48d18c5a 0x2dc09c48d580be 0xd4427e831d11c3)) (q (w 0x109c035806d0886 0x239e45a860304ea 0x256c476c5d10fd1 0x23dc2e887c691ef) (w 0x16fc28283250c8e 0x2240bc860909fa 0x118c317865b11ce 0x235446888a30742))) (q (q (w 0x148a451c4c70992 0xe841f548d180d2 0x54c09c48d5880a 0x1e92473c50309f6) (w 0x110c21348f78376 0x1ee414c87b69203 0x241e47887c4920b 0x21c2484c8eb0f89)) (q (w 0x7bc0d648718ad2 0x18b447a87bc923b 0x104443249238c5e 0xd9e3178366926f) (w 0x24f607c81330171 0x16da4a6c4d50db5 0x2b4093421d843a 0x17ac32987ca815b)))) (q (q (q (w 0x149431789230f8a 0x22fe3178367117e 0x1f0c3e583f10f8d 0x17fc30185ef12af) (w 0xd9e1b388b892bb 0x20a4b3c1690f71 0x1ef24b8c1331352 0x1f0c3dd862d133a)) (q (w 0x227c26349858c5e 0x18bc3e188bf0ace 0x3f452d87a2913f 0xf040e684cd042e) (w 0x12043b385851156 0x159c2e0895d0bda 0x1f1445f83670f8e 0x20f24d2c62f1246))) (q (q (w 0xf241e287b7042a 0x1614455815f01fa 0x1bcc4ae85ed0ece 0xd9c3e385670eca) (w 0x18bc3de89230f8a 0x269436d84cd0c5a 0x18f432084d900a2 0x1eec4c285c3113e)) (q (w 0x17c31787c3117e 0xf2642387b8878b 0x5e40bf87b7064a 0x25742df876701fa) (w 0xd9c3e385eb0f96 0x132431789230f8a 0x22fc26a84c707ba 0x7fc11983c8908f)))))) (q (q (q (q (q (w 0x1d9c07e80f90f6e 0x170c42385c112ba 0xd9c3e385eb0f96 0x132431789230f8a) (w 0x135426383d907ba 0x13f43e043c9917e 0x5e432385050a16 0x227e18189e8908f)) (q (w 0x1f124aec5050c8d 0xd9c3e389230bde 0x211c3b349858c5e 0x131c1ee83c9130a) (w 0x1ef41e284d50992 0xf1631788bf0c5a 0x1f1c2f589170f95 0x1efc49187c506ce))) (q (q (w 0x257a1e2c62f078a 0x5fc05c43c98a26 0x22fe07c8082908f 0xf1449185e90f89) (w 0xd9e31783670f8e 0x13cc277816d161d 0x19ec2768ab4878b 0xc5415f843d0286)) (q (w 0x287444a8afd14fa 0x1edc196829905b6 0x1d9c1ba83790f72 0x17c42fb87c50f86) (w 0x1d94379827b0bd6 0x248e1a983670f92 0x19ec06281a11509 0xc4c21e81430b8e)))) (q (q (q (w 0x2bf454f8a05062a 0x257e1968299112a 0x10ac13286850cf5 0x184c2db85b5029e) (w 0x15bc2c386ab0c92 0x1f143e185c711d6 0xdd43b386010c0a 0x1d94379895f0f72)) (q (w 0xb6c13d87c706a6 0x1edc1b387c91246 0x75c0ed81be84cb 0x248c46187c68857) (w 0x99613283710f72 0x1f12491c9610599 0x5ec27e46f18de2 0x1dfe2d2877e92c3))) (q (q (w 0x1f2a4c2c1310645 0x25824d2c26512f6 0x5e447049618306 0x26c600c810091c3) (w 0x1a6243bc59f10ed 0xb6c4b9468d8d1a 0x4400a86d492e7 0x8d24e5c05f0026)) (q (w 0x140211ac5c104ea 0x60c4f349cf8a3e 0x27860a988e093b7 0x278e281888509f6) (w 0x1e0c2c949e788ce 0x29c23c1c05f059a 0x3fa4f4c05f002a 0x27e626384cd09ae))))) (q (q (q (q (w 0x102420284df009d 0x13824ffc05f0b36 0xfda505c55d1522 0xb6c4af43f780be) (w 0x285e1af883092bf 0x267250ec775059d 0x152c4c94a1f8b92 0x29ba4c9c05f0a92)) (q (w 0x289a511c05f002a 0x9540e44a2985f6 0x160e2b485828393 0x17c290851f00dd) (w 0x252617d8948945f 0xc7c115813100dd 0x1ba51dc05f063a 0x17c147406f80be))) (q (q (w 0x14602f8050851f 0xf52027c05f009d 0x17c0fa43d580be 0x78602f81e083eb) (w 0x4200ac05f0029 0x17c009401180be 0x80e02f82028027 0x2a11cc05f0471)) (q (w 0x17bc008400b80be 0x89c18e405f8bda 0x187e127861e947b 0x4a51fc5d11375) (w 0xd544af422f845e 0x24b6283892c948b 0x293617882db0f25 0x13ec098841d00dd)))) (q (q (q (w 0x142c2794a5589fa 0x192c4a988a894af 0x22d24a9c5310a26 0xada52dc5f90bee) (w 0x24443fa41c7838e 0x29b617a885494cf 0x29be0d78327056d 0x8e62fc85f70471)) (q (w 0x3ba538c6650cbd 0x80c2664a798142 0x4c3924a8583e6 0x26aa546c0150022) (w 0x87418e4a9185ea 0x2a7e2128234843b 0x22d2553c6a50cfd 0x1ba2557c5ff0bfa))) (q (q (w 0x19fa55ac011002a 0x1dd42c94abd8d86 0x42e1bc810a957f 0x21da560c3e70081) (w 0xde400a4ac383d6 0x7a41674ac586ee 0xcec42286f6958f 0x1a740934acb8322)) (q (w 0x276c129823695a3 0x802129c17d064a 0x1332569c54f0a9a 0x4d427e40f981f2) (w 0x17b42f788b495b7 0xcdc4c6850095bb 0x2ad60098ab495c3 0x2b960dd82e1040d)))))))) (q (q (q (q (q (q (q (w 0xc8a573c3f71309 0x210a574c13102b2 0x119c27d4aeb8ea2 0x2162579c54915db) (w 0x243440748598522 0x195c4a54af59022 0x2bee292835315ef 0x2bcc1d2843509f6)) (q (w 0x252c2988af4960f 0x204a584c35315ee 0xe945844b0f8a62 0xee420184c70846) (w 0x118c27c801b0832 0x2c1e5798337160e 0x2c2640a838d1011 0x1fda58acaeb06cd))) (q (q (w 0x1f2a58cc8230796 0x1ed44138b1b8e06 0x2c8e298880c963b 0x6b4596c1af0afd) (w 0x2cd64988808965f 0x7e418d83a5165d 0xee42cb85a5131e 0xdc4424884b0832)) (q (w 0x7e619b808d0036 0x108c1d2897b1295 0xcde58381f909f6 0xe9458381f915f5) (w 0x7e619b8465086a 0x1dac3e281bb0f5d 0x2c1e4c783378afe 0x2cbe3f184830fc1)))) (q (q (q (w 0x2cde401856f1001 0x1fa43e38a4b0f39 0x4840aa80de9677 0x231c3dd411f823e) (w 0x5563e187bf0f8a 0x230259ec5c9146d 0x16945834b3f8526 0x2d0e3a8857a9683)) (q (w 0x205441389150ff5 0x5460a88138922b 0x2bcc045808d06f5 0xddc00941f983f2) (w 0x5ec27f4af386f2 0x263c5964b458306 0x20b44868830965b 0xdcc1ba8012968f))) (q (q (w 0x2d2e11681ac9693 0x7e44b0827b0025 0x2d364e1884283f3 0x270c4a84b4f8f96) (w 0x2d463e587b5104e 0xe761fe839d0329 0x1fec41389c31339 0x1d443244b539012)) (q (w 0x2d5e4c78b4296ab 0x20c205ac0b502a1 0x202441687fb11f6 0x4439e83bc82a3) (w 0xd344248501002a 0x9ec1a68b4506f6 0xb9416987da8e7b 0x1b8c2e4875896b3))))) (q (q (q (q (w 0x73a5adc0110eb3 0x140409b863f007a 0x2bde1d28af696bb 0x26325afc34b04b5) (w 0x2d8e27d8b6188ce 0x2d963f3890d0fd1 0x1ee25b3c65d16c5 0x5a43f387a5001a)) (q (w 0x2da657c87c4801b 0x25845b3827b06f5 0x2dae1f1804096cf 0x2db600a801103fd) (w 0x23dc3dc4b6f8a86 0x26341cf808691ef 0x14941a98af6931b 0x543ac4af786e2))) (q (q (w 0x2bdc59383731092 0x263427d8961074a 0x2d9c0fc8ae1026e 0x1bae45086ea8eb3) (w 0x133426384d90e35 0x200c4eb88049143 0x128a4ebc64b0a26 0x13ea232c01108ca)) (q (w 0x1ba24c6c85d131a 0x290427e4af78cae 0x269400f83310cba 0x272c00a80110c62) (w 0x1cf44b083531096 0xdec13d81f90eb2 0x4239ec27b12c2 0x149457b49eb93d6)))) (q (q (q (w 0x197423680151483 0x2d1425184fb04f6 0x1cf40fc8353069a 0x17ac4b2801c95ef) (w 0x17ec38b8567074a 0x193c0428961010e 0x7e43ac873d10ba 0x2c9c4bd86e8964f)) (q (w 0x1d640fc864f10ba 0x2c744184b278e7a 0x2d1632e8b26963b 0x2a64280831b0b81) (w 0x2d9c1da8a4096cf 0x11943ac81f906a6 0x258439e8b2704f6 0x4e20fccb4515ee))) (q (q (w 0x191a0a9c15302f6 0x54c281473d8ea2 0xd341f6801902a7 0x540098b5a8eb3) (w 0x7e425587589483 0x2bde23680148eb3 0x9ec0c1865d06f5 0x6b404247598eb2)) (q (w 0x242648487c6964f 0x54e00c842502a5 0x18325a2c9170fc5 0x5fc45a4b5b88da) (w 0x1704211860c96cf 0x2dce1f681f896e3 0x2dca5bac545098d 0x2dd25b9c1f90956)))))) (q (q (q (q (q (w 0x4c5b74b75851e 0x2de62d283b896ef 0x524b2c9651061 0x2dee1b983750bee) (w 0x2bec13d85ed0029 0x2dcc5bd83a50306 0x7e257dc88d0eb2 0x5257dcafb0956)) (q (w 0x2bda5bdc3730a92 0x9ec18d85030306 0x1cf257bc39f0b82 0x2bdc0fc850515f6) (w 0x2c820fcc75916e6 0x16841dc475986da 0x112c25583bc95ef 0x192c478899e95f7))) (q (q (w 0x4e42fc80109643 0x112c4e788491606 0x2a641dc819500d6 0x2dce56a88029607) (w 0x18c45bec76b133e 0xe945834b7f874a 0x17c458185a516fe 0x2c1e00881389607)) (q (w 0x29062a4854b1481 0x2a641dc844b09f5 0x2e06318800c96ff 0x2dfc44685a51606) (w 0x2e1609980109707 0x2e1e3eb89fd0ea9 0x2e1c1b288710fcd 0x15044c18a1a86cb)))) (q (q (q (w 0x1dac3a787e7101e 0x15fc2bd8025049a 0x21c64c78abb0cae 0x2c1c56383650cad) (w 0x2e042cc88710a86 0x10a44e788e102fa 0xee40ca894b00d6 0xd9629283a51532)) (q (w 0x5f4265846d0aa9 0xd34280806b11c2 0x16945c083ed077a 0x7e41b2840307fa) (w 0x183a1b2cb831606 0x2412307c08b0112 0x199c23a4871932a 0xd924cac1db120b))) (q (q (w 0x7e40e94a1b8bd6 0x2b1e2f485ac9577 0x5a43f189170fd9 0x5a432987ec9607) (w 0xb3c37683a89703 0x1dd456e89e90e2e 0x2e0e2f7805f0bda 0xff420184c71605)) (q (w 0xff42928b8087fb 0x2e0c541834d0c62 0xd940fc8ac70b2e 0x5c11a43fd9436) (w 0x11045bf8501137a 0x2de42d2806b00da 0xd9657d836507fa 0x1f621fec653168d))))) (q (q (q (q (w 0x24c440149bd87e2 0xe942bd87550c4a 0x2bf45b24a1b8ea2 0x2c0e1b283a50ea2) (w 0x8d25a3cb690fcd 0x1b42e08a83045e 0x17f41f683bd069a 0x23dc4768580846b)) (q (w 0xe9431885fb02d2 0x2c0c1b285ab046a 0x17fc0be8b0691ef 0xee45bf89cf00d6) (w 0x167c2fe82351532 0x273e2e88822846b 0x2c1e1b281f914e1 0x4c4e588b70039))) (q (q (w 0x1f0a5b2c9eb0ece 0x2da63f28823116e 0x159c4e74b819156 0x20a4e7c57f0b02) (w 0x256c3e34b838266 0x273e0d789ce970f 0x21411781e3035a 0x8be096812f16ca)) (q (w 0x2d94144822516bd 0xa26044860c844b 0x2c0c1d289cf0449 0x7040d6422586ca) (w 0x8bc112806e939f 0x13ec27e84230512 0xedc5838afb0c62 0x8d42d483a5111a)))) (q (q (q (w 0x8961b28b0311ee 0x1c5c00989870039 0x180c144c011045f 0xe94300854b130f) (w 0xd9458188f7046a 0x32c55a4afb844a 0x2592065c7170026 0x4406545b38b66)) (q (w 0xe9432985b28197 0x8d41128afb0a4a 0x8961b28b0311ee 0xf211ac2750b81) (w 0xd543e840b38166 0x16ce55381be86cb 0x1c8a47bc5130ff9 0x1bca4b2c0131262))) (q (q (w 0x152c55d487b90f6 0xc541338220954f 0xc1c1094221862e 0x2c9c306421380a2) (w 0xb943e542678eea 0x59e2118166860f 0x202255dc9791689 0x5e427f4a499492)) (q (w 0x2bee587883289ff 0x1f9227fc18109fd 0x144c3f04b0386b2 0x285650a87ec960f) (w 0x1d263f487490f8d 0x2c3e407838d1005 0x2c9e196833b0f71 0x192c19688ef0f71))))))) (q (q (q (q (q (q (w 0x2d7e2898800968b 0x20143d387030f79 0x1c0e31785131002 0x169c381862f1689) (w 0x18b411281950b42 0x18b40ca4703844a 0x1c0c5c4c59b16cb 0x2c6c3da4225844a)) (q (w 0x21c04180ca8e07 0x2343a64b1b810a 0x13fe27f81008e9b 0x4a5c5c2350c19) (w 0x28943e84b4b9696 0x2e3640087a71006 0xa225c7c67d0d11 0x2e4604280870106))) (q (q (w 0xe945c8843516ad 0x2d5e112834d0946 0xbc252814b0c95 0x25942bf84870912) (w 0x21c04185670a26 0x1b6404280310d76 0x2dca017c7230dae 0xc7419384879222)) (q (w 0x21245538013045a 0x2d5c2d2802f086a 0x128c1de8429032a 0x7e4112834d074a) (w 0x4c0f68b4a9093 0x2a9e4fd801292cb 0x183c553846d1119 0xbc21a8b2d086a)))) (q (q (q (w 0xe9425183bd0852 0xd345ab85a51092 0xc72017c225032a 0x7bc1168b4b056a) (w 0x17ec50d42b58026 0x10a60ca802f0b2e 0x183e3918a9d0039 0x212604580890c15)) (q (w 0x2c3e5a18569161d 0x2c3c26385430569 0x10a430784351092 0x128c1d2802f0b2e) (w 0x65411281f9069a 0xe34392402f873a 0x144c40142b58e46 0xbc2018194873b))) (q (q (w 0x194c374402f87da 0xbe318802e8807 0x2012214c2330649 0x21c305460f8a26) (w 0x174451b4849810a 0x2c3e36e801d0dae 0x2cb600e890d0dc5 0x1b7436b8b3d0dc5)) (q (w 0x15244fd8608967b 0x7bc0094b578cbe 0x2cb423681ef9696 0x128c54184fb0396) (w 0x6541a6806d0b3e 0x89401783a5077a 0x2cb61d28b2c9697 0x2dce18e832716a9))))) (q (q (q (q (w 0x16bc1db806f044e 0x2dca113cae10262 0x2dfc2368013045a 0x4dc59682270b3e) (w 0x7e45a58ae1026a 0xe9459e4227844a 0x1f5c0dd81148b5f 0x45641587c50f5e)) (q (w 0x1b40e585f303dd 0x166425185af0772 0x165c54c8a83005e 0x2c3a113c225044e) (w 0x12bc05c43b990ba 0x128c232834d0302 0xee42928403026e 0x8942ff802f074a))) (q (q (w 0x100a1dcc2270bf6 0x2a645bf84a30a4a 0x17ec11283b90b3e 0x166456343b9844e) (w 0x4d419244af8b2e 0x12bc1dc82330026 0x7e411385fd0bfe 0xd7c3eb4227844a)) (q (w 0x1104098806e8773 0x2c22257c4fb09fa 0x128c59645af8ca6 0xe945a14ac7946a) (w 0x2c3e113898f15c3 0x2d8c1d285f91481 0x218c4154b2d961e 0x2d045bf4b4b8f92)))) (q (q (q (w 0x2c3c113802f074a 0xe94329894a961f 0x2c3c2928b2d1683 0x1bde0c786f6961f) (w 0x1b7436c89410dad 0x217412a8aa7165b 0x89c0fc83a5063a 0x13f409a84fb0846)) (q (w 0x2c3c1128a550456 0x4d44c34aa7805e 0x4d442e825504ce 0x2a9c5bc831d0456) (w 0x295422084230456 0x7e41d284fb09fa 0x99e5878227044a 0x152c09b8b2508c9))) (q (q (w 0x2a9e0c080b8930f 0xc6628083190b81 0x1192592c4a30805 0x1bc0ac8403154e) (w 0x1494192822b0462 0x100e18c84f90852 0x2a9e29286ff1649 0xe9455389871659)) (q (w 0x2c3c112802f03f2 0x2ad2553c22704ce 0x21404385eb0ca6 0x2de422084a31506) (w 0x8940fc89b5154e 0x2a9e1338525161e 0xc6427c85bf0649 0x10d427c8428964b)))))) (q (q (q (q (q (w 0x2c3c5928266965b 0x2a9e55381f9044a 0x7e411286ff04cd 0x2c942518b90964b) (w 0x2c3c1338b2d074a 0x89c55381f9044a 0x100c4c38b90964b 0xe9418c8441165a)) (q (w 0x7e41338aa7164a 0x89e5878227044a 0xe9401789410db9 0x168c36b85950db2) (w 0x8942d08a990946 0x7e411289b5044e 0x128c5c48b1a84cf 0x8944da82270dfe))) (q (q (w 0x23ca133c26703f2 0xad2201c5890c4a 0x99c2a289870c5a 0x8944da8227074a) (w 0x110451d426783f2 0x8940fc826709f6 0xad62d08b6484cf 0x89c1a6c62d0699)) (q (w 0x99e13382250632 0x1b5c5ae8a250e25 0x168c25186e30db2 0x11b400943198b2a) (w 0xad4563831d045a 0x12ba15aca351506 0x7e415a898d147a 0xad61338227044a)))) (q (q (q (w 0xc6651a8319158d 0x140409889ed15ed 0xbc11382b5146a 0xe941fe8267044a) (w 0x72a1fec2670a4a 0x18b412a81950b4e 0x17e45c4863716ae 0xc641fe85490026)) (q (w 0x2a0c113802f03f2 0x89415a8267146a 0xbc1a684fa805f 0x8d400a402f844e) (w 0x2d020b3ca8302ce 0xbc1cf81670a4a 0x1fe450f8824832b 0x251440742279056))) (q (q (w 0x99e3fa88031042 0x5215ac7551055 0x65454185490bf2 0x16a218cc02f073e) (w 0xc6450d83b50c0e 0x2a0c0ca8549002a 0x656017839f02ce 0xd363de81bb0f4d)) (q (w 0x13ea1fec275046d 0x656017839f032a 0x11063aa8a370f5d 0x110622087550f89) (w 0x652251c5130fa1 0xe7c18c8167162a 0x151c00a4195805e 0xbfc27f43198a86))))) (q (q (q (q (w 0xe7c0ca84fa895f 0x2b34517402f805e 0x89422583bd09ee 0xba0cac02f03f2) (w 0x14942d742258956 0xc6400a82250a96 0x13d41d2846d046a 0x2df20cac195005e)) (q (w 0xe941df8597063e 0x5740ca84f703f2 0xbc22582250a46 0x65401785050e7a) (w 0x65622583be805f 0x200a0fcc8eb0dc5 0x23bc3e2439f925e 0xe7e1cf880e877b))) (q (q (w 0x1f22225c4790fdd 0xbc44644f58676 0x4d4281402f844a 0xb7442c4225802a) (w 0x13fe12a835089ef 0xc7c1918273046d 0x169e281844307ee 0x522d4c06d11a1)) (q (w 0x22d4033441f883e 0x1b6c2664067802a 0x133407a84e68b5f 0x4d428186db098e) (w 0x18de2f685ef00ce 0x288a36bc27b1399 0xf5c04346ff8022 0x2b34005831e87af)))) (q (q (q (w 0x876193821c8017 0x57442cc4430a45 0x2b3418f8503145e 0x1ba468c13710ba) (w 0x13f427d81310836 0x26361ec83a2930f 0x169e09b85a710b9 0x6b421182790c19)) (q (w 0x2e2a4e6c4350466 0x286e21283a308d6 0x287e1b7836d0025 0x288c4f484f70ecd) (w 0xdcc1ba83a90e2e 0x119442e44f786a6 0x289628987ee9447 0xdc41b9801109ed))) (w 0x4f786ea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,999919526551707802),(6,1144042960696279208),(7,968378385838825631),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,9408713264989821378611),(16,145140366901257),(20,1148594558451811162241908863297452767048679428),(21,117658147291287),(22,45),(23,129758010237125),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,3136275286093304504340),(36,11953868503918762827842),(37,56631425884201),(39,11275534473),(40,13423018121),(41,13423149193),(45,7248511029),(46,15089778950057228369924),(47,132506923024531),(48,8523595807),(49,1040415),(50,69825095983126),(51,69521425950597087592038558),(55,13691617436),(61,14942214005766452543494),(62,5839167561),(63,968374537346662553),(64,193141617416390632146481496068),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,569518614692926630583441023126),(76,65289853509026811628535944),(77,65289410679062857648423062),(78,67103500542394934978904210),(79,131955422773452),(84,1270064574820999191),(86,10404224894390134603803),(88,6107602964),(89,106663500767381),(90,102265185853589),(98,32989107314727),(101,76775645018625510192038046),(102,10182836931263069331474),(103,10182981046451145187346),(104,10182981059645553156114),(110,98966449619093),(111,954862087519248530),(112,954862087519273109),(114,12628761323979081256974991411682344964),(118,270246767524896803),(119,10256777044239291965458),(124,999917328065093779),(127,819742003801809042),(128,963857191877664914),(129,963870386017198226),(130,963870386419859607),(131,6107603004),(133,1148536114761744543),(138,74962034712087604405026876),(141,69520245214843587771252886),(143,534854176828936405283429826696),(149,50583239802947),(159,1270046982970499095),(164,855784544581509218),(168,9372026982012110307454),(169,71032583252144118314819770),(170,8634112172071532789812),(178,8523096095),(179,8707921669664317980867),(180,139650057699387),(185,4787228079226556281432398798028962),(196,126455112851618),(198,8523571287),(201,10805821596),(202,121510263587013),(203,10805805208),(205,7248076835),(210,1342132618984276011),(219,2190742895205290982783951424323588),(222,995399983804268701),(223,10773132750418941878306),(227,56826302738952798155849876),(228,103915929772194),(229,98967590600869),(231,8486331036854419472534),(232,6912548899),(233,1148550411768807614),(239,10846928735012546469922),(240,132507057873052),(247,8523323606392395554974),(250,72846340961485183151268008),(251,1035923583082487970),(252,8633950013894020702300),(253,1035927981531652258),(255,972895730032459922),(256,113261375971486),(257,69823399079013472785457310),(263,65289669010055928265121957),(264,6308929565),(265,5030532812734094830307495147503768),(266,53881774465043),(270,7010604980520757248061),(272,737844302162181460226912567322),(274,67103463590368790980288686),(275,9150639029330002247765),(279,594280739692542725493286387780),(282,129758144315567),(284,1148550406735061138),(287,1342130966160039973),(289,1459212463790161989),(290,56631426277455),(292,59927142178848),(297,70730388551099426396192927),(306,140200551809076),(307,70730646913616595026526302),(310,47834460635158),(318,6107398173),(319,745501),(322,51682885541955),(323,11216124826914795126824),(324,72544035606999844420567108),(327,13356228766),(342,2292105426830165765949484571869188),(345,11216124833512066236456),(346,1117021358502281284),(349,279253966779727917),(371,382835108740407321),(380,56630352207925),(386,927837191354384408),(387,1144013269855313977),(396,1004423127856865454),(407,418867204697006109),(411,8634112153377686962244),(412,490946789235949621),(416,434221),(420,101553901346193908850819104),(421,12685099188),(422,954862088324022309),(423,119989023840512291612180484),(434,954863182198333499),(435,2039860),(436,8523309087),(437,8523276335),(447,1040442028197167250),(454,5839167556),(459,884741),(460,427893096052129848),(462,128657088397405),(463,8634040113371674280004),(467,52230963560504),(468,927841590474686518),(470,6577299529),(473,6107619350),(476,1053942376886517823),(477,1035941177416278210),(478,128654940913756),(479,116561924391109),(481,14647124667723489001476),(482,698225990808482368784529850389),(483,981891382267494453),(484,1941589),(486,21103076649220552562976365720838914052),(489,12027664488512367419458),(490,140203236319390),(491,8080606259921722556562),(501,1035945575865442498),(502,121510263562434),(504,8523751527),(506,46734613487686),(507,112162871140533),(510,128654404575394),(513,3800452665382795788326),(527,986399931912011934),(528,1058459725174702275),(532,1058450378587398298),(533,88255385108873683681992741),(538,1062978718233223331),(543,16107839691),(544,1053941280126369860),(547,1080985971058180305),(549,954873079749312593),(559,855787295844196515),(562,67405731997299143102152851),(568,1368167),(570,14315096779698712215556),(571,925773),(573,12396716465226540220488),(576,12080996517),(579,15705210940),(582,7584178250),(584,32989040255012),(585,855785096552456355),(589,46734814511125),(593,116560447119414),(599,5050864751123136243077158024700050),(617,7584178261),(622,14462751801482010001480),(624,2271830445472209030954462866440196),(634,136351522422845),(635,631424381922790167652928487592),(639,103915929772188),(648,14499559723433250127876),(650,17614096474918247351157474233877225490),(668,56630956449871),(669,30789882642461),(670,8523571279),(672,8523538511),(684,7248502861),(685,753741),(693,14646948997100780822546),(705,876580),(709,463909248754442263),(723,579423041849062757504434585747),(724,14832795821),(727,8486502191234794717334),(729,1541591888941272553707278082113540),(733,7315496992),(741,7181344845),(753,16108069098),(754,56630687899670),(775,131955623329885),(780,7583957040),(782,986391685037899923),(783,59927544922157),(787,7181082669),(795,41210956511948212002687535793548361915),(806,7181402172),(807,1058467972988494019),(819,14351864145614343290884),(820,884821),(821,572004985123258393),(822,1769969080590188548),(823,14794631044877875544068),(824,15089787958356128956422),(825,62129655504975),(827,3252489),(828,34088887451677),(829,14315015698961427202052),(830,1040431),(831,14610163604140780027908),(832,3186983),(833,14942204997467551956996),(834,3186987),(835,14351918195407746891782),(836,1582216129875072045039775274549252),(837,14610172612439680614406),(838,2285845),(839,696325),(840,1148554259925287102),(841,3219749),(842,3252501),(846,3186971),(847,3219739),(849,3219787),(850,3252517),(851,3350821),(852,3285319),(853,925741),(854,5704744989),(855,106663500726277),(856,1058450378587496602),(858,696349),(861,106663500726289),(863,3252549),(865,3252551),(866,62128715800601),(867,1927017100693637863179502787624964),(868,3187019),(869,7248601156),(874,873800593164091450),(875,129205234262191),(876,1035934577795940454),(877,126457461932231),(878,873797294629208116),(879,900826588974825544),(880,8523571255),(881,1053948976305422442),(883,252231819259592726),(884,1144020968852832382),(885,1245189),(886,6912663593),(888,128654940790836),(890,6641602579141110317219),(891,91882494631631095138156573),(893,463918595677020185),(895,1117005968963780728),(897,9371756729744812286055),(899,927840490963058796),(901,1116999371088609400),(903,113262516822174),(905,873798394140835894),(907,1035941175671111782),(909,100065961246871),(911,46732801359897),(913,954869784503271508),(914,963876983758012502),(916,569483248557709473859642834972),(918,382838407678042137),(920,1058466322244468931),(922,3959857193),(924,6107390005),(926,16108044380),(928,981891382267494493),(930,968378385838825619),(932,8855274923878597517424),(934,139652943757487),(936,16108044397),(938,7248633924),(940,579413671530262612657850040474),(942,876603),(944,2089303612203088261587729672962052),(947,927840490963058740),(949,15435915332),(951,140202094731350),(954,13825794206),(957,981897980142665818),(959,72845197051658138817970329),(961,8560329686730864517286),(963,70125667485961969869537416),(966,999917878962151625),(1050,100067638714425),(1051,972895730301067417),(1052,14462598659850004201478),(1053,1080992568866095295),(1054,2089281327771555914135819929124868),(1055,986402131136774339),(1056,1121523315708190921),(1057,884789),(1058,925749),(1059,860274950338150547),(1060,9372026982010902036626),(1061,1148547112361484495),(1062,11073847394),(1063,103915929829525),(1064,1541626551262151142884897198227460),(1065,1062978719374139562),(1066,855785096552505513),(1067,14499483139698522718212),(1068,121510263611548),(1069,3210012722792375926809),(1070,999920078253678739),(1071,2089303614319446410256819423412228),(1072,9187383865151929393302),(1073,876597),(1074,876618),(1075,1121523314097201315),(1076,1153058407294771353),(1077,2711877),(1078,121510263562396),(1079,53881774612516),(1080,102266796671027),(1081,1121523315238314150),(1082,1121496924677259414),(1083,1040449724912836774),(1084,56631426211919),(1085,98959805005829),(1086,6912770084),(1087,843781),(1088,56631426146377),(1089,745532),(1090,1148538315932745878),(1091,824258248953872534),(1092,986406529182982294),(1093,8523571262),(1094,122060489261253),(1095,14966317118),(1096,8523489359),(1097,1058466323385409690),(1098,753723),(1099,5839167493),(1100,7584145444),(1101,1144036913717887150),(1102,1040463),(1103,75263602169766953224446100),(1104,9187478466035421986971),(1105,77078208559971686550274263),(1106,66524144902149),(1107,1040432131384615062),(1108,8523538494),(1109,843814),(1110,6912786470),(1111,843846),(1112,1884165),(1113,986392784549527699),(1114,113261375897751),(1115,7583785013),(1116,925788),(1117,999919527357014163),(1118,50583642497050),(1119,968380583385489559),(1120,279255616047169562),(1121,925755),(1122,56631426211913),(1123,58830785011785),(1124,8523595831),(1125,745525),(1126,8523538487),(1127,14227791877),(1128,999919526551707795),(1129,1040439),(1130,4706088545755149215797724833194180),(1131,15704367109),(1132,50583642497056),(1133,828762948092846230),(1134,1040432681274646678),(1135,1040449724912705686),(1136,102265051635863),(1137,968391031161823382),(1138,50583239729188),(1139,8191340768108593004690),(1140,59380205264969),(1141,7584178268),(1142,131953878474810),(1143,753717),(1144,876636),(1145,463922444504809545),(1146,876629),(1147,117661972013142),(1148,414379000178581529),(1149,62129588314185),(1150,66524413337636),(1151,30788003479560),(1152,1053963822665654466),(1153,7584186441),(1154,1906727261937892175623328725254148),(1155,128654940799028),(1156,1080992565509718068),(1157,100616455241791),(1158,7584178244),(1159,571987942692929558),(1160,876604),(1161,1724210337328127398455371941068804),(1162,76775276011683138864168998),(1163,1040471),(1164,70730278001249820706619546),(1165,34088820342809),(1166,1040427732599865507),(1167,70730351788226115544473747),(1168,70730351792736862132076738),(1169,6789226069122697846866),(1170,1044962120432017571),(1171,53881908928562),(1172,50583374045204),(1173,1121496923871953046),(1174,50033618231376),(1175,50583374045252),(1176,5704925252),(1177,50583239802953),(1178,7584186409),(1179,1663083),(1180,51682885672982),(1181,6308986905),(1182,986406526565646483),(1183,508937546970218504),(1184,56629412667433),(1185,1548380),(1186,463922444504834121),(1187,6912663587),(1188,65289927183393321821347976),(1189,139653681233988),(1190,9187514495933093601479),(1191,15905603652),(1192,59380540547113),(1193,8523538517),(1194,968391031162069145),(1195,1144046262183952436),(1196,7181492294),(1197,6174498869),(1198,1810540),(1199,36574175286758807074635780),(1200,120960977461407),(1201,7584055356),(1202,7600900832114974679198),(1203,1144016572014460980),(1204,70730351788226115544768659),(1205,69825163124761),(1206,6174670873),(1207,62128581582873),(1208,571994493996662073095202496662),(1209,164713781164942721221524460351161785958404),(1210,7584178212),(1211,6912925769),(1212,1040443),(1213,1564799),(1214,62129319878729),(1215,925776),(1216,544969643463712790),(1217,770077),(1218,986391685037899933),(1219,8191345281054673428652),(1220,1148520721598955670),(1221,270248416993779748),(1222,968384984049549507),(1223,15705358435),(1224,999917328065355935),(1225,9408956492909703970936),(1226,140211955081156445484528077969202564087812),(1227,1153061707239055519),(1228,50583642480713),(1229,265743168031834150),(1230,59380540809289),(1231,128655343566909),(1232,7584178256),(1233,7584178249),(1234,12819267636),(1235,463922444504735766),(1236,1040435979809480854),(1237,1040435979876753577),(1238,981901272838471763),(1239,131955623305300),(1240,963877533245440151),(1241,1826943),(1242,1058450378654703779),(1243,1040475),(1244,9445854480257496055977),(1245,884827),(1246,1080963974650716214),(1247,70729171056983362311127202),(1248,60755311598650549368701076),(1249,139653681234029),(1250,116560313409685),(1251,8523595835),(1252,423386197420040217),(1253,927843789497942074),(1254,5152326321881675633140641572356259),(1255,779216205366214819),(1256,1703910595355922394420617379184644),(1257,884813),(1258,14631469149),(1259,131957100544060),(1260,30789882683399),(1261,122608164495519),(1262,6174449693),(1263,434205),(1264,121508518387863),(1265,77077212341207866380173498),(1266,963886874597425235),(1267,77077212341207866715717818),(1268,7600842277073078861864),(1269,71032583247640517277892755),(1270,112712626897052),(1271,121510263496884),(1272,34088887427097),(1273,65289927250954462923260050),(1274,7181492262),(1275,1035950524204638402),(1276,67103315993896003271114898),(1277,11745394851),(1278,128655075156022),(1279,75264155603631956639121576),(1280,1053948976305422396),(1281,70729023113665776215015450),(1282,279255616248537126),(1283,98967321780281),(1284,981902378591313972),(1285,18611098715296109563894988303579086852),(1286,126458065084500),(1287,5704925261),(1288,58830784667689),(1289,770065),(1290,1144016572148334655),(1291,1144046254264148023),(1292,10219838514597906743300),(1293,628946084214071732561113546947),(1294,927845989125177494),(1295,927846539149631651),(1296,1080992566852010065),(1297,8117553783566612283539),(1298,116561655078984),(1299,968378385838825625),(1300,968378385771602073),(1301,999917878961954969),(1302,999917329071923353),(1303,121510733455532),(1304,6107603017),(1305,14351949740946371952644),(1308,544968544220520489),(1309,8670956115124821655739),(1311,925787),(1312,9408893442514920783940),(1313,30789882683409),(1314,4464621005034888495108),(1315,1040449724912951449),(1316,1144031967324389459),(1317,34088820318233),(1318,100065759666233),(1319,115708965659177771275718529090860410257412),(1320,1724197948860790897544003651158020),(1321,69824827531286),(1322,8670969634721742938284),(1323,409874300838428698),(1324,46734143701000),(1325,140203907072151),(1326,128654940856372),(1327,5704736821),(1328,9445854489053589078169),(1329,14315164335341316472836),(1330,51682885197843),(1331,128656282812476),(1332,10182981050299704344597),(1333,51682885148691),(1334,855784546662473897),(1335,828761847171096613),(1336,1148554260529266878),(1337,118478235595455469220659206),(1338,409875400349900825),(1339,696379),(1340,10256777044239291965461),(1341,6912581673),(1342,34088820293677),(1343,753681),(1344,6308864032),(1345,120960977551519),(1346,69823657405488098287272086),(1347,14647093112288856678418),(1348,51682885673030),(1349,7969822189045649948808),(1350,963883581633183830),(1351,1736721),(1352,1040435979809628329),(1353,51682885574723),(1354,50583642480708),(1355,66524413337641),(1356,13624737989),(1357,999917328266616985),(1358,925781),(1359,71335294313373298058428578),(1360,483357),(1361,1747458781786275844),(1362,56631157776457),(1364,5839142919),(1365,5503361059),(1366,62129588052009),(1367,129208119705751),(1368,5638722814242337950353095494139922),(1369,382838957232504857),(1370,1144027566728003710),(1371,83418980863148113956872210),(1372,423388948615307290),(1373,14362820735),(1374,12064512921968861904900),(1375,1044962120969011358),(1376,1040449724778561682),(1377,1040449724912951465),(1378,1148531167764930743),(1380,445889352217042980),(1381,11215872627534551384089),(1382,104466155413658),(1383,753709),(1384,14351828114618972332050),(1385,1148540514955804839),(1386,696380),(1387,1080970574069645421),(1388,1724175665335251888982071854546948),(1389,999920078253678751),(1390,132506923024535),(1391,1751954682080706564),(1392,131957100421218),(1393,6789090952341407989793),(1394,29139809910792),(1395,8080592741425252483229),(1396,986391134141128853),(1397,16108044341),(1398,122060556427471),(1399,28110661563311823107014692),(1400,50583239802930),(1401,1148531167496429731),(1402,1080992567791370308),(1404,7248240693),(1405,1144050659156230239),(1406,884795),(1407,47834460561437),(1408,391859900986621981),(1409,1035930177400258623),(1410,423386199232012319),(1411,116560715554874),(1412,1144031967324389444),(1413,12175256455500821782597),(1414,7248453709),(1416,7248388165),(1417,5167816745),(1418,16712073450),(1419,1810621),(1420,8855473093253559672903),(1421,9372026979811878781074),(1422,9372026979810939306110),(1423,47832447229983),(1424,15704997980),(1425,1035945570563047519),(1427,12483723325),(1428,6107602997),(1429,696373),(1430,71335294331400890976002211),(1431,963886880972759098),(1432,1810485),(1433,972894630654935093),(1434,1144030862041038916),(1435,1053968770869780564),(1436,141304358961387),(1437,8855274923877523652670),(1438,70729318594896708802592836),(1439,34088820318234),(1441,131957099610180),(1442,12483723356),(1443,1053944579466559594),(1444,1148531167496462499),(1445,136355146793080),(1446,139653681233973),(1447,139653681676414),(1448,9371999958213175083134),(1449,9371999958215322828926),(1450,16108044348),(1452,136351656124469),(1453,1144046262184304814),(1455,126458065109085),(1456,15705137349),(1459,113262516879511),(1460,1080990366889836646),(1461,968387732694122642),(1462,7969961827023786885278),(1463,67405695090315589963759774),(1464,628946084214071732561113366698),(1466,9408825884671951233182),(1467,67405695090315592111341726),(1469,77077249234685017944711326),(1472,1080990366889836582),(1473,986394981894971547),(1474,986401579770011795),(1475,1080962874132365371),(1477,76775645045663053291045066),(1478,8634112170970813104212),(1479,2576059161281104684444008994357252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466443,get4 s2466443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a51aca2f09f9 0x62251bc3310526 0x162c2f24a3d8356 0xffc264458b8796) (w 0x7b45b843ff899a 0x16120c4c189147a 0x288430941ed8ae2 0xbc43c745719052)) (q (w 0xf6402045e585de 0x38c087478f81f6 0x24de49b84fa9443 0x1f0a51ec8f10a0a) (w 0x12741584aa790c6 0xef419b833b0376 0x263c3e287af1006 0x24442e4821c893b))) (q (q (w 0xd4c4c7800d043b 0x36503849d0caa 0x28f224ec4cf098d 0x2bde3298ac78a4a) (w 0x133c41c8541101d 0x2ec0a684b110ae 0x6ec28283a50562 0xd8c1a08b130676)) (q (w 0x1ebc1de83370cfa 0x1e043a787110f8a 0x263c2d6800d15ee 0x2942006c655140e) (w 0x74432a845d02de 0x6da587c6530b0a 0x160c48881b78546 0x2c962e48627066e)))) (q (q (q (w 0x16141e085250939 0x1b04024449d8ca6 0x1b1a5a0c05d050a 0x19541258439029e) (w 0x23c448889590cfa 0x15925abc5830ed6 0x2c3a288c511031e 0x200c388874f0f02)) (q (w 0xec42ed857a961f 0x19f453d8b0e96bb 0x147457f864a961f 0x1ebc3188b0e96c7) (w 0x2bdc410800d131e 0xf3635a83cc801b 0x253e1d2894f005d 0x1ab22adc5170ab5))) (q (q (w 0xba452143438686 0xdc2c442e98eca 0x2c4436546ad8072 0xcfc33c4a438bb6) (w 0x2bde21e857a8cf3 0x22aa587c3f71475 0xcfc32541d583aa 0x20e442b8b118a32)) (q (w 0x21fc5b2c5350a6e 0x290c0ea85670d5a 0x2dce5478b7194f6 0x51c5bcc47b0ac9) (w 0x17745b24b7d8d9e 0x1e9c52186690cfa 0x2dcc377872b0ec6 0x1a1c5be872896e7))))) (q (q (q (q (w 0x244a5bec74b0efa 0x15e4252849f0296 0x9a410249138362 0x1e6a102c65504c6) (w 0xb7417987d51536 0x17745be8913040a 0x14d429b864b0bb6 0x20042898b230cd2)) (q (w 0x1df43a5870d0f5a 0x16b41f7861116e6 0x10cc36542638a4a 0x9a60c885bb0aca) (w 0x11ea131c2630ca5 0x11542c242f38d9e 0x244e00889e88d9f 0xe3c1fb83531475))) (q (q (w 0x2dc4049809505d2 0xe3a174c2ef001a 0x2aea54dc093012a 0x16b413182e9093a) (w 0x19f45b242e98ace 0x1bbc24eca43005a 0xba617487630e56 0x11fc1db851f08a1)) (q (w 0x1f0a1dbc5df083a 0x2d9451d8b1307ee 0x1df432a835306c2 0x1eb4016870d0e96) (w 0x3413183b705d2 0xcb41d346ef8b5a 0xbbc37787e51606 0x98c1db82e90f5a)))) (q (q (q (w 0x1a22006c5ad001a 0x34329426393be 0xba6212898c801b 0x2c3a1dbca2f14a9) (w 0x22543f546ef92f6 0x201c28986ef0f5b 0x10d409b870a8ddf 0x2bec17485030f5a)) (q (w 0x107423f84510a0a 0xba601785250dde 0x20e423d818b0ac1 0x158653b87ea88a3) (w 0x342d682e90ca5 0x1bbe142804885d3 0x1f6a174c63105d1 0xd841e644918922))) (q (q (w 0x151c1188010879b 0x4dc4688893064a 0x263617486328e17 0x2aee1ff80fd15b9) (w 0x151c2a185ef0dfd 0x17b437f4abb9576 0x28d256ec36f06da 0x17bc37f8135159a)) (q (w 0x46a56ecadd0bda 0x15540c18181165a 0x2aec56e874d0bda 0x13d439a84910fd6) (w 0x1ecc3e481bb131a 0x46e2d6800d05d2 0x46c3298ac71055 0x1b44228411b801a)))))) (q (q (q (q (q (w 0x8442ae885708aa 0x170c334880685d3 0x18c44a887c888a3 0x170c3d9882508a2) (w 0x96a006c00d0236 0xd14146822b038a 0x7162f780128237 0xd160e084710359)) (q (w 0xd1436e8b2b0e45 0xa9c24d44518456 0xebc24f864b094a 0x1fcc40085130f86) (w 0x46c327885d08a2 0x2b9c03742a78b52 0x4dc35d849c88a3 0x11c620e85c088ab))) (q (q (w 0x4c4281445188a2 0x140a248c06f0b7e 0xa9c248841d08aa 0x159c356887f0a4a) (w 0x1144119800d0b4a 0x342d28525054e 0x17b42f7822488a3 0x14942288455884a)) (q (w 0x4c40ae832288a3 0x124423885228923 0x2344423801088e3 0x124447786dc8923) (w 0x4c428285030846 0x6d452844f582b6 0x14dc437867d0682 0x1c8c36f86bb0a6a)))) (q (q (q (w 0x107428181370dba 0x8cc11884f50a46 0x21fc292845508e2 0x1c8a238c5670d5a) (w 0x11c452a44f58a26 0x169429282a708a2 0x18dc59142a7801a 0x149400685a5054e)) (q (w 0x11464ef8b8e854f 0x1aec29a85371486 0x11c636e80310d5e 0xdbc06b81fb0425) (w 0x108c13d805f0922 0x234430e850304aa 0x8ec22a8471026e 0xedc08d828d0456))) (q (q (w 0xedc11583450a4a 0x108c0e242138a4a 0x13f427d86d9026a 0x1f0c477850510ba) (w 0xa9c1db811b0426 0x149422a800d0b4a 0x10740ad806e8237 0xa9e20e84348427)) (q (w 0x170c323850514a9 0x46e292811b0bc2 0x1f7a1a2c8950da9 0x22543f243b7912a) (w 0x16fe2828b4488e3 0x96e0e0822904b5 0xd122f0c0830139 0x2c1a31bc94304b6))))) (q (q (q (q (w 0x17a31bc63712f2 0x18dc27e86dd8266 0x16a4327800d051a 0x114231bc11b0a4a) (w 0x1be43dc87370eda 0x1bcc3978b8e88a3 0x11444ad83350eca 0x191c2ed85350a6e)) (q (w 0x8ec28286310c96 0x96a11dc11b0c6e 0xa3403485e10696 0x13f431886dd0c9e) (w 0x46c31b800d0476 0x12743f2423b8a4a 0x96e37c87370eda 0x712146c01b153d))) (q (q (w 0x1c0424e41c58bda 0x144c400873f0ee6 0xcd608d825b112a 0x1c922f0c3410cf5) (w 0x2142b38067118a 0x4bc0e286d90dbe 0x1074211806f025a 0xa345178a3509f6)) (q (w 0x149400685a5066a 0x2e3a006c23b0236 0x144c28b873f0ee6 0x191c19985350a6e) (w 0x4f41cb825b0c92 0x145c1a08450825f 0xcb43dc85350a6e 0x4bc31886490c8e)))) (q (q (q (w 0x340f085c30236 0x46e0438426801b 0x200c3b9870116ad 0x1274410412f9002) (w 0x23d434787810e9e 0x98a097c00d025e 0x1f141a085350a6e 0x2084521867d0c62)) (q (w 0x2b1c3c0874f0e22 0x1f1419887e6827b 0x4bc006813c83c3 0x271c3f0400d8ca6) (w 0x1ddc1e583f8825f 0x192209ec0970122 0x8ee2ee857d0496 0x4c412dc273063d))) (q (q (w 0x8c430e4263930a 0x9ce0e28ab50dd2 0x2e4281815b10b1 0xc8c0bf82330dd2) (w 0xc8a146c135063e 0x4d41468a350456 0x1ba421188ba851b 0x115414681c504e6)) (q (w 0xa364e1864684e7 0xa3444a82730fd9 0x5ec0e242738a0a 0x1ba411989b50646) (w 0x20b2146c85d0c9e 0x9cc146800d126e 0xd5c094428d801a 0x6741898317862e))))))) (q (q (q (q (q (q (w 0x202214fc003053e 0x1fb444a83338a26 0x8821abc00d066b 0xa4c1558acb14d2) (w 0x18c43e583071472 0x215c34286950d6e 0x494550867b0cfe 0x17741ab849509fa)) (q (w 0xcb457e89110bb6 0x1e2c139828d0fda 0x9ce00688330e3a 0x21743748adb0389) (w 0xc9c488882d0c9e 0x18c41a5428d962e 0x34139828d06ae 0x161422e82e884e7))) (q (q (w 0x1b440c58b78851b 0xd5e33d88570d0e 0x22b2153c5df054d 0x1b3c23d43f98782) (w 0x1574228c8570da2 0x20245ae85130422 0x14942b3871d0f16 0x1464228856288ab)) (q (w 0x114649d81910a2e 0x6ec15880bb1665 0x18c426d87cb0676 0x29ec22a84510f42) (w 0x1e2c30882ef129e 0x209c2b388330e3a 0x343da82730a4a 0x2742228c5ad07de)))) (q (q (q (w 0x122406644558a76 0x2cd425286950a77 0x23bc49d8acf0cfe 0x20242898211075e) (w 0xeb4318871d0f16 0x14942d287fb0ace 0x151c2f78ab48b5b 0xcec488882d0a86)) (q (w 0x3b424789048c6f 0x205448a88f31526 0xc1c19d83410c6e 0x1c743c585ad0f96) (w 0x20cc41385670eb6 0x149422885a50ff6 0x2042006c00d04e6 0xfc440240ed87e2))) (q (q (w 0x114644a879484e7 0x194a2d6c2550dad 0x1e1438a8753093a 0x2a74400449d87e2) (w 0x155c30946379046 0x208c32985d10c8e 0x6b224ec00d093a 0x124c58d468f8466)) (q (w 0x19a440444938e8a 0x20c436cc5d10c62 0x202236ec49d001a 0x210c3e546e98c62) (w 0x3441885d10dba 0x6dc324400d893a 0xf3c41e82c0836f 0x151c387449d897a))))) (q (q (q (q (w 0x28ac03f8a270a86 0x101e04f8406897b 0x77a36ec2e50f85 0x77e3408687163e) (w 0x1a0645582610c29 0x21fc53d88791415 0x3c401e47259426 0x149449d83048e6b)) (q (w 0x540088722905b 0x282a423c3751692 0x13d41a248599426 0x23dc44a87e290df) (w 0x191c57e8b069177 0x24562f5800c920b 0x59a49bc01110dd 0x123c3334167884a))) (q (q (w 0x210c3dc4943836a 0x2be43b3494f95fa 0x141459049519396 0x26161ff85ae92f3) (w 0x263659f88630fcd 0x4940e9835304ca 0x3448a897909fa 0x1d741ce42658c62)) (q (w 0x9943aecb21160e 0x2a4c4a14265922a 0x203c47988fd08ea 0x1f143a787110fce) (w 0x299c2e485dd1042 0x2c844a786451426 0x1db459287e688eb 0x250e19b80270f72)))) (q (q (q (w 0x17242bc898b0f89 0xcdc4a18afd065a 0x11d41f785a5140e 0x149448a8631131e) (w 0x1d7400682650a8a 0x26142814265922a 0x11d62a2817f02f6 0x11d45ba84cf00cd)) (q (w 0x15142fb81d30bf2 0x17e423a80669287 0x11d62a285f703a6 0x5454689770dbd) (w 0x17e438b80130022 0x74c2fc8b66930b 0xef21ffc3ff0bee 0x274631883bd91e2))) (q (q (w 0x1622505c1db0579 0x19fc1e586a50856 0x53c12588010ee6 0x128c1d68027075e) (w 0x23dc3b589110b06 0x4521d6c8f1144a 0xd6c36341158676 0x162425b82c30d6a)) (q (w 0x24a453d81d70e4a 0x203c1ce82db16ba 0x1c4440187af0fae 0xb0e4c788210f02) (w 0x23cc2c4848f1329 0x203c1e583411526 0x1d3c38887f50fae 0x284c4c788210f8a)))))) (q (q (q (q (q (w 0xa142ed84548857 0xcdc53d88430376 0x1e0438887af101e 0x281c4c788210f8a) (w 0x1efc35f86ee88ab 0xcdc5098b250cfe 0x53c48885830496 0xcdc488887f0872)) (q (w 0x1154478898f154e 0x1f141ce88ee866f 0x2d74392892888ab 0x200c3d7880f073a) (w 0x203a247c98f1042 0x28f441087f512ee 0x1afe0068943122a 0x38c21583711439))) (q (q (w 0x20843fa880f134e 0x17242fc87068857 0x152c215854b0a92 0x245435f85250a92) (w 0x10ae006894304ca 0x13de2fb84f703a5 0x10ac2d2800d04ca 0x1afc29283368d7f)) (q (w 0x16944a1849507de 0xcde48a800d0856 0xffe2a283ff08e9 0xebc1fa8557073d) (w 0x1fd440782670796 0x26121cfc8211006 0x74c1ba83f58bee 0x10ae00683ff04ca)))) (q (q (q (w 0x10ac2d284f70019 0xdc40e9447584ca 0x15241ff898489ef 0x155e00684750a96) (w 0x12c508828d06ad 0x1d0c3d485cb0422 0x12e40687fd0e0a 0x21f40c784331681)) (q (w 0xd342af855d0c4e 0x189c42b418f8f7a 0x11ec01486d10f46 0x157c2ae814502c6) (w 0x24bc43c8a6b0756 0x63c2e589391252 0x281c4678a130d5a 0x97417484b88053))) (q (q (w 0x1c5c31385cb0906 0xa43a587c31002 0xa6509804b119e 0x1c8c00f8aef1679) (w 0x4c00a89e90376 0x14142fc84650ece 0x281c2a585490052 0x18444c7852508aa)) (q (w 0x11d42ab83ef0b4a 0xffc1328915066e 0x12e3188029801a 0x5161b88a5b1439) (w 0x10ac2a4854b075a 0x99401482a1131e 0x341ff804b073e 0x13dc1614029922a))))) (q (q (q (q (w 0xffc13289150c22 0x16941f7804b001a 0x1494247418f8052 0xffc48a8611031e) (w 0x16941f7804b001a 0x63e51e80298052 0x2dec5a48a2309e9 0x23c410e850506e6)) (q (w 0xa40c7854b0a92 0x9940258915131e 0x4f43b84029801a 0x17ac415404b8efa) (w 0xcb44888029001a 0x1bfa09ec0290fd6 0x4f41b983750bee 0x340e98029001a))) (q (q (w 0x20942b3821c831f 0x264c2f7882b06e6 0xa4006813d031e 0x4f622185028053) (w 0x63e1ba88d10105 0x25420e9c0290cc9 0x4c00e85d10c62 0x2b5a132c0150022)) (q (w 0x191a146c0110026 0x44009828d09ea 0x192c19688ec8587 0x257427d42e98c8e) (w 0x180419bc4670ea2 0x13f428282e8869b 0x9ec1a6826502f6 0x3401481d30cbe)))) (q (q (q (w 0x2b141bc82c284cb 0x128c3b9895e8587 0x21fc289860f160e 0x1804161863705d2) (w 0xd4c13d82650eba 0x74c014800d0cbe 0x74e2b785b4801b 0x247c281844309f9)) (q (w 0x11ac4f34265816e 0x22c04486088587 0xe7e1aa83a8869b 0x2bda1d6c5670f85) (w 0x58428a43ff8872 0x5861c4838b04be 0x109a12fc83b0cbd 0x1a9c0df442b88ce))) (q (q (w 0x1fac461882e88ab 0x140a006c00d0052 0x2082232c4fb13c2 0xebc3aa447590ca) (w 0x34316875c88f7 0x13de5838b44891f 0x17ac2d1862f02d2 0x32247c00d091e)) (q (w 0x69c01f45158c5e 0x34316848e834f 0x20244be87fa891f 0xebc3fd455787e2) (w 0x21c20346279012 0x23e43d044078082 0x179a31bc809102a 0x1d24418444f889e)))))))) (q (q (q (q (q (q (q (w 0x1a9c1f887028d4f 0x13ec36d88a08d7f 0x183c5c346c789fa 0x16c3dc46ef8fd2) (w 0x1bbc2e888c3160e 0x123e28a848f00b7 0x145645a8011023d 0x36006862d091d)) (q (w 0x1f92247c5c51269 0xb9c3d046ef82d2 0x1bba173c7cb0f6a 0x5a43d287cd0dda) (w 0x73e07d81ce8ddf 0x1f2a381c9350f45 0x16fa383c7a11496 0x1c7c3d045bf8c5e))) (q (q (w 0x1d26149871e8e4b 0x1dae4048b2b0f95 0x11c23d2c5131689 0x494460447196be) (w 0x1ef4149835909fa 0x18bc2df87a50fc2 0x1f2a2dfc62f0ed6 0x110c04e47258e4a)) (q (w 0x54473842b00d6 0x17ac3ae409d8022 0x140a2dfc5bf0ed7 0x19c0bd817f0b5e) (w 0x211440245af89aa 0x16e2df805a8f4b 0x20043e187490f35 0x18bc02d45bf8fca)))) (q (q (q (w 0x9ce139880880b7 0x1e5c16c891b0f2d 0xada3a4c3650fa2 0xb643c841af835e) (w 0xc0c32147a985a6 0x1fd626f889e8f5f 0x16ba41dc3bb1109 0x21f632f85f70bf2)) (q (w 0x131a44fc3591675 0x1e3e26a84c90f1e 0x2306264894d0999 0x208c41089a30fe5) (w 0x227e44f87e89187 0x1962467c0a30441 0x14bc20b48ed86c2 0x161a1cdc39b0972))) (q (q (w 0x62c2af41d983b2 0x2541c844178a66 0x76433344b98126 0x76642b867b1072) (w 0x80a216c42d1615 0x54c32741f383e6 0x80e17b84bc82a7 0xa3225ec54513c5)) (q (w 0x224129428d802a 0x32e00a80ca84a7 0x1242203c03b080d 0x541444491826e) (w 0x23ce1718aca8513 0x94a48ac48514ad 0x151c5b742538306 0x73e00b81ce9237))))) (q (q (q (q (w 0x6da42cc02310b1 0x297c3f541b7804a 0x202248fc05b100e 0x1dac52f8525138e) (w 0x297c3d282a109ee 0x13dc58388ee89ef 0x4c39144f7923e 0x1e4e17187928ed7)) (q (w 0x4400a80130dbd 0x247e24c82aa8dbf 0x1dae00880150ed5 0x20c238fc71f0609) (w 0x13dc1b349438ba2 0x13dc2b0880689ef 0x85c13581fa89ef 0x13d447841fb8436))) (q (q (w 0xdd400880150dc6 0x17e432f85eb1692 0x137c3c342178cc2 0x27dc4a286df0b42) (w 0x2a3401d801f0e3e 0x1c5c3b580150026 0x85c292854b0022 0x18d427b85f90bee)) (q (w 0x8cc041421786ce 0x6c11b421b884a 0x124410dc21b084e 0x16a4291832302b6) (w 0x13f4281844313de 0x2d42135c089026a 0x55c13145618bde 0x17bc5a941578326)))) (q (q (q (w 0x2ec2b081570fea 0x2ad428989290c6e 0x18d427b8809102a 0x23ba0c9c21706ce) (w 0xd9c0c9891711ee 0x64e31a84f704d6 0x1ac0ac80b90435 0xc94566850106a2)) (q (w 0x5f40c0818313de 0x64c2aa874d13b6 0x5f610b863509ee 0x64e47788630739) (w 0x5f42f6821786ce 0x2b3442780b882fb 0x16a4227421b93b6 0x2cac0be87a484c7))) (q (q (w 0x20843018716889f 0x11dc1e780488ac3 0x18de2b388c50b0a 0x1af238fc373108d) (w 0x161c31b83d103be 0x8920efc5670b0a 0x152c0c787a5884a 0x4d421487f58112)) (q (w 0x2422462c375108f 0x23143b349098a26 0x1f2c48486030c02 0x1f0c3de87c707e2) (w 0x5f431a84f7089e 0x19641c1861682fb 0x144415643838ac6 0xe0c29b85351072)))))) (q (q (q (q (q (w 0x197a140c6170502 0xc921c1c54b06ea 0xf3c0f6444f8262 0x11e4156861683db) (w 0x14465668236855b 0x80445a89890751 0x8d45ad888c8a6b 0x200211ac4251436)) (q (w 0x2d24423427384e6 0xfda30bc6030026 0x4c09a8323054e 0xa9e11985ef0bda) (w 0x5f231ac29d0011 0x1fd4546417d8c5e 0x224c1dd46598c2e 0x242607881370996))) (q (q (w 0x240c2e985d50501 0xfc166428188f2 0x1c3c1664479807a 0x246c1b6870a8ba7) (w 0x1e3e26a8b1b0f1e 0x72c21185ad0c19 0x8d43c789cd086a 0x242458d45ad82fa)) (q (w 0x1cc422683be8f1f 0x27140ab811d098a 0x193c2808a830632 0xefe212823504c6) (w 0x131a46dc0f711b5 0x1b6c306827b165a 0xf24481c4350846 0xc0c1df878f1213)))) (q (q (q (w 0x22d21dfc17d09b2 0x131c265854704f6 0x1c2c09b88930776 0x9641a8478f9636) (w 0x4c4118827b063a 0x98c32785010632 0xb3211ac425046a 0x3ec1b6836f0402)) (q (w 0x12040e4861c81f7 0x190431e80fb03f6 0x1e3c38581371126 0x150c52a41c99636) (w 0x124c0f28a1f139e 0x27ca0fdc23305fa 0x1b1c2a185470776 0x5f4481826303f6))) (q (q (w 0x9bc10c41fb802e 0x10d40d384230c1a 0x18f41e48017139a 0x8d40e481fb0c82) (w 0x1460be83bf00a2 0x69e4f786d71169 0x224c264885d04d6 0x9ec00841c9826e)) (q (w 0x4dc44981c90a8e 0x9ac07f41c98e16 0x2cb20fdc4c90f1a 0x1134107425984f6) (w 0x6b412c85e70892 0x151c00981e3139e 0x7fc11981fb0a86 0x26e417e82350392))))) (q (q (q (q (w 0x5f402884d510d2 0x8d40be40518cc6 0x259412b81ca841f 0x1e3a12bc5430a8e) (w 0x9be0be820f1212 0x1b1c26680f9034d 0x26cc0be81371126 0x19041dd80fb163a)) (q (w 0x14438581371126 0x3e60be826f046a 0xb24211827b0c19 0x13ea07dc189086a) (w 0x69e13181898b7a 0x3ec0e585a90d8d 0x3ee0be81a7139a 0x151c00983c904b1))) (q (q (w 0x190407d82598a86 0x9bc11a80f91636 0x62207cc05102fa 0x5f42d6826304ae) (w 0x1b5c12a81ca81f7 0x3d445a81a7139a 0x724264878d03f6 0x83c58d80fb04b2)) (q (w 0x5f407c84d50392 0x146317827300a2 0x13241d0871b0a05 0x32408640f9898e) (w 0x4361b6885481f7 0x6262a1854716ed 0x151c26182011255 0x288426641a78a86)))) (q (q (q (w 0x9cc3a886688393 0x9940fd405180a2 0x1c920fdc4c90f1a 0x240427e420f8522) (w 0x95638d82358a06 0x5a43ef86c50f29 0xa4c1734257913e 0x95c3f688090f96)) (q (w 0xbfc0e7811e84af 0xb2208fc20301ee 0xbf406581e904f6 0x14402d85470a86) (w 0x47c12b40cb82fa 0x16c292817d0c5e 0x73e065805300a2 0x16c292862f04ad))) (q (q (w 0x73c26c80cb00a2 0x100432141cf82fa 0x3dc17f811f0996 0x1afc2df411f89aa) (w 0x32c0e7862f023e 0x32e028817d0cc6 0x1cdc3b682810fbd 0x1fa208fc9c70df2)) (q (w 0x47e097811f138e 0x4be3f68a150e0d 0x47c41385571061 0x47e028805b0a4a) (w 0x4ba0e7c66310d1 0x47c31781cf0ca6 0x32c028805b0a4a 0x14431786ee823f))))))) (q (q (q (q (q (q (w 0x27a028c11f0196 0x32e206840b088a 0x132407c83dd04a9 0x83c3e540f9898e) (w 0x4be28983bc823f 0x69e17e810d034d 0x19e2f6826b00cd 0xbf408681a70311)) (q (w 0x1c3c09b8b6a834f 0xb2c0f2850306de 0xbf449584cd1182 0x19c09741cf834e) (w 0xbf4086862f034e 0x200a097c17d00a2 0x69c033812f147a 0x14417e810d0c5e))) (q (q (w 0x23d4410412f82fa 0x19e2f780668407 0x2cac107c5ef0ed5 0x95603385430a8e) (w 0x267212bc17d06ce 0x192a12cc7cf13fa 0xcec169862b123e 0x263c12c82658522)) (q (w 0x96413287d484b3 0x218c4014259931e 0x14412b836704b2 0x2284281412f825e) (w 0x4be317812e84af 0x1eda132c11f0fb9 0x9be464851311de 0x4343c680fd1169)))) (q (q (q (w 0x135417e81a7039e 0x151c2f78514834f 0x14520e7c04d0a86 0x73c2f7878d04d6) (w 0x13543178303009a 0x132413588b4839f 0x83a140c5ef0f1a 0x14942a1854704de)) (q (w 0x135431781a70502 0x83e0be8051025e 0x1dfa137c5c90f89 0x22d40ff828b03c6) (w 0xc0c13583d901e2 0x7ec3c684c70992 0x37a0f1c4d50c5e 0x48c13880f115d2))) (q (q (w 0xa2c0ab877f10c2 0x18bc181804d0a2a 0x26cc0f140df89aa 0x144097820f034e) (w 0x73c13240f182fa 0x144097862f034e 0x48e078880902fa 0x47c2a1854701bd)) (q (w 0x48c0d387dd03c6 0x4bc31780f11012 0x11e206fc05102fa 0xc6400980110c82) (w 0x150c2a385ef0312 0x85c317817d00ce 0x9645c6406780a2 0xd9c317806704aa))))) (q (q (q (q (w 0x19e06f805102fa 0xa0206fc25b0645 0x13540c985ef0312 0xd9c028806702fa) (w 0x174c51340678c5e 0xa2c0f4821881e3 0x3dc17f80f0823f 0x59c02f886e81e3)) (q (w 0x2d142e18505038a 0x151c028875d1086 0x19c02d862f06ce 0xf4266405182fa) (w 0x1e04344403d8082 0x95a02fc7110e9e 0x22c135406788ce 0xdd4423834c8247))) (q (q (w 0x19c2d7412f8116 0x197c1b98371051e 0x1514451812f0c72 0x21f45ba865e80cf) (w 0x18bc03381230cc2 0x5f4028854500b6 0x22404587a480a3 0x2344214808280b7)) (q (w 0x1f52033c05b026a 0x552097c7dd137a 0xfc43ce41559086 0x3b440641678f36) (w 0x88c4c3808481db 0xee20bec85d045a 0x113c27f41898b92 0x69e2b785b68327)))) (q (q (q (w 0x1e4a0e2c4630809 0x11ac2c941cf8f52 0x1b7c03e8a8c83c7 0x4a0fdc5ff0ed6) (w 0x2afc020820f8bfe 0x19c32781fb0b36 0x182a10bc8d100a2 0x7ea10cc59304f2)) (q (w 0x2afa111c05100ce 0x17fc00a80130082 0x2baa12ac8d100ce 0x1cf212bc367042e) (w 0x88e12b85050446 0x10418e84ff1239 0x182c10c817d07b6 0x4c431788d1042e))) (q (q (w 0x144111859b0016 0x864116837e842f 0x27bc12a831d0c16 0x2344111859b042e) (w 0x12ba10bc0510c5e 0x7c44d482c908ce 0x95e48b87d28447 0x234045841f09f5)) (q (w 0x88c469825684b3 0x2174043815100a2 0x14410b85fd04b2 0x14142fe873c82a3) (w 0x54610b805102a2 0xf5a111caed042d 0xfb44ff4257911a 0x234412b801b10ce)))))) (q (q (q (q (q (w 0x5441ef84610446 0x7ba0a8c21700a2 0x107401e8a3b09fe 0x4d427d885d0c9e) (w 0x86210bc4fd0262 0x7bc56084c70c7a 0x182c0be831d09fe 0x18bc0988135042e)) (q (w 0x13ec233885d09fa 0x54009803c82fb 0x234403385ff042f 0x148c1fe81bc8447) (w 0x212456083a30886 0x117c30541bd8b52 0x88c0de862f13de 0x544468888d02fa))) (q (q (w 0x18f4492422380a2 0x13340de84d901fe 0x22c1f485fd098e 0x5f4468888d0446) (w 0x20fa0a8c05102a2 0x6f6446817d87ca 0xc82111c0511092 0x8dc09a862f13de)) (q (w 0x16542c985f50eea 0x10212bc5a900a2 0x13f409a8abf0742 0x1042c9425989f6) (w 0x17d4112403f807e 0xfc12c82570742 0x2344028859504aa 0x40c0cb8184844b)))) (q (q (q (w 0x2e09a800a8207 0x14411285f50026 0x5460a880510be6 0x2afa0c2c27b0c15) (w 0x18bc0914197851e 0x5440288123832e 0x7ee01e81fa844b 0x9ec0ad84910106)) (q (w 0x13f422184250a46 0x1442cd81510a06 0x193c131885284ab 0x4d409b831b03f6) (w 0x1442cd815104aa 0x7ec0c2815083f7 0x18bc13541fb844a 0x7ec028820f04ab))) (q (q (w 0x1b42d48920841f 0x18bc12a81ef0396 0x7ec107801b00a2 0x1b602882250b3a) (w 0x1d6209ec13d12d1 0x4dc42e85a913de 0x22c1be85fd0446 0x544036862f011a)) (q (w 0xc6c37a41cb80a2 0x18bc27d85030b52 0x7c423381e30b3a 0x22c0a8805106fa) (w 0x1b60e5806d011a 0x148c11b815d0c39 0x1654091415d8b52 0x17cc036815100a2))))) (q (q (q (q (w 0x27b2036c05100da 0x4f442e412380d6 0x61418e413d826e 0x11b403641518352) (w 0x78e28883248397 0x2b020fdc1cb0c15 0x1d3413a81971166 0x14410c81fb0112)) (q (w 0x86a0fdc1cb00da 0xc7a107c1810306 0xfc2128a8313de 0x1b409a8183041e) (w 0x8660fd80510c5e 0x2afc0cb870b1581 0x1440fd82190aaa 0x2afa0fdc1cb00da))) (q (q (w 0x1e8a10cc5551582 0x2bac3e387c5091e 0x7414689348437 0x13e419242239226) (w 0x61445980850746 0x6160e5806d04ea 0x37c0ac812101c1 0x4dc05c863f02ae)) (q (w 0x6142608ac1098a 0x72c03685550c16 0x166c2ce80530c5e 0x178c017825300a2) (w 0x88a070c1fb00da 0x1cc2090c011002a 0x2a0c131802f0b1e 0x4d41078083084a)))) (q (q (q (w 0x167407085ff0242 0x18bc0e5806d03f6 0x64c0a8402f80a2 0x4c0f7822d0bfe) (w 0x10a430540e1832e 0x38404481350306 0x4c2ff8aea81c3 0x1440e5802f06ce)) (q (w 0x60c214821a8243 0x3842ce8121026a 0x1b4028862f005e 0x6410c402f8396) (w 0x22ca070c59508da 0xfc008812184ea 0x1654236819701c2 0x144036802f04a6))) (q (q (w 0x386028802f0bd2 0x18bc4f781231231 0x4d40c189db0852 0x38400d85f50026) (w 0x1b4028802f08da 0x1b604481e2805f 0xfc30286070029 0xcda070c02f00a2)) (q (w 0x38400980510bfa 0x108c20c815c81c3 0x4dc42e80110a06 0x1440178607002e) (w 0x1440de80868247 0x55e4d186e282a3 0x5436f801d0bf6 0x144017860702a2))))))))) (q (q (q (q (q (q (q (q (w 0x546028859b0246 0x3840a886050025 0xbc02886070246 0xfe00a803e81c3) (w 0x14401f86031629 0xfe01780e10a92 0x482091c6070025 0x48c01f801106e6)) (q (w 0xbc070854900a2 0x17ec47d86e2807f 0x543b586df003a 0xfc2cd85490c0e) (w 0xfe01780e100a2 0x48c01f86070021 0xbc02880e10a92 0xfe01780510be2))) (q (q (w 0x1b609a837500d9 0xfc2a583750015 0x1e0c4d5400b805e 0x272a01fc1eb05fa) (w 0x22c3fa40e1873e 0x4400a803a8243 0x180c300876682a3 0x152c00a41218242)) (q (w 0x4d408141598a92 0x12a405c410386ea 0x4dc0c7810510ba 0x1ac47041058032) (w 0x5762328427046a 0x6163b3833b1401 0x48c30381590022 0x63e31885490a96)))) (q (q (q (w 0x1b8a0c9c5c91055 0xe0c0918015147a 0x181409e86070cca 0x4520c7c18f0c5a) (w 0x17c40c7411591e2 0x1b7c0ab801c831f 0x181c0ac801102af 0x48e2a585490246)) (q (w 0x520cbc8650dc5 0x454483417d82fa 0x63e2fd818e822b 0x48a0dec5050e79) (w 0x15a42da41238be2 0x267a0e5c7510ae2 0x26920f7cb5510ca 0x17c40e541fb931a))) (q (q (w 0x48e09184fb0822 0x48c282818f1641 0x10440e541238bf6 0x1d440aa418f89f6) (w 0x55609185450c62 0x72e386877d1489 0x48c2a4854b1309 0x2d2a0aac54502aa)) (q (w 0xaac137420f8c62 0x17743374219906a 0x139408480cf0d2e 0x2ec0a680a70962) (w 0x284c21e86450432 0x253c3158b4510f6 0x263c24a8871106a 0x2a9436f42198c62))))) (q (q (q (q (w 0x97a10dc717151a 0x48c31682238cca 0x2362fc808d02aa 0x6120c7c155031d) (w 0x48c1fa41858026 0x63c0aa84fd026a 0x12d451e880e844b 0x21c431582190b0a)) (q (w 0x104423a898f0c62 0x11d40bc814909f6 0x104427e85f7013a 0x263c046815509f6) (w 0x48c316818f044a 0x2341a981fa811b 0x55427e81250c62 0x55427d8a99044a))) (q (q (w 0x2dc0bc8238811b 0x1b6c0c7808d099a 0x55409184fb09fa 0x17dc09a8534811b) (w 0x2de15c8acd0bf2 0x236046850513a1 0x72205bc371016d 0x83a0a4c3c107e6)) (q (w 0xb2a046c08d0c5a 0x180c10d415585ee 0x152c2a485450a4a 0x1f8a0c7c123011a) (w 0x180c04641c9954a 0x1804462871683f7 0x25ca107c08d0246 0x2a940f6858b0a5e)))) (q (q (q (w 0x1b7c0258a8d114a 0x4400f80311076 0x48445a80150a6a 0x83c3008617118a) (w 0x7b604681fb0246 0x208c3f281cb0fa9 0x2be20e5c717132e 0x83e4e58767051a)) (q (w 0x7ec0f6808d0c02 0x14bc4ef82ac8433 0x1fa43dc81c908ee 0x72637c87370fc6) (w 0x72457e89770edd 0x72c025821902be 0x7b4332808d0c02 0x18b4091818f03f6))) (q (q (w 0xa7c09282208393 0x141434e868509fa 0xca447e8aa10526 0x1f7c1db8aa30d56) (w 0x72437e87f70f76 0x2342d884e90096 0x726091818f03da 0x197c0a9817f011d)) (q (w 0x199430082190392 0x63c04681230c5a 0x2342f5863103da 0x180446286fe811f) (w 0x23431686030247 0x22dc3e4418f811e 0x20bc0c787eb0c62 0x2342f5808f0c5a)))))) (q (q (q (q (q (w 0x35c26d84b0811b 0x16ac0278408811f 0x63e10e856081af 0xe8c042884d13f5) (w 0x15240c785850782 0x181c4c787510a96 0x9d432e832509f2 0x1d442da8b46831f)) (q (w 0x72422c842c8393 0xe4c02486bd0d92 0x2d0c21c8b690b0a 0x63c024c98f0e7a) (w 0x2341f7849509d2 0x181c4c78ae10c0e 0x63c4598048831f 0x19741f7849509d2))) (q (q (w 0x18c413a8607011a 0x90c435842c8093 0x26844328a4108e6 0x44009801d0dc6) (w 0x1254274804902b2 0x152c2a4808d07de 0x5400981968093 0x4d423382230c0e)) (q (w 0x13ec27e885d0822 0x63e0de80490c5a 0x133c26d80170209 0x542034105811a) (w 0x106c0418138832f 0x4b400a406b80d6 0xf5c035806f0236 0x2d5443281e080d7)))) (q (q (q (w 0x63c02484fb0822 0xe8411a4049837a 0x18c4024411b88c6 0x22641a081b68093) (w 0xfbc14682890ace 0x1243018717011a 0x4e431881208273 0x1aec2fd80490c2e)) (q (w 0x5640088121803a 0x152402486030c2e 0x17ec02441398a96 0x6de3018048831f) (w 0x4e42a58549041e 0x20d43e441398c62 0xfac20241bd96b2 0x23842fd84c9001a))) (q (q (w 0x12c420380db0c2e 0x193c42584db011e 0x13ec21f8049083a 0x482047c08d09fa) (w 0x193c42581350c2e 0x48609c84fd0092 0x8a40d681cd1701 0x4c096806f0382)) (q (w 0xfac20480d70076 0x212c09085fb001a 0x13ec21f841d0c9e 0x133c31680490c06) (w 0x13f404780dd0962 0x27aa047c08d0272 0x124301808f0266 0x23e318813909fa))))) (q (q (q (q (w 0x180430b88c5032d 0x2da206bc049011a 0x108c4734121915e 0x2314008412d8116) (w 0xf0409041978c02 0x34096809f080a 0x6dc28f808d01ae 0x4e404785fb094e)) (q (w 0x24f41f540d78092 0x180404f8011080a 0x35c00c8197001a 0x2340db84a7095a) (w 0x4e404785fb0a3e 0x29c2047c6310092 0x12ac301822f12c2 0x18b409c818f0c02))) (q (q (w 0x23c1da83a50092 0x2e1427e409f811a 0x4e425586031096 0x1260478049013e) (w 0x13408f408f8bf2 0x5640c2409f85f6 0x18c42a58549011e 0x152c047801081af)) (q (w 0xa206bc54901ae 0x133c07c40298b2e 0x11f40e240f9811a 0x54423f8098823f) (w 0x47c00984270082 0x13f442e8135083e 0x540c2409989f6 0x103c02681148243)))) (q (q (q (w 0x141426d812108fa 0x136c04c8a2f016e 0x2343168029011e 0x140a04cc0d70092) (w 0x45609e8137023e 0x197c08d86210809 0x26409a83750a06 0x12401484db022a)) (q (w 0x26606b862d011a 0x217409a84670241 0x23c06b84fb09fa 0x2340828114825b) (w 0x40c09041058092 0x2dc07c81050bee 0x2640968521145e 0x18b404680490052))) (q (q (w 0x235204cc08f01ae 0x132432f86210be2 0x36c05a88e102f6 0x2d626d84b1023e) (w 0x28f43eb81e11405 0x13f404c812510e2 0x5cc03540b781ae 0x188c18581e5041a)) (q (w 0x197c16782cb0c36 0x17dc04e813302f6 0x12c4267802b016e 0x13ec27e80b501ba) (w 0x35c316808d0052 0x264024834b011e 0x1ae08d85028053 0xa428280991641))))))) (q (q (q (q (q (q (w 0x4f409a81848053 0x2d842fc85f70a06 0xa41da80d70092 0x25e427d408d811a) (w 0xa406b808d16c2 0x43c3af40298c62 0x1242f58028811b 0x1fbc46388008053)) (q (w 0xa431940498ffa 0x2662258804811f 0x66c42f828301c9 0x17144fa89350c2a) (w 0x172c43c8b19079e 0x12454489390422 0x263c461826710fe 0xa0c22a40499426))) (q (q (w 0x24d430a819b0d82 0x25d448689f50c6e 0x200c40288010b8a 0x23c15088f5016b) (w 0x15f205bc6070052 0x7643b085d50366 0x35e1e780eb01d2 0x16ac271804f0195)) (q (w 0xddc1658a6d05ee 0x21e450780d70fae 0x2dc41488210422 0x24e455483c101c6) (w 0x2d424188971512 0xa8412e85490092 0x1514509898f011e 0x12601485250c0e)))) (q (q (q (w 0x18541e982831579 0x11dc2e283ab08e6 0x268c10889591342 0x1ff4407881115ea) (w 0x284c024880d0e0a 0x151430380290a4a 0x13e47b88ea8093 0x124047c60700a1)) (q (w 0x244440140498052 0x64c1d782b4816f 0x1d243f040cb8ff2 0x200c59b821c81af) (w 0x20ac47a880681b7 0x180c2fc804881bb 0x39625188948093 0x28140d08a6502c1))) (q (q (w 0x19e453e8313062a 0xcb41b282db0532 0x3e63fe87e10fa2 0x2862081c59f0811) (w 0x15740668433067a 0x260c1c6864d14d6 0x120c49d88ef0942 0x4400981f8820b)) (q (w 0x4542f8801c822b 0x56400885fb09ea 0xa42a4854b0026 0x20f445541158092) (w 0x3a41e883cf01d6 0x1d9c443891281d7 0x24e40758a888237 0x4c00886bb0d5e))))) (q (q (q (q (w 0x3ae38b80290ed6 0x3ac29a8a771395 0xa43b58525022a 0x1240ac8545151a) (w 0xc42024c54b0a92 0x3ae1958389047a 0x2ab40da81df0d95 0x1dcc05a89750b8a)) (q (w 0x200440188050e7e 0x20f41d5839a816b 0x120c25b80e90b12 0x2c1208ac5330ace) (w 0x258c414411f8a66 0xdcc5384121873a 0x208c2698820825b 0x4b6024812c8267))) (q (q (w 0x19ec127824b0af9 0x4b209cc89715fe 0xb6c1d3412d8bf2 0xd3c08a849c82b3) (w 0xb6c06086cd022b 0x1f341ab86710d16 0x225c44a8acf0eda 0x120c55485330a5e)) (q (w 0xec41d785131252 0x3aa0b0c38d0756 0xf644fc40a98152 0xa4096875c81d7) (w 0x5ce014875c825b 0x3aa096c6030259 0x23c09640198032 0x4c0ab408f8052)))) (q (q (q (w 0x11bc08140eb802a 0x24d430983a51226 0x1b8c00e85c5121a 0xf5400a801302a2) (w 0x4407541038c0a 0xd4136874281d7 0x14bc544412d8072 0x3ce079815482a3)) (q (w 0x1f4405a81dd1155 0x54205ac6111002 0xf3c1a7415187a2 0x8da0aac58d057a) (w 0x40c075415784a2 0x181404783830022 0xa43ae80eb8cca 0x1a0402f41038c22))) (q (q (w 0x105c19f833d16ba 0x21e4269839d0242 0x1d444c780b50266 0x2d601481030c22) (w 0xa405a804f101d 0x1b342168864809f 0x1d5419e851700ba 0x13a405b85c911e2)) (q (w 0xa440187730e02 0x3a406640b588a6 0x1a5c1a782bf10b6 0x2b3c1d5866f0cfe) (w 0x2c04081c483141e 0x1d742f880ea8243 0xd6c0aa40eb8052 0x293c2e7867f03ba)))))) (q (q (q (q (q (w 0x275c35a8647067a 0x14bc299829d0536 0x15bc16d8105124e 0x20a43ec88230a26) (w 0x1e143a987151022 0x53c05a4105900a 0x36c05b88f10e3e 0x45205ac0291006)) (q (w 0x17c34586a30182 0x128408f835b14e6 0x2b3c2418a0f0f02 0xb6c1c683ab0a26) (w 0x2b3c1d788590242 0x23d43c088ef141e 0x21e4289838d0942 0x4b416d88970906))) (q (q (w 0x306101898f09d2 0x2d406088f50fad 0xc7a05ac0eb009e 0x2a32060c13506ea) (w 0x193419380c10bee 0x23c05a88f7101e 0x3ac014804f020a 0x8d2027c0290eba)) (q (w 0x1b603681350036 0x197c33285f70a6a 0xae4047804906e2 0x11e2027c173009e) (w 0xa406e40b58022 0x2a743b5404f809e 0x4c2f5801d0052 0x19c0478601002a)))) (q (q (q (w 0x30602488d1009e 0xc43578b2b0205 0x4400980150d76 0xd4c58084830942) (w 0xa438f838d05b6 0x5400984f506ea 0xa404783a90022 0x13c30080c106ea)) (q (w 0x180403385348183 0x196206dc2b906e2 0x12406d80c10c02 0x23c091804f011e) (w 0x4841c640c1809e 0x2c1c3e682db0942 0x120c37c87370eda 0x3ae2fd804e81bb))) (q (q (w 0x1f441b2832d02b1 0x58207cc0f90fc2 0x215c09c821112c6 0x3741ad88390d0e) (w 0xec456781511656 0x272c0af8567125e 0x1cdc3b68b070f9a 0x2a452740dd8df2)) (q (w 0x76c41c80e90d3e 0x2a6c58082bf03ba 0x47c14c83551336 0x225c072812d02a2) (w 0xb6c07240a98906 0x11c407c80dd0152 0x23c27480eb1176 0xa4060804f0b62))))) (q (q (q (q (w 0x37659c865e8153 0x54c5798379126d 0x2a401480c101ba 0x1804024808f009e) (w 0xa406084f7009e 0x4f40368216809f 0x1b6027808f0092 0x1f7a054c011042d)) (q (w 0x3063f387e91346 0x5fc0bd806b1109 0x1d44269857080d7 0x20a423d87f681cb) (w 0x1a42072c75101ca 0x13c04780a900d6 0x263c2c240e98092 0x3a403683c108e2))) (q (q (w 0x23fc22840eb8052 0x13f420485050086 0x3d40bc84e7149a 0x22242638b6101c6) (w 0x3401480eb097a 0x3a4304862100da 0x23c054806b0cbe 0x2212006c04f0092)) (q (w 0x2a400680fd01d6 0x360278049011e 0x22bc23840438bf6 0x3740bf88850782) (w 0x13c05488c50052 0x10c0068049011e 0x169c4f7861c801b 0x21c42e85a9046e)))) (q (q (q (w 0x10e04780490052 0x32035c6050019 0x29bc2be40e988d6 0x263c40185c9016e) (w 0x2dc2fb80e4816f 0x3fc4fc81170226 0x18cc41f8043002e 0xa4446800d0116)) (q (w 0x3a4263888500d6 0x34300804f0092 0x2de2fb866480d7 0x12403583710cbe) (w 0x22e4402406b801a 0x13c161800c81cb 0x8d2006c06b0092 0xfa41f386ff026a))) (q (q (w 0x1ac1ee822680d7 0x5c4fc80ca80d7 0x22c446817d0086 0xa4403806d00d6) (w 0x124047804f001a 0x27e400b80428197 0x20944ce87f90032 0x1b4045806b0196)) (q (w 0x13c04780490326 0x48c0068029100e 0x1b200cc00d011e 0x124047801901b6) (w 0x641b8865f016e 0x201c28987ad0092 0x1f7a006c029001a 0x27200ccb2f1266)))))))) (q (q (q (q (q (q (w 0x14404780490c0a 0x10e00680290016 0x13e40280990c25 0x7ba035c75115f9) (w 0x62036c5030822 0x1d44005804f00d6 0x66014800d0cc2 0x2c00c806b160d)) (q (w 0x6600686610052 0x1012027c59d007d 0x23e2cd83db0c72 0x271408e866901ad) (w 0x5c4317863b0c72 0x144047815d046a 0x1d44021808b0016 0xa4223888d0032))) (q (q (w 0x23e00686610092 0x166c1ed803f13fd 0x5744b88234807f 0x111c047808b007e) (w 0x2c0288049111a 0x3433080430052 0x1b200cc65b0032 0x10c32f800b02f6)) (q (w 0x14402480190be2 0x30200cc029001a 0x17c4420800b00d6 0x3402880490032) (w 0xa402885fb0052 0x175c586400d801a 0x4400986e28033 0xdc432f4029802a)))) (q (q (q (w 0x22d4100811a807f 0x12616c879e8087 0x1ae052814b10a1 0x202a036c0ed1029) (w 0x1282047c4850906 0x155204cc08f13aa 0x60404ec551001a 0x2b34427831e816f)) (q (w 0x32e04789ac8183 0x1ff206bc5c91031 0x292400680cb011e 0x32e4e4866a811f) (w 0x105206dc17b06f5 0x245455c80e988b6 0x2bc2002c0050146 0x2b7c31540a3814a))) (q (q (w 0x1a5c05180cd054a 0x52c21d867b0cde 0x41c323849f049e 0x343c540a3890a) (w 0x31c25040eb8ef2 0xf601e8a8c81db 0x4432b88a90a4a 0x2d207cc0150026)) (q (w 0x11e205ac0150026 0x54009801105fe 0x51439686d481ff 0xb8c00a80130022) (w 0x21d43b380ff060a 0x1c8a081c8b50402 0x4c00a80110a0e 0x1c8c47c80510ef6))))) (q (q (q (q (w 0x41600980150022 0x1040828595157d 0x22d410088750ece 0x5400880ff060a) (w 0x11c36f41058026 0x3241008873008f 0x4c00a80110e46 0x44e4898767060a)) (q (w 0x80443a80470ecd 0x443918913116a 0x131a023c013002a 0x14402384d50aa6) (w 0x1040828a8d0226 0x3fc18280c905c6 0x22d410088750ece 0x1c8c08180b505fa))) (q (q (w 0x11e00980150022 0x11a05ac4d103fd 0x13543c340478c5a 0x8042c980508193) (w 0x4c00a80110082 0x104100859281ff 0x40e00980150022 0x4c0088a310e45)) (q (w 0x3fe07f877b002a 0xebc4a0862f0ecd 0x1c5c2d189130e46 0x4c00880ff0b2a) (w 0x294a07fc62d002a 0xec064410581ce 0x4c00a80110082 0x32607f86df0b42)))) (q (q (q (w 0x3fc36f85a10f0d 0x5400880410076 0x29d43bd403b8026 0xc140828ab5001a) (w 0x1c8c241803b09be 0x5400880ff0dbe 0x11c1d48a8d0026 0x2d4064403b8c5a)) (q (w 0x5400980110076 0x11e0098b6c8077 0x1443bd850712dd 0x1c8c01d801d0206) (w 0x4c00a8011016a 0x136418284d50dbe 0x11e023863d008e 0x2ad402389171519))) (q (q (w 0xec14689ba808f 0xee023800d0ef6 0x11e2fd85690051 0xf205ac0430e25) (w 0x1c4a01ec5250a62 0x80446486571216 0x540098011116a 0x540098011007a)) (q (w 0x143c2868a62807b 0x1aec357864b0c92 0xf455a800d0ef6 0x3260088013002a) (w 0x143427984310c8d 0xcfc18f867b024a 0x1a1c0648327067a 0xc42fd87170a72)))))) (q (q (q (q (q (w 0x5400886bb0d5e 0x343bd848b0026 0x26fa064c03d156a 0x78c09d8069068e) (w 0xf1c00980110ece 0x14d41ad835d0192 0xd4c00a80130022 0x1a601e8ab5001a)) (q (w 0x18ac02385670e2d 0x1a40708043003e 0x7f400a80130022 0x2ad4006877b0916) (w 0x20b40544043807a 0x10445a88e30e82 0x3400980150022 0xf455a8043151a))) (q (q (w 0x2ae422d89148083 0xd6c1ae81250d0e 0x14d421d831f0cf6 0x191c24f8327067a) (w 0x142c08386b5068a 0xd4c0208723090a 0x4435d86af0062 0x343bd80150026)) (q (w 0x18aa020c03d156a 0xce433f81b50786 0x210c33c850d0552 0x7c15d88ef0676) (w 0x1aec357803105ca 0xa1c0628586803f 0xe4c2c240438712 0x15fc315829d0cce)))) (q (q (q (w 0x159c35281bf0786 0x11c14d8a0a808f 0x10c19686d50a6a 0x1adc2fd87170ace) (w 0x19fc33d88570052 0x176c30f85c90ba2 0x7f435d86af0062 0x440098015003e)) (q (w 0x2ad4006877b0cf2 0x10401d86ff007a 0x2ad4006877b1376 0xb6c05a4031807a) (w 0x4c008801f0062 0x7f401d86ff002a 0xf455a800d0ef6 0x1d041a2401f8082))) (q (q (w 0x3400a80130022 0x7c48986ed0a6a 0xc44698ab48063 0xc407c8ab48077) (w 0x80401d87131216 0x540098011116a 0xc42f887168063 0x7201dc03d156a)) (q (w 0x17ec014803b091e 0xc438b803d156a 0x244c00980150022 0x1b9c3994011803e) (w 0x26a009c035006e 0x28ac07b894902ee 0xbdc5134015809a 0x7e006880a803b))))) (q (q (q (q (w 0xa62fa85f30021 0x2c22018c50b1011 0xb6c3ee403b8c4e 0x21c0428010807b) (w 0x60c4c840418106 0x17f42ff80108087 0x1a62368abe808f 0x102041c2330645)) (q (w 0x42042c64f10ba 0xdcc00840878a9e 0x5ec1be409b86ea 0x1fca054c323063a) (w 0x1ac205ac7f707e2 0x1b3c30940c586da 0x17b42f780108193 0x44405080d081c3))) (q (q (w 0x17a45a740d1821e 0xbd43c18a9081f3 0x3e60f5859901f2 0x10204ec46d0139) (w 0x343e540d981b2 0x3fe3df8a090a62 0x15cc31581a30b11 0x2e605c80408207)) (q (w 0x42082c1e710ed 0x1eda089c6010c06 0x1e8208ac7a9039e 0xbc3ae411782ce) (w 0x1f2a017c62d001a 0x18b4028411b86be 0x2b0426289a8823f 0x28ac0c180f08243)))) (w 0x3c626c883707d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,817072465857181552969544540179),(4,14647012050793696116740),(5,136903896236219),(6,2089179),(7,968378385838825631),(8,13825851550),(9,100059316658183),(10,65289927264466362994860185),(12,7583998029),(14,968378385771700377),(15,140202094575702),(16,145140366901257),(20,16175128734),(21,117658147291287),(22,45),(23,16712024283),(24,1144030862041129051),(29,1144031967324995710),(30,1144014369366941753),(31,1153061707239088311),(32,13020446866),(33,118210789105823),(35,15772475550),(36,1116976278525124663),(37,126458200129553),(39,136904701305001),(40,136904634491092),(41,13423149193),(45,8670969634170376511647),(46,15089778950057228369924),(47,579387977797812130688010534940),(48,8523595807),(49,1040415),(50,69825095983126),(51,8670969634170040967327),(52,1044962122109862046),(53,12629004750034642023317240070635831300),(54,1144046262184230998),(55,13691617436),(61,14942214005766452543494),(62,5839167561),(63,968374537346662553),(64,193141617416390632146481496068),(65,1058449279075770522),(66,8670969634721742938274),(67,1148540514956066990),(70,5608062417580499017736),(71,117661972283475),(76,981902380738715668),(77,140201558532283),(78,14967029918),(79,72846340826355751168843929),(81,227808473426960793862789971972),(84,9371792768990950310058),(86,10404224894390134603803),(88,6107602964),(89,106663500767381),(90,1080990367828926536),(91,122609909481623),(92,873787398487720084),(96,855786745618448533),(98,1058448729051619482),(100,508966138433781839),(101,572008835561480217),(102,10182836931263069331474),(103,10182981046451145187346),(104,683368291194011359987143745544),(107,128657491075162),(108,873797844385112213),(109,1144019321196232859),(110,1148554260193722558),(111,103366643802266),(112,16175161502),(114,131955623166036),(116,12175328522440708546626),(117,8456454161),(118,414377900465430553),(119,10256777044239291965458),(120,9187518998431598567577),(121,855784546662342809),(124,9372031483960523825278),(125,3136198723248492560392),(127,117659824545844),(128,963857191877664914),(129,56630352330787),(130,1040449724912836771),(131,6107603004),(133,1148536114761744543),(134,842274297670394025),(137,17114685598),(138,100067638968377),(139,1144046262183723032),(141,1144013265626914868),(143,16711991515),(144,69823694298985043343106194),(149,50583239802947),(150,14361993223),(151,1144046262183968822),(159,1270046982970499095),(164,549710360194214470123518165017),(171,1053937981793280162),(178,8523096095),(180,139650057699387),(196,1053942376886542399),(198,8523571287),(201,136355146301549),(202,121510263587013),(205,7248076835),(210,1342132618984276011),(211,59380809392170),(215,846777897163325477),(222,136351657132089),(223,10773132750418941878306),(227,56826302738952798155849876),(232,6912548899),(233,59380809392202),(234,6912598057),(241,8633932013241286017178),(249,8523364145387386757278),(250,72846340961485183151268008),(251,1035923583082487970),(258,571987942156083236),(265,8670965130571285889173),(266,53881774465043),(272,737844302162181460226912567322),(285,802861),(287,1342130966160039973),(290,56631426277455),(292,59927142178848),(308,56631023476761),(311,128654940938292),(313,1144046262184214612),(318,6107398173),(319,745501),(322,51682885541955),(339,8892389109849510027427),(345,11216124833512066236456),(349,279253966779727917),(372,16107651164),(377,14315177848892333588552),(380,56630352207925),(387,1144013269855313977),(395,5719862356479637961961729977188370),(407,418867204697006109),(409,139652204839005),(410,139652205330558),(416,434221),(417,5704687645),(420,101553901346193908850819104),(435,2039860),(436,8523309087),(437,8523276335),(459,884741),(460,427893096052129848),(462,128657088397405),(470,126455917600820),(473,6107619350),(481,14647124667723489001476),(482,698225990808482368784529850389),(486,2576076493047298329823473377001476),(489,12027664488512367419458),(507,112162871140533),(508,13355507750),(511,6577430605),(513,3800452665382795788326),(528,1058459725174702275),(532,1058450378587398298),(533,128656552321218),(534,1486237360290619461),(544,1053941280126369860),(568,126458065797222),(579,15705210940),(582,7584178250),(589,46734814511125),(593,116560447119414),(604,4026990609),(622,14462751801482010001480),(624,2271830445472209030954462866440196),(669,83419017873729301931819029),(670,8523571279),(672,8523538511),(684,7248502861),(685,77),(693,14646948997100780822546),(705,876580),(724,14832795821),(729,1541591888941272553707278082113540),(733,7315496992),(752,14315015703909229527044),(754,92369178271801),(775,131955623329885),(780,7583957040),(787,1144030867007455301),(794,119988322814695694584037380),(820,884821),(822,1769969080590188548),(823,14794631044877875544068),(824,15089787958356128956422),(825,62129655504975),(827,3252489),(828,4161208349),(829,14315015698961427202052),(830,1040431),(831,14610163604140780027908),(832,62129655570479),(833,14942204997467551956996),(834,3186987),(835,14351918195407746891782),(838,2285845),(839,1058448727910678691),(841,3219749),(842,3252501),(851,9372026955621683495024),(852,3285319),(854,6913015815),(858,696349),(865,3252551),(868,3187019),(875,129205234262191),(876,139650124464241),(878,1035926878462722105),(880,8523571255),(884,139650124464212),(885,1245189),(888,128654940790836),(891,91882494631631095138156573),(893,463918595677020185),(897,810740299487608884),(903,113262516822174),(909,100065961246871),(916,569483248557709473859642834972),(922,968380583385440407),(924,6107390005),(926,16108044380),(930,968378385838825619),(936,16108044397),(938,7248633924),(942,15705211066),(961,8560329686730864517286),(983,9445854489604351402137),(1051,972895730301067417),(1052,14462598659850004201478),(1057,884789),(1058,925749),(1067,14499483139698522718212),(1073,876597),(1078,121510263562396),(1084,56631426211919),(1088,56631426146377),(1089,745532),(1091,824258248953872534),(1092,986406529182982294),(1093,8523571262),(1095,14966317118),(1096,8523489359),(1098,753723),(1100,7584145444),(1101,1144036913717887150),(1102,1040463),(1107,1040432131384615062),(1109,843814),(1110,6912786470),(1112,1884165),(1116,925788),(1118,50583642497050),(1119,968380583385489559),(1124,8523595831),(1125,745525),(1126,8523538487),(1127,6044420523312590522178867751460883),(1129,1040439),(1131,15704367109),(1132,50583642497056),(1133,7932928714643200041113),(1134,1040432681274646678),(1135,1040449724912705686),(1138,50583239729188),(1140,59380205264969),(1142,8523595823),(1143,753717),(1145,1369123426731884569),(1146,876629),(1147,117661972013142),(1151,30788003479560),(1154,14228602988),(1157,100616455241791),(1159,571987942692929558),(1160,876604),(1163,1040471),(1169,6789226069122697846866),(1170,1044962120432017571),(1172,50583374045204),(1174,50033618231376),(1175,50583374045252),(1176,5704925252),(1177,50583239802953),(1181,6308986905),(1183,508937546970218504),(1185,139654083887213),(1187,6912663587),(1189,139653681233988),(1193,8523538517),(1194,968391031162069145),(1195,1144046262183952436),(1197,6174498869),(1203,1144016572014460980),(1205,69825163124761),(1206,6174670873),(1213,1564799),(1215,925776),(1216,544969643463712790),(1217,770077),(1221,270248416993779748),(1223,15705358435),(1228,50583642480713),(1234,12819267636),(1237,1040435979876753577),(1239,131955623305300),(1240,963877533245440151),(1242,1058450378654703779),(1243,1040475),(1245,884827),(1248,60755311598650549368701076),(1249,139653681234029),(1251,8523595835),(1257,884813),(1258,14631469149),(1260,30789882683399),(1261,122608164495519),(1262,6174449693),(1263,434205),(1266,963886874597425235),(1272,34088887427097),(1274,7181492262),(1283,98967321780281),(1286,126458065084500),(1287,5704925261),(1289,770065),(1291,1144046254264148023),(1295,927846539149631651),(1296,680074332206211080),(1298,116561655078984),(1299,968378385838825625),(1300,968378385771602073),(1301,999917878961954969),(1302,999917329071923353),(1305,14351949740946371952644),(1307,34088820318250),(1311,925787),(1313,843853),(1315,1040449724912951449),(1318,100065759666233),(1324,46734143701000),(1326,128654940856372),(1327,5704736821),(1328,9445854489053589078169),(1340,10256777044239291965461),(1341,6912581673),(1343,753681),(1344,6308864032),(1346,69823657405488098287272086),(1347,14647093112288856678418),(1349,7969822189045649948808),(1351,1736721),(1352,1040435979809628329),(1354,50583642480708),(1355,66524413337641),(1357,4161208337),(1360,483357),(1365,5503361059),(1367,129208119705751),(1368,5638722814242337950353095494139922),(1369,382838957232504857),(1371,83418980863148113956872210),(1375,1044962120969011358),(1377,1040449724912951465),(1380,445889352217042980),(1383,753709),(1384,14351828114618972332050),(1385,1148540514955804839),(1386,696380),(1388,1724175665335251888982071854546948),(1391,1751954682080706564),(1393,6789090952341407989793),(1394,29139809910792),(1400,50583239802930),(1404,7248240693),(1405,1144050659156230239),(1411,116560715554874),(1412,1144031967324389444),(1416,29),(1427,12483723325),(1428,6107602997),(1429,696373),(1432,1810485),(1439,34088820318234),(1446,139653681233973),(1450,16108044348),(1454,6577365069),(1457,5839167517),(1458,314465484770814726244317315076),(1473,986394981894971547),(1477,76775645045663053291045066),(1479,2576059161281104684444008994357252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466443 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc07887450241 0x3c617f84d91456 0x1f644188a170ca9 0x232c40d412181e2) (w 0x18bc3e38121001a 0x48e47783668243 0x496006881b0a12 0x49441888cd1021)) (q (w 0x1fda099c1210fb2 0x18b4530880500fa 0x484408813305fe 0x1f4092866280fb) (w 0x232c08f881a80fb 0x1f631787c700fa 0x4860a3814f0abd 0x15ea092c0bb15c5))) (q (q (w 0x4ce3128647092e 0x1e7208dc11b0f6d 0x5c080407d80fa 0x40609b8040802f) (w 0x10206ac0d50081 0x8c035404181a6 0x3262b380c880d7 0x5204cc4950131)) (q (w 0x2c200ac2fb09ae 0x5942af40a38146 0x2cac1b340d38a6e 0x1fac09bc62d0fc2) (w 0x4ee5218b8e8273 0x1052076c51d01d9 0x13bc002812700f2 0x5a002c48509e2)))) (q (q (q (w 0xa8c324401782fe 0x1e62b3862b1132 0xb22030c53f00c1 0x91432941278f06) (w 0x157c21b8080827b 0x172440140818aba 0x51e2e4880e828b 0x52e2e485dd00bd)) (q (w 0x132c26380f500d1 0x54e28580a282a3 0x420aac5c91041 0x270a0acc5470a86) (w 0x5763a885f1122e 0x22242c8890b0ca9 0x51c07e89b701ae 0x17c44e1802902ba))) (q (q (w 0x18b400540fd8ea2 0x270c0c486548017 0x3f607e87510be2 0x143c4ee415582aa) (w 0x19ec1878ad082bb 0x18ac27881630156 0x12ec090855f14fe 0x153404340ab8916)) (q (w 0x192c12780aa810f 0x47a055c5270a12 0x2ca40a2411f81fa 0x9bc08f80d70c5a) (w 0x18c4137411f8c5e 0x14940a485848243 0xbc40c8896d1276 0x3f42848155131e))))) (q (q (q (q (w 0x5120a4c11f0326 0x29fc0a480a30c62 0x2ac13781470d5a 0x235c2ed850911de) (w 0x35c07e8155131e 0x2c440a540a3801a 0x263c44085db028f 0x28c4e1867d01fa)) (q (w 0x28c4e1806302aa 0x227403181468147 0x35a0a3c67d0bb6 0x270c006833f04fa) (w 0x9242704149828e 0x14a40a580730aca 0x184417881911276 0x28c46b85db0ea2))) (q (q (w 0x3406b85090292 0x24ec29681471386 0x270c00680d70a12 0x23bc09040a3828e) (w 0x270c00680d70a12 0x1d40a54121828e 0x52e2ed807100e6 0x235c0a981210289)) (q (w 0x51c4e1800d01ae 0x3f44c781550d5a 0x28e05181490296 0x28c06bc11f0325) (w 0x3f608d86548147 0x33e0678003119d 0x46e030853d0d0d 0x19206cc0d90171)))) (q (q (q (w 0xdb4008406581ce 0x43a073c31d06de 0x1f2a08fc19105da 0x18b4199862f11de) (w 0x241ca83c48243 0x516337867f0d42 0xf4c22c845d09dd 0x1b6442287ca828f)) (q (w 0xbec01541499062 0x55600681208297 0x1e120b0c00d0e8d 0x13b431541638c32) (w 0xcc4172839082cf 0x1e220b8c0950126 0x1dcc0b881738c5a 0x2acc03e417194be))) (q (q (w 0xcc43168845100a 0x59c3ff407d8526 0x18b440080510ace 0x1f40518a5f0bd2) (w 0x210c1ac88ef167e 0x27544ad40518526 0x59e03b812880fb 0x18b403e805102a9)) (q (w 0xaac47980ce80a3 0x1adc359869505ca 0x144c42b86830cfe 0x192c1a08911087a) (w 0x1c2454b89df15f2 0xcc41498739103a 0x1f6006805102e2 0x6920aac23f146d)))))) (q (q (q (q (q (w 0x5ac51b8b3f02ce 0x1264061862b0252 0xcc43258af90526 0x33c110850b0686) (w 0x1a0c35086970d66 0xa4c1a08aab0cde 0x2be421e802302e2 0xabc198864b029a)) (q (w 0x2be405185b10662 0x2b7c2f040c38526 0x30c17580bd0eae 0x262c02881710c56) (w 0x53457c843d0046 0xa4c19882af0c96 0x1a5c1a0866e817b 0x192c57c843d02e2))) (q (q (w 0x12640538ab70662 0x534011898b017a 0xa4c19882af0c96 0x1dc0b58154814f) (w 0x244411080af0252 0x1acc33786a10526 0x10f40b880250d06 0x2be412683310c96)) (q (w 0x2be2768077814e 0x6740a185770c56 0xa4c1ac8a37167e 0x2be4198864b014e) (w 0x2cfc0ce80ae817b 0xcc432580a7146e 0x192c183832e815f 0x14441983310542)))) (q (q (q (w 0xc5a03ec07d017a 0x2bc03b8003033a 0x19bc2bb86a10c56 0x2be4325824d087a) (w 0x5c419882931106 0x1de03e80a7004a 0xb3203ec3490abd 0x17a40b140a7955e)) (q (w 0x191a057c095012e 0x23d43b940bd8146 0x154057805f0c62 0x164038807300ea) (w 0xb8425c405f80ae 0x17c3b280af8676 0x30e19d84b880bf 0x29fa067c0af06cd))) (q (q (w 0x38c04641298a12 0xd4c16482cf05ee 0x7340eb8769071e 0x25404880930412) (w 0x15402c805f0e52 0x1c4039805700ea 0x1e2417780af0eca 0x14c42b1405f819e)) (q (w 0x21406d84fc811b 0x29fc3bc85250a0a 0x27d43c0888b0ac6 0xd4c3288093012e) (w 0x236c0f481cd003a 0x1fc0f5872905a2 0xbc43af82e50eca 0x17c3b182db0ed2))))) (q (q (q (q (w 0x15c03a805500b2 0x1dda057c07100e6 0x24c04b80af011a 0x25c2938562811b) (w 0x2be04680eb0126 0x2b4c51689d514fd 0x1ddc00e807f06ee 0x1d94178875f015e)) (q (w 0x2343c5800d05ca 0x229a046c2db0ed2 0x244049804b1442 0x1d7c046805f0ec6) (w 0x25c1d783fa8097 0x6fc2bf40af8122 0x22b41e980070726 0x734349866d0d52))) (q (q (w 0x3bc44386990d36 0xae439086e50966 0x38c45387290542 0x15402c805f0ec6) (w 0x1c4039805700ea 0x16629880ea80af 0x15c3bb8a130a4e 0x24c088810f017e)) (q (w 0x15e3af808d0122 0x1e0a02fc6310ee5 0xbd40f58a910b3e 0xfbc02b805e80e7) (w 0x28434680ee80af 0x12cc088810f01a2 0x15c3b8804b015e 0x244038809300aa)))) (q (q (q (w 0x1d7c15082b9011a 0x1ddc49680588097 0xd4c318801d0ee6 0x24c04b8563071e) (w 0x12e025808d012a 0x12c3b2808d0185 0xb240a582ce8097 0xd7c0468a9a80ab)) (q (w 0x3aa025c04b0ed2 0x2a3c0b9804b0252 0x4dc00589d48097 0x18b41b3805111de) (w 0x14614d86348017 0x15e019803511fd 0x1d1a02cc5670d59 0x1844331800d1376))) (q (q (w 0xcc572405f8ba2 0xba038c72f006e 0x1cbc46587470bd2 0x1d2c02f87530c5e) (w 0x16743d7402f80b2 0x1cac16a82c080bf 0x1ccc397829100be 0xd407884d90c5e)) (q (w 0x1643a5802f006e 0x45407d873e805f 0x18bc027872f0c5a 0x1643a58033006a) (w 0x1caa017c02f0e4e 0xbe317802f00e2 0x1c9a027c1610eb5 0x14c4027405f823e))))))) (q (q (q (q (q (q (w 0xd401c84bf0766 0xbe017804f8e86 0x1c6259812d0e7d 0x1d600685070e8d) (w 0x1d1c24289330e75 0x23639f8075001a 0x167c1f084d702a1 0x1c9c16f80568123)) (q (w 0x1ccc01787570122 0x1c43a1808d1586 0x4a046c0590e96 0x1d1a009c73305ae) (w 0x1cfc03a800d1332 0xd4523805e8127 0x1cec02c874b0066 0x1cac03887430126))) (q (q (w 0x15e43234071811a 0xdc0198207093e 0x1d40068747090a 0x1cac038873305ba) (w 0x1cfc0178757011a 0xcc01c8a5880e3 0x1d6c01a890e8073 0x1d4a03ac03700e2)) (q (w 0xcc1b7893f0052 0xde02c874b006e 0xd401b801d00bd 0xde03a87330066) (w 0xce019803500bd 0x14c1f380d50231 0x7c42668a8502ea 0x3dc00e82f7148e)))) (q (q (q (w 0x1d2c0fe803300fe 0xd6432b852500b2 0xdc39b80750e66 0x1cba019c0710eb6) (w 0x1d5c177803313b2 0xce39f812d005e 0x4b404880390e75 0x1cac39f80590e96)) (q (w 0xbc402b40338066 0x1d5c01980358e4e 0x3dc0274033805e 0xd60178757006a) (w 0xbc3ab82e500ad 0x1c9c17d88dc806f 0xd4453872f006e 0x1cba01ac0590e96))) (q (q (w 0xbbc01989d90c62 0xbc3ab80350e56 0x4e01787570026 0x4c39786310065) (w 0x35439a811c8027 0xb3400b82c8805f 0xce025867a802f 0x19fa01ac04b10ad)) (q (w 0x12c02e40378096 0x13e02586828073 0x1ea029c04b0cdd 0x19c202bc0130096) (w 0x1a1a02cc0130096 0x20e202ec04b0026 0x2202fc0130096 0x4c51940098026))))) (q (q (q (q (w 0x1d600983c280e3 0x1ee025801316c9 0x236009804b0799 0x2b62049c04b0b65) (w 0x1aa04ac0130096 0x4ea035c0130096 0x46a04bc04b0026 0x202057c0130096)) (q (w 0x54a040c0130096 0x512061c0130096 0x142025c0130096 0x17401940138026) (w 0x1efc24587c080a3 0x149c006881c819f 0x78a068c81315f6 0x27d206dc01106de))) (q (q (w 0x104a075c61504c2 0x10bc27580350002 0x1924323814f0482 0x1b3402f81d3034e) (w 0x3ac32a816f00b2 0x19cc32940018ca6 0x29e408840018002 0x1660c882ed023e)) (q (w 0x3ae1d083e31715 0x3be31689d50245 0x3c619e82490c91 0x20440368a3f003d) (w 0x3ee02786b8803f 0x1c3a087c3e30841 0x17417941118306 0x79434741159122)))) (q (q (q (w 0x46e28980bc8233 0x21a042c2a70109 0x211441140878c06 0xd7c1cc88c8823b) (w 0x284543411f85b6 0xaec4c089f1006e 0x28616d82910556 0x48e0ee835b0579)) (q (w 0x1e0a094c5090179 0xf84266412d858e 0x209c0068816826f 0x15e403889308277) (w 0x50e384824d0066 0x5160cd829b0579 0x3bc40e82e50f81 0x159c09e80968297))) (q (q (w 0x54e318814a82a3 0x129405d81af0935 0x1b4c03e40bb893e 0xe1405d8039075e) (w 0x192c1688327067e 0x2b3c32385d10bb6 0x1ffc4ea814b0e12 0x176c01a40bb82a6)) (q (w 0x42e0e6810a8297 0x220a9c6310f81 0x17ac40d4009852e 0x218c40c884502ab) (w 0x82a0a9c153103e 0x239403e8021070e 0x840d881428043 0x1b4c01b86770176)))))) (q (q (q (q (q (w 0x1c2419f85db0072 0x1ac25040bb867a 0x191c2ed807115e2 0xbc1ec840a80d7) (w 0xc066809909ae 0x16940c3806b0332 0xeac3f8807d009a 0xcc40d83a5075e)) (q (w 0xe436980370d2a 0xcf4384833f0bb6 0x191c05d87ab0602 0xe3e081091172) (w 0xc24f853b0949 0x191c2ed80370d2a 0x1c244ea833d067e 0x2f2001c1090ffe))) (q (q (w 0x207c4ea88b902aa 0xe644e3402f82a6 0xc325406b86b2 0xe150863113aa) (w 0x26603d85bb13a5 0xca05dc655005d 0x17404c89831502 0xd8444e80f10133)) (q (w 0xbc38480630176 0x644077881d05e2 0x1f02001c0030f32 0x194a001c00311de) (w 0x1954016836100f6 0xc01787090a2e 0xbe2b580368007 0x16e205dc03509b9)))) (q (q (q (w 0x1a14364821f085a 0x2a423380e6819b 0x20ca073c6d70b82 0x22406d40ef8242) (w 0x6a40ab40898116 0x36e00680028117 0x127c25080c70129 0x140c10980b8818f)) (q (w 0x2e2090c18302fe 0x4a400140418082 0x2c3324143801a 0x293402487da82a7) (w 0x3544e040498016 0x55605d856481ab 0x13bc279816d0159 0x55e05d896c815b))) (q (q (w 0x9c380892f0e09 0x17ac32980ee82c3 0x4d402d812082c7 0x9742f6801100ce) (w 0xa9c2d4855b00f6 0x1f2409c833d010a 0x1c6447788950c96 0xc29288070a26)) (q (w 0x2c2f580ef0a56 0x2c3cf405b82c6 0x21600587c880cf 0x139a090c00b100d) (w 0x2c31941638016 0x5ae005882e82cf 0x1eca0b6c00b0e31 0x2c184416f8016))))) (q (q (q (q (w 0x37600580dc82e3 0x6f2068c00b01a1 0x1cd4020400b8016 0x3dc17d82cc8083) (w 0x5de281800282e7 0x141c494812511b1 0xde454584db0f7a 0xb441d980e30596)) (q (w 0x281c1788791009a 0x13600680030016 0x134071c653060d 0x100a026c4b301fe) (w 0x1b7402687bb0796 0x281c00581cd03d6 0x1e42026c4b301fe 0x2c50382f102e6))) (q (q (w 0xc1c4458002824b 0x3dc2668ad302b2 0x566503800b03d2 0x5641e083ad0b11) (w 0x3dc46e86dd06a6 0x73416882f10f22 0x1e445148a070016 0x281c005812505e2)) (q (w 0x3fc1688922824b 0x33c00587bf009a 0x3fc0718125001a 0xa006c2e5024a) (w 0x4440b9404d89f6 0x169404f40cf9452 0x960128092813f 0x12049c0270129)))) (q (q (q (w 0x8c02540058a16 0x25620e80028097 0xa071c4250005 0x108c00140ff8a86) (w 0x4962a380028223 0xa09ac1350005 0x40400141318262 0x5665c180028203)) (q (w 0xa0b9c4fd0005 0x171c00040038a02 0x4b6162812c8003 0x2b2075c3e701d5) (w 0x9dc00e40ad8c52 0x17ac094401d80fe 0x165c093417981b6 0x5ee37880da824f))) (q (q (w 0x17ac3e38a3f01b5 0x2fc049417b82f6 0x49407f80108127 0xc8c06f808a81ff) (w 0x5f6208804c8117 0x6060fa81250051 0x5dc0b984430855 0x61e0808172830b)) (q (w 0x9205cc0c10171 0x15ec2c0856d0496 0x1be04a806e8183 0x1320c4c0950b81) (w 0x79400b418f8222 0x64e17787b4802f 0xc070c13501c1 0xa540044197812a)))))))) (q (q (q (q (q (q (q (w 0x10ec21e892e8013 0xe3c159838a8333 0x7341fc84cc8337 0x158a0d0c07f01ee) (w 0x6e42be4115822a 0x1c20d2c5690b9a 0x3fa0d3c03303a2 0x1f420d4c1a1003a)) (q (w 0x4ac00941ad8dc2 0x12144f240138c52 0x1234292817c8257 0xbe4411417d8ca6) (w 0xe8a0d7c7d90f8e 0x42075c0e301d6 0x6ce0c78173026a 0x1c6c45f80e302ed))) (q (q (w 0x4160828137008e 0x1a209bc0ff0365 0x4142cf83e1024a 0x4940ac818480d3) (w 0xf8455f8181124a 0x61a082c5f30b2e 0x30a026c04d01c6 0x19a0acc50b02c2)) (q (w 0x22444bf406785c6 0x17a4051418180be 0x19541b080cc830f 0xcc3e28441113a) (w 0x156c37986470a32 0x6c42c140cd805a 0x3363d187c5019a 0x3344d280e1063d)))) (q (q (q (w 0x26dc0c38649064e 0x1f1c3e5816912ce 0x5a60ce85b6819b 0x24441ff814f004a) (w 0x297405180bd0b06 0x3340fe85e90f8a 0x1c0a066c7c7005a 0x6020cec0cd0ba2)) (q (w 0x19f40c0c061006a 0x6d6379850d005a 0xc7402a8231026d 0x5f43e289a5063e) (w 0x6740f581b5164e 0x14143248327029e 0x1f2c06685d11172 0x15407e87ca80ab))) (q (q (w 0x1744123861480ab 0x53c1b5850d0302 0x33645c85d10c92 0x3f60a6814f0561) (w 0x1520a6c67d015d 0x61c42141819196 0xa14408419d80aa 0x4dc2bf800900f6)) (q (w 0x2b241548205006e 0x176c28280fd0bfe 0x210c32580a30bba 0x1a9c3d881bb0676) (w 0x60402a819d0e2a 0x4dc05b81b28013 0x7ac2fe85ff059e 0x1fa43ec80a306a6))))) (q (q (q (q (w 0x1ac08f86490caa 0x67419d864b0a0a 0x26004818100aa 0x2441885e91699) (w 0x175c2ac400980aa 0x24422805480d7 0x5ec46580da8013 0xca004c00900ab)) (q (w 0x1bda057c0af04fe 0x54402b833f0d72 0x15e2b3813d0cfa 0xd8c33c80fb0335) (w 0x159c11d805702ca 0x1e202bc67d1486 0x5da03cc1af0ba2 0x3f607f80fb8222))) (q (q (w 0x8ec0318b1102a1 0xd4c050411f8ace 0x31411887dd064a 0x28603b87ed0676) (w 0x2dc0c184290171 0x44405080ff0022 0x384001817301c6 0x2d343f685050a12)) (q (w 0x1dc4ef855b11de 0x1254458811f0f96 0x1ca2001c00902ce 0xd040318361113a) (w 0x156c32585190caa 0xc3e188270676 0x277c04b40038012 0x159c09e80630682)))) (q (q (q (w 0xc45889570292 0xc4ab811d0012 0x2860bc80038012 0x2de089810b1155) (w 0x1e43ec894700e9 0xdc0558811016e 0x8ec2ad89bb147e 0x5ec06d815d0ace)) (q (w 0x22c400180db0252 0x2f203ac0090142 0x142445c88230bd6 0x2400180db00ea) (w 0x262ee814a8007 0x1d604280770271 0xd042ad89df0069 0x18c44e88ed00be))) (q (q (w 0x384598817280bf 0x5b402f85250a56 0x210a03bc08501de 0x21403a807701ae) (w 0x21140b540758006 0x1d60018075010a 0x21c06e407782f2 0x5aa03cc6010136)) (q (w 0x1d406d8077147e 0x6c0c240038006 0x3a00dc1350112 0xda40a8400f86de) (w 0x3400140759542 0xb84067816e801b 0x19c516895508d2 0x214001800b02ce)))))) (q (q (q (q (q (w 0x5b402f4003801a 0x3406880ef010a 0x4fc46c40038006 0x142005c8bd0766) (w 0x12006c53d00d6 0x1943ec405181d2 0xa02fc8110f3a 0x156150800380aa)) (q (w 0x202032c6310005 0x1d44828b0700f6 0x176c2ee867d027a 0x11c419a8567120a) (w 0x50c033c0651162 0x1e5a03ac0670bd6 0x142417440778186 0x19e03a806701b6))) (q (q (w 0x1d638a80c31009 0x5e00182f5002d 0x412040c6690f2d 0x17a43ae40858bd2) (w 0x49a033c06700ca 0x21e00181eb05ea 0x2414044c5d10c1d 0x19e032806705d2)) (q (w 0x229a039c0730005 0xe5a04dc9ab025a 0x189c4a540a18ba2 0x17e02f88308157) (w 0xba05bc0610019 0x8ec10a84a516ba 0x1f7431388090ace 0x15445888270666)))) (q (q (q (w 0x26e2cc809a805f 0x1fea05cc0d90005 0x30432440b5816a 0x208c00c83af0ba2) (w 0x22e403a401980aa 0x127c01380c28183 0x2860508714819f 0xe041b183610229)) (q (w 0x14c402b86571486 0x1c0440487fd1002 0x121c282819681a3 0x19c19383f70c96) (w 0x149407d40d78006 0xd4c1b786570022 0x36603380e1063e 0x15aa06ec0d70236))) (q (q (w 0x24a45078037014a 0x191c5b185dd15e2 0x37440a8333011e 0x34402a81091162) (w 0x184400a8087013e 0xc31883ef03fa 0x24446687fc810f 0x1f4416d80571002)) (q (w 0xc31881fd0e02 0x5fc07180d48123 0x226c1be817502ee 0xc0406b80df063e) (w 0x19c0708631010e 0x177c0c4409f8006 0x27c119808307ee 0x27e001806701c2))))) (q (q (q (q (w 0xd7c0a280250b05 0x128c1ce802d05b6 0x28c05e851d0a36 0x7f43088091013e) (w 0xc02a80870c62 0x120c2448ab0813f 0x1f457883530316 0x1a643688013063e)) (q (w 0x2401b832701c2 0x2b3c32580bd0bb6 0x202401e86470d6a 0x27c38e83330fba) (w 0x4241f78631010e 0xf600180670c22 0x25c03dc07b1305 0x156c44080630cfa))) (q (q (w 0x1fbc5068801005a 0x35c06c402d9162 0x1f603380e1018a 0x21e00181c30231) (w 0x15a4474809b0059 0x28c05e8a25073a 0x4ea04bc07d0006 0x25c07c803b0352)) (q (w 0xc01e830100ca 0x35c4bd831e812f 0x9204fc06701c2 0x5142b4858307fe) (w 0x128c1ce82db06be 0x192405e833f067a 0x27c052c0550146 0x17a419f802e81ab)))) (q (q (q (w 0x189c404894b15aa 0xf404b806501aa 0x26a017c1fd0212 0x34201ec0030602) (w 0x42401e801502b2 0x18c41f781fd0c22 0x33a04bc003005e 0x424048809b890a)) (q (w 0x2022048c6110a12 0x25c048871d0186 0xc01781090c62 0x26c01688088123) (w 0x42401e80650a12 0xb201ec091005e 0x424052809b0bd2 0xf4032850903fa))) (q (q (w 0x1ba2016c091005e 0x42401685090136 0x542016c003005e 0x75453d855b00f6) (w 0x22c43d3880100c6 0x19401ec513005f 0xa44ed801a80f7 0x2f4243832700f6)) (q (w 0x6e033806500fa 0xa6014836f01e5 0x1ee017809f0235 0x61c32388d30945) (w 0xb4032801b00f6 0x42404d802e8037 0x19c03280290a12 0xcfc0a840298006))))))) (q (q (q (q (q (q (w 0x22c406181ac805f 0x61c4dd40918212 0x6c01480650122 0x1c424f401b805a) (w 0x1b4401085790362 0x1ad400480330cea 0x20243238acf0c96 0x1942ad871d0666)) (q (w 0x42400d87b50326 0x2ba004c02d0c22 0x1e9c4008a7b03aa 0x6e285850d0e02) (w 0x864008061005d 0xa004c1790011 0xbd4001402985ee 0xbe0e18002805b))) (q (q (w 0xa038c2b70005 0x1fc001409187ee 0x25e548800280ff 0xa04dc8a70005) (w 0x15401240a581e6 0x1560e38002804b 0xa00ec01d0005 0x2d407f80190342)) (q (w 0x192c19f8015003a 0x36c03282730a26 0x39a001c1fd0012 0x7400181f70356) (w 0x170c469812f00fe 0x1cf432583270c8e 0x36c0a482730a26 0xe032800900ce)))) (q (q (q (w 0x8c1b085d90019 0x260c03a80d31376 0x9cc29580b10cae 0x142400481090292) (w 0x3403c8128801b 0xe03380650006 0x93c277843100a5 0x149c24581410d42)) (q (w 0x26ec45e800b0c96 0x19c1868509003e 0x254c036400b8012 0x524032800304e6) (w 0x29404e400d8012 0x3200ac371007e 0x584005400d81b6 0x19400685090006))) (q (q (w 0x133444781488007 0x3c0f9835306e2 0x19c03f8a2701ee 0x292005c0290012) (w 0x11c3a8400d86de 0x7648b88f68033 0x540a480190c8e 0x194005800902a6)) (q (w 0x2e0338003001a 0x2c4a988d30fa5 0x2e032800901ca 0x24429180830081) (w 0x6540bb80eb012a 0x4dc09280f511be 0x17fc09a80890016 0xc2e187510032))))) (q (q (q (q (w 0x36c0a4806700ca 0x17fc09b400b8012 0xc0be839d001b 0x141406d814900ce) (w 0x7403280090c1e 0x2406d814900ca 0x302001c00b0c8e 0x19428480090212)) (q (w 0x67c01240038006 0x202400088028013 0x63441340019002 0xbc402b400b901a) (w 0x31407e8010802b 0x66a00ec02d001e 0x1ae418f812306a6 0xdc02783270026))) (q (q (w 0x2d7435a864b0322 0xccc3ee8acf0ace 0x27c40488270f42 0x384458801d0092) (w 0x19c03281fd0006 0x25ac40440138c22 0x8e20a80ac803f 0x1b343508af10756)) (q (w 0x1ad421d803900a6 0x93c00f8485152a 0xc3428489bb0c96 0xa6001807700ce) (w 0x5640480151001 0x4422988b10051 0x19c016800f021a 0xa600985b100ca)))) (q (q (q (w 0x5600180150f2d 0xa6c0a385890fa9 0x15d41d581a30d86 0x31c01b893315e2) (w 0x2a5435a80bf0876 0x191c12780c30162 0x542858485020e 0x184400980291162)) (q (w 0x4e259806503fa 0x4c4080886d021d 0x44043801d026e 0x76016810d001e) (w 0x184019867d00b9 0x3b412789430876 0x12140838647152a 0x44229801d0a16))) (q (q (w 0x19c016800f021a 0x22c408b806504e6 0x250a00ec0030026 0x9cc334812f11a6) (w 0x4e00e801300ca 0x24c2b6887902ad 0x3b45678a0f1266 0x20541998b090942)) (q (w 0x1f404788270f42 0x4c4588611002a 0x760fe80650006 0x1a84002845d0045) (w 0x1c0818af10d9a 0x10ec025803900a6 0xcf424f8647017e 0x41c00580770d6a)))))) (q (q (q (q (q (w 0xc34095850b0162 0x1600188b100ce 0xfbc5678a0f02a9 0x1f740c886fb01da) (w 0x209c3d088150666 0x7404f803b011e 0x7f43088015000a 0x19400988b10b62)) (q (w 0x23432a40058006 0x250c0cc824f0a82 0x9cc45886470c96 0x1403682730a26) (w 0x18aa002c0650026 0x283c11d857d0012 0x54003c14f0266 0x7f432388b10c92))) (q (q (w 0x144c780a300ca 0x2d5400386468013 0x263c00486110002 0x1940fe80050146) (w 0x1740af81128003 0x1a0411d80c90066 0x200403588b90a1e 0x1c0440289af141a)) (q (w 0x19400085eb01b6 0xf141ca8050800b 0xe402986cd0d42 0x9c05886470876) (w 0x192c24f833f067a 0x12142858067061a 0x36c2d88005000f 0x600081430002)))) (q (q (q (w 0x2ea002c06500f6 0x69c2b2893308ae 0x24ec0c882690d6a 0x209c3d08333159e) (w 0x184400288090f6a 0x400188b100ca 0x1c00f8076800b 0xc2004c0030a12)) (q (w 0x84404400b8036 0x191c325824f000e 0x445880050016 0x262002c0650b62) (w 0x18c078889d0cfa 0xc08b81490322 0x1400088b10bca 0xf432340058006))) (q (q (w 0x191c19980010146 0x600280a300ca 0x1c4d7400582f2 0x194009c9bb0017) (w 0x1400080db0b62 0xcca000c0010286 0x1940c38647013e 0x19437580090002)) (q (w 0x92002c0030b62 0x15a412583ff02d2 0x53c051839d0b06 0x5605e81fd0013) (w 0x1405180650c92 0x11403180588037 0x128c2598085144a 0x150421685b4803b))))) (q (q (q (q (w 0x1a64364801d11ee 0x6941ff80350066 0x15a43aa808111a6 0xe5c1ce83330012) (w 0x19432480bd029e 0x6c00280a30002 0x534019401b8006 0x1434285833d1012)) (q (w 0xe5c05e814f0036 0x1405180650c92 0x6e33e80b6800b 0x17f432a80730155) (w 0x43400783530022 0x194033802d012e 0x5fc18f400f8002 0x49432584c9064e))) (q (q (w 0x640448163026a 0x46000800300ce 0x3632385050019 0x19c00180690022) (w 0x3343e8401d8002 0x740038809100a 0x1403280a10b62 0x245aa400f801e)) (q (w 0x3c03280bd000a 0xdbc053400983fa 0x7ac033802d012e 0xc9c0458070801f) (w 0x26c4059800f16aa 0x25c00b802b06de 0xc033802d0136 0xbc0f3868e801f)))) (q (q (q (w 0x38c05c8522802f 0x1340bb817f012a 0x192c19389db063e 0x19400c81350112) (w 0x19c0008017000a 0x128c0658080803b 0x7e292814911ee 0x743238505009a)) (q (w 0x1940018009001e 0x19c0008017000a 0xcf400d8808802f 0x17c003864904fe) (w 0x2842d880170016 0x140328009001e 0x2d52003c0030002 0x1940028007002a))) (q (q (w 0xc9c021831e800f 0x224325813507c2 0x403380190022 0x19c0328005001a) (w 0x22432540098002 0x4d41b7831f064e 0x2e03380010032 0x3603389db0139)) (q (w 0x1340c78a1f1369 0x191c1938505001a 0x2e033800b0c92 0x1540bb815b00dd) (w 0x276c041822b009a 0x22432583270152 0x19c00c85ff026a 0x2400581710002))))))))) (q (q (q (w 0x1c001800500ca 0x19c2ff81b2800f 0x191c2828003003e 0x14004800b000e) (w 0x2012000c00100ca 0x4c0004003947e 0x600280650b62 0x5241ce817d0c1d)) (q (w 0x405e80050a0a 0x142c001400780ca 0x19400080bd000e 0xe0bc8001800a) (w 0x406d85b10025 0x2001c00300ca 0x46a000c0030286 0x4032812100b6))) (w 0xc000816a8007 0x19409086690ba2 0x2 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h114 h119 h122 h123 h125 h126 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466443 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4117,(R u1 Z7 1),(R u1 Z7 1)⟩,Z957,Z1835,(R u119 Z2846 119)⟩,⟨(R u71 Z303 71),(R u32 Z1172 32),(R Z2061 u112 112),Z3376⟩,⟨Z522,Z1415,(R (R Z2327 u105 105) u125 125),Z3917⟩,⟨(R u71 Z730 71),(R u32 Z1593 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4005⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4153,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),Z1890,(R u119 Z2893 119)⟩,⟨(R u1 Z370 1),Z1269,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3446⟩,⟨Z578,(R Z1478 u125 125),Z2362,Z3939⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),Z2690,Z4031⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u6 Z1065 6),(R u70 Z1938 70),(R u122 Z3094 122)⟩,⟨Z428,(R (R Z1346 u59 59) u155 155),Z2201,Z3641⟩,⟨(R u6 Z641 6),(R u62 Z1499 62),Z2399,Z3958⟩,⟨Z872,Z1746,(R (R Z2751 u113 113) u125 125),Z4054⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1116 7),(R u119 (R u71 Z1994 71) 119),Z3295⟩,⟨Z473,(R u32 Z1386 32),(R Z2270 u112 112),Z3897⟩,⟨(R u7 Z688 7),(R u32 Z1543 32),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3980⟩,⟨Z921,Z1780,Z2783,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z976 u52 52) u148 148),Z1848,(R u119 Z2855 119)⟩,⟨(R u71 Z311 71),Z1190,(R u57 Z2074 57),Z3384⟩,⟨Z527,(R Z1426 u96 96),(R u62 (R u48 Z2332 48) 62),Z3921⟩,⟨(R u32 Z745 32),(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4009⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1905,(R u57 Z2928 57)⟩,⟨(R u1 Z379 1),(R (R Z1291 u58 58) u154 154),Z2156,Z3498⟩,⟨(R Z602 u5 5),(R u32 Z1482 32),(R u48 Z2384 48),Z3944⟩,⟨(R u65 Z824 65),Z1698,(R Z2694 u114 114),Z4038⟩⟩,⟨⟨Z163,(R u6 Z1073 6),(R u70 Z1947 70),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z437,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3661⟩,⟨(R u6 Z648 6),(R Z1528 u96 96),Z2422,Z3962⟩,⟨(R Z896 u114 114),Z1752,(R u62 (R u50 Z2758 50) 62),Z4060⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1127 7),(R u71 Z2002 71),Z3318⟩,⟨Z490,Z1390,Z2276,Z3902⟩,⟨(R u7 Z697 7),Z1550,(R u57 (R u50 Z2493 50) 57),Z3985⟩,⟨Z929,Z1789,(R u119 Z2833 119),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1852,Z2859⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1220 57),(R u57 Z2081 57),Z3412⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1449 u157 157),(R u48 Z2340 48),Z3929⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u119 Z2639 119),Z4016⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,Z1045,(R u6 Z1915 6),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z391 u137 137),(R (R Z1295 u58 58) u154 154),(R Z2165 u105 105),Z3522⟩,⟨Z616,(R u62 Z1488 62),(R u48 Z2388 48),Z3948⟩,⟨(R u50 Z849 50),(R u50 Z1710 50),Z2700,Z4044⟩⟩,⟨⟨Z189,(R u70 Z1089 70),Z1952,Z3211⟩,⟨Z446,Z1375,Z2252,Z3690⟩,⟨(R u70 Z664 70),(R (R Z1533 u96 96) u126 126),(R Z2430 u112 112),Z3970⟩,⟨Z902,Z1763,(R u62 (R u50 Z2764 50) 62),Z4066⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1148 71),(R u48 Z2016 48),Z3328⟩,⟨Z504,(R u32 Z1394 32),(R (R Z2299 u61 61) u173 173),Z3906⟩,⟨(R u71 Z714 71),Z1573,(R u57 Z2502 57),Z3991⟩,⟨Z939,Z1800,(R u119 Z2837 119),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z1880,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1229 57),Z2124,Z3424⟩,⟨Z574,Z1462,(R u62 (R u48 Z2345 48) 62),Z3933⟩,⟨Z792,(R u1 Z1650 1),Z2680,Z4023⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1056 u69 69),(R u6 Z1923 6),(R u122 Z3090 122)⟩,⟨(R (R Z417 u89 89) u105 105),Z1322,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3550⟩,⟨(R Z627 u69 69),(R u32 Z1493 32),Z2393,Z3952⟩,⟨(R u50 Z858 50),(R Z1742 u114 114),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4049⟩⟩,⟨⟨(R u6 Z257 6),(R u70 Z1103 70),(R u7 Z1971 7),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨Z453,(R u32 Z1381 32),Z2259,Z3854⟩,⟨(R u70 Z676 70),(R u32 Z1538 32),(R u48 Z2439 48),Z3974⟩,⟨Z911,Z1774,(R u62 Z2768 62),Z4073⟩⟩,⟨⟨(R u7 Z296 7),(R u119 (R u71 Z1155 71) 119),(R u48 Z2028 48),Z3355⟩,⟨Z513,Z1405,Z2317,Z3911⟩,⟨(R u71 Z723 71),Z1579,(R u50 Z2560 50),Z3997⟩,⟨Z949,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u119 Z2841 119),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4118,(R u1 Z15 1),(R u1 Z15 1)⟩,Z963,Z1839,(R u119 Z2847 119)⟩,⟨(R u71 Z308 71),(R u32 Z1178 32),(R u57 Z2067 57),Z3378⟩,⟨Z524,Z1421,(R (R Z2328 u105 105) u125 125),Z3918⟩,⟨(R u71 Z732 71),(R u32 Z1595 32),Z2594,Z4006⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4154,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,Z1892,(R u119 Z2894 119)⟩,⟨(R u1 Z373 1),Z1274,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3489⟩,⟨Z579,(R (R Z1479 u89 89) u125 125),(R (R Z2381 u112 112) u126 126),Z3941⟩,⟨(R u1 Z806 1),(R (R Z1687 u105 105) u113 113),Z2691,Z4032⟩⟩,⟨⟨Z141,(R u6 Z1067 6),(R u70 Z1940 70),(R Z3103 u123 123)⟩,⟨Z431,(R (R Z1347 u59 59) u155 155),Z2203,Z3645⟩,⟨(R u6 Z642 6),(R u62 Z1500 62),Z2419,Z3959⟩,⟨Z873,Z1748,Z2753,Z4057⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1118 7),(R u71 Z1997 71),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨Z474,(R u32 Z1387 32),(R Z2272 u112 112),Z3898⟩,⟨(R u7 Z691 7),(R u32 Z1544 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3981⟩,⟨Z925,Z1783,(R (R Z2800 u114 114) u126 126),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z977 u52 52) u148 148),Z1849,(R u119 Z2856 119)⟩,⟨(R u71 Z312 71),Z1196,(R u57 Z2076 57),Z3385⟩,⟨(R (R Z550 u44 44) u140 140),(R Z1427 u96 96),(R u62 Z2335 62),Z3922⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4013⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4159,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u6 Z1909 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z382 1),(R (R Z1292 u58 58) u154 154),(R u122 Z2160 122),Z3500⟩,⟨(R Z604 u5 5),(R u32 Z1483 32),(R u48 Z2385 48),Z3945⟩,⟨(R u65 Z830 65),(R u50 Z1701 50),(R Z2695 u114 114),Z4039⟩⟩,⟨⟨Z164,(R u6 Z1074 6),(R u70 Z1949 70),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z440,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3663⟩,⟨(R u6 Z650 6),(R (R Z1529 u96 96) u126 126),Z2424,Z3967⟩,⟨(R Z897 u114 114),Z1754,(R u50 Z2759 50),Z4062⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1142 71),(R u119 (R u71 Z2003 71) 119),Z3319⟩,⟨Z493,Z1391,Z2278,Z3903⟩,⟨(R u7 Z700 7),Z1552,(R u57 (R u50 Z2496 50) 57),Z3986⟩,⟨Z933,Z1795,(R u119 Z2834 119),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,(R Z1874 u5 5),(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1223 57),(R u57 Z2083 57),Z3413⟩,⟨Z557,(R (R Z1450 u61 61) u157 157),(R u62 (R u48 Z2341 48) 62),Z3930⟩,⟨(R (R Z789 u96 96) u112 112),(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4166,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R u6 Z1918 6),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨(R u65 Z396 65),(R u122 Z1308 122),Z2170,Z3524⟩,⟨Z619,(R u62 Z1490 62),(R u48 Z2389 48),Z3949⟩,⟨(R u50 Z852 50),Z1715,Z2707,Z4045⟩⟩,⟨⟨Z190,(R u70 Z1091 70),Z1958,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z448,(R u32 Z1376 32),Z2253,Z3696⟩,⟨(R u70 Z668 70),Z1534,(R Z2432 u112 112),Z3971⟩,⟨Z903,Z1768,(R u50 Z2765 50),Z4067⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1150 71),(R u48 Z2019 48),Z3351⟩,⟨Z506,Z1395,(R (R Z2301 u61 61) u173 173),Z3907⟩,⟨(R u71 Z717 71),Z1575,(R u57 Z2503 57),Z3993⟩,⟨Z942,Z1806,(R u119 Z2838 119),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1883,(R u119 Z2887 119)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1231 57),Z2126,Z3427⟩,⟨Z575,Z1468,(R u62 Z2346 62),Z3934⟩,⟨(R u1 Z795 1),(R Z1661 u161 161),Z2681,Z4026⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1057,(R u6 Z1924 6),(R u122 Z3091 122)⟩,⟨Z421,Z1339,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613⟩,⟨(R Z628 u69 69),(R u62 (R u32 Z1494 32) 62),Z2394,Z3955⟩,⟨(R u50 Z860 50),(R Z1743 u114 114),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4051⟩⟩,⟨⟨(R u6 Z261 6),Z1105,(R u7 Z1973 7),(R u119 Z3246 119)⟩,⟨Z460,(R u32 Z1382 32),Z2264,Z3866⟩,⟨(R u70 Z677 70),(R u32 Z1539 32),(R u48 Z2450 48),Z3977⟩,⟨Z913,Z1775,(R u62 (R u50 Z2770 50) 62),Z4074⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u119 (R u71 Z1156 71) 119),Z2034,Z3372⟩,⟨Z516,Z1409,(R (R Z2323 u105 105) u125 125),Z3912⟩,⟨(R u71 Z726 71),(R Z1584 u96 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3998⟩,⟨Z950,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u119 Z2843 119),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4119,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z973 u52 52) u148 148),Z1846,(R u119 Z2849 119)⟩,⟨(R u71 Z309 71),(R u32 Z1181 32),(R u57 Z2070 57),Z3380⟩,⟨Z525,(R Z1423 u96 96),Z2329,Z3919⟩,⟨Z735,(R u32 Z1599 32),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4155,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,Z1895,(R u57 Z2926 57)⟩,⟨(R u1 Z376 1),Z1275,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491⟩,⟨Z580,(R (R Z1480 u89 89) u125 125),Z2382,Z3942⟩,⟨(R u1 Z811 1),Z1693,Z2692,Z4034⟩⟩,⟨⟨Z161,(R u6 Z1069 6),(R u70 Z1944 70),(R u62 Z3178 62)⟩,⟨Z433,Z1354,Z2214,Z3647⟩,⟨(R u6 Z644 6),Z1512,Z2420,Z3960⟩,⟨Z882,Z1749,(R u50 Z2754 50),Z4058⟩⟩,⟨⟨(R u70 Z274 70),(R u7 Z1122 7),(R u71 Z1999 71),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨Z477,(R u32 Z1388 32),(R Z2274 u112 112),Z3899⟩,⟨(R u7 Z694 7),Z1547,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3983⟩,⟨Z926,Z1784,(R (R Z2801 u114 114) u126 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,Z1850,(R u119 Z2857 119)⟩,⟨(R u71 Z313 71),Z1202,(R u57 Z2078 57),Z3388⟩,⟨(R (R Z551 u44 44) u140 140),Z1428,(R u62 Z2337 62),Z3927⟩,⟨(R u32 Z751 32),(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4014⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4161,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u6 Z1912 6),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u1 Z385 1),(R (R Z1293 u58 58) u154 154),(R u122 Z2162 122),Z3501⟩,⟨Z610,(R u62 (R u32 Z1485 32) 62),(R u48 Z2386 48),Z3946⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1705 50),(R Z2697 u114 114),Z4042⟩⟩,⟨⟨Z187,(R u6 Z1076 6),(R u70 Z1950 70),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z442,(R (R Z1372 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3670⟩,⟨(R u6 Z651 6),(R (R Z1530 u96 96) u126 126),Z2425,Z3968⟩,⟨Z898,Z1757,(R u50 Z2760 50),Z4063⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1144 71),(R u119 (R u71 Z2004 71) 119),Z3320⟩,⟨Z496,(R u32 Z1392 32),Z2283,Z3904⟩,⟨(R u7 Z701 7),Z1571,(R u57 (R u50 Z2497 50) 57),Z3987⟩,⟨Z935,Z1798,(R u119 Z2835 119),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4131,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,(R Z1875 u5 5),(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1225 57),Z2117,Z3415⟩,⟨Z560,(R (R Z1451 u61 61) u157 157),(R u48 Z2342 48),Z3931⟩,⟨(R (R Z790 u96 96) u112 112),(R u1 Z1647 1),Z2678,Z4018⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1051 u69 69),(R u6 Z1920 6),Z3052⟩,⟨(R u65 Z399 65),(R u122 Z1313 122),Z2181,Z3545⟩,⟨Z622,(R u62 Z1491 62),(R u48 Z2390 48),Z3950⟩,⟨(R u50 Z854 50),Z1721,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4047⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1100 70),(R u7 Z1965 7),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z450,Z1377,Z2257,Z3756⟩,⟨(R u70 Z670 70),(R u32 Z1535 32),(R Z2433 u112 112),Z3972⟩,⟨Z905,Z1769,(R u50 Z2766 50),Z4071⟩⟩,⟨⟨(R u7 Z287 7),(R u119 (R u71 Z1152 71) 119),(R u48 Z2022 48),Z3352⟩,⟨Z507,Z1403,Z2304,Z3908⟩,⟨(R u71 Z720 71),Z1576,(R u50 Z2547 50),Z3994⟩,⟨Z945,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u119 Z2839 119),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1886,(R u119 Z2890 119)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1232 57),Z2135,Z3441⟩,⟨Z576,(R (R Z1476 u89 89) u125 125),(R u62 Z2348 62),Z3937⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),Z2682,Z4028⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u6 Z1060 6),(R u6 Z1925 6),(R u122 Z3092 122)⟩,⟨Z424,(R (R Z1344 u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632⟩,⟨Z633,(R u62 (R u32 Z1496 32) 62),Z2396,Z3956⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),(R u119 Z2729 119),Z4052⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1110,(R u7 Z1976 7),(R u119 Z3257 119)⟩,⟨Z468,Z1384,Z2265,Z3868⟩,⟨(R u70 Z679 70),(R u32 Z1540 32),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3978⟩,⟨Z916,Z1777,(R u62 (R u50 Z2771 50) 62),Z4076⟩⟩,⟨⟨(R u71 Z301 71),Z1163,Z2043,Z3373⟩,⟨Z519,Z1410,(R (R Z2325 u105 105) u125 125),Z3915⟩,⟨(R u71 Z727 71),(R Z1585 u96 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4003⟩,⟨Z951,Z1828,(R u119 Z2844 119),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4120,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z975 u52 52) u148 148),Z1847,(R u119 Z2850 119)⟩,⟨(R u71 Z310 71),Z1186,(R u57 Z2072 57),Z3382⟩,⟨Z526,(R Z1424 u96 96),(R u48 Z2330 48),Z3920⟩,⟨Z739,(R u32 Z1601 32),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4157,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R Z1901 u69 69),(R u57 Z2927 57)⟩,⟨(R u1 Z377 1),Z1286,(R u122 Z2155 122),Z3496⟩,⟨(R Z601 u5 5),Z1481,(R u48 Z2383 48),Z3943⟩,⟨(R u65 Z821 65),(R u50 Z1696 50),Z2693,Z4037⟩⟩,⟨⟨Z162,(R u6 Z1071 6),(R u70 Z1946 70),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z434,Z1365,(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨(R u6 Z647 6),Z1513,Z2421,Z3961⟩,⟨(R Z894 u114 114),Z1751,(R u62 Z2755 62),Z4059⟩⟩,⟨⟨(R u70 Z275 70),(R u7 Z1124 7),(R u119 (R u71 Z2000 71) 119),Z3317⟩,⟨Z484,Z1389,(R Z2275 u112 112),Z3901⟩,⟨(R u7 Z695 7),Z1549,(R u57 (R u50 Z2490 50) 57),Z3984⟩,⟨Z928,Z1786,(R (R Z2805 u114 114) u126 126),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4127,(R u65 Z23 65),(R u65 Z23 65)⟩,Z991,Z1851,(R u119 Z2858 119)⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1213 u96 96),(R u57 Z2080 57),Z3390⟩,⟨(R (R Z552 u44 44) u140 140),Z1434,(R u62 Z2339 62),Z3928⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R (R u32 Z1612 32) u64 64) u160 160),(R u119 Z2626 119),Z4015⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4162,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u6 Z1914 6),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u1 Z386 1),(R (R Z1294 u58 58) u154 154),(R u122 Z2163 122),Z3517⟩,⟨Z613,Z1487,(R u48 Z2387 48),Z3947⟩,⟨Z845,(R u50 Z1707 50),(R Z2699 u114 114),Z4043⟩⟩,⟨⟨Z188,(R u6 Z1077 6),(R u70 Z1951 70),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z443,(R (R Z1374 u89 89) u123 123),Z2251,Z3689⟩,⟨(R u6 Z653 6),(R (R Z1531 u96 96) u126 126),Z2427,Z3969⟩,⟨Z900,Z1760,(R u62 Z2761 62),Z4065⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u119 (R u71 Z1146 71) 119),Z2011,Z3321⟩,⟨Z500,(R u32 Z1393 32),(R (R Z2297 u61 61) u173 173),Z3905⟩,⟨(R u7 Z706 7),Z1572,(R u57 Z2499 57),Z3988⟩,⟨Z937,Z1799,(R u119 Z2836 119),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R Z1876 u5 5),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1226 57),Z2122,Z3417⟩,⟨Z563,(R (R Z1453 u61 61) u157 157),(R u62 (R u48 Z2343 48) 62),Z3932⟩,⟨(R (R Z791 u96 96) u112 112),(R u1 Z1649 1),Z2679,Z4021⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1053 u69 69),(R u6 Z1921 6),(R u122 Z3089 122)⟩,⟨(R u65 Z405 65),(R Z1316 u89 89),Z2188,Z3546⟩,⟨Z625,(R u32 Z1492 32),(R u48 Z2392 48),Z3951⟩,⟨Z856,Z1730,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4048⟩⟩,⟨⟨(R u6 Z256 6),(R u70 Z1102 70),(R u7 Z1967 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z451,Z1379,Z2258,Z3823⟩,⟨(R u70 Z673 70),(R u32 Z1537 32),(R u48 Z2437 48),Z3973⟩,⟨Z907,Z1773,(R u62 Z2767 62),Z4072⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1153 71),(R u48 Z2025 48),Z3353⟩,⟨Z510,Z1404,Z2306,Z3910⟩,⟨(R u71 Z721 71),Z1578,(R u50 Z2548 50),Z3995⟩,⟨Z947,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u119 Z2840 119),Z4109⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R Z1025 u5 5),Z1889,(R u119 Z2891 119)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u57 Z1234 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3443⟩,⟨Z577,(R (R Z1477 u89 89) u125 125),Z2360,Z3938⟩,⟨(R u1 Z800 1),(R u65 Z1673 65),Z2683,Z4029⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u6 Z1063 6),(R u70 Z1935 70),(R u122 Z3093 122)⟩,⟨Z425,(R (R Z1345 u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635⟩,⟨(R u6 Z635 6),(R u62 (R u32 Z1497 32) 62),Z2398,Z3957⟩,⟨Z866,(R Z1745 u114 114),(R u119 Z2742 119),Z4053⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1113 7),(R u71 Z1988 71),(R (R Z3260 u123 123) u125 125)⟩,⟨Z472,Z1385,Z2269,Z3896⟩,⟨Z686,(R u32 Z1541 32),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3979⟩,⟨Z919,Z1778,Z2782,Z4078⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1168 32),Z2049,Z3375⟩,⟨Z521,Z1411,(R Z2326 u125 125),Z3916⟩,⟨(R u71 Z729 71),(R u32 Z1590 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4004⟩,⟨Z952,Z1833,(R u119 Z2845 119),Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
