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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 983047) (lf 548871) (lf 548871)) (lf 26940786663461) (lf 4765294659) (lf 131407546245291)) (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 129206509461699) (lf 141303419363561)) (node (lf 18143619768329) (lf 34088618967062) (lf 5704933443) (lf 3227925)) (node (lf 12819095703) (lf 68723570810909) (lf 6510338079) (lf 3342703))) (node (node (node (lf 73733) (lf 14227767313) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 46734412161093) (lf 7584194605)) (node (node (lf 1450129) (lf 123158187999296) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 14027432133) (lf 679987)) (node (lf 7969822190145161560200) (lf 35737953542169) (lf 1777815) (lf 3227943)) (node (lf 106113677893785) (lf 139101174472877) (lf 53332622835744) (lf 12482723845))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 12027628456416746422278) (lf 9298240007368015970476)) (node (node (lf 29138736029715) (lf 14227914836) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 14027448523) (lf 7382745150)) (node (lf 981886983818403986) (lf 105565532782744) (lf 51683154083914) (lf 3293509)) (node (lf 1351717) (lf 516127) (lf 7181492323) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 116559507521576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 128107132035269) (lf 7449927727)) (node (node (lf 117110136316053) (lf 15704342630) (lf 117110136316053) (lf 117110136316053)) (lf 31339638464533) (lf 62128917192781) (lf 3211529)) (node (lf 1302559) (lf 1548349) (lf 16980336845) (lf 3195219)) (node (lf 810742502000967812) (lf 141300197744825) (lf 60480052543526) (lf 12885426183)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200743953) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252224121671548936) (lf 5033746499) (lf 130857723322538)) (node (node (lf 1695879) (lf 109963645616186) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 1053955576194228418) (lf 132507057660081)) (node (lf 252219172996694024) (lf 1515577) (lf 12470404363979179180050) (lf 3227927)) (node (lf 53328528793625) (lf 106115557187765) (lf 15101321435) (lf 1105925))) (node (node (node (lf 1122437) (lf 15033171985) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 97926090784102505085681668) (lf 8389500973)) (node (node (lf 1812111379) (lf 12885884992) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 15906480325) (lf 8389492796)) (node (lf 10404224882845128286226) (lf 66524279119897) (lf 15101272277) (lf 3178801)) (node (lf 8264866511433774596240) (lf 9298023808194401632412) (lf 123710025113761) (lf 13422362629))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020251173) (lf 927851487757353094) (lf 62129856929895)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 14966972619) (lf 141303419248833)) (node (lf 4093878299) (lf 34638576115755) (lf 423388398255423514) (lf 3227975)) (node (lf 3557072931) (lf 105565935583390) (lf 7181459491) (lf 16912449541))) (node (node (node (lf 1417373) (lf 128654135607336) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 8560226109437932765320) (lf 131957436268750)) (node (node (lf 7822230220957683957892) (lf 131957099724906) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 252230719546621972) (lf 101553901350691461298487312) (lf 3244301)) (node (lf 2080595991) (lf 68723839311931) (lf 15101239453) (lf 3211615)) (node (lf 3154452519) (lf 106115557105825) (lf 16108036296) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 12080021521) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 13356277955) (lf 1941613)) (node (node (lf 927837191354318982) (lf 12483084346) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 7315497035) (lf 9445818464107210014928)) (node (lf 88520954929289) (lf 8120639541) (lf 5704925204) (lf 3244315)) (node (lf 53330676293661) (lf 103916399665325) (lf 15101321375) (lf 1089553))) (node (node (node (lf 1105927) (lf 15704342545) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 117111747322053) (lf 132507057873069)) (node (node (lf 5570224147) (lf 123158724870216) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 5436465223) (lf 17249050813)) (node (lf 120409073885339) (lf 66524279021593) (lf 15101272217) (lf 3178813)) (node (lf 2885984291) (lf 4362592315) (lf 17248821457) (lf 14630469637))) (node (node (node (lf 7379454313395251101828) (lf 10201382936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 44535120437257) (lf 62129856897103)) (node (node (lf 83417800140907063963435012) (lf 131956025983066) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 417827) (lf 16040845519) (lf 3162371)) (node (lf 10805813403) (lf 279255615845777434) (lf 122060489179290) (lf 3244363)) (node (lf 3557138469) (lf 35738356162593) (lf 7315431461) (lf 1187975))) (node (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (lf 1433647) (lf 1663051) (lf 1974385)) (node (node (lf 10256524826167014998022) (lf 138554572243056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101167217803412) (lf 132506252353743) (lf 3162383)) (node (lf 6375858207) (lf 68723570860077) (lf 16980287645) (lf 3195245)) (node (lf 6912532515) (lf 141300197630113) (lf 61030211084363) (lf 15033171975)))) (node (node (node (node (lf 1597587) (lf 12885426193) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 1613893) (lf 7315742797)) (node (node (lf 401425) (lf 138550948364346) (lf 401425) (lf 401425)) (lf 16040583343) (lf 14027432139) (lf 9445818464106941382832)) (node (lf 7969714099905612644488) (lf 3825541145) (lf 14564368581) (lf 3277089)) (node (lf 87046201075363972919820304) (lf 139100906021021) (lf 1843297) (lf 11274616837))) (node (node (node (lf 581639) (lf 983057) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 954875284611965060) (lf 139104396091565)) (node (node (lf 10403094675) (lf 13422755912) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 7449731147) (lf 901214)) (node (lf 120409073868947) (lf 106115288604825) (lf 119311307448473) (lf 3350935)) (node (lf 11208532131) (lf 516155) (lf 843875) (lf 835589))) (node (node (node (lf 368645) (lf 138548666662936) (lf 368645) (lf 368645)) (lf 7315365933) (lf 43985364615176) (lf 7449960551)) (node (node (lf 99516339626131) (lf 128657893703776) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 62127843434569) (lf 3227907)) (node (lf 1319069) (lf 104466222637210) (lf 15101288605) (lf 3178833)) (node (lf 99517413499043) (lf 292768064666533920) (lf 7248314404) (lf 12080021511))) (node (node (node (lf 385055) (lf 119858847760436) (lf 385055) (lf 385055)) (lf 7449485359) (lf 12175328513094859710530) (lf 62129789829200)) (node (lf 10671546515) (lf 4228276263) (lf 132506252353737) (lf 3293455)) (node (lf 14966595743) (lf 68723839311925) (lf 1135030265628426396) (lf 3162479)) (node (lf 92370185240710) (lf 9445602264933595480224) (lf 495455339820105802) (lf 15704342535))))) (node (node (node (node (node (lf 286739) (lf 1106040) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 5033730115) (lf 130307900137643)) (node (node (lf 1695889) (lf 12080578612) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 129207314800843) (lf 132507192074449)) (node (lf 18143619751945) (lf 30789681332246) (lf 5704933395) (lf 3277077)) (node (lf 14966579351) (lf 95507501207548606221221916) (lf 6376087631) (lf 3252619))) (node (node (node (lf 172037) (lf 14228267092) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 5167980613) (lf 68727060930637)) (node (node (lf 1712273) (lf 12885737536) (lf 1712273) (lf 1712273)) (lf 35737416605737) (lf 1712333) (lf 6577340466)) (node (lf 1269787) (lf 66524816023605) (lf 1827015) (lf 3162411)) (node (lf 123705863938201) (lf 139101174472861) (lf 53332622835744) (lf 12483338298))) (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 13490512067) (lf 1135037413930401964)) (node (node (lf 46730922074131) (lf 128657088397396) (lf 46730922074131) (lf 46730922074131)) (lf 7084346957107568115856) (lf 14966989007) (lf 141304224686305)) (node (lf 1286173) (lf 1531963) (lf 51683154083866) (lf 3342661)) (node (lf 24741763391523) (lf 106115691405487) (lf 6913024067) (lf 16107217008))) (node (node (node (lf 1286289) (lf 119858042454056) (lf 1286289) (lf 1286289)) (lf 11879686309) (lf 128107668906181) (lf 110620845065368920025317422)) (node (node (lf 117110136348821) (lf 16107044966) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 62128917192777) (lf 3227913)) (node (lf 2214846487) (lf 35738222026805) (lf 16980336797) (lf 3277139)) (node (lf 1368103) (lf 141300197744817) (lf 56631426072614) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 10201735192) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 5570617411) (lf 1071986469458493610)) (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 1053962173398221003) (lf 141303419314385)) (node (lf 252219172996677640) (lf 4362543157) (lf 1744981) (lf 3277079)) (node (lf 53330676293663) (lf 106115557187757) (lf 123710025195727) (lf 1089543))) (node (node (node (lf 1220741) (lf 15033573472) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 112713432342723) (lf 110016824881924623630434348)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 1941709) (lf 1024060)) (node (lf 10404368998033204142098) (lf 35737953443865) (lf 14564368585) (lf 3211569)) (node (lf 8265006124671624773776) (lf 9298010295745849426076) (lf 141302345490593) (lf 13422862408))) (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 1646665) (lf 7584211051)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 16040714443) (lf 141304157569248)) (node (lf 2214830101) (lf 34638576115739) (lf 14967070923) (lf 3342663)) (node (lf 29140078370853) (lf 105565935485086) (lf 7315677253) (lf 16912523388))) (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 8560262138234951729288) (lf 131957436268718)) (node (node (lf 1237015) (lf 15704457322) (lf 1237015) (lf 1237015)) (lf 270246767524872212) (lf 114912858317001) (lf 3260685)) (node (lf 4228112411) (lf 33539064504365) (lf 16980385997) (lf 3277151)) (node (lf 56628003282983) (lf 141300197728417) (lf 16108036264) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 12080783412) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 13624713411) (lf 7584194667)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 5436448837) (lf 9445818464107210014896)) (node (lf 119307817394327) (lf 4362543145) (lf 46734747664404) (lf 3277083)) (node (lf 53330676293657) (lf 103916399665309) (lf 14967070927) (lf 1187973))) (node (node (node (lf 73735) (lf 15704662122) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 918844288368394372) (lf 139104127639757)) (node (node (lf 3422773267) (lf 13422608456) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 6376005711) (lf 16980484285)) (node (lf 102815008776339) (lf 106115288703145) (lf 14564270233) (lf 3195197)) (node (lf 3422855203) (lf 532543) (lf 15101206689) (lf 14630821978))) (node (node (node (lf 237585) (lf 128653061865496) (lf 237585) (lf 237585)) (lf 7315267629) (lf 43985364631620) (lf 62129856897071)) (node (node (lf 83418980732527781374738436) (lf 14630715482) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417811) (lf 8781650092566125297862) (lf 3187075)) (node (lf 10537361557) (lf 105016045559963) (lf 15101288661) (lf 3260747)) (node (lf 88253503491431971867082756) (lf 35738222010401) (lf 7248560196) (lf 10201653272))) (node (node (node (lf 385041) (lf 105565196386356) (lf 385041) (lf 385041)) (lf 3288719403) (lf 58829979623499) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 16912449656) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 123709085556937) (lf 3211535)) (node (lf 10805829787) (lf 68723570860061) (lf 1008926177527169180) (lf 3244397)) (node (lf 6912598055) (lf 7121298999747529801888) (lf 59930565173323) (lf 15033491552)))) (node (node (node (node (lf 1597603) (lf 12886089792) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 4899512387) (lf 7315742765)) (node (node (lf 663569) (lf 109964048269376) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 13758980293) (lf 9445818463007429755056)) (node (lf 7969822190145161576596) (lf 8120639529) (lf 14564368533) (lf 3178789)) (node (lf 106113677910173) (lf 106115557138605) (lf 53332689952801) (lf 11275378728))) (node (node (node (lf 1122439) (lf 1187960) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 1630279) (lf 1135039063399416012)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 6375989319) (lf 901182)) (node (lf 837756402579759250) (lf 105565532881064) (lf 123709622395033) (lf 3178821)) (node (lf 11476967587) (lf 4228341807) (lf 876643) (lf 1089638))) (node (node (node (lf 368669) (lf 98967321215016) (lf 368669) (lf 368669)) (lf 11879686315) (lf 128106595147973) (lf 7449960527)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 62128917192783) (lf 3326211)) (node (lf 12684861589) (lf 855787295844155546) (lf 14698586317) (lf 3244369)) (node (lf 99517413531813) (lf 292768064398032928) (lf 61029808365607) (lf 12080701492))) (node (node (node (lf 647199) (lf 123157382692916) (lf 647199) (lf 647199)) (lf 3154468903) (lf 129206509478091) (lf 62129789829168)) (node (lf 711652314142883974) (lf 3422871575) (lf 8265082710607389065360) (lf 3326223)) (node (lf 10671579287) (lf 68723839311917) (lf 1826911) (lf 3211631)) (node (lf 95668787273862) (lf 9445602264933327044768) (lf 495455339820105770) (lf 15704580202))))) (node (node (node (node (node (lf 548883) (lf 16912449543) (lf 548883) (lf 548883)) (lf 2066251531580122365960) (lf 5570601027) (lf 131407411765419)) (node (node (lf 1302663) (lf 138550545711156) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 129207314768067) (lf 132507192074417)) (node (lf 252219172996694036) (lf 34088618868758) (lf 6107586627) (lf 3162391)) (node (lf 14966841503) (lf 95509714830349899919622172) (lf 6376087583) (lf 3187075))) (node (node (node (lf 303109) (lf 14630469649) (lf 303109) (lf 303109)) (lf 1400875) (lf 5704851525) (lf 68727060930605)) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 15906513101) (lf 2072701)) (node (lf 50031738740763) (lf 31339638497305) (lf 1630359) (lf 3195179)) (node (lf 123708011454621) (lf 139100905971885) (lf 6510215200) (lf 12885426181))) (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 13893181639) (lf 1135039063399170220)) (node (node (lf 46731190509587) (lf 131955623329876) (lf 46731190509587) (lf 46731190509587)) (lf 8855234388183685070992) (lf 16040730831) (lf 141304224686273)) (node (lf 2214830107) (lf 34638710399019) (lf 51683154018330) (lf 3162439)) (node (lf 29139809902627) (lf 106115691405471) (lf 6913024035) (lf 983045))) (node (node (node (lf 1417361) (lf 123156577386536) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 8560262142083443769540) (lf 132507192090831)) (node (node (lf 6641530511650192507012) (lf 983142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986916) (lf 101553310987325458780586000) (lf 3178765)) (node (lf 4228128799) (lf 35738222026797) (lf 15101239501) (lf 3342675)) (node (lf 2751782947) (lf 141300197744801) (lf 60480052314150) (lf 13422362631)))) (node (node (node (node (lf 1335429) (lf 11274616849) (lf 1335429) (lf 1335429)) (lf 252227970163572744) (lf 5570650179) (lf 129758144315562)) (node (node (lf 1695903) (lf 119859250413626) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 1679437) (lf 141303419314353)) (node (lf 88520954929301) (lf 3825639465) (lf 46734814781461) (lf 3162395)) (node (lf 35736342732825) (lf 106115557187741) (lf 123710025195679) (lf 1106053))) (node (node (node (lf 1351813) (lf 835601) (lf 1351813) (lf 1351813)) (lf 10994736881380318609451) (lf 117111478853827) (lf 139104396091627)) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 91882494649641645491191824) (lf 1695823) (lf 8389492796)) (node (lf 102815008792731) (lf 66524816023593) (lf 14564368537) (lf 3244337)) (node (lf 1335331) (lf 1564735) (lf 15101272273) (lf 14227767301))) (node (node (node (lf 6198790635083801870468) (lf 119856968712216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 44535120453701) (lf 62129856929871)) (node (node (lf 46732801155093) (lf 14630568026) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14966972615) (lf 141304157438144)) (node (lf 4093911069) (lf 279256166205636650) (lf 14967070875) (lf 3162443)) (node (lf 3020234789) (lf 105015844126878) (lf 7315677221) (lf 1187847))) (node (node (node (lf 1679533) (lf 11275272232) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 8560262142083443769480) (lf 131957436039342)) (node (node (lf 1677910035) (lf 138554169589866) (lf 1677910035) (lf 1677910035)) (lf 103366442524836) (lf 123709085573321) (lf 3293453)) (node (lf 6375596059) (lf 33539064504349) (lf 16980385949) (lf 3318163)) (node (lf 6912548903) (lf 106115288670369) (lf 15638003880) (lf 14630469639)))) (node (node (node (node (lf 1597575) (lf 12482723857) (lf 1597575) (lf 1597575)) (lf 128105521160357) (lf 13624729795) (lf 68727060930667)) (node (node (lf 139273) (lf 131953878499386) (lf 139273) (lf 139273)) (lf 12819226791) (lf 7315529805) (lf 8892402629997261095088)) (node (lf 88520954912905) (lf 4362543129) (lf 46734747664404) (lf 3178785)) (node (lf 87045020344130017658339344) (lf 139100906021045) (lf 14967070879) (lf 10200743941))) (node (node (node (lf 188423) (lf 16107044881) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 954873085387358340) (lf 139104127639725)) (node (node (lf 3025491222364862709779) (lf 128656283091016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030849709) (lf 7449747535) (lf 140754468831420)) (node (lf 120407194820755) (lf 106115288703129) (lf 123709622493385) (lf 3277117)) (node (lf 2886000675) (lf 4362592303) (lf 123709622460577) (lf 15033171973))) (node (node (node (lf 368657) (lf 131951596797976) (lf 368657) (lf 368657)) (lf 4094009381) (lf 40136872591368) (lf 7584211023)) (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 1712209) (lf 3195139)) (node (lf 12684861595) (lf 105015911211163) (lf 15101288653) (lf 3293515)) (node (lf 95119098552483) (lf 35738221944865) (lf 7248560164) (lf 11274616839))) (node (node (node (lf 647185) (lf 109963242962996) (lf 647185) (lf 647185)) (lf 3288719399) (lf 58829979607107) (lf 62129856716849)) (node (lf 10268893331) (lf 846777897163456660) (lf 132505178579145) (lf 3244303)) (node (lf 10805829783) (lf 35738221977645) (lf 1135030266031079580) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 9445602264933595545776) (lf 61030076801099) (lf 835591)))) (node (node (node (node (lf 873787397950718084) (lf 13422362641) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 46734412128323) (lf 8389533805)) (node (node (lf 1187977) (lf 116561118134336) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 1679563) (lf 811091)) (node (lf 7969822186296669536392) (lf 8120639513) (lf 14295802005) (lf 3195173)) (node (lf 106113677910169) (lf 106115557138589) (lf 6510329936) (lf 12080021509))) (node (node (node (lf 1237127) (lf 16912449553) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 56629748359235) (lf 1135039063399415980)) (node (node (lf 84672462880915) (lf 119860995244116) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 7449731143) (lf 770110)) (node (lf 981871590655615122) (lf 105565532881048) (lf 1794139) (lf 3195205)) (node (lf 11476983971) (lf 4228341791) (lf 811075) (lf 15704342533))) (node (node (node (lf 630813) (lf 102265856147496) (lf 630813) (lf 630813)) (lf 11611234469) (lf 110514274869385) (lf 7449960495)) (node (node (lf 99516339658901) (lf 15033368672) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 53331750395977) (lf 3350935)) (node (lf 1286293) (lf 103366643761306) (lf 16980336853) (lf 3342673)) (node (lf 774711505958748292) (lf 292766964886405152) (lf 61029808136231) (lf 12482723847))) (node (node (node (lf 9961593105864873607174) (lf 12080431156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 129206375243971) (lf 62129789599792)) (node (lf 1253401) (lf 4228177943) (lf 8855446076609906966672) (lf 3178773)) (node (lf 12819095707) (lf 68723839311901) (lf 6510338139) (lf 3285391)) (node (lf 95668720124038) (lf 9445602263833815416992) (lf 486447590205374506) (lf 16107044871))))) (node (node (node (node (node (lf 548899) (lf 16912539772) (lf 548899) (lf 548899)) (lf 252227970163589156) (lf 6644342851) (lf 130857723322570)) (node (node (lf 1433735) (lf 105565599039546) (lf 1433735) (lf 1433735)) (lf 4058562945784431853606) (lf 981897982156300482) (lf 141303419347177)) (node (lf 252215324504653832) (lf 34088216215574) (lf 6107586579) (lf 3211543)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 12913153249393756454942) (lf 3219847))) (node (node (node (lf 565253) (lf 14630920282) (lf 565253) (lf 565253)) (lf 58827831861283) (lf 5704884293) (lf 8389501005)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 1679557) (lf 1024108)) (node (lf 50031738707987) (lf 66524279119913) (lf 122060287819926) (lf 3309867)) (node (lf 123708011454617) (lf 139100905971869) (lf 17248821471) (lf 12885991488))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703019) (lf 13893165251) (lf 1957999)) (node (node (lf 46732801122323) (lf 14228062292) (lf 46732801122323) (lf 46732801122323)) (lf 434227) (lf 13893198023) (lf 141304224555201)) (node (lf 1946378261) (lf 34638710399003) (lf 50033282596890) (lf 3211591)) (node (lf 2751766563) (lf 105565935583406) (lf 7181459523) (lf 1089656))) (node (node (node (lf 1679505) (lf 11275124776) (lf 1679505) (lf 1679505)) (lf 15906250925) (lf 7969930299079227113608) (lf 132507192090799)) (node (node (lf 7822122132367603810436) (lf 16912449638) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270246767524986900) (lf 101553901283135817486237712) (lf 3195149)) (node (lf 6375612447) (lf 35738222026781) (lf 16980386005) (lf 3162463)) (node (lf 56627600613411) (lf 141300197728441) (lf 132506789159081) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 11275477032) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 6644392003) (lf 130857655943338)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 5167996997) (lf 132506789224625)) (node (lf 84122774184073) (lf 3825639449) (lf 5704925252) (lf 3195163)) (node (lf 53328528777241) (lf 139101174472891) (lf 15101321423) (lf 1187845))) (node (node (node (lf 1613957) (lf 1187942) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 117111747289283) (lf 132507057873101)) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645356941328) (lf 5436465227) (lf 17249050861)) (node (lf 102814874558611) (lf 66524816023577) (lf 15101272265) (lf 3309873)) (node (lf 2617548835) (lf 4362592315) (lf 17248821465) (lf 14228168788))) (node (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 44535120453641) (lf 7584211047)) (node (node (lf 46732801187861) (lf 128657491050586) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 16040714439) (lf 141303352131776)) (node (lf 4093878293) (lf 279256166205636634) (lf 14698504347) (lf 3195211)) (node (lf 3557105701) (lf 1581121) (lf 6644342821) (lf 1105937))) (node (node (node (lf 918828892453732484) (lf 138549740404776) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 8560262142083443753096) (lf 131407344681134)) (node (node (lf 2080579607) (lf 16107110512) (lf 2080579607) (lf 2080579607)) (lf 103366442524820) (lf 132505178595529) (lf 3326221)) (node (lf 6375596055) (lf 68723570860085) (lf 16980287693) (lf 3178861)) (node (lf 56628003266595) (lf 141300197695665) (lf 1925227) (lf 14630838362)))) (node (node (node (node (lf 1335443) (lf 12483436602) (lf 1335443) (lf 1335443)) (lf 128105521225897) (lf 111063963566275) (lf 8389501035)) (node (node (lf 270353) (lf 12483231802) (lf 270353) (lf 270353)) (lf 16040452263) (lf 7315497029) (lf 9445818464107209818288)) (node (lf 6789122479188201341064) (lf 8120705081) (lf 5704810516) (lf 3211553)) (node (lf 87046200935750735069642768) (lf 139100906021037) (lf 1008928926708908190) (lf 10201636888))) (node (node (node (lf 319495) (lf 16107315312) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 954875284410613892) (lf 139104396091597)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 6375989323) (lf 7449862207)) (node (lf 120409073901723) (lf 101716973658265) (lf 123709622493337) (lf 3309885)) (node (lf 3615787041520735256611) (lf 4362592287) (lf 9445746397715736690848) (lf 15033475168))) (node (node (node (lf 630801) (lf 10201530392) (lf 630801) (lf 630801)) (lf 7315234853) (lf 43985364631560) (lf 7584210991)) (node (node (lf 117108257235091) (lf 15033221216) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 53331750412361) (lf 3219847)) (node (lf 1286299) (lf 104466222637226) (lf 16980386011) (lf 3342667)) (node (lf 99517145063587) (lf 292768064666533936) (lf 6577225764) (lf 11275395112))) (node (node (node (lf 647175) (lf 116560312827956) (lf 647175) (lf 647175)) (lf 4228259887) (lf 12175256455500821782594) (lf 62129722499121)) (node (lf 10671562903) (lf 4228325415) (lf 132506252353741) (lf 3260687)) (node (lf 12819112095) (lf 35738221977629) (lf 1135026967093543068) (lf 3342701)) (node (lf 96218610196643) (lf 9445602264933595545760) (lf 61030076801067) (lf 1106022)))) (node (node (node (node (lf 1089541) (lf 13422960712) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 5704818755) (lf 7584194637)) (node (node (lf 1319057) (lf 119859653066816) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 15906480331) (lf 811059)) (node (lf 7969822190145161576584) (lf 35737953542185) (lf 118761551593620) (lf 3227941)) (node (lf 123708011454623) (lf 139101174472885) (lf 6510329888) (lf 12080685108))) (node (node (node (lf 1368199) (lf 16912621692) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 56630151028807) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 7449862223) (lf 7382745150)) (node (lf 981886983952629915) (lf 101716906541208) (lf 52232909905947) (lf 3227973)) (node (lf 93469629776035) (lf 516143) (lf 811043) (lf 15704563818))) (node (node (node (lf 630829) (lf 105564391079976) (lf 630829) (lf 630829)) (lf 12684992683) (lf 128106595147913) (lf 7449927759)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286629) (lf 62127843418185) (lf 3178761)) (node (lf 1548445) (lf 104466155389082) (lf 14698586269) (lf 3162451)) (node (lf 810740302977712260) (lf 106115691389105) (lf 60480052543558) (lf 12483354682))) (node (node (node (lf 1302673) (lf 128654940913716) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 129207314784459) (lf 62129655382064)) (node (lf 18143619768341) (lf 34088618967078) (lf 6107603027) (lf 3195157)) (node (lf 14966579355) (lf 68723570810925) (lf 6510338127) (lf 3309935)) (node (lf 1384489) (lf 1597507) (lf 495454789460115498) (lf 16107233392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d6188831710e5 0xbc247bc0e10a3d 0x104c30348f983ae 0x23f6379807c91f7) (w 0x1e1c37948ff8dae 0x2406004807d0daa 0x22c2481c1f103e6 0xde43544905884a)) (q (w 0xee435d49078c3a 0x242e1c483589213 0x243631a863300dd 0x243e37887850eb1) (w 0x18436887850dc9 0x33c489c0091223 0x245e242860c922b 0x31c368c6d10011))) (q (q (w 0x1b5c37349198da6 0x1bcc48ec0611237 0x9b424f806e923f 0x1ba24fc6090c1e) (w 0x74448849218ac2 0x1b5400449118012 0x241648288be9247 0xd62492c1ed05fd)) (q (w 0x33443d4927878a 0x10642eb4929909e 0x24b6117835a9257 0x72497c5bb0bfd) (w 0x17e2498c485047e 0x17ea499c5bb0c2e 0x183a49ac5bb0c26 0x1e1439d4937847e)))) (q (q (q (w 0x9cc11449398e9a 0x1b542de800884e7 0x13fc351493b8dae 0x24fe1cd806e927b) (w 0x2506311862500c1 0x175a4a1c5b90ba9 0xc341744945884a 0xdbc1724947858e)) (q (w 0xe7c35a49498592 0x25361cf83fc9297 0x144a4a7c4ff0f59 0x1704351495189fe) (w 0x1d263c1874892a7 0x8c17449558dea 0x25661648957804a 0x175a390c7830e41))) (q (q (w 0x9c012895b8b72 0x257e21f85de92bb 0x1aea4b0c95d0f71 0xe8403749638c9e) (w 0x259e160822092cb 0x1af24b4c2c107f9 0x15ec35e496b8afa 0x9c011895092db)) (q (w 0x164c241855092a3 0x25c61b486aa92df 0xfea4b9c39506b1 0x1e1c38749758582) (w 0x1f409586f30e1f 0x1af425f86ba92ef 0x25ee0c283ca92f3 0x1ba386c7850e19))))) (q (q (q (q (w 0x12d435c497d8c72 0x26062bf85a312ff 0x1b062c1865b0d81 0x2424c1c43b0bbd) (w 0x193c2f04985852a 0x16e42f149878b72 0x262e2dc85de9313 0x18dc4be498d8c9e)) (q (w 0x18de31b869a92fb 0x1ae24c7c57f0d7d 0x138c22c49918cbe 0x265616382e89327) (w 0x15424cbc61d0d4d 0x1b7437d49998272 0xb041f946dd80fa 0xe2417646fb8666))) (q (q (w 0x9c01185169337 0x1d9e3c28766933b 0x25d24b4c33312d1 0x12cc4bf499f8666) (w 0x94011899492ff 0x268630e86a8932b 0x1af2399c7870e65 0xa3c0fe49a38766)) (q (w 0xd5c11182210376 0x269e1d986ba934b 0x1ae24d4c6170f79 0x7dc10f49ab8c8e) (w 0x26561888994935b 0x25f24d7c2c107e9 0x1a744a249b182b2 0x26d61cf82ee9367)))) (q (q (q (w 0x47a4dbc53b0b6d 0x24824dcc339034e 0x6041fc49218ac6 0x10c08549bb82ea) (w 0x1ad41d08920937b 0x26fc31c8920937f 0x270e25384369383 0x12ac037856d0c85)) (q (w 0x25961d18964938b 0x271e35a857112f9 0x1b144e3856f12c9 0x104c24d8436938f) (w 0x1d363c2874c9393 0x198c37c876d0efd 0x10942e9477f80fa 0x185630a86a69397))) (q (q (w 0x1aaa4e6c0cd05cd 0x185c35349cf86f2 0xeb41b083f893a3 0x1b4636986d093a7) (w 0x1b42369c3ad06ad 0x23fc37349d5859a 0x275e066851091ff 0x272a4ecc6e500c1)) (q (w 0xd8c17249db8c26 0xb9a4eec3230592 0x19644d349df8192 0x17ec248847693c3) (w 0xb1c18045ff8bfe 0x2796271867893c7 0x248a48fc91f00f9 0x1b5236bc6d7083e)))))) (q (q (q (q (q (w 0x184c2e946d58f0e 0xecc17f49238b76 0x27a616786a293cf 0x174a4f5c6170d51) (w 0x27b62dd8619084e 0x27be28085031225 0x1a8a4f8c1ed0bc5 0x108c2e949f385ae)) (q (w 0x27de07082f293eb 0x205a4fcc6590bc1 0xeb41dc83f9071e 0x264e212899293f7) (w 0x17524fec6590bbd 0xec44b549ff8b76 0x280e32586b89403 0x28162dd86170ba9))) (q (q (w 0x177a503c3ad0d79 0x10942874a098c8e 0x276e2dd89da9417 0xba2506c1930b3d) (w 0x10ec2334a0f839e 0x284e0e7895a9423 0xfe250ac3610d55 0x7b44074a178d66)) (q (w 0xb1c3514a198bc6 0x28761b1834e9437 0x287e2dc81f10bc1 0x15da510c359102d) (w 0x19c03185790b12 0xeb41cf83f89447 0x27c4d186bd1036 0x169c511857b0142)))) (q (q (q (w 0x289e3038832944b 0x1acc34b88370c96 0xeb41d8881706b2 0x1af409184710c8e) (w 0x2842a185410d72 0x169c511857b0146 0x1624413882309fe 0x289e3238a269453)) (q (w 0x1a8c35c84710bea 0x11c627f857b0a82 0x11c43598a0707f1 0x208c2bd80a1013e) (w 0x162441385a71446 0x204c514881b058e 0x73c1724471944a 0x28a6271859c944b))) (q (q (w 0x16e4515c1ed0bc1 0x28be06682e8945b 0x20bc518c64f0d71 0x28d630885d29467) (w 0x1a5251bc57b1465 0x28c05086990d5e 0x1ae432c882e9473 0x26ac51c4a3b9066)) (q (w 0x18b434086069473 0x26ac34b4a399472 0x18b405180a11472 0x152c51b88371476) (w 0x19c03184710ae6 0x250a238ca230af6 0x106428f4a23839e 0xcec0708340946f))))) (q (q (q (q (w 0x28e606d82f28677 0x282251bc0bf146d 0x184435a4a3b8876 0x28fe16382e4947b) (w 0x165a520c3f91035 0x20c03f855d0ace 0xdbc355447188e2 0x291630886a69487)) (q (w 0x202c29680e10241 0xc24188831d1026 0xfca523c09f013a 0x1af435583ad06c2) (w 0x20fc2bd80a1013e 0xee45104a4988e2 0x29241f083e70d7a 0x1534238857b0d9a))) (q (q (w 0x20c03f85a70b2e 0x288650a83f88b4f 0x1a5a524c5b913e1 0x1ae435386470c22) (w 0x20da525c0a30142 0x20fc2bd8a4b132e 0x20ba238c5a708e2 0x7b418145a78b72)) (q (w 0x293652286969497 0x25c440b8a1506b1 0x29464cb883e949f 0xc02529c61d0cf5) (w 0x7042eb4a5581d6 0x29661dc86bc94af 0x1a5a52dc6590d71 0x191c34b4a17942e)))) (q (q (q (w 0x206c3628a1694bb 0x20dc0c98647075a 0x28a42cf86b90d7a 0x15f405180a1013e) (w 0x202c415852b103e 0x19c2b985750a5a 0x1a8a50bc82700c6 0x17d43514a5f8b92)) (q (w 0x1bd403e4a618696 0x298e30989fe8deb 0x282a532c3b10d75 0x208c40f8a6789fe) (w 0x209c50b85290a5e 0x285e32386ba903f 0x278435d8611144d 0x20ba513c3b30d4e))) (q (q (w 0x12fc2c2807d0cc2 0xecc37886bb0d7a 0xdf403086e50f0a 0x1a9c35586290c4e) (w 0x265c41b86c91036 0x209c3e680930f1e 0x20fc051809f0b6e 0x207c03180670aea)) (q (w 0x16e43514a6988e2 0x28404f89fa94d7 0x1af44d1881b13f7 0x18b44194a6d8afa) (w 0x28432386590d2e 0x15f44d14a6f8146 0x209c362881b14e3 0x29b453485671056))))))) (q (q (q (q (q (q (w 0x29a42b3882b104e 0x20dc2be8a3294db 0x209c2b3882b14da 0x193c4174a3394d2) (w 0x20dc40d83b30d76 0x15dc2db86c30d8e 0x19c40f8a330ae6 0x11c4051809f00c6)) (q (w 0x28ce05d8358903f 0xeb435d4a6981f6 0x29ce212845294db 0x153c1ac4a7589c6) (w 0xce41f94a778c0e 0x29ee212851694f3 0x1a8c28085031205 0x1aec0b8857f05f2))) (q (q (w 0x1e3c2e08a030bc2 0x29f632787cd0126 0x27ec1c786af14ed 0xee41d988171036) (w 0x20cc35d881f075a 0x20bc336864f14fa 0x208c52885571056 0x19c440f80810106)) (q (w 0x274e4e986ba94ef 0x207c53b855d14a1 0xb1c188830094a3 0x20bc53786ba94ef) (w 0x204c362894c94df 0xc2418b83111036 0x29ba4a6c0a1013e 0x29ba4fdc6c513f6)))) (q (q (q (w 0x29be4fd881b0766 0x176c48185010d45 0x1af417f816d015e 0xd6440b82cf06a2) (w 0x181c304854f044a 0x1e3c35d86470cbe 0x24e40f87cd0126 0x205c303854f12e5)) (q (w 0xb1c16786471026 0x1ac404983010d76 0x2784419862d14de 0x27ec40d83cb0766) (w 0x1574411882f129a 0x20dc40f808100fe 0x36c177409394a2 0x181c30483331262))) (q (q (w 0x20cc4078813102e 0x19640f682c7059e 0xc0430883610c8e 0x1a9c35586bb060a) (w 0x19c2bc86cd148e 0x207c03187930fa2 0x153c527478f907e 0x206c1e587cd944e)) (q (w 0x20403f878f0d92 0x20fc5288837103e 0xbcc409478f905e 0x7440b81bb1486) (w 0x1e4c3e880bd1262 0x169c50c4931890a 0x149c21d84490bce 0x153c24289310a36))))) (q (q (q (q (w 0x1a5441986070c12 0x18441b086470cb2 0x20c35386ab0d76 0x11c405180a10fa2) (w 0x20bc5288837103e 0xf2c3e6881e8107 0x20c2bc86c91036 0x20403f806300ce)) (q (w 0x20bc41f8a51106e 0x872031c78f01d6 0x7b440786fb03c2 0x191c34081fd0bc2) (w 0x185c4198607047e 0xd641ab854f0b72 0x20403287930fa2 0x20bc050809f013a))) (q (q (w 0x167a032c611103e 0xd840324067829a 0x206c40b86a70d56 0x18c1d683b30772) (w 0x18e41f8a51106e 0x1aec1d683b31481 0x18441b086970c8e 0x28404f86a70d56)) (q (w 0x294441b80630146 0x251a031c093107e 0x18c41d4065839e 0x1fe153867e80c7) (w 0xb92040c6210ba9 0x1e143bc40838592 0x11c620984888127 0x1a8a244c7850de1)))) (q (q (q (w 0x16ec47045a78592 0xbc28f47798b72 0xfc4c2478f8056 0xb3c1d782fe8f9b) (w 0x206e2dc89ca902f 0x229240fc4a509f5 0x39a417c89306d2 0x20ce17882ed02b6)) (q (w 0x20de2b5856d00dd 0x20fe2b8856f00dd 0xf1a033c0670d55 0x18fa1e3c3c90116) (w 0xd3a1e4c06b00d2 0x1d1231fc2cf0772 0x1d1622087290f0a 0xaa403e84890e51))) (q (q (w 0x18ec036863c9263 0xd5c0aa849e8c77 0x4bc1ac415586be 0x1204037801d071a) (w 0x16e42f0449f88f6 0x184427a86948c7b 0xe2c46486a900de 0xfcc3628361071a)) (q (w 0x251e41187af07f6 0x253636484f90d31 0x1aa24c2c481082d 0x89449a49fb86c2) (w 0x5cc0a881a89433 0xa740f18218944f 0x175433d85e10382 0x193c30e8a418b72)))))) (q (q (q (q (q (w 0x293e3278a40948f 0x55c11b89210279 0xd6452786131186 0x291c464838f06ae) (w 0x12c07b88230f5e 0x24ac2354a4f81ea 0x7040dc801d0886 0xb042f382230442)) (q (w 0x12c07a8a4f118a 0x16e43f587af0a66 0xaec49088bc9257 0x5d435c83f30afa) (w 0x208c3d78a3301f6 0x1b1c45f838f0fd6 0x29464cb88c8949f 0x29a2527c64f149e))) (q (q (w 0x86a534c17507d6 0x78c17c82e50382 0xe242f086bb10ee 0x251c1f9864706c2) (w 0x29a44a3c5e70582 0x212c18e8a4f118a 0x231c2dc87eb1256 0x119c21589c2949f)) (q (w 0x244037844509d6 0xfdc15b82bb0342 0x208c3d7838f07ea 0x29a602585330fd6) (w 0xe241c581b903c1 0x179c1fa82230442 0xfd2537c8c50582 0x19ec354829d06c2)))) (q (q (q (w 0x5d407d4a7d8c3a 0x28ce1c783f71466 0x1a6a53fc64f14f9 0x1aa40d4861109f2) (w 0xfd40ba8361071a 0x231416085e7128e 0xc7451988c914fe 0x231c527892b1096)) (q (w 0x24ae3f588230b72 0x1e0c33e872d0551 0x10a4233873f09aa 0x7042eb84190802) (w 0x78c0f9843b0432 0x187c3108987131a 0x16e422581ff1482 0x20843d688c50c9e))) (q (q (w 0x12c08f83f1079e 0x179c4d249478a66 0x1fac1f883eb128e 0x251e299804b023e) (w 0x29a44648a4714dd 0x12c08f819d128e 0x251e49587af0a66 0x26961ac8a2707e5)) (q (w 0x1ae4519c57b0a4d 0x291e11f83569483 0x22f4527c57d0d71 0x269415d8a699242) (w 0x14bc45f86cb071e 0x193c4c6843b1482 0x208c3d785e7118a 0xe3c36389a49483))))) (q (q (q (q (w 0x7042ea861d1192 0x22fa537c8230436 0x187446486c714d2 0x29bc14e82bb0cf6) (w 0x1ebc327898703c6 0x1f2534c5b91046 0x2692487c4e7121e 0x1b144648823142a)) (q (w 0x296a537c8c50d92 0xb045374a7f8afa 0x24ac5208a69118a 0x289c1ac492b928e) (w 0xa7451e867a928f 0x29f4464838f07ea 0x184434d4a3d8c9e 0x232403784f50d52))) (q (q (w 0xd841c7838d0716 0xb042f383f51483 0x1ebc4958a3d118a 0xd5a495c8c11046) (w 0x18744fd4a6f84ba 0x2a060dd81e094fb 0x2324541c38f0d69 0x2a1e308861d150b)) (q (w 0xd5a39ec7870e79 0x136c3a24a8986c2 0x19e40e884010552 0x16e44a185d30cf6) (w 0x2a2e11e83568e8b 0x2a3613b827505fd 0x230c1ab82371241 0x22f441187af0c26)))) (q (q (q (w 0x1d144c64a8f949e 0x1cfa3a2c98703e6 0x50c48f473f8f06 0x8dc048806f02c2) (w 0x13d42778357047a 0x184431386290d2a 0x198432c88c30d4e 0x1fa441187af0cbe)) (q (w 0x191c3f588210f5a 0x1a8c20584409523 0x1caa549c5b90bbe 0x232248dc0611236) (w 0x23142f386c51522 0x24ac1f383ef0c9e 0x2a3c3a243ef9182 0x1fa452886c7117e))) (q (q (w 0x2a4a3a2c3cf1042 0x16042bf807d12aa 0x231436488bf0d72 0xfbc2f081f30e8a) (w 0x20843f488c10b72 0xf9c163844b03fe 0xfbe495833310ee 0x1cbc214876d0e81)) (q (w 0x19ec33c82a90926 0x2a1c4a185d303a2 0x1d061e788210f5a 0x223a2c94707f1) (w 0x1a9c46446d58daa 0x179c34986110c5a 0x193c46188c50582 0x23044a3c6470cb2)))))))) (q (q (q (q (q (q (q (w 0x6941fc495587de 0x208c3d78a409523 0x174c20087409483 0x26344c38a8703e6) (w 0xccc43b83ef0b72 0x25540ff844b1256 0x16e42fd88c28e83 0x253434d86110c02)) (q (w 0xd5c3a2822509f2 0xb042f388231482 0xce41f78741118a 0xfbe46089551256) (w 0x19ec354837f0551 0x1a4c25286988c03 0x1d0634e85d2894b 0x1bb6030876d0dd9))) (q (q (w 0xe041bf84df1235 0x180635486790c02 0x1d1633883ef0bd1 0x19e248dc64f1181) (w 0x69c534492b951e 0x1a94365874507e6 0x1d1653e88c10ce2 0x255635d82f7130d)) (q (w 0x246c3a2829d14a5 0x138c48d892a8e8b 0xe3c36388bf1257 0xfbc45687451192) (w 0x29061c086aa8e8b 0x1b2a529c3bf123d 0x24ae33888bf1256 0x326064838105cd)))) (q (q (q (w 0x1f415484d90cf9 0x1e143c386f10e56 0x3244a086e50dce 0xefc1e086010c4a) (w 0x232448d86018d76 0x1eb43f4892b0d8e 0xc241e781ff1042 0xccc43b82c707ce)) (q (w 0x22b43a283391096 0x23fc4a043e787de 0x24424f86068dcb 0x8dc11f823d033a) (w 0x185c4618357134a 0xe2437d86a70c22 0xb043f588230f5e 0x1d162c086bc893f))) (q (q (w 0xa0c17f48ff8782 0x18a4030492b850a 0x1b9c35389a58c4e 0x260403e86f30f0e) (w 0x23fc41087ad0fd2 0x290416383111256 0x61c50a83f294d3 0x191c24f887714d2)) (q (w 0x22fc36288c90582 0x231c1f388c50d92 0x24433288c294fb 0xa4c0b986a70c2e) (w 0x1bec24f890b06ae 0x127e3f588230712 0xfcc543c1870b49 0xdfc0308361092a))))) (q (q (q (q (w 0x21dc52086a70d56 0x1bcc3c386e7093e 0x1ae41df857f00fa 0x1eb43f48a7d0d76) (w 0x232447f82c11042 0x231436488bf0d8a 0x1b9c4d2449f87ce 0x1bce03e86f30f0e)) (q (w 0x290441087ad0fd2 0x16724d2c2c71256 0x23fc4d2857f096a 0xefc2bf86f2934b) (w 0x1fa44d286bb0d72 0x290447f88210f5a 0x21dc4d2c6a70de7 0x22fc24f83090666))) (q (q (w 0x231436286c91192 0x3244a043e787ce 0x1cac3c386e7150a 0x18441298a8d0552) (w 0x1eb427186790cfa 0xb1c42583cf1042 0x127e13082428193 0x244037847b0c0d)) (q (w 0x18440b981511186 0x19fc48586470c96 0xa7415b82bb0cfa 0x1ebc1c483f507ee) (w 0x1b9e1f387eb1046 0x1b924a0ca8707f5 0x15ca372c8ff1482 0xfdc0ac849d1242)))) (q (q (q (w 0x181c37288c9071e 0xa7415d867f0c22 0x195432588c31282 0x208c3d786470cae) (w 0xf9c41087ad0fd2 0x138c37388770b32 0x1b924a0c3ef115a 0x61c46485a30afe)) (q (w 0x2a341fa83fb071e 0x250433c867d053a 0x1b9c43b82c70622 0x20843d687e909c6) (w 0x231c1f788ad07ce 0x1226244807c8dcb 0x290435d898114a5 0x1aa4246825711fe))) (q (q (w 0xb1c1888a6905ca 0x61c43b88c900de 0xe241c7838d0716 0xb041fa83fb06c2) (w 0x208c3d786e5118a 0xf9c41087ad0fd2 0x28f446046e5918e 0x17342f046e787ce)) (q (w 0x864460864703c6 0xb9430881c10d2e 0xb1c18884f70d52 0x21dc464806f009e) (w 0xe3c1c6838b034e 0xfd41fd83610712 0x22fc37388c50582 0x1fac41187af0dca)))))) (q (q (q (q (q (w 0x1b961f388c707de 0xd5a300c2c70c01 0x243435a46e7846e 0x94412782e49283) (w 0x1bc43c287290552 0x19e454684d900fa 0x5c430982c70cf6 0x20843f48a030d76)) (q (w 0x230c2b6894089b3 0xe3c06488bf09b2 0x1ebc48d86011192 0x20843d687e91046) (w 0xc241f383cf03fe 0xce4425833310ee 0x3261f788ad0dca 0x1366317863100dd))) (q (q (w 0xd5c27b823700dd 0x196446184d90d2e 0x29a445f81a51182 0x208c3d783f9030e) (w 0xccc43b83e7118e 0x32446282c10dca 0x13dc45f46018c8e 0x1bc30886f30d2e)) (q (w 0xd841c6838b0d52 0xf9c41187af0c02 0x1b9419988770612 0x191c06488c50582) (w 0x1bc64d886b48c03 0x1bce464838f07f2 0xf9c41187af0c02 0x180606488c50582)))) (q (q (q (w 0x1bc048822f04dd 0x1a4c27b84f1042a 0x199404849b18d2e 0x3040824a3d8cce) (w 0x102c17e843f1206 0x17044a985e10bbe 0x208c51e88c31182 0x1fac41087ad0fd2)) (q (w 0x29144d84a3d858e 0x61c0d2819f147a 0x1fac41187af07f2 0x22fc35d83c107ce) (w 0x23141608601134a 0x212c19988770192 0x22b437283090672 0xb043798a1507de))) (q (q (w 0x208c3d780c9118a 0x8bc14d40c987ce 0xfbe025812087cf 0x2314300c64f14d9) (w 0x8dc30646e58192 0x1b9637288c08de7 0x134a498c5811261 0xd5430749a58906)) (q (w 0x26c645e848312de 0x28f634984c50d35 0xeb435e857d1361 0x294e0d083fc9363) (w 0xff2534c62d0d69 0x230a53ec38d034a 0x191c32c869709b2 0x29f435d88230f5e))))) (q (q (q (q (w 0x24427882c1075a 0x208c06483c3078a 0x3b44814a7d8fd6 0xbfc180841b02de) (w 0x18442dc85d30d7a 0x191c4a38697115a 0x230441087ad0fd2 0x251e35d82c70582)) (q (w 0x2a161c786f107f9 0x1832547c4eb08cd 0x192c35d4a958906 0x19644d888c2952f) (w 0x26c61d686bb0c8e 0x2443648a99917e 0x1fac41183c3078a 0x47a54dc0c90dca))) (q (q (w 0x29f454c4a9d8096 0xf0c1e280911536 0x32437287eb1046 0x1b145424a7d9182) (w 0x22fc2788946950b 0x12b41d688c11362 0x208c1e183c50122 0xf8418486e50fd6)) (q (w 0xccc43b83391096 0xf62064c0c914fa 0x2722372c1930642 0x126c2384947805e) (w 0x26c604f8a2688e3 0x7720efc02d03bd 0xb40f041dd805a 0x10e6017843883c3)))) (q (q (q (w 0x10da219c02f0865 0xfc0fe4437805e 0x7e601f81f883fb 0x7ea0d5c09f0355) (w 0xf407d41fb807e 0x6a604f81a881f7 0x13a139c24704e5 0xec026404f8076)) (q (w 0xb0e05082c2809b 0x3a2050c0a10589 0xac07340e98056 0x39601580e481cf) (w 0x13ea162c0a309f9 0xec02844fb8146 0x10d6017843480a3 0x270a224c0410891))) (q (q (w 0x28c40f44fd805e 0x207e12e8a808147 0x122068c02301a1 0x26c27340498042) (w 0x13a604d84e889cf 0x11a022c0210089 0x26c27240478042 0x10a6013842889cb)) (q (w 0x7d2220c0390881 0x940e941f5806e 0xaa604c82a883a7 0x65a069c02301a5) (w 0x25c0cc4197812e 0x65604b81948333 0xaaa157c099055d 0x26415642ab8132))))))) (q (q (q (q (q (q (w 0x3c601a80f0855b 0x1bc24e0c6c51381 0xdc481409f813e 0x1b6636c80088de3) (w 0x182004c6db0011 0x1ba403046db8dd6 0x18637780608dd3 0x1f2375c6f700f9)) (q (w 0x1d94284407d8df2 0x1bde3af85088ddf 0x142237cc7610a11 0x1e1438245098ec6) (w 0x1c8e3c287228e0b 0x1bfa37bc7850ded 0x1e1c38e46ff8f0e 0x1c963c387248e3b))) (q (q (w 0x1dc23a7c7870e9d 0x1e1c37c475f8f0e 0x1b8e3c186e28df3 0x1c22380c7830e01) (w 0x1e0c38f47098f06 0x1b663c186d88e3f 0x1b6a3a9c77d0ea5 0x1df437546db8efa)) (q (w 0x1d563b687548dd7 0x2203ec76d00f9 0x1ce403040098e72 0xf601e801c80c3) (w 0x72044c0890039 0xc400e47398f12 0xee01d801c8063 0x7201fc03f0039)))) (q (q (q (w 0x21400e40418082 0x21e043801c810b 0x723b0c7cf0039 0x1fbc00e47638fa2) (w 0x1db63ef801c8ecb 0x723b8c7d70039 0x1f4c00e477d8fee 0x1e163ed801c8f07)) (q (w 0x723c3c7e70039 0x200c00e47898ff6 0x1f463f9801c8f9f 0x723e9c8070039) (w 0x1fac00e47d78fc6 0x763ff801c8fb7 0x242008c0110121 0x5404840138026))) (q (q (w 0x2463c68090802b 0x112024c0330091 0xcc02340458066 0x12604a8048808f) (w 0x11a022c0950089 0xa40274047812a 0x136014804c809f 0x207a028c02900a1)) (q (w 0x7c39c478d805a 0xc63c580308e73 0x1d8201dc0290075 0x1e4c3b147618f22) (w 0x2463c980908ec7 0x1db23b2c7b30ec9 0x1e6c3b8476d8f46 0x1df63dd877c8ee3))))) (q (q (q (q (w 0x1e123c1c7970f05 0x1eac3c347858f3e 0x1e263df87888f0f 0x1f423c9c7c70f9d) (w 0x1f2c3e947bf8f6e 0x1f3e3d387d68f97 0x723e8c7af0fb5 0x7344a1401d8f86)) (q (w 0xebc18989248fa7 0xcac1ee43af859e 0x98430747d78326 0xc7c512460f8c0e) (w 0x9a40ee47db8592 0x18223efc2f105de 0x57428f47e384b6 0x14604e80508fcf))) (q (q (w 0x27634086870c0d 0x1fae016802b05e1 0x1fbe30e861711d1 0x1e243f9c5bb0ba5) (w 0x1fee4d188868fef 0x1ffe3bc86170ba5 0x27e23fdca590ff5 0x136430348038b82)) (q (w 0x8fc26c8608900f 0xcc4021820c903f 0xc7418d88409207 0x38c1ce82ee9387) (w 0x138426d891e9393 0x289611f815493f3 0x133626184cd08d9 0xbfa513c2310c15)))) (q (q (q (w 0xd8c3ed4a7d859e 0xc6c188885a8fb7 0x217c19388729503 0xcb4191885a9533) (w 0x12bc4804a999532 0x16f42df859d0152 0x1a8c28885430a82 0x1af41de83bb095f)) (q (w 0x2a6e3ea8799101a 0x1c640ca81450a85 0x16742cf897f0dd6 0x1c540ca4a9f89fe) (w 0x2a8e2dc88c09543 0x2764552c4270a1d 0x31c1b58aa78da2 0x20c2de85bf019e))) (q (q (w 0x2aa616486a305d2 0x65423c87530e31 0x2aae38486f48ea7 0x234c0e783271551) (w 0x1ec43f6882510c6 0x440098764955b 0x1ad2557c827002a 0x15bc558c90d12ca)) (q (w 0x16ec3514ab38ae2 0x26c04b85a2956b 0x20ec55988ea956f 0xeec48f4ab98f8e) (w 0x186c1b68abb877a 0x1af435c865b0c32 0x23f430c891c957b 0xee41804abf8baa)))))) (q (q (q (q (q (w 0x11e43a689d89583 0x2b160f688029587 0xdac563c1cb05c9 0x2b2e15383d69593) (w 0x1672566c18707f1 0x79c4804acf89ba 0x6542d24ad183d6 0x2b5628286a295a7)) (q (w 0x28dc17445c78b8e 0xd1c2a24a378bae 0x73c2ea82e50be2 0x2b5e19382c90b76) (w 0xba4056841b0a11 0x73c37586a30bae 0x1fb441288af0b76 0xef41dd865b15ae))) (q (q (w 0xb2428586bd0d72 0x73c51b4ad7864e 0x14ac19382c90b76 0x1bdc4ec4ad795ae) (w 0x186430d840506da 0x175c17282e9015a 0x16ec0e786a30baa 0x2b5c2be87b1104a)) (q (w 0x1bde164850b064e 0x20ec45489c711dd 0x1bdc50187db0f8e 0x20b43fa891e95af) (w 0x2b6e2be88d295b3 0x20a37bc6f715ae 0x16ec19385d5157a 0x20144798abd839e)))) (q (q (q (w 0x23542be87c9107a 0x89c0db46f78dee 0x171c28386d90392 0x2b5e2dd82c90d46) (w 0x218c56ec57d14b1 0xec435e46f78dee 0x15f4559885f15bf 0x203c3cd886310d2)) (q (w 0x1dda570c6f710de 0x2472571c62b00c2 0x2b962eb88fd092e 0x23544678ab3113d) (w 0x29642be87b3104e 0x1bde37b8ae10fb6 0x1a8c3d9c5070db1 0x271c44048278b8e))) (q (q (w 0x21cc409879f1406 0x21ca570c57d15be 0x2b8443f8ab315be 0x204c44288790afa) (w 0x122237bc6f70f3e 0x27644818ad704ea 0x186442788b10dd2 0x160c2c2852d0a56)) (q (w 0x16ec55e8a370baa 0xdb41b58ab311b2 0xc9c3ed80831142 0x21ec0e782c911ba) (w 0x1edc41588651196 0x1fc446f87b51052 0x13fc54d46f78dee 0xb2443088630afa))))) (q (q (q (q (w 0x140428186d09537 0x2b5e27f89d6957b 0x2962570c64f1211 0x1a742ea4adb95b6) (w 0xd1c35a86110a86 0xc9c0e7808306c2 0x2a6c45e88c90d7a 0x123c0678752868f)) (q (w 0x167c00080770bea 0x1a8c2a0850f0a22 0xb2427f8ad7153e 0xeec1de8ab70d72) (w 0x175a000c6bd0762 0xba403bc69d0a1a 0xb240e78aad0a1b 0xd1c00085f5864e))) (q (q (w 0xb2456440019536 0x22f23a9c327068f 0x2b6c000857d0bea 0x236a000c6f71536) (w 0x24222fac8d70c9e 0x31c5534a9b8c96 0xba42de85bf019e 0xb240e786a30ea6)) (q (w 0x13fc41487b50fe2 0x232c46e8aa7864e 0x1bdc00088bf10ca 0xeec1a584ae8003) (w 0x15f42a186bd024a 0x1f64408887909fe 0x443b887b0f3a 0x158c55840018dee)))) (q (q (q (w 0x280c46181258ac2 0x1f6c44e89c1118a 0x230a1a5c7af1046 0x1c0437a44af93fe) (w 0x2a40a2829f01a6 0xd3c1eb86e507b2 0x9fc4bb414585ce 0x1bde0e780828dcb)) (q (w 0x5124bbc1cf0bb1 0x51616483b106c6 0x184431a81cf095d 0x51444e83a10d6a) (w 0xd2c2c0857f1242 0x1fa441087af1046 0x2afa1a5c861064e 0x2b92257c5bb0cba))) (q (q (w 0x73c2dc8a230cc2 0x187c2708678955b 0x15741a588c69563 0x12fc2c081448697) (w 0x20141d886bb0d7a 0x116255fc327107a 0x2a4c4734ac98086 0x242455688e69527)) (q (w 0x20f440286f706da 0x23cc19387530f92 0x2b6e2bf858110de 0x2962572c0430415) (w 0x4401f4adb95b6 0xd2c56d4ae7802a 0x33c173434b8002 0x2ba6164836d15b7))))))))) (q (q (q (q (q (q (q (q (w 0x21ac325812510d1 0x2bae3cd880f1382 0x229a576c2350c11 0x228a577c8a50c96) (w 0x10942ec4af18c9e 0xd3406386e495e7 0x15fc57482e7069e 0xd8c35d86bd0b02)) (q (w 0x20343ea885f0762 0x167257ac2c90a7a 0x1c542448af792fe 0x24ac55580f095f3) (w 0x200441c8aab8602 0x2bee16482e7018e 0xd8c04181cf15e9 0x140420e850e8107))) (q (q (w 0x140c0638510883b 0x2aa62868aa895fb 0x1e9457fc2c9039e 0x2bd404188190fc2) (w 0x107457e86d88107 0x2bd624486f513b2 0x1aec2c0857f0776 0x145a580cae90d72)) (q (w 0x2c0e24489d9084e 0x7440e48aeb1601 0x2aa43ea8799101a 0xb2440687990faa) (w 0x101e20386a29553 0x2bae13c8283040d 0x26ce21289b30a1d 0x832580c5bb11d5)))) (q (q (q (w 0x822582c0950132 0x2c1457f8033006e 0x812019c2c912ae 0x13840da8047055a) (w 0x4ac2d2835109ba 0x1ca44ec870f032a 0x122447e86df0e2a 0x16042bf8aeb15ea)) (q (w 0x2ba44ab86bb0d7a 0xba406680c7068e 0x6542cf42058592 0x73c0194af995f2) (w 0x144a019c0831552 0xc340194083884a 0x2aa4540886c9553 0xce1a580010066))) (q (q (w 0x20140e783b90409 0x2772554c83d079e 0x2aa44558aff839e 0xc3429e886f11e6) (w 0xb241744aa990de 0x2c1e0e78325019a 0x2c2628085030da9 0x41a580331551)) (q (w 0x236c32588d88067 0x18444ff88d88697 0x1edc0e789bf024a 0x196446c4aa99056) (w 0x2aa43ed88a09617 0x401988df10ca 0x1f6e2df893a8067 0x1a8c2eb82d50dad))))) (q (q (q (q (w 0x1d3c47e46d78fb6 0x107c25b84771277 0x248c4f685f91406 0x220443f85bb0c96) (w 0x26fc4e081250c22 0x1e7c40887d90a7a 0x107436a49bf9026 0x32c0618aa993b2)) (q (w 0x2c345848510961b 0x21ca586c48911fa 0xef41dd83b1137e 0x2c242874b0f910a) (w 0x1af42c089be9623 0x1974092887e937f 0x1aec409879f137e 0x26fe330887c824b))) (q (q (w 0x49658781251109 0x11c10481ed10f9 0x1dc36b4b1381fa 0xd9c1b28b030186) (w 0x2c4c421819307b2 0x122447e86df1366 0x20443ec879d15d6 0x276406286d49627)) (q (w 0x14442878427083e 0x31624488fd1612 0x2c4c0e381cd137e 0x160409288731532) (w 0x2c3c35d86bd097e 0x1f643ce887b10b6 0x32c08541259022 0x21fc3258880961f)))) (q (q (q (w 0x2204327887c9627 0x2c5e2dd887e962b 0x220a58cc9f90b39 0x157443b4125824a) (w 0x40198885024a 0x122455488fc8003 0x4962bf8af68067 0x8aa554c1c91611)) (q (w 0xc9c37b45f78bee 0x2c6e521800095ef 0x2c7600180070a11 0x239258fc7130255) (w 0x49447e4b218cb2 0x4c3c94b23923a 0x2c9e05480d2964b 0x4aa594c0130ee1))) (q (q (w 0x23120b4c169015e 0x482595c8c10c9e 0x52c5504b2d82b2 0x2adc092859f0912) (w 0x23f4313891c9543 0x12545694b2f8776 0x4942448b230e2a 0x24744df88fc9663)) (q (w 0x4c3c249bf8c4e 0x204e4098011002a 0x13ea599c19307b1 0x18a43544b358932) (w 0x2cba59cc371166f 0x160440887d90f3a 0x26fc35d4b2f8afe 0x1a9c1b88373165e)))))) (q (q (q (q (q (w 0x20443ec879d0d56 0x247a4dfc57f0b02 0x16740928371092a 0xeec1de86ab0d4e) (w 0x2cee0338b2f8d7a 0x1f643ce887b137e 0x658d80011022 0x1f4a4dfc2cf1581)) (q (w 0xeec47e4ac18c52 0x9341a64b1b877a 0x2b4a126c3710d52 0x2ba259ec9f90e2a) (w 0x73c1024b3f864e 0x25c2d24205864e 0x138448e4b418136 0x65436287170ffa))) (q (q (w 0x167c2ce88050fc2 0x1d4c59f895915f2 0xec41dd83bd064e 0xdb44ef4af98d7a) (w 0x71417449df8592 0x23144ef8b189687 0x231c44e87530d8a 0x23243d688210fd2)) (q (w 0x81657f82049633 0x81401a8037060d 0x2cf257fc2c90772 0x1b1447786570912) (w 0xd8c1b6836b1152 0xee4186890915f6 0x2bfc47987c51002 0x2d042bf85810a7a)))) (q (q (q (w 0xc040538a0e95f7 0xc9c1dc89091556 0x20843f488c715ff 0x15fc2c082c915f6) (w 0x4ac115835095f7 0x231438787250c96 0x1b1407681e511fa 0x277c1808a7d1256)) (q (w 0xee44848145113a 0x20843f488c70ea6 0x2bec1928b071192 0x15fc2c0853d0592) (w 0xba40d78b0895f7 0x24ac06689d711fa 0x242457e8aab14fa 0x21b44308a810772))) (q (q (w 0x2bec40687990faa 0x296416485810afe 0x1c941154afb8002 0x27e42d14b3d91fa) (w 0x27e42d24b45832a 0x1c64362819511a2 0xeec1d886eb113e 0x2c1c3a98b3f040a)) (q (w 0x218c46a88bd11a6 0x15fc3d887ed104a 0x2be2102c57d0b02 0x20e454f4af9956e) (w 0xef457c88d31002 0x2be635e83b10776 0x2d14550836d05cd 0x1bac38c83b10592))))) (q (q (q (q (w 0xeec1de86b90caa 0x1fa441087ad0d7a 0xc9c36288c50ea6 0x2be446488c7113a) (w 0x2c62550c6bd0762 0xef45508325160e 0xc9635e83b10776 0x218427f89d7153d)) (q (w 0xc9440687d510c6 0x1af41de83bb0762 0x8160008afb040a 0x71413f816d0065) (w 0x1aec4bc834d069e 0xb241d8836313ba 0xce57e8753167e 0xc96375876b0b0d))) (q (q (w 0x195c192816f0601 0x236c1dc86bb12f2 0xb2401988a10d8a 0x22fc41487b50fe2) (w 0xce29e8865064e 0xd34063816d0dc9 0x1b9616482e7069e 0x40198aa71195)) (q (w 0x237452c88bf10ca 0x239a019c20511be 0xc9c1dc8a7d03da 0x2a7e2ae886f040b) (w 0x2a7c3f68aff10c5 0x16042be82c91682 0x29f254fc0330afe 0x1b1445b4aa183da)))) (q (q (q (w 0x2ac44684aa79136 0x227c58d86c5123a 0x1adc5a0855d0fda 0x15fc2be80010762) (w 0x1d4c19489df12b2 0x234432788cc95f3 0x20940a2889f0d8a 0x2be435d855d0fda)) (q (w 0x15f4019850b0002 0x2a7c194857f0b02 0x19f412982a8828b 0x218a57cc4e30cf2) (w 0x15f401981450aba 0x1adc1648a92828b 0x20141dd86f50e92 0x2a4e41e85810afe))) (q (q (w 0xab454981cf1205 0x16041dd807d0e5e 0x2afc41e88050afe 0x2a4e43787530a16) (w 0x2afe2bf85811559 0x239c437883d100a 0x1d4c3388a930d76 0x277c0a2886f0d96)) (q (w 0x454f832912b2 0x157446940018066 0xcc00088f30afa 0xce37587188003) (w 0x452c4145832a 0xee455088d68003 0x443288dd064e 0x116c21940019486))))))) (q (q (q (q (q (q (w 0x184c45241958822 0x256658486a28e33 0x27e24d0c36f1341 0x137422949f98136) (w 0xce01981969527 0x167a54fc0a701e1 0xd8c37b4afb8322 0x2c1e27f850e95ff)) (q (w 0x138627084970cf1 0x1ba258cc19301a5 0xdbc57b4b3f8dc6 0x2d1e1d88b32968b) (w 0x2d26209849b0865 0x2d2e2e281e70bc1 0x216c1dc8aa110f9 0x44418a810002))) (q (q (w 0x2d3e0538510969b 0xb3c1808aab0a06 0xcac0c983da96a3 0x82412782ac8657) (w 0x18943544b538416 0x27621b8c3710c4b 0x1aaa5aac067159e 0x188c3534b5786e6)) (q (w 0x2d665ab89d90c47 0x195c35d4b5b86e2 0x1aec32788e696bb 0x1b1c4788b5f8772) (w 0xc9c57f88a696c3 0xd8c5654aff91de 0xee435d864f1146 0xc7c4544acb95fe)))) (q (q (q (w 0x2d84565cacb064e 0x12ec22b4aff969a 0x10842874b6192fe 0x161c27f891d16c7) (w 0x2d9637588fd0ed6 0x2d9e213861f12ed 0x2ba4174891913b1 0x1d7248cc2c9068e)) (q (w 0x9d41564b6980c2 0x11c5b5c20d0412 0x31c36b86e10e56 0x73c17480cd00ee) (w 0xb243a98567118a 0x1f043fe83cf0896 0x1b5e47788f1064e 0x15b44a08a631185))) (q (q (w 0xd842b388230f5e 0x1bde19381cf0dee 0x208e4a083a1106d 0x16fc10480371231) (w 0x1b8435180470b7a 0xba448e80cd00ee 0x2ba40e78b67160a 0x255c2258b4d0dee)) (q (w 0x2d7c19387530592 0x208c55a88ea8def 0x234c2b388c709fe 0x20ec479856d0aae) (w 0x2d3436b86f70f8e 0x1b5e5658aff0592 0x1bde2de85bf1231 0x73c2b389b31189))))) (q (q (q (q (w 0x1eba41dc8f1116e 0x73c4d949198ace 0x2bfe0e78b049597 0x19f2582c3bb16b9) (w 0x1a8a5afc09b0132 0x2d9c17480770dee 0x255c3f288ad039e 0x2b2c46046f78592)) (q (w 0x1bdc484864f0ace 0x1bde1938aff0ace 0x2472565c6130cf1 0xd1e1a38ae916ce) (w 0xd1c47e8b1b16b9 0x160c41c88010f8a 0x231c2ab88d30b0a 0x296437b830d0ace))) (q (q (w 0x8144794347969a 0x1b5c5a6883b068e 0xd1e2b68822840b 0x203c5598a9b10d1) (w 0x139236bc6c70f36 0x2ad443446f78eb2 0x1b5c43084ff1046 0xb242b6855710c6)) (q (w 0x1b1c435879b101e 0x1b5e102886f169a 0x7240e8816d1679 0xb244ee834d069e) (w 0x1aec4bc864b06c6 0x217c1d886bd160a 0x1f54436886b0dae 0x2382102c205101a)))) (q (q (q (w 0x1b5e35c8a030c9e 0x1aea407c1cf14c5 0x2d1447748238cb2 0x2d7a41dc2051342) (w 0x187433f49dd8c9e 0x21aa59ec09b0132 0x92411549a19342 0x20ec4d04b458362)) (q (w 0x154c46a4205840a 0xab4103483b8ace 0x2d9e15f86969343 0x1ae25b6c4ff0a85) (w 0x116440e4b6f8b06 0x254a5b8c09b012a 0x160c4c84b7389fe 0x2dde0d3812096eb))) (q (q (w 0x14d629d85351095 0x2de600980150079 0xc0a49fc9c9127d 0x23f25bdc3010502) (w 0x2dfe25d8b7d82e2 0x266a5c0c17b01f5 0x3bc3784b83866a 0x2e1e1408986970b)) (q (w 0x187433c844d0ba5 0x2dfa226c64f0b72 0x10042204b89923a 0x1b743a585d30976) (w 0x5c42dc861d16be 0x113401c86bb170e 0x113632786b90976 0x177a5c3c0391711)))))) (q (q (q (q (q (w 0x11362dc864f089a 0x2e262df82cb0d45 0x244259bc37f166d 0x124456149118392) (w 0x151c20785f30b06 0x1efa207c6a30a86 0x17ce41580130022 0xb92415c48f0851)) (q (w 0x127a561c5d50d3e 0x2e2e1ac835d0522 0x2e3613d81b50451 0x2e3e1ac825f06bd) (w 0x144a5c8c15706b9 0xe9c0374b93819a 0xd841794b95874a 0x2e6607082ee972f))) (q (q (w 0x1ab25cdc1d113fd 0x244a356c62906f6 0x6aa5cec427083e 0x5d6090811d02ea) (w 0x1b420d5c69d0a25 0x74a5cfc5bd0b7e 0x45a38dcabd0e36 0x5fc1ad4ba18302)) (q (w 0x73c2ea4ba3830a 0x2e9e0e789fe974b 0x139c5d4c18f0b49 0x1a8c2e5850e9757) (w 0x2eb62e785128b97 0x172c3534baf8d46 0x2ece41384769763 0x262a5dac23d0c11)))) (q (q (q (w 0x1ae43be83bf170e 0x7c00586470d76 0x2ede3c8800f001a 0x2ee61df892b0d75) (w 0xb925ddc91d11fa 0x23f25dec1d106ea 0x15fc35c4bbf8782 0x5341eb4bc18caa)) (q (w 0x14ac3c34bc387b6 0x69c29d8118978b 0x263a5e3c02b0052 0x13fc288498f8caa) (w 0x27325e5c7651793 0xef43a24bcd8652 0x2f3e1c483568e8b 0xac016839f05e5))) (q (q (w 0x2f4e1c7835697a3 0x2f5636d87350705 0x11da5ebc55d0ec9 0x28541794bd98806) (w 0x1e125edc02b005a 0x2c5ed8bdd9486 0x2f6e3d1800f001a 0x2dde015802916ed)) (q (w 0x2f5a5efc6270d4d 0x340058a590afa 0x1f6c4ac4bd7801e 0x5bc49580ed11fa) (w 0x25e418082ff035e 0x7c1748a590d76 0xee416787910f16 0x1e4c3c280cd063a))))) (q (q (q (q (w 0x2f44007800d0016 0x2c006800f0f96 0x2f5c2b387b692b3 0x2c3e589590fa2) (w 0x4724acc00f001a 0xce418080eb0a5a 0xa43e889190002 0xc441dc82cf0056)) (q (w 0x2c0078bd10f0a 0x25e45a84bd7801a 0x1e443c587450d76 0x26cc3d54b518772) (w 0x73c18080eb178e 0x2d443db83b9059e 0x2f443c2831117ae 0x1f2c4ac87970f26))) (q (q (w 0x2f1e005800d001e 0x1e6c19c8a55022d 0x2d443db81a7178e 0x2564188879717ae) (w 0x1f2c3c98bd10f0a 0x1e8c16783b917b6 0xa4007800d0016 0x14c45bb49598056)) (q (w 0xa4290812094ab 0x11142334b518056 0x169426a84e30f0e 0x745a881870226) (w 0x5ec14482c10122 0x78c1ac83570432 0x3ac1808303075a 0x3c006800b005a)))) (q (q (q (w 0xc44163802f0052 0x29543db8959071e 0x1b144d740918672 0x8641e181fc935f) (w 0x3401682c1135e 0x29564ac838f0052 0xeb41ab828f03f9 0xb410c81e305fe)) (q (w 0x344ac838f0052 0x2dde00681fc96a3 0x2ddc10f85330bd1 0x24408e8b51056e) (w 0xb1c0158029005a 0x24619c8a550622 0x1d942b38ad70f5d 0x3c006800b0aae))) (q (q (w 0xe1436d873494ab 0x3c52a87ca96a3 0xa1a52ac00b001a 0x6c41df8a8d1256) (w 0x7c55e8489035e 0x122143c7910f16 0x2dde2d2810b09c6 0x1cc45bb818f0709)) (q (w 0x95409282870dbe 0x273417489d711fe 0x2dde18882c7019a 0x1d942be8a291789) (w 0x34005851f0aba 0xbe017802b001e 0x150c1d6812306b1 0x1f425e2c57d0d7a)))))))) (q (q (q (q (q (q (q (w 0x29543db8b77005e 0x3c3e58343079e 0x2b32017c00b001a 0x15f435e859f075a) (w 0x15743b285670f6e 0x2956007800d0016 0x3c0068ad70ec9 0x139a566c7af0016)) (q (w 0x5342d2810b08a2 0x1cc43ac838500ba 0x23fc0928255050e 0x2734288851705d2) (w 0x33456685570f6e 0x1b141608a550f5e 0x2443c1802f0f86 0x3400587cb071e))) (q (q (w 0x25641a183cf001e 0xbe0ff8311058e 0x6dc17f827d0459 0x175c20d86d103e2) (w 0x1e2c00f80ad05c6 0x2462dc8723058e 0x2c41808b7b177d 0x7c21f843d0da2)) (q (w 0x174422987910f16 0x1a8c04882e90392 0x1a5c26a877d0b72 0x185c4ec891d176e) (w 0x2cdc1c086110c4e 0x7c00586ab0d4e 0xb1c3c8800f001a 0x265c00e40918622)))) (q (q (q (w 0x3c006800b050f 0xdfc3138bba94ab 0x1a9c52088ff024a 0x1e443c5801f0d56) (w 0x7f2566c311058e 0x179c10e894d052e 0x1edc36480910f0e 0xb452a82c1159a)) (q (w 0xa4007800d0016 0xbe01789590686 0x2461e080ef0601 0x2d2312c37f0c49) (w 0x16f436880ed0182 0x1e2c00f86a31712 0x154c3b240b5858e 0x1f4406980ad081e))) (q (q (w 0x3c006801f0016 0x1dc2e5440f8f22 0x2cc2207c40f0b97 0x172c06980a716f6) (w 0xf3c3c5840f0f6e 0x189c374870105d2 0xb941c087910d4e 0xc4459b801f058e)) (q (w 0x172e0548128881f 0xba41a1870d081e 0x73c16382e50702 0x5bc35e440f8622) (w 0x2b361e0830114ab 0x10a44818a8d0559 0x2e942eb861d080a 0x30409480b50d3a))))) (q (q (q (q (w 0x1cfc566840f019a 0x2764374872b0e1a 0xb941c08bdf123a 0x1e4400f8b3705d2) (w 0xc441638343079e 0x1b1435a40b5839e 0x1cdc376861f0f86 0x7c3088259070a)) (q (w 0x3c3e583cf0f22 0x103e0a7800b001a 0x15f435c84b90a91 0x15743db84890eca) (w 0x29c3e8891916f6 0x16f436880a9018e 0x103c5d2869d0b7e 0x7c17482e5159a))) (q (q (w 0xc4416387910f16 0x3400787cb039e 0x1144272440f8016 0x29a400e867f12fe) (w 0x3400585990d8e 0x3342144549801e 0x1c3639d86df008e 0x1c34481845115a5)) (q (w 0x1e2456685490f6e 0x2e944bb8b9b0b7a 0x17c1288259041a 0xba4172814f070a) (w 0x73c18882c7079e 0x2c006800f0f96 0x103c3ac87310e2a 0x2c05a87cb071e)))) (q (q (q (w 0x2d61a1800f001a 0x1dc2207c65b0911 0x34005802f016a 0x23f2017c959001e) (w 0xe2417940b59612 0xac016802f0f3e 0x334032402f92b2 0xbe01787c680cb)) (q (w 0x1e9a2a4c3791399 0x1eea386c02f0766 0xa7410c877103da 0x1c3417f83db03c6) (w 0xc2c014802d0326 0x3f419e82c70f4e 0x3400582d9005e 0x273c3e54715801e))) (q (q (w 0x3438a87b70ace 0xbc3d3800b001e 0x1cfe1d989628e77 0x1ebc2a485570f95) (w 0x1e9c18582c70e76 0x2c006800f005e 0x3345e587150f6e 0x34005873b0f5e)) (q (w 0x1b545bf4549801e 0x1af44bc83248e2b 0x1f0e3c8878b0e77 0xf2a3e3c37715b5) (w 0x1c840fa49198532 0x18b44c6801c92b3 0x10ec1ec83610d6a 0x3ac08c8527030e)))))) (q (q (q (q (q (w 0x1df44f083010f12 0xb1c185802b0052 0x2c007800d0a62 0x1e9c1d985490f2e) (w 0x26343be49cd805e 0x3400585270876 0x7418080eb001e 0xb1c18589cd0d86)) (q (w 0x2c007800d0a62 0x1e9c1d985490f2e 0x268c3d349cd805e 0x27364e6857b005e) (w 0x3ac08c818707b1 0xac01483b30602 0x1e5c29882c70616 0x27343e583790a92))) (q (q (w 0x1e9c005800d001e 0x12ec2ef49cd805e 0x2b6e296878e95a7 0x1aec598c9791555) (w 0x1e443c58afd11fe 0x1edc2a4830b058e 0xbc3d383b3139a 0x273456d87d0939b)) (q (w 0x1e5c007800d0016 0x14b428f45498a92 0x2dde0c883d8939b 0x93c1eb4bb786ee) (w 0x2b1e1ba8ac69777 0x1f0a5dfc4e30cf9 0x64c3c787af1792 0x2a3408c878301fe)))) (q (q (q (w 0xf641eb818702c6 0x2c01682f306c2 0xac014800f001a 0x15243cf802f0f4e) (w 0x1faa0b1c30101d6 0x1e3e2a4879f0612 0xbca0b1c70d02c6 0x1e7c015802d13f6)) (q (w 0x143a3e1c61d0a92 0xe5417947eb883e 0x2a36015802d13f7 0x1e7c015802d05e5) (w 0x1f0c3e54bc78a92 0x2a3435587ca8f87 0x58c1678bcb8eda 0xd84005800d001e))) (q (q (w 0x1e7c015802d05e6 0x78c18241638a92 0xcdc08b821901d6 0x61c0c9879b0f2e) (w 0xf5c1ec829d054e 0xa40168bc706c2 0x1e3c2a4879f0056 0xa601787a70e1a)) (q (w 0x2f1e21281ab1395 0x10945e3867708b1 0x14a429787af0f56 0xcdc3c180ff0202) (w 0xf5c1ec82a70f36 0x1e8c1b082cf0602 0xb454682f105e6 0x1e3c2a4879f0056))))) (q (q (q (q (w 0xbc3d3870d02c6 0x1edc007800d0016 0x3400587c30052 0x12cc2734029801e) (w 0xb45cb46778b4a 0x1eae2a4879f0056 0x1ba417f81af0db1 0x1a84281850100ee)) (q (w 0x109428b850f0296 0xf643c8878b003e 0x1e9c3c7870d0f56 0x2b6c1a0478b805e) (w 0x247439582ab03fe 0xa40178791003e 0xb42a4879f05e2 0x14dc3cb401f8056))) (q (q (w 0x1e9c0c8818d0f6e 0x7a3c8c163005e 0x1f2a00fc79104ea 0x29f45e54791951a) (w 0x1e3c38685490f3e 0x1e5e007800d0016 0xf5c3c5801f0fa1 0x1e9c3c7870d07b2)) (q (w 0x2c3d58797005e 0xc0200fc00f001a 0xcdc16787830202 0x2a343cd82f10f46) (w 0x189c22c87cb0406 0x1e5c00f8423092a 0x15243cf802b005a 0x1eac1eb825307b2)))) (q (q (q (w 0x1c34007800d0016 0xae3c7802f0f4e 0x1e42016c4b109d1 0x1e7c53e876d0d52) (w 0x2c3c7870d0a92 0x1eea080c00f001a 0x1c341eb824f1286 0xac3c7802f0f4e)) (q (w 0x1c8439644e98f56 0x8042dc81f50556 0x108c2ec85d3035e 0x40413a84e9003e) (w 0x1eac1eb80290056 0x1e3c01787a70e1a 0xb4c28186a2803f 0x1e0c0c987b68053))) (q (q (w 0x3400585330a5e 0x58c01787a7001e 0x1eac1ec801f0f0e 0x1c343c7802f0f4e) (w 0x2e007800d0016 0x1af2006c2cd0d45 0x181a007c16502ce 0x247a00fc4830cca)) (q (w 0x10f422a402b876e 0x106c2de85d6805f 0x58e14e86948203 0x1af2274c44d0039) (w 0xdf435545498b0a 0xbe021802e8e1b 0x1cb615181cd040d 0xbaa3c5c4d5150d))))))) (q (q (q (q (q (w 0x11523c7c37503a2 0xb60218ac9005a 0x11560e482cb05d1 0x7343c8c1c71225) (w 0xd1e36383468f2f 0x17823cdc1670209 0x24723cfc1eb15d6 0x2b4447e820704a6)) (q (w 0x250c3e987908f47 0x1e443cf87a28f23 0x24423c8c5b90f2e 0x7d23cbc427083e) (w 0x1b4c35d41f5836a 0x2c043849f0da7 0xd1e00583468f47 0xbca3d3c15d05dd))) (q (q (w 0x1df23d5c1dd02ba 0x1e1a3d7c9090c9e 0x8542878469084a 0xbbc17984ff03ba) (w 0x1f4421b82c50eca 0x15c441b892102ba 0x18b4020803b0112 0x24341d386330c6a)) (q (w 0x1ae23dbc00b0ec6 0x2db42a086bd14c2 0x2e2c27f857d0eda 0x55c3e887bf0eca) (w 0x1e242b8856d0ac6 0x2eca3ddc6b30f6e 0x1b7437a83490eae 0x9f420181710eda)))) (q (q (q (w 0x1e8c4bf84930362 0x24d42fc8a030d76 0x192c33c87f70baa 0x1eec4be801d0b76) (w 0x1d8c01887610e72 0x1acc3db87890c22 0xb5c41347a38016 0x1c9c36a847704e6)) (q (w 0x1f447e86f50eae 0x124c201827d0dba 0x17e449a867b0362 0x19e44bf85d50ba6) (w 0x16ec50186bb02e2 0x184401887610e72 0x9ce00e87890c96 0x28fa16bc4b316f9))) (q (q (w 0x1e9c4be47bb8622 0x1b141cf86b50016 0x5640d447c38ec6 0x1ad43d5897c82b3) (w 0xccc3b186c5073e 0x1ad20d4c00b0f86 0x1b140d487ab8c72 0x1e8c35a41a9873e)) (q (w 0x9ac17647a3873e 0x25cc52c876c8f87 0x15743b2813d0afa 0x2c042815d01ce) (w 0x209e4b1877c8fef 0xd5c490825d05e5 0x1d8c3fb8157027a 0x1db40058973010a))))) (w 0xe7c19a83e10f5e 0x1b1c3df81a9003a 0x7a38f46 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008905283852263477),(4,15089733908562725355524),(5,133),(6,53881573122067),(7,270367),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,1085497268340744399),(20,6577365011),(21,12961514582984054673821333534338498564),(22,831929559864841930209755471897),(23,3800358079344857653273),(24,106663500726279),(25,1947304454500553425822304321011718),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,13423149193),(48,15089778950057228369924),(49,145),(50,46732801286169),(51,68725987065885),(59,46734814511125),(62,14942214005766452543494),(63,508966136890007593),(64,62128984006692),(65,46734747705364),(66,873787398823231620),(67,873794545850138756),(68,932351786366419076),(72,30789681274905),(73,3187055),(78,1157557611157856458),(79,9445872508948784095364),(80,1080961229026328744),(81,1067476271016558792),(90,1724210337932664095240080878256132),(98,1724197948860790897544003651158020),(100,954869236425367636),(104,10182836931263069331474),(105,10182981046451145187346),(114,810733705035423890),(115,954848893111279762),(116,954862087519248530),(120,1252017190694215698),(125,86871620378770),(128,4899495972),(146,794703),(162,1582186419313723367543556622385158),(170,71939757092571824331554948),(172,123156108132504),(177,8892402629997261094961),(180,1270064574820999191),(186,554662426678488025538321612936),(202,128106796474565),(203,10625756950164884652056),(204,10625756967207516225564),(212,76473450295073266034032786),(213,54431530385428),(233,10773132750418941878306),(238,94569275629730),(239,98967322140834),(240,98967590576290),(250,10847144907794861588519),(252,11275657378),(253,11678318759),(254,11678310562),(258,1080962877890191413),(294,562984042241605677),(313,8855504637148152479890),(323,1080970574069645437),(340,11215908654132681343016),(341,11216124826914795126824),(342,11216124835161333678124),(343,11216124835161333661736),(353,864788446912544936),(354,1080987069898670284),(363,118478235568433871456436230),(402,237713202851774099552966148102),(405,3578961118363514118169),(413,959372286162698389),(419,1139539913442074768),(421,1080992568462663776),(440,68727060521005),(471,56629211389993),(483,12886466746),(484,131957302050973),(499,71938096872088344611627174),(503,65289410679062857581273236),(515,45084607799346),(519,117572131616617501670113286),(526,5704884291),(532,11953868503918762827842),(537,112163609419970),(538,116561655931074),(539,116561924366530),(540,116561924391109),(544,1468216364308684866),(548,113263121064130),(550,8389533799),(554,30789882634260),(568,128656686538949),(580,14351918195407746891782),(591,1067481766225600674),(594,9445818464106941358256),(599,18445208852475244106111465812607942660),(614,8560293671679284551816),(620,8892398125842777112708),(624,508967237542584389),(626,12396644407632502292552),(627,12396716465226540220488),(628,8855310942778535420007),(637,1008921229322191048),(638,14228693186),(644,14757800629119163580434),(646,3136320322089578283044),(666,1013429226659545112),(676,6107414559),(723,53881573171253),(739,58829979541554),(741,10404224882845128286229),(761,8265069193209423577184),(762,131956428628064),(763,90069069184355891866329122),(767,817073675336435017756311044138),(768,12818718823),(775,130857655943341),(778,8389533803),(785,8389533773),(786,68727060471853),(795,77380587593332631719747760),(797,138554573168874),(798,7382818854),(799,4027015194),(827,101553901355202757373001760),(854,8389140525),(864,58829979639870),(872,14351864145614343290884),(873,103366643761262),(874,14499438098204019703812),(875,15704399966),(876,14647012050793696116740),(877,14794631044877875544068),(878,15089787958356128956422),(881,3252489),(882,10140227016895845920811819837317568344313110331398),(883,1058450378654703789),(884,14610163604140780027908),(885,14794640053176776130566),(886,14942204997467551956996),(887,15052948534298516406290),(888,255039224581416696507137130500),(889,1062978718233223341),(890,14610172612439680614406),(891,14315105791298295660616),(892,14499546212087229857810),(893,72844901930781155104465056),(895,3219733),(896,3252501),(898,3186967),(900,3252503),(902,8389140509),(903,3219739),(906,15786022664454862723915522857144205316),(908,1053947873505157184),(909,1724210330074572507794143667339268),(910,3219749),(911,3252517),(912,3252519),(913,3186987),(914,3219755),(918,292764765124894758),(921,3219773),(924,106663500726277),(925,29017540363932835590045702),(926,3219781),(927,7584145473),(928,7248437316),(930,6510043167),(932,3252551),(934,3187019),(935,3219787),(937,544967994061987881),(938,3318091),(943,3219821),(944,106663500726289),(945,106663500726417),(946,981891382267494490),(947,3187039),(950,873800593164091450),(952,873790697559441448),(956,1917027),(958,106663500726374),(959,2271904730338006148787891343589382),(961,873787398353469464),(962,873797294629208116),(963,900826588974825544),(964,1053948976305422442),(965,14027071585),(966,12080996517),(967,292764765661798420),(968,1148594558451811162241908863297452767048679428),(969,106663500726392),(971,1724175668055445663579429754945540),(973,3505133592628055687188),(975,3800470662737129971748),(977,76471716296622339662299282),(979,103366442524829),(981,1153060609002537133),(985,119989245278008415965200388),(987,76473302905768810835624082),(989,66524480446500),(991,1008912980031717472),(993,1067456478129332397),(995,3136239257296285614109),(997,1135013769598091388),(998,927846537807249552),(999,873803891698974784),(1000,954869784503271508),(1001,59380540481577),(1003,3578961117264002490393),(1005,1769969080590188548),(1007,828761848514101396),(1009,1071986469458288813),(1011,118761551593629),(1013,5704925251),(1015,131957099831405),(1017,7248633924),(1021,12886425694),(1023,128651249934404),(1025,7181492262),(1027,72846562340417467099250820),(1031,62129588052009),(1033,927840490963058740),(1035,35738087784486),(1037,59380540809289),(1039,596759038692632340331748262020),(1041,7181492286),(1043,873787397950545982),(1045,11953868503369007013954),(1047,8633941019887496151101),(1049,64079857656636174083702916),(1051,1139534412326764676),(1053,123709353328730),(1055,1139527815256998020),(1146,105565196853305),(1147,972894630655205529),(1148,828761848581218452),(1149,1071986469458452675),(1150,14462598659850004201478),(1151,794655),(1152,1582191371073917402547305542893572),(1153,4464440855001540362265),(1154,1008922878186094661),(1155,68727060570165),(1156,901179),(1157,869299194237984922),(1158,9335119983611806351492),(1159,2271830445472209030955562512285702),(1161,1541626551262151142884897198227460),(1162,115708633757849303062952939926953771712516),(1163,1062978719374139562),(1164,131404525985950),(1165,116555816755284),(1166,14499483139698522718212),(1167,1582216129875072045039775274549252),(1168,1139531113791881348),(1169,7584178244),(1170,463904850238128169),(1171,869298094726176922),(1172,8264952076524132671509),(1173,61026653847599),(1174,7010609527555657932954),(1175,60480320782378),(1176,16118816470942442617270201544165425158),(1177,68726859587658),(1178,62129789820970),(1179,1071985917487964323),(1180,2711877),(1181,12212095882857438904326),(1182,53882177364018),(1183,527424119073666837143614521476),(1184,77380587566286841209553028),(1185,7248601124),(1186,53881774612516),(1187,14228742341),(1188,562982392772861988),(1189,1153060608667033781),(1190,72846562326919315621159088),(1191,116554340130821),(1192,6107602949),(1193,58830784970802),(1194,62129789788217),(1195,30789882757125),(1196,14647174186978827886626),(1197,6912770084),(1198,843781),(1199,495452590436900937),(1200,5),(1201,7584145470),(1202,9334971341736573534340),(1203,72846340790327503503016072),(1204,77380144655277889508679840),(1205,6510305342),(1206,1826878),(1207,129207314800794),(1208,8389140539),(1209,1139515171880214682),(1210,77380144655278989221634208),(1211,59378191736873),(1212,647230),(1213,122608432963758),(1214,9335137999109827461252),(1215,663631),(1216,6510207008),(1217,109408789782626),(1218,1058459725174702275),(1219,7584145446),(1220,6912786470),(1221,7382818886),(1222,7584145478),(1223,62128917176382),(1224,6912983119),(1225,508960089911664648),(1226,8120606725),(1227,1024113),(1228,999919527357014163),(1229,869297544769216676),(1230,696325),(1231,77380144655278989020307616),(1232,6166129837423787090421638926483492),(1233,770113),(1234,71939757236704607144108230),(1235,901185),(1236,128651249950725),(1237,1957982),(1238,70124486727690471777525896),(1239,76473450290568017609162921),(1240,123156108107928),(1241,5704851492),(1242,1139516820946329748),(1243,77379554490082916455153817),(1244,68010047216050380687458440),(1245,9445602263833278406807),(1246,2693476858882863341588),(1247,3959881750),(1248,9335137989216705839236),(1249,92369178271801),(1250,8744810656957734191236),(1251,9335137985918170955908),(1252,959372835851509917),(1253,59380205264969),(1254,117111142949012),(1255,8389140533),(1256,1024107),(1257,9445602257235134496829),(1258,117570471166459236979884036),(1259,46734747541529),(1260,14315015698961427202052),(1261,62129588314185),(1262,7584145425),(1263,265743167897444377),(1264,7181492289),(1265,34088618991638),(1266,508967238280945737),(1267,35737886408742),(1268,6577340475),(1269,8389484604),(1270,7181344845),(1271,1724210337328127398455371941068804),(1272,56631426072617),(1273,53881573171219),(1274,59380205199433),(1275,959370086870974617),(1276,2292152470062705267505270049783812),(1277,1139513522209980564),(1278,58830785101894),(1279,7248633892),(1280,53332421386299),(1281,7584178270),(1282,8389484580),(1283,1564766),(1284,131398552535110),(1285,5704925257),(1286,53332622712857),(1287,252230719546662932),(1288,7969930299079092404295),(1289,56629412667433),(1290,1548413),(1291,1957950),(1292,94015828377707),(1293,6577340469),(1294,2398355985198288879642),(1295,7382818851),(1296,9445602264932790042749),(1297,59380540547113),(1298,71939757092571823861792900),(1299,8781713157803979694253),(1300,62128917299273),(1301,60480052543529),(1302,7382818857),(1303,3136198723250170396697),(1304,7584145502),(1305,118760544583775),(1306,15905603652),(1307,65289853013548929068187684),(1308,959370086870974611),(1309,131404995027042),(1310,9445818463007429746864),(1311,32989107363876),(1312,8389042205),(1313,8389091381),(1314,1941629),(1315,1058450378654703779),(1316,6912786473),(1317,463901551300517910),(1318,9445818464105330507901),(1319,7382769755),(1320,138552693104724),(1321,77378373745326615895974041),(1322,4161003543),(1323,11073765444),(1324,770107),(1325,7181492318),(1326,9445818463005818880111),(1327,58829375422499),(1329,7584178212),(1330,7382507579),(1331,6107603017),(1332,1153060609002922172),(1333,6912884786),(1334,1564782),(1335,855787295844180133),(1336,6510305345),(1337,46734613487686),(1338,508960089911664710),(1339,66524614664214),(1340,58337681405927365620793497),(1341,5704851476),(1342,34088820342822),(1343,58830785093723),(1344,98967321780281),(1345,1153060608667033787),(1346,626470504780319687255820206212),(1348,104466155388989),(1349,1058450378654703791),(1351,65289632134584929007206536),(1352,77379554359468630784475293),(1353,436891499952128068),(1354,1062978719374237866),(1355,7584178238),(1356,864790095776915513),(1357,7584178235),(1358,65289410679062857581273238),(1359,1252017190694215701),(1360,463904850439503913),(1361,14227890260),(1362,5704925261),(1363,9482765974551113826368),(1364,118780098097457755651620868),(1365,18444620622986284244504678298051280902),(1366,151102486305501592598293289490979265495044),(1367,981897980142665818),(1368,62129789739085),(1369,77380587566300587587928196),(1370,7181320242),(1371,6510329873),(1372,9445872493555956514922),(1373,1582216135013560243774555336785924),(1374,14351949740946371952644),(1375,151102486690971364751168823626022367838212),(1376,68726389317673),(1377,486421748863377444),(1378,7181492265),(1379,2398328960301788405801),(1381,62129789821008),(1382,3758506015),(1383,53332622811209),(1384,17115392637100354808231985657279463428),(1385,495452590437032015),(1386,53882177216562),(1387,50033483751449),(1388,252563344871812350326308306948),(1390,6510305339),(1391,6308765755),(1392,7584145467),(1393,2515296122368746694291070814126084),(1394,2693476862731758125081),(1395,62266099929281262238433412),(1396,382838407678042141),(1397,499930348118155300),(1398,1071986469458256035),(1399,1080992566315180096),(1400,105560700477504),(1401,59379332751396),(1402,115708965801159593283899495581450191814660),(1403,544968544220520489),(1404,752701700098635905929279029288),(1405,53332622712861),(1406,5704687635),(1407,30789882683409),(1408,15704457315),(1409,14124629597067598885097520321049706500),(1410,7583785007),(1411,6107603012),(1412,14499523693536048365572),(1413,1053965465556934752),(1414,14124629597067599032680482858759929860),(1415,3136198711703888928776),(1416,14499523685289711157252),(1417,1080992565509873716),(1418,131953475838004),(1419,128654940856372),(1420,683372221236001323004608028690),(1421,14462598669197799194630),(1422,1801489334609272867),(1423,14757800599428658323474),(1424,8053973099),(1425,1967581912344453783094773048983556),(1426,62266837830567208183529592),(1427,10182981046451346538517),(1428,510089935508051612032952303656),(1429,131955623321684),(1430,7969822188495894118536),(1431,309514329740724337111914823684),(1432,2251500987497013088345595953938438),(1433,3578961118364319547417),(1434,1008921229322182856),(1435,8389042221),(1436,8389091373),(1437,37782510954678263002218500),(1438,8389533713),(1439,9777116656828877504516),(1440,794641),(1441,2066274054526262861844),(1442,1342130966160039973),(1443,3578961117264740810777),(1444,13624737989),(1445,60480052076579),(1446,123157383282747),(1447,46734747295763),(1448,2515206977083842388215272709423108),(1449,752701396169895885061033869320),(1450,960679252996409779283183140868),(1451,8389091357),(1452,117270416697576653773209604),(1453,14315236413278399889412),(1454,7583809583),(1455,7584202769),(1456,52232104517640),(1457,46734747738185),(1458,1070565090953529531326796545373653565565878276),(1459,77380144857966262831554733),(1460,12433447803443052937220),(1461,752701396169895883961522225160),(1462,51683154108442),(1463,7382720591),(1464,13422329873),(1465,481941791085076530),(1466,6912958543),(1467,3578961118364319547421),(1468,62266099888742817472839812),(1469,30789681405974),(1471,118478235523397875182731270),(1472,85222352937106),(1473,869297544567750809),(1474,2089281327770965555271218149588996),(1475,1927017100693637863179502787624964),(1476,5503361059),(1477,8744810636617775857818),(1478,1342104577746755623),(1479,104466155413658),(1480,103366643761309),(1481,382851052867067929),(1482,9334971339537013407876),(1484,959370087072440473),(1485,59380808982573),(1486,1724175665335251888982071854546948),(1487,1751954682080706564),(1488,57732997009081030029770888),(1489,1004406083547381919),(1490,59380205002793),(1491,59380808982569),(1492,53331682893849),(1493,831929559901744427205965094937),(1494,445903097857089556),(1495,382851051658977300),(1496,68725181661234),(1498,1071986469458370735),(1499,3578961118364051087389),(1500,3758506031),(1501,2398355985748245979173),(1502,292764765661839405),(1503,508967237542551600),(1504,7584096335),(1505,292768064398032925),(1506,846779540793155666),(1508,6107602964),(1510,4464494904794943995929),(1511,869299194237984938),(1513,1139516821349032106),(1514,1541621604640814286542195166150660),(1516,12175256455500821782597),(1518,7158147437602473484347),(1519,1024077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c09e825d1241 0x209a3d7c00b12e6 0x1d8c0ae87af075a 0x9ca3b1c00b010a) (w 0x1d8c17742738f6e 0x6a400e839f1336 0x6a413947638f46 0xe7c3d182ec84e7)) (q (w 0x1ebe12e82408f47 0x18243dbc6471211 0x147428d84668fef 0x1e2228dc15d0ae6) (w 0x1e8c3d787f71536 0x21c3b1876d04e6 0x6a600581a9003a 0x1ba139c00b1219))) (q (q (w 0x2c490406f8016 0x1e8e00589c08ec7 0x271a3fbc00b12c9 0x2c4be48278016) (w 0x244600589c4921b 0x1362419c00b1065 0x2c0aa44d98016 0x20de005883682ab)) (q (w 0x2a1241fc00b107d 0x2c04f49218016 0x1060058040813f 0x22201fc00b007d) (w 0x2c01e40898016 0x2160058084807b 0x21a403c00b100d 0x2c51240878016)))) (q (q (q (w 0x207e005881e92cb 0x2aca4bec00b15cd 0x2c4a049c18016 0x27160058b789283) (w 0x24fa4e3c00b1729 0xa9448f400b8016 0x28962318434927f 0x2986163830b05fd)) (q (w 0x1e0a542c2c714d5 0x202c00980150022 0xa416886d89017 0x9c01285d8950f) (w 0x3c13c88fc951b 0x247a559c6bb12f2 0x16742cf84d7029a 0x189c4fa4ac9959e))) (q (q (w 0x24341cb86b493eb 0x243a56dc56d106e 0x4942ce816b050a 0x109c2128b6d0d7a) (w 0x2b9e2be8a4f0a1e 0x4f216ac2d50d45 0x14143d9415182a2 0x12ac0af806e8f67)) (q (w 0x57c12f806e96f3 0x2d725bec35906be 0xe4c0374b5d84ee 0x2e5617683938722) (w 0x224a5cbc23f0c19 0x184c2fc4bb3958a 0x2f2e1ca8356978f 0xba25e8c2c10d25))))) (q (q (q (q (w 0x1afa5ebc5d70d3e 0x2d0a5edc3bf0cae 0x2da42734b438596 0x8b611681b696d3) (w 0xf5a5f0c13906b9 0x6242cf4be384a6 0xbc405b883297cb 0x12cc25f867897cf)) (q (w 0x2fae1bd83d697d3 0x2fb61da86610d75 0x1aea5f7cab307b1 0x2fce32b8bf1877e) (w 0xc12150c2a1127d 0x94c1ee493f862e 0xaaa5fac37b0d52 0x10542244bf7937a))) (q (q (w 0x2fee31089d897f3 0x1af25fec1c11365 0x30062c08bff876e 0x1692601c2510555) (w 0x9641ee4c05892a 0x1d042874c0784a6 0x39600c80e48e83 0x2e62604c5b90ba5)) (q (w 0x195433c4c0b866a 0xa0431e4c0d89b6 0x30463308c0f8d76 0x304e2df81af0ba9) (w 0xaaa60ac01b086d 0x305e1ec83dd04ee 0xbd260cc23f0c11 0x70460dc517017e)))) (q (q (q (w 0x260e4c18466983b 0x298260fc1bb03b9 0xcdc1784c218766 0x15fc4c84c2381c2) (w 0x33418782e6984b 0x9640078ac8984f 0x28fa614c6ab0b3e 0xee453e4a3f8616)) (q (w 0x25f6009897c9857 0x1f3a3e6c0630f99 0x18c0098011002a 0x4400a877c985b) (w 0x2e02617c0630026 0x6ec3d74b818176 0x2fe62638bf88f5f 0x2dfa415c4031055))) (q (q (w 0x26c16b4b7f8072 0x27f62e089fc85af 0x2f1a18fc31f158d 0x1ee456c4ac78b76) (w 0x51604b814495b3 0x812568c03715a1 0x943cb420585b2 0x2a1e34f8a868f2f)) (q (w 0x19a6334808f0cd5 0x19ae031815300dd 0x1ffa5cdc61b1735 0xb6400047ff8bde) (w 0x25f6031897c8003 0x88a5e3c04b0441 0x128421b4c318096 0x1f2a619c46b08da)))))) (q (q (q (q (q (w 0x18c00980150022 0x55c2538578986b 0xb1261bc9470aa2 0x15e261cc4c10932) (w 0x30e42a881570946 0x14040e489149877 0x3d40748120922b 0x18c00889c481d3)) (q (w 0x22044e788a6938b 0x30fe05d813a987b 0x2172620c0690af1 0xb3c4384c43839e) (w 0xa1425c877e988b 0x311e35e86b90a82 0x4a2624c6111035 0x136434b40b38166))) (q (q (w 0x312e03185a9034a 0x21f4626c44d1101 0x67c4094c4f8cce 0xee4167830698a3) (w 0x2cd62608b34860f 0x20da629c1810179 0x31560318693057e 0x18f262bc2bf07f9)) (q (w 0x8941374c5983c6 0x31762f3869a98b7 0x151c2a0816d0b95 0x317e0d385b68b97) (w 0x31860f681f103a5 0x2f1a631c2cf1569 0x196443f4bc78bce 0x319e098835c98cb)))) (q (q (q (w 0x30fa634c3ad12d9 0x193c5734c3f82f6 0x90a573ca4f09fe 0x121a635c01b0902) (w 0x2502263c4c7082a 0x18c2b08563138e 0x4400a876c98db 0x902637c0630026)) (q (w 0x31c630686070526 0x1ba639c3b30d7d 0x31d603185650ad2 0x2ca603180151651) (w 0x18223b1c0630ec5 0x1c5a63bc06304e6 0xcd41774c798dfe 0xea263ec0dd18f7))) (q (q (w 0x2c1d4c26902be 0x2e0318b9905e2 0x229a1c9c0630725 0x20fc3204b998766) (w 0x54592464180c6 0x9ac1794b2580c6 0x320613481e098ff 0x18c2af855b00dd)) (q (w 0x3216316860a9907 0x7444a1825905c9 0x140428186f0990f 0x322e12c8bd49913) (w 0x1ba139c06304e5 0x18c027406f80c6 0x136031804c809f 0x1fda3d1c0630f45))))) (q (q (q (q (w 0x18c41347f780c6 0x2436031890c904f 0x1362488c0631221 0x18c0aa44d980c6) (w 0x20de031883682ab 0x248241fc063107d 0x18c00a492180c6 0x460318010802b)) (q (w 0x201a009c0630025 0x18c4b2480780c6 0x207e031881e92cb 0x25024e0c0631381) (w 0x18c4e3494180c6 0xd1e0318346938f 0x2e5256dc06315b5 0x18c5be4b9580c6))) (q (q (w 0x18e0318b7896fb 0x2de633286670021 0x5f41cb823306ad 0x279a646c13d00de) (w 0x323e18982d103ca 0x2f8a5ddc2551775 0x25e43bf4be384b2 0x1b0c56d477f8d76)) (q (w 0xbb419d82f295b7 0x32461cb883e8677 0x324e1cc839700dd 0x32561c6838b00dd) (w 0x325e1ae817d0279 0x4a64cc3b10699 0x12245ac423b8476 0x1af44bc858516b3)))) (q (q (q (w 0x2d6264dcb0506e2 0x2dba1b8c3bd06e2 0x326c1b88b598caa 0x75c1764371960a) (w 0x326e2b484d896df 0x1ad464ec56f138d 0xc7418b8846993f 0x328e1cb86e69943)) (q (w 0x32961ce839b00dd 0x329e346868704dd 0x103a654c0dd05dd 0x55c1ac440f8cba) (w 0x32b613083569957 0x149a657c1dd05e9 0x98c0504cb1888a 0xcc402182089967))) (q (q (w 0xcc402181068413 0x39c03481dc820f 0x121463848339066 0x1c7e38f86e8996b) (w 0x1a5a0c6c18d161d 0xadc10c4b0f851a 0x32e609b8c2e996f 0xbd265dc0e11399)) (q (w 0x20fc4e38cbd83b6 0x32fe65d80e1094e 0x32924dbc4f9136d 0x32946544cc1894e) (w 0x126420b4ca980de 0x11a621584691987 0x143a1d2c3a50f55 0x251457e8517122a))))))) (q (q (q (q (q (q (w 0x24563648c5e8f57 0xeae035806d0755 0x136462fc39318cd 0x201a633c6090c5e) (w 0x331e0378cc588fe 0x332623f84ab0c0d 0x332e3138259123d 0xc2418882ef0f09)) (q (w 0x2bf437882fe999b 0x24741c1841d058e 0x1df433088fd0e66 0x1aec35386ab04b2) (w 0x1af42bf8581199a 0x1f441d683cb079e 0x2df40ae815f186a 0xd0c09887630abe))) (q (q (w 0x4401887610e72 0x1a40a1806b002a 0x10742ac87be883b 0x18443238607090e) (w 0x4400a86a70d76 0x90c0358b7d075a 0x1a40af815706ba 0x54492877c883b)) (q (w 0xccc3b883b90022 0x290c3e7878505de 0x33343b682cf12e2 0x57c0088015083a) (w 0xe64037441d82ba 0x2204491887e8ee3 0x23c449188ec999b 0x33461638924999f)))) (q (q (q (w 0x39a669c80f10c1 0x335617682f3066e 0x70466bc7790bad 0x21ac5d3888099b3) (w 0x196435f4ba791d2 0x21bc509888499b7 0x1b3434b4a1391ce 0x2c8447542c38586)) (q (w 0x23ac41188e49643 0x22944e7887e99bb 0xf7c34b4cdf8ffe 0x73c43443df87c2) (w 0x33862eb87ff10fe 0x17045154ce38ef2 0x239c673c64919cb 0x33a647888ed10de))) (q (q (w 0x33ae46185c11181 0x174a676c5c10bc1 0x2262667cccf0fde 0x54c09d4cef969a) (w 0x33ce226889499e3 0x182267ac6c90d2d 0x211267bc2990522 0x33e644b888b179a)) (q (w 0x1fbc476861311e1 0x33f611c81be99f7 0x10d622d84110869 0x33fe23084a10871) (w 0x862680c44d11dd 0x1b1434b4d038382 0x23d418588a89a0b 0x3426008801c9a0f))))) (q (q (q (q (w 0x13ea685c1df04dd 0xbba686c4610942 0x19644734d0f866e 0x319443e4d1191da) (w 0x310e621887098cb 0x344e36686970bd1 0x345645288231145 0xbca50ec2c91439)) (q (w 0x2ecc42e4d17994a 0x2b144374bb39122 0x28e268cc8ed11ce 0xa643034d1b994a) (w 0x23cc68088e49a3b 0x347e1c982f29a03 0x4ee0ab817d0275 0x348667d87790ba5))) (q (q (w 0x6409dc13b0aa1 0x1a9a691c94709fa 0x25b46914d2599f6 0xafc6824d23875a) (w 0x5f423885509a4f 0x30fc2a84d29811a 0x23c1e64c3f8a4e 0x149c23881811a57)) (q (w 0x6542af8519187e 0xbba238cd23094e 0xa645874d23994a 0x11c66348470961f) (w 0x2d242af8519187d 0xf32696c4a70872 0x149c0c08d2f99ee 0x129c0ca8d2d08c6)))) (q (q (q (w 0x34741e64d2d88e2 0x11c469681850a96 0xdbc1b4887288e3 0x8d454a80129a5b) (w 0x34c62688014952b 0xbca695c08d1a55 0x2302699c15d02be 0xb245e64d359046)) (q (w 0x2324479888510b2 0x230a69bc6ab1132 0x81443b4d359a6a 0x15640374d399116) (w 0x64242813a9a77 0x34f618d89248277 0x220a69fc9711139 0x28926a0c8971486))) (q (q (w 0x13443364a258a32 0x9ba6a1c54b0c0e 0x6044e24d45846e 0x1834241866c9a8f) (w 0x352667b82370c12 0xf2c0c081850a4d 0x154c51286cd161e 0x11840ca84fd0aba)) (q (w 0x149a6a5c4a70866 0x9741ae854d1702 0x320c1c58d1f1816 0x8dc54a8d0a9a9b) (w 0xafc6a68a1319c6 0x352c1e183c50716 0x11c42538419032a 0x1574641851d144a)))))) (q (q (q (q (q (w 0x34345874a9589fa 0x33444344ce3811e 0x2a542f54cd191c2 0x342e0c28d28952b) (w 0x3482686c5e70865 0x10642ae8c831a92 0x129c54a8d0d08e2 0x134c00a4a9589fa)) (q (w 0x9bc58786851a53 0x1bc48b8cd9194e 0x156409b835506a6 0x10646348c370aa2) (w 0x2a54209841119fe 0x9ba1a9c4a708e2 0xf2c148828d19b2 0x106468587a3072e))) (q (q (w 0x1bcc1a984710ec6 0x104c23883530ec6 0x295c1374353952a 0x1b3467183ca94af) (w 0xd4c2a9855d1a16 0x15441aa8a5699b3 0xe2c1d6877912da 0x17b415e8cd91906)) (q (w 0x320c20984710832 0x1bcc54a8353085a 0x104c23883531906 0x10646904353952a) (w 0x1ad252bc35312db 0x1d8c1cb85570d9e 0x542c984d299b3 0x295c3348cd90786)))) (q (q (q (w 0x104420984711a16 0x295e67f8353152a 0xd542a881851a61 0x104c3068cf711f6) (w 0x295c2ae8d2086ab 0x2a541aa841906a6 0xa34137435388e2 0x162c26943558522)) (q (w 0x238c32c88e888e3 0x193c32588e091f7 0x274441748fb91f6 0x129c219482f8d56) (w 0x2a562a984fc94af 0x221266cc55d09f9 0xee466e4ce3839e 0xec44524d0b912e))) (q (q (w 0xec44554d319126 0x1ffc4494d499132 0x24ac01a891e9a97 0x2b34126897906e6) (w 0xee431f8909137e 0x26fc5d94035859e 0x270c0058a809a9b 0x149c0758d4d0612)) (q (w 0x1474218845b08c6 0x2a5452b8c371a16 0x352a005ca570bce 0xee444c4a578772) (w 0x295e35e8a571a17 0x2c6a5c57b0832 0xb1c622400b99b2 0x35365768084988b))))) (q (q (q (q (w 0x353e621895b1121 0x353a6a8c01718e1 0x251c3034d4f969a 0x35563f186969aa7) (w 0x1f3c6abc9710ed9 0x2de433280130f96 0x35663668d550cce 0x18326aac6cd1aa9)) (q (w 0x60c05e4d5b846a 0x356c04281350aa2 0x7640fd81be826b 0x1f7c07983409ab7) (w 0x353c6ad8085017a 0x355409a854f0c0a 0x34342308d590116 0x14746418a950866))) (q (q (w 0x2c20c84a709fa 0x4d611d860881e7 0x345a219c3b91249 0x320c28e860904ba) (w 0x562230c4a709fa 0x1a041fc83f5066a 0x2a54005835308c2 0x329427e8c83057e)) (q (w 0x9743044461894e 0x353c57680851a36 0x26ec0bc85269a2f 0x118468b868107f2) (w 0x343415f8d4f194a 0x13f46418a95032a 0x106407984a7144a 0x221a005c00b06a6)))) (q (q (q (w 0x336400540f38766 0x1ae20bcc5eb0017 0x1134453446191f6 0x345e45188ab144b) (w 0x25b26a7c1db05d9 0x290c4404d558016 0x30244484d59912a 0x35666ac8a430c3a)) (q (w 0x22626adc08b0cd9 0x191c3558d5d9212 0xbcc1b0825f0c12 0x3564627425f83b6) (w 0x313e4e282310c12 0x22c07c866d1a99 0x239c685896281f3 0x97c07c8c4f11e2))) (q (q (w 0x320c61f85270906 0x118c20c855f0a3a 0x5e42f48c3708b6 0x13a207cc00b1aaa) (w 0x4461a8c2f0026 0x152c118860c82f3 0x164c0bc84fd1906 0x116e52c889084bf)) (q (w 0x116c3278a591129 0x355412f80f889d3 0x22c6a1425f8016 0x355400580f904be) (w 0x181c149860c8017 0x2e54a800a81f3 0x1f7a12fc57b08c1 0x2dc01e42938682)))))))) (q (q (q (q (q (q (q (w 0x2e66c800a8683 0x188438fc71f03a5 0x21c2627c5d70ba6 0xce44d84cd999f2) (w 0x20a267cc3f507f2 0x255c3ce4d43956e 0x19f4129867892af 0x13c19e82189a9b)) (q (w 0xd601a888e9aab 0x6fa578caf1114d 0xc6c219423b8476 0xacc1374433859e) (w 0x280c44a4d598462 0x358627486b89abf 0x358e44883b11145 0x21fa05dc0bb0079))) (q (q (w 0x22026b2c893040a 0x224a6b3c895040a 0xbb26afca591abe 0x358a6b4cca50666) (w 0x35ae35e8d310cb2 0x35b644483b11135 0x35be56f8af10d71 0x35c644a8971114d)) (q (w 0x34b443889cf110d 0x193c5324d2d8d56 0x35d6515885a9ae7 0x5e26bbc60d19ad) (w 0x35e60438089010a 0x35ee30380f90cd9 0x5e267eccfd0025 0x247a67eccfd03ee)))) (q (q (q (w 0x185c4524d7d9822 0x36061c48c0a9aff 0x29be1c98a6f1a3d 0x13f4253851d1906) (w 0xd7a6c1c00b06a6 0xecc4514d85847e 0x338e671886e9b0f 0x1eea108c2110535)) (q (w 0x23ac43f8869039e 0x362e1d988a49b13 0x284e50987ff1b11 0x1de46708ce30bad) (w 0x219c32c886899c3 0x363e52d88689b1b 0x19646c8c9a31149 0x130c26886969b27))) (q (q (w 0x36560e485d689a3 0x365e18b831b10bd 0x846117821104dd 0x21826ccc3b31151) (w 0x1ae26cdc877039e 0x15ec52b4d6b9ad6 0x367630b889294af 0x1ae26cfc5bb11d9)) (q (w 0xae41fc4d939b26 0xd5c14483f49b43 0x164c2ca80149b47 0x15345be800a9b4b) (w 0x36926d3c4a706a6 0x36a66d3854b01f2 0x1534253835316f9 0x22ac50688589b57))))) (q (q (q (q (w 0x36a46a54dad91be 0x2b226a5cdab0aba 0xd6452b4dab82ca 0x36a42a683530832) (w 0x352c2c4857902be 0xe5c4964a57894e 0x1e8c2bd8d6a925b 0x1d8c6d38da5125a)) (q (w 0x36a41a9854d14ae 0xd6a12fcda904be 0x129c21c454d992a 0xafc64a826e925b) (w 0x18342a78b8e94af 0x77c52b4d4b9906 0x77e64a8237148e 0x352e64182371a95))) (q (q (w 0x35ae020803d0a4d 0x8cc1ab83611425 0x4e42a78d6b0de6 0x2c6c18d0d16fa) (w 0x157464183530832 0x284e12f8519094e 0x1a04686c22f1a51 0x325467c83570d16)) (q (w 0x2784476468b857a 0x337e66f88ab11ce 0x1a2c66f81db1a3d 0x30fc37985ed026e) (w 0x284c209842d0aa2 0x129c1a98419032a 0x14742af851904be 0x14662a9855d1906)))) (q (q (q (w 0x10b40058d4b1a41 0xd4c20c85190bd2 0xad4694400b8aba 0x13c423842b58d1e) (w 0x11c41f3801488e3 0xad62a88137056a 0x221a1f3c5b307f1 0x11c6449889113c2)) (q (w 0x26dc0868a6f19c1 0x179c0fc82b50d02 0x333c2a88b810036 0x6541a984190a4e) (w 0x1bcc3bc843908c6 0x97c61b855900de 0x129c0058947086e 0x22a41bc8882856b))) (q (q (w 0x65415a8c3e86f3 0x15644a3843908c6 0x129c005825f186e 0x14664e888e0856b) (w 0x1ad43408d0d06ad 0xe5c67f819506a6 0xad42a881370ec6 0x251c253843704be)) (q (w 0xac4108468b8016 0x17ac33484d3002a 0xe5c37981370d16 0x1d8c67f819506a6) (w 0x10dc12f82b50aa2 0x30fc0058947094e 0x158c21c8463032a 0x251c253825f056a)))))) (q (q (q (q (q (w 0x4dc2a8400b8016 0xa441214195802a 0x3102108c35906ba 0x79c0db425f80da) (w 0xab20dbc1c50596 0x320a0e2c4890e52 0x198424442b1971e 0x236461486a6856b)) (q (w 0x1fe43de88ed116a 0x1af435c82851a86 0x10de1e18da086a7 0x1aac2cf82451b55) (w 0x14c448a44399906 0x19a62aa8d3a88c7 0x2ed2345ccf71515 0x445924a138cce))) (q (q (w 0x2a2e19a8ca894df 0x19a40af849d0af1 0x2e3c1ac85511906 0x110c20b4b258272) (w 0x181c2678d7a9703 0x2ed624284cf882e 0x32b2614c2b90535 0x23ec35d4c378716)) (q (w 0x2e643278d869883 0x2172654c6bd0d72 0x59c0844cad8636 0xc4443b4ccf82de) (w 0x3386188887499bf 0x149a47bc53911ed 0x11c2686c5890a5e 0x242444a44719212)))) (q (q (q (w 0x222c532889c9a43 0x224432c88929a53 0xcb419788409a77 0x360e22180409a97) (w 0x10045c68477125d 0x175c30c87250e9e 0x197c5564da196fe 0x33441c08a2b0782)) (q (w 0x1ef43fc88311b12 0x1de45d2862911c2 0x2ab6434887f064e 0x1aec25d81710189) (w 0x334635c85df1696 0x13e46c4cb670cd1 0x191c6684da58d92 0x1cf42144da79b4a))) (q (q (w 0x1aec5bf84011b53 0x2ab26d5c6b90bbe 0x3682556cd1913a2 0x2bfc1dc8ba5039e) (w 0x36865cd82810976 0x36866d083b310bd 0x14f46d08ac510b5 0x1ae44fe8a990ef2)) (q (w 0x368640188230cb2 0x33c22a8b091435 0x5c41408b8711fa 0x200c5cd89ed1046) (w 0x36826d7c9fd0976 0x1f1a6d0caad0f46 0x20b456c80c50596 0x235a6d8c7b90fea))))) (q (q (q (q (w 0x36c42bf8db38aae 0x1ae435d8171076a 0x16046d94db59146 0x196c32e8db11b67) (w 0x33c1bb82ea9b63 0x36c435e83b7095e 0x1fd44168db50cb6 0xc9c0e788a30f72)) (q (w 0x23043d1887d10ce 0x2e9430d86190aba 0x1de46d0886710fa 0x2c2400644af955a) (w 0x12ec0b88b7f15a2 0x177c2f086b90d76 0x175c20f879f1696 0xf62568c1cf064e))) (q (q (w 0x1224376800f06ee 0x2f8c315876f0eea 0x321c16687909b43 0x12243b7862b00b6) (w 0xedc6d04db1864e 0x1e7c568865f1b62 0x175c20f8ba5092e 0xba23cfc1cf064e)) (q (w 0x1bb40678b4313aa 0xc9c315876f0eea 0x1dbc12287628edf 0x157424b88c3083e) (w 0x21a45d281cf0bae 0x20c43fc87bd10fe 0x19c455686a5095e 0x69c4db44af8ef2)))) (q (q (q (w 0x11024eac6c90edf 0x21ba556c4bb0816 0x278442f4b4393a2 0x2d0e5628b430f46) (w 0x361a6d0c4b717b1 0x36cc0624db58f46 0x1ee43fa882d0c36 0x36de35d865d12f2)) (q (w 0x107c36c8db30de9 0x1ee43fa882d0fe6 0x19740148db712f2 0x36d44608c8f0d76) (w 0x15743bc87a31146 0xe0a3f9c9d111ce 0x196c2078abb076e 0x1cd44ec86b90d7a))) (q (q (w 0x36d435e4db38db6 0x1fcc4e888e71b6f 0x33423f9cb4310ce 0x1ef43fc88310d6e) (w 0x5bc0624b439186 0x7b46478cd1860a 0x109c31385d29b73 0x79c22085e29b77)) (q (w 0x25e46dc4dbd800e 0x1ef43fc88311686 0x36e64618c111582 0x33425a1cac11685) (w 0x334649281ed05a2 0x369a6dfc5810189 0x26826d3cac1148a 0x1f40e381e70e5e))))))) (q (q (q (q (q (q (w 0x369c46c85811b7e 0x36e44528b4312f2 0x1ef43fc88310ce2 0xc6c4618c111582) (w 0x2d0e35b8a2a9343 0x10ec6dcc0eb0a4d 0x7b42f183051b83 0x2d0c434852b1b87)) (q (w 0x268418d857b10d2 0x11a4d0c8ed10d2 0x964371820d0fae 0x1bd43e981cd04a6) (w 0x1adc1da8b4b1b7e 0x371619685810afe 0xcb40f6872d19a1 0x371e5f187d28e5b))) (q (q (w 0x1bd43a48dbd018a 0x15fc6e286bb0cc2 0x1574461832d0b02 0x155c3d188d9114a) (w 0x1de42f6844b1342 0x23843de87f91062 0xaa4d0c7f310d2 0x322c3554dc98e1a)) (q (w 0x372e3538067165e 0x36ec6e48da71149 0x1af435c86611582 0x20c43fc87bd1322) (w 0x36ec6e48dcb11b2 0x1fe441882d91582 0x1ae433089910f7a 0x369e46188ed0d7a)))) (q (q (q (w 0x364260fc25d183d 0x23843bc8da70f46 0x6442d04d9190d2 0x2a2d0c91d09ce) (w 0x168a51ac419146a 0x1d7447e84e7001e 0x3736030891d1b4f 0x154c46c806717be)) (q (w 0x1fe4418844b1582 0x1ae433089910f7a 0x36442ae88ed11c2 0x12bc3f988691342) (w 0x19a2257c5ed0ce2 0x26866d287f38c62 0x2faa6c8c7491b79 0x14ec48a4beb8546))) (q (q (w 0x22743648d889b4b 0x18446d58647139e 0x20845d28bdf0bae 0x16e422588771b36) (w 0x2bfa6c4cc1109f2 0xc9257fc811064e 0x18f42ef80370976 0x30446d5c6b702e2)) (q (w 0x3436c4dcf8b72 0x107c3a38dbd157a 0x175c48e89d90dd2 0x2b044ae81cf1482) (w 0x3342006c5b91b76 0x30444ae89a11532 0x373c35d864712f2 0x36f629e85991582))))) (q (q (q (q (w 0x374601c80370bc5 0x16e46e88dbd1b11 0x191c4d088aa9b13 0x22144648ad10f3e) (w 0x17bc3388aff1b12 0x2b462dc8dd112ba 0x362641085b91b55 0x36ae2bd852f1b85)) (q (w 0x227442585351229 0x36246d5832d0662 0x16642dc857b0a7a 0x1ba29acc1109f2) (w 0x25746684d89846e 0xc6c56085b91ba2 0x166429e8dcf12f2 0x7b41054dbd9822))) (q (q (w 0x375604c80951ba7 0xcc440c8da51011 0x369627c8dd5065a 0x36aa29acdbd0a69) (w 0x19ac1794dab8b72 0x291c1ac823703ba 0xeb46a4839306ae 0x7ac330863c8cd7)) (q (w 0x375e3238a2a9b7b 0xcb46d54dd99342 0x14d46ec88ab0cd6 0x12bc56885551b4a) (w 0x14d62f685b90af6 0x23f4568c70d1239 0x33426d2c57f0b02 0x20a2668cdcf12f2)))) (q (q (q (w 0x36ae04d80970b4a 0x16046df8d910de9 0x16e46e8895d0afe 0x14f46688d919b7a) (w 0x16e46e8895d0896 0x1692668cac11b7a 0x1d6427386ab029a 0x160447e8489123a)) (q (w 0x334445f8ddb8afe 0x16e46e8895d0896 0x36ac5608bdf1b7a 0x94c0f6820699a3) (w 0x237c6c887d3039a 0x19c4668883d1192 0x139c2d24cd18896 0x377e3ac814d1bbb))) (q (q (w 0x14d42f6831b19a1 0xaac0b383da8a6b 0x24744bc872f11fa 0x1c343568dcf0dda) (w 0x1aea0b3cc1117be 0x26843238cd19b9e 0x14f40b38de190be 0x20343ea87990ce2)) (q (w 0xc5c6f04de38b32 0x378c2cc880d0a7a 0x30443148dda9bc3 0x37844328bdf0d4e) (w 0x1e643ea880d10de 0x17b422586710a6a 0x36ec48e4535895e 0x2b343bd869f1bc3)))))) (q (q (q (q (q (w 0x1da26f1c3250cc6 0x24ac2c3869f1bc2 0x1aec4bc8de300f2 0xf3c38686ad1b0e) (w 0x20b42f786710a7a 0x166446087b90fea 0xeb40cf8a208ed3 0x199433386bb185e)) (q (w 0x1b244d086470d0a 0x228c19687689bc3 0x377c56c47699bc2 0x378e3fa882d0912) (w 0x145c287814f13dd 0x81a6f2c1c70ba2 0x2bac35d82770502 0x378c6f2831b04ef))) (q (q (w 0x160435586270c52 0x1da446b86a70afe 0x1ee443388c111ce 0x19c429a882d0fea) (w 0x14d625785ed0896 0x16e46e8895d0e59 0x328c3b1472d9b7a 0xeb41d8888f0ed3)) (q (w 0x378c4bc872c9bc7 0x2282396c44b1b22 0x36443968de58f46 0x378a396c5570896) (w 0x37444ae8be31b8a 0x14426c8c7d30b72 0x140c36f80470186 0x15fc2c087910912)))) (q (q (q (w 0x83420f8d911bca 0x1f4c0e6825312b6 0x112c396805b00be 0x16e46e8895d0aae) (w 0x94e2ab8dab1b7a 0x178c35b820107b5 0x64421484010bbe 0x18ac48e8c091286)) (q (w 0x23f43af873d12ba 0x36f42dc8dd10afe 0x124c604472d8b02 0x1e460c98c050b4a) (w 0x1e4442585331b85 0x364645f85b90af6 0xeb41d887691115 0x371c6c8872c9b8b))) (q (q (w 0x17bc22586711b8a 0x364645f88210d4a 0x36446e2c7a31139 0x94e18d855704a6) (w 0x247439482ab1785 0x1aec33088fd0912 0xec43b4885c9b23 0x4dc5944de7875a)) (q (w 0x2f8400f868b06ba 0x18b43b18237072e 0x1e440688b029bd3 0x36446df805d0006) (w 0x16042bf88fd0dfe 0x2eec5f185d49bd7 0x198418b85b91bd6 0x1e8c42f8de714ca))))) (q (q (q (q (w 0x21946f4885d0002 0x1e643ea880d10c2 0x94e2ab867104a6 0x1b8455e8aa51239) (w 0x71c10580470dbe 0x2bac1418bc30656 0x16043bf86bb053e 0xeb43b48d62853f)) (q (w 0x1a2c65c835c8657 0x1d8c11b8397003e 0x7345754cb98c5a 0xcac532829f0efe) (w 0x1fd441685ef079e 0x228a14fc5810f72 0x32e4448829f0f46 0x219c46088d70636))) (q (q (w 0x19c429a855704a6 0x94e25785ed0896 0x221214fcbdf1b91 0xa7c29ac66b0f3e) (w 0x25742f789910d7a 0xf3c6de85b91ba2 0x2bae2aa86710f3f 0x2bac56085351b8d)) (q (w 0x25742aa85ef0ce2 0x2bae1e785b91ba2 0x8dc09c89170fa1 0x13640378aed171e) (w 0xedc47e891d0286 0x264435e8647075a 0x222c5ef8ac10d72 0x25742aa8aeb1192)))) (q (q (q (w 0x2b7c6de85b91ba2 0xd5c0988d8895d7 0xe4c6e4c359171f 0x343fd88731bcf) (w 0x16e46e885550896 0x22ac35e83ad1322 0x37a635c86471342 0x22746f6c9ab1341)) (q (w 0x94c6ea8aeb1bd2 0x14d2575c4af0bda 0x17bc35e879f1582 0xf3c2dc8dd112ba) (w 0xf0c62583f88a6b 0x242a3cfc6670572 0x2baa5c7cca5171e 0xa243054aeb8636))) (q (q (w 0x13d4161c2c30d2e 0x191c036862f08fe 0x1b3433886b90a6a 0x1d642d04535879e) (w 0x1af41db88fd0912 0x22fc3568bdf1322 0x36f46a185351192 0x112c338895d1ba2)) (q (w 0x16e412984af0bda 0x346e5453595d6 0x197c45588a117be 0x16e44ae8dd10d72) (w 0x37a65ab8aba8b43 0x21ec5c78def911e 0x2f7c560800d1b96 0xeb42dc8dd112ba))))))))) (q (q (q (q (q (q (q (q (w 0x2e3c685400d8d7a 0x5942cf4df1875a 0x256c24b841f1b62 0x37c44428ce31446) (w 0x17bc338800d11be 0x198432f86bd095e 0x16e44ae8dd10d72 0x94c57585350b42)) (q (w 0x3312006c5ed0896 0x191c257800d00d6 0x139a006c2530d72 0x2aec35e41658eb2) (w 0x26446e645359322 0x2f7c0338ac11b7a 0x1fa446487ad117e 0x17b42258671001a))) (q (q (w 0x2bac6a18aeb04a6 0xa7c35e400d84a6 0x1ae432f86610d5a 0x168640687d50f32) (w 0x16862d08ded10bd 0x30444c886291b99 0x21940338bdf0d4e 0x1f54406886f0b42)) (q (w 0x112c338800d0f32 0x3612984af0bda 0x11c06281c70419 0x167c506824507a2) (w 0x122436f832d0ec6 0x3724651877087a3 0xedc1e88de28b43 0xf4635e89910896)))) (q (q (q (w 0x139c21384950ba5 0x167400784890eb2 0x19c46f287718b3e 0xf42575c9910b72) (w 0x19844ae8dd11a86 0x2baa1e8c5b90d72 0x16e435c86611ba2 0xf4622583d11a86)) (q (w 0x222c35e83ad0b41 0x153c1ae4aeb95be 0xf445758dc4998b 0x12c42ef43d18ac2) (w 0xddc24b8ae28963 0xcb4172831f12b6 0xf42575c5b9174a 0x19843b843d18aae))) (q (q (w 0x1f542dc86b91322 0x2ca26d8c865101a 0x36c44304b298022 0x112c338855707a2) (w 0x94c25785ed001a 0xeb450a8dc8801b 0xf4656f88910d7a 0x36c631482851b99)) (q (w 0x1ae435e81250c4e 0x378446b80670d4e 0x112c33883d11146 0x239c3dc87f5105a) (w 0x1af40928db087a3 0x235c03386a70d72 0x239c1e8848d0aaa 0x1fd4416844b0ce2))))) (q (q (q (q (w 0x94c0068db70f72 0x182a006c4af0bda 0x94e6418237198a 0x8dc30443d18726) (w 0x3435d86471906 0x36c61d98cc5895e 0x223a6dbc3ad1b91 0x37165ef89711b4a)) (q (w 0x237c42c87910e59 0x16e46e8895d1b8a 0xf6a396c32d1b7a 0x1cb26e2c0970132) (w 0x142c2f7844b11ee 0x33bc4e788708e5b 0x371c6e2872d169a 0x19c46d883b3065a))) (q (q (w 0x17b4257800d0aa6 0x2f7c6ed472d8016 0x22ac45088191582 0x154c22586710e5a) (w 0x37444ae85ed001a 0x94a396cdbd0b72 0x36dc35d4253992a 0x36c664a82530c8e)) (q (w 0x247447e816d0069 0x247201ac88f06e6 0x160447e84891bbe 0x213c19880349b8f) (w 0x112c5ef86ab1b8e 0xcc46e1403592f2 0x23dc2bd88590a56 0x370c6d580349b87)))) (q (q (q (w 0x257447b8c83048a 0xd66de85b91ba2 0x223c5608a41157d 0x2d346778aff10e2) (w 0x37444ae86bb006a 0x1cb46d88b430b72 0x12bc00685530ce2 0xd600585b90bda)) (q (w 0x2f7c3568c111b49 0x1f543cc885f0e5b 0xbe43514abf901a 0x1aec2ef8aad1687) (w 0x112c12986470c7a 0x9140374db18b72 0x21745ab891d0fce 0x23f437a87491b62))) (q (q (w 0x1f543cc8bdf1822 0x14ac2c0857f101a 0xd44378865157e 0x17b4257800d0aa6) (w 0x18c464140358016 0x12bc0068035157f 0xed45ef8da4806b 0x1ee43fa882d198a)) (q (w 0x228c356855311ae 0x342ad803511ce 0x33144b88890998b 0x156c01a88e71146) (w 0x4dc5be4cc5801a 0x199c35d8c2f075a 0x156c12986470cca 0x1aec1418a7c84a7)))))) (q (q (q (q (q (w 0x1a9c3138ad91576 0x21440378331048a 0x2d345ab88f70fce 0x2c66282531122) (w 0x239c3dc87f5105a 0x14ac46b85810afe 0x156c01a88670aa6 0x2afc2f684af001a)) (q (w 0x2a2201ac4af001a 0x94e64186ab046e 0x2b7c4478a0d1089 0x20646f488869513) (w 0x379c5ef8ac11512 0x264435e83ad0cd6 0x23dc2dc895d1ba2 0x2f7c5608ad08cd7))) (q (q (w 0x1e3c3eb80d29513 0x18ac1b0805b0546 0x2bac24b82cd1b92 0x22146718ba512b6) (w 0x1d7c54488df1132 0x17bc1db88fd0dfe 0x1f5e35e83ad0b72 0x29045ef8b371b99)) (q (w 0x1f5c45088731156 0x19844ae8aff1ba2 0x2d3454c86b90cbe 0x16e4285844b0cd6) (w 0x1f5e520891e8cd7 0x210447b89cf10b5 0x21bc432885f141a 0x2964447466b8cd6)))) (q (q (q (w 0x28361d68b8f11ef 0x2f7c4c880671b99 0x28346a18a899582 0xeb45c78d0b0d7a) (w 0x25746e88dbd0d7a 0x2c335844b0b72 0x2a6664a8dc8941b 0x156c54c4ad1911e)) (q (w 0x2e3e023820c95d7 0x16e46e8895d1511 0x2b445758cef1b7a 0x112c57f86bd075a) (w 0x2d34338855b0cd6 0xd40058553141a 0x17b4257800d0ab6 0x914641466b8ce2))) (q (q (w 0x2f7c60889911b9a 0x1f543cc844b00ce 0xeb457547d5901a 0x1f544324a0d8d7a) (w 0xd42a9866b10de 0x19ae33885ed001a 0xeb46f38b2f1121 0x1fd441680670d7a)) (q (w 0x1f5647388d70f72 0x94e35e83ad04a5 0x239c3ea8b4d1122 0x342ad85530cd6) (w 0x3455f8035095e 0x36006855d095e 0x2e5a01ac4851701 0x2f841ae87930a9e))))) (q (q (q (q (w 0xe4c3348237122e 0x19ae4b88896895f 0x50c2bc47d5895e 0x1f1433088fd123a) (w 0x379c53688391002 0x16046dd866b14db 0x16e43ea88dd0afe 0x1f564798ac1118e)) (q (w 0x2a265cb81390f25 0x11fc01a85510cd6 0x23cc005857b0faa 0x12be2aa84ae8fab) (w 0x13d44d586cd0585 0x281c6f3806d08fe 0x2b7c44b42c3895e 0x21b445487d50586))) (q (q (w 0x13bc22289a48587 0xf1453744af8cca 0x269600f87d58786 0x4dc11e801f0029) (w 0x242c1ab847f1512 0x26961c489a51bce 0x2afe47e8b571239 0x1f142bf85811b7a)) (q (w 0x225c6dd88391002 0x376446e8ac1134a 0x231c2f685b90586 0x34472886d11e6) (w 0x1f146f486bc95a3 0x16e46dd88391002 0x225c56889911582 0x17b446382c3134a)))) (q (q (q (w 0x3447988e510da 0xf443238a2c8587 0x199c0fd43d18ab6 0x8d40ec8aed037e) (w 0x147c64180db1ad6 0x29642bd852b006a 0x17b416183d1112e 0x3400588e510da)) (q (w 0xde451f88a883f7 0x220c0e788f30587 0x77e3ea81de86f3 0x67c1b789b71a6d) (w 0x199c0ef8a6f112e 0x1b244d086690cca 0x23cc436855506f2 0x22a20efc57b1106))) (q (q (w 0x268644183d1939e 0x2e5c523847f1929 0x26843ea8b250f26 0x2d3444b8035095e) (w 0x23cc005857b03be 0x22a44e788f283bf 0x269600689a19106 0x155464a8db70d79)) (q (w 0x26dc1dc8896936f 0x77c4d289b78d7a 0x26960fd85ed001a 0x18448e86611b4d) (w 0x290451fc9910d72 0x165411e801095a3 0x4e4592896f06be 0x2bae01a879306bf))))))) (q (q (q (q (q (q (w 0x23746dd8ac115a1 0x19c446381df134a 0x20043e285ed0896 0x23942dc886d1072) (w 0x340fd888311e6 0xb0e161888283bf 0x32543ea8a4715d5 0x2d3444b84af0586)) (q (w 0x23cc005857b0aa6 0xde443642c38ab6 0x28321bcc00d03f6 0x220c0e781df0586) (w 0x17b400681fb10da 0x26dc5a644af86f2 0xb0c1bc84af112e 0x7ec44181cf03be))) (q (q (w 0x77e006886d0bda 0x23940fdcac511d5 0x77e00681df10da 0x2bb41ae81371231) (w 0x8dc5f08793148e 0x225a161c763072e 0x21b445482c3075e 0x77c3d1800b006a)) (q (w 0x77e00685ed11ca 0xb0e32c8a2d10d9 0x3447281df11d6 0xde652288f283bf) (w 0x1d8a006c00d03be 0x3600681df0c72 0xaf411b81db04dd 0x12be33481df8722)))) (q (q (q (w 0x7040ea89450f0d 0x28543eac26f17c2 0x22744e78876934b 0x1162506c9a5136f) (w 0x2764568c045092a 0x1d043e38bcd0dbe 0x143c1b086a1157a 0x10943ea83230392)) (q (w 0x23244558885128a 0x1f24402883d1176 0x2836506824503fe 0x2bae64a87d50191) (w 0x283611b89171419 0x2bb40df864718b1 0x2bac5064aff83aa 0x155411b82bd122e))) (q (q (w 0x179c25786690b72 0x1a744d24a0d801a 0x269611b89170a1e 0x2692575cd870d75) (w 0x22cc4738425057a 0x179c50686691182 0x317c03749a5801a 0x1d8439687ce941b)) (q (w 0x4e409b85f3186a 0x316623f860c8f9f 0x13ec6894c5f941a 0x1542302c4830c0a) (w 0x1bc3028cc58262 0x1a5c33287ce8c0b 0x181423f84a30aa2 0x37444ae857b04be))))) (q (q (q (q (w 0x1b3400685e70b72 0x317c11e823f134a 0x182a302c9a504be 0xd5c23f83ad142e) (w 0x1e9c03747cf941a 0x340c4a24a0d8712 0x26643c3803b007e 0x1f3c11f8a0d08fe)) (q (w 0x181419980c90712 0x179c2bd89a504be 0xbd2302c5b9001a 0x1f3e037839302ba) (w 0x1f3c4ccc06b198d 0x18143428213042e 0x85e00689a504be 0x121400f8a130329))) (q (q (w 0x85e2bd82170c0b 0x57e098815f06b9 0x57e0af8c590af1 0x1a165928c530021) (w 0x1a143e580850839 0x57409885510906 0x2cdc0e480c48f9f 0x15fc2c089451822)) (q (w 0x1efc3c387610f96 0x154409c87850fa2 0x8f43e7857908fe 0x15ec302815f047e) (w 0x85c2dc8dd112ba 0x31600685e7134a 0x57e17182f310f9 0xd8405f80770382)))) (q (q (q (w 0x1094355850f0a2e 0x31445988c111ce 0x35f2062c00d0bce 0x16045ef82179482) (w 0x1ce43b087cb0afe 0x1f3e3df87850062 0x1a1406b81fd1aa9 0x120c36684fb161e)) (q (w 0x2f842a8838b04d2 0x18143e78139164a 0xaf411b806d048a 0x2bfc2bd8c8303be) (w 0x1df227dcc83046e 0xd8452b8be103aa 0x1b44e786ab1146 0x77c27d88e710fa))) (q (q (w 0x3142a98c83046e 0x15ec302800d0bce 0x11fc0ae806e818b 0x1a1623f8b9689f7) (w 0x239c45d881b1191 0x18c46418a450f9f 0x342f380c50c22 0x8641998c2c818b)) (q (w 0x22401d803f12e2 0xbca01fc76d010a 0x25c444d49a58172 0x373c4bc4a0d9112) (w 0x30442128b71064a 0x283650685b91ba2 0x28365068d3f1115 0x285e364819f12d1)))))) (q (q (q (q (q (w 0x224452bc9711145 0x58450b8a0d15ff 0x15442418011141b 0x8d4118803f134a) (w 0x15ec29e8a1504de 0x26960ed8599057a 0x19841a8816d0649 0x6c431e86b7097e)) (q (w 0x143c350871b035e 0x22642dc8425128a 0x20f447388bb1192 0x5250bc7c9100a) (w 0x9bc118801f141a 0x76c15e8a15134a 0x9142cc82d9142e 0x340ff85e7018a))) (q (q (w 0x2f743b649a58a7a 0xce40d383fc941b 0x16cc5bc8cf497bb 0x16b42934b79833e) (w 0x191c4dd844919ea 0x1aec6ac83cd1a56 0xfe41fe83ad042a 0x1aac1b0857b0bce)) (q (w 0x16b615e8d2d0d92 0x283433286670025 0x67c2d98b7919ea 0x16b669682bd0b5a) (w 0x3e41fc819f0029 0x16b4242813b003e 0x34b435586c906c2 0x11622d6c2bd0af6)))) (q (q (q (w 0x33456849bb808a 0x1dcc36f85170c56 0x140436c8abd0e82 0x251428781c90a06) (w 0x232444285b9084a 0x1f2440288e71176 0x19c44d285ad0ee7 0x17bc00685e703fe)) (q (w 0x9ba2d6c245018a 0xfa0eac1d5046a 0x76c50a81d5010e 0x16b62d6825e807f) (w 0x33e4323898b15fd 0x2742a888070876 0xfc242813b082e 0xaf4034800b142a))) (q (q (w 0x76c50a8a390aa6 0x205410b8890807f 0x21ea09dc8710fba 0x4ea4d2c88f1486) (w 0x1f646be413b8f42 0xdcc43e88110f3a 0x15fc2c0813b1486 0x1aac3538627134a)) (q (w 0x914006803f0277 0x15ec06285ad0aa6 0x2bb43238d5c807f 0x105c51d88068fb3) (w 0xd8459949a5890a 0xbcc4558d491942 0x1f643e580db1a36 0x1b40ed8cbb10b2))))) (q (q (q (q (w 0x106c549891c941b 0x277c2ee86f111fa 0xc4417f8aab0cc2 0x20143e48d0b1212) (w 0x29444c82c9107a 0x283444287d90f96 0x16e42bf8581134a 0xfc47388bb11be)) (q (w 0x342f385ad0aa6 0x1a4122800b018a 0xbd45bc80e6807f 0xccc364896917ba) (w 0x1f6636489688b5b 0x322a09ac6670269 0x10943968517029e 0x1f7440a8891141b))) (q (q (w 0x2224445888f0f42 0x2af42874a398c4e 0x1efc21289d9035a 0x1ed445f88290fe2) (w 0x1ce46be47bf9162 0x1fc63be80310ec2 0x75c69981d719a9 0x1efc2bf85810fe2)) (q (w 0xdcc313825906c2 0xfc33486a71472 0x1aac00685e705b2 0x6c65a47bf818a) (w 0x34cc10a82ee8fe3 0x354423f806f02ba 0x1fc43df86ab06c2 0x85600680c5007e)))) (q (q (q (w 0x4d600f81350025 0x1aac35382590275 0x31401f82150cd2 0x14f42cc8a168277) (w 0x239c2dc894504ae 0x2c7a10ac8c91176 0xd441a686eb0292 0x6c431e86b70cc2)) (q (w 0x1a84281871b035e 0x15fc2c0850f0f7f 0x1f2429e821511be 0x109444c883d100a) (w 0x16e44a287cf04ae 0x85646488bb11ce 0x95c10a82d90ee5 0x23242dc89450f9e))) (q (q (w 0x320c09d88e71176 0x342f381ff0ce2 0xfe01f80c50bde 0x179c64186a70f9d) (w 0xfc3188611001a 0x322c1848166807f 0x145c05f814f05ea 0x22d44618627084a)) (q (w 0x20c43fc87bd11c2 0xb644e886a70d56 0x10941718516818b 0x22d4461887f128a) (w 0xc9209dc9d10d56 0xa0425d816782e2 0xb8e0ed8cd4842b 0xa040d78b1116fd)))))))) (q (q (q (q (q (q (q (w 0xccc2128c1a8fe3 0x285441788b51186 0x2744461482f93a2 0x12ec5888b1a942f) (w 0x200c4fe8823035e 0x232444c8945084a 0x20f447388ed1176 0x31251cc7c9100a)) (q (w 0x22d41b089450382 0xd0c29e89d10d56 0x274446c40c58b32 0x22d450686aa9477) (w 0x267441887f911c2 0x31451d89d10d4e 0x285c6dd834305b2 0x10943f840c58276))) (q (q (w 0x200c4fe8823128a 0x239c47688bb1192 0x3143e48805107a 0x342f381ff0ce2) (w 0x20ba062c03f0ef2 0x1de445a89450382 0x1de409d89d1142e 0x342f380c51472)) (q (w 0x1e6a062c03f0ef2 0x2f7c4bc8d9102de 0x23846c588a510a6 0x274441887f90f7a) (w 0x35a405f80e10612 0x7fc0ed8d1f172a 0x1f5a3cdc06d048a 0x154c51d857f0b02)))) (q (q (q (w 0x238443f8bdf1822 0x91441887f90f7a 0x320c4e886710f36 0x15fc2c08abe8f37) (w 0x2f7c60885531476 0x1fe43de88e11126 0x27444498b391062 0xdbc449479b8f36)) (q (w 0xe446a747d790fe 0xfc3cd800c8fe3 0x9242ea40c5818a 0x17fc1dc8b8d0c36) (w 0x2dfc21e87250e9e 0x27f441182810976 0x22ec688879b9006 0x31441e88e711da))) (q (q (w 0x1de400685e70a7a 0x16b4454403f807e 0x1542062ca1512e2 0x1604536847f1512) (w 0x181425788dd0afe 0x7543c944af8af6 0x1aea2d6c23717c2 0x2d5c6f489d9056a)) (q (w 0x77a15ac57f0b02 0x18a425741df8c62 0x23942dc8dbb1036 0xfc45c88c711e6) (w 0x2394624800d0bce 0x231c00685e71172 0x33c4f744af807e 0xf423c9c5170a1e))))) (q (q (q (q (w 0x1eaa1e8c5ad0716 0x16e459b87ab884a 0x12bc44185b91b76 0x239441c88010f8a) (w 0x23cc00685e71172 0x225a257c03f118e 0x76c15e8069018a 0x12bc479825f001a)) (q (w 0x18a415a40c5807e 0x20be2dc8dbb1036 0x20bc46e80c50cd1 0x23cc46384af112e) (w 0x20e447285e71172 0xfc00687c51002 0x1f1441788dd0fe6 0x22e447288391002))) (q (q (w 0x231c479800d0bce 0x350401f84af112e 0x31601f88f3095e 0xad2257c1df1905) (w 0x2f7c41c88010f8a 0x2394122855311ba 0x314257889711e6 0x314641803f001a)) (q (w 0xaf430283d0856b 0x23cc2bd8c830c62 0x31415a8d411106 0x31601f88f3001a) (w 0x31415ac9d111d5 0x22c201fc03f11e6 0x26646f340c58ee2 0x1ae435e8647075a)))) (q (q (q (w 0xf4601f800d03be 0xccc1cd86c907e9 0x25c46dd8dca8ee3 0x20743f287a91162) (w 0x32941fa47f3915a 0x20be16083330d92 0x2b7c35e889b075a 0x179c44487f30aaa)) (q (w 0xf4416c803f001a 0xaf43b847f38b72 0x205414f88868ee3 0x37a24ccc7a10fba) (w 0x1f8440c87a517be 0xeb43b8899915be 0x264435c86bd0cc2 0x2aec4cc4771848a))) (q (q (w 0x272c5b88dd10c52 0x10944a2802517be 0x2b7c44e47e18b72 0xeb441787e11116) (w 0x264435c86bd0cc2 0x15543b8806f0286 0xf4401f800d0bce 0x372c6f747718fe6)) (q (w 0x16e44e58629053e 0x37a23f0c6bd17be 0x1f8444589999672 0x30446e886bd1a86) (w 0x26443b88bdf12ba 0xb6401f85b90fe6 0x1554417477187a2 0x235c56486aa8fc3)))))) (q (q (q (q (q (w 0xa146b183bd0fc2 0x2ce435c86bd075a 0x1fd43dc88b31122 0x342f38771105a) (w 0x18aa1dec3d1007e 0x1f843af88df159e 0x1af41d68d491636 0x16e44c8894504ae)) (q (w 0x22ec46487cf1132 0xef4402883d11ce 0x342f3867107a2 0x226a1dec5ef007e) (w 0x1ea459b829f1532 0x21d41d6881d0fca 0x1dc616e851287a3 0x7244ec8abd0d46))) (q (q (w 0x8f462847cf9482 0x33d41ab83f909e2 0x21cc1608c950d92 0x95c308829f0f9e) (w 0x10944a289cb16e2 0xeb44ae8bdf0b72 0x27be4e7889c8fe7 0x191c3f980c9136d)) (q (w 0x1ae435e83d11ba2 0x179c2aa8c111322 0x31445643d18b72 0x1f3c6e5887a818b) (w 0x25144e58257053e 0x26445ef85b9084a 0x2cdc01547f38d7a 0x22fc43b889d00ce)))) (q (q (q (w 0x350c06287f30192 0x30446e889910d7a 0x19c41e88bdf12ba 0x1dca062c5b90bce) (w 0x2324442894503a2 0x16e406283d19176 0x17bc2f381ff0ce2 0x27d434e8b62818b)) (q (w 0x12f425a8a728ee7 0x27640498663096b 0x1ae435e82850ee6 0x239c43e8b371482) (w 0x20b43dc88b31182 0x2ce452085348127 0x2074444887517be 0x21c229ac7a90fca))) (q (q (w 0x1af431487cf1bd2 0x2f7c4e58b711ba2 0x26442128945004a 0x290c43b47cf8b72) (w 0xf4429a87cf1116 0x3142f780930b72 0x7fc33883bd0126 0x17bc01f800d0bce)) (q (w 0x22c43f28a3e8127 0x2cdc52087a9103a 0x12bc43a855317be 0x22cc049803f0ce2) (w 0x31600685e71176 0x35b43f08b3b1161 0x1f943d486bd075a 0xef62f38889103a))))) (q (q (q (q (w 0xef443a8a431111 0x342f388bb018a 0x154c04940c5807e 0x24c01f8252877b) (w 0xf462af89a484a7 0x25943e581390561 0x1ae435e8647075a 0x239c2dc8a3507a2)) (q (w 0x94e049803f04a6 0x350c5ef84391bdd 0x26446858c83048a 0xa142dc895d1ba2) (w 0x235a158c6b90d7a 0x1fd43dc88e70872 0x1ae435e82850562 0xfc06280931a86))) (q (q (w 0x2292049c3bd04a6 0xa7c09d83530fc2 0x22d4461881b0c52 0xeb441887f90f7a) (w 0x1af44c886590cc2 0x1ae2062c7790d72 0x31428c413b9a22 0x95435440c58276)) (q (w 0x1222129c6290baa 0x23641298b550782 0x20c43fc87bd116a 0x1af44c886590cc2) (w 0x154c09d87790d72 0x8a423b85fc8563 0x196c0e487230e9a 0x36cc20d8b550cba)))) (q (q (q (w 0x1ffc12989eb0d72 0x185c2ea806713ea 0x1ee445988e111ae 0x14f4158882d0fea) (w 0x154c09d83430ef2 0xfc00685e7018a 0xee469d40c58126 0x24c06286b90d7a)) (q (w 0x2f843e8403f807e 0xaf411b81d50faa 0x18b43028763072e 0x2a9c18b8dea8127) (w 0x7fc33882d9074a 0x198435b8245103a 0x175c24b862a818b 0x26240d78c130277))) (q (q (w 0xb243518aad1612 0x1d2c3bb80c510ea 0x19c433086dd11fa 0x16e46e8895d0d4a) (w 0x9142c0857f103a 0x22b444487631212 0x16e404985ef1162 0xd8462d40c58af6)) (q (w 0x704350834f06a2 0x10944a2816d0a1e 0x223c41488bf064a 0x116408180d08563) (w 0x17426e8c050392 0x145c31585031612 0x10944a289cb0a1e 0xd4e2dc8dd112ba))))))) (q (q (w 0xcdc6c887911095 0x1e8c176889d0612 0x7fc33889c703b6 0xef63b182450ac2) (w 0x174c22984dd0c55 0x1a8c284841b087a 0x2941de88770592 0x1ddc1a9888b0fa2)) (q (w 0x1bac36e88fd0e06 0x257435286710a7a 0x1d8c12285b91ba2 0x2bb415885811682) (w 0x191c35b84bf0cc2 0x374431685ef0a7a 0xac63b182bd0b72 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123156577083445),(4,15089733908562725355524),(5,129758010237125),(6,132506789306536),(7,270367),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1085497268340744399),(20,6577365011),(21,12961514582984054673821333534338498564),(22,831929559864841930209755471897),(23,3800358079344857653273),(24,106663500726279),(25,1947304454500553425822304321011718),(26,1058466322445795523),(29,106663500726409),(30,106663500767378),(31,138554640244955),(32,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,15906349228),(50,46732801286169),(51,68725987065885),(55,13691617436),(59,46734814511125),(62,14942214005766452543494),(63,508966136890007593),(64,62128984006692),(65,46734747705364),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,30789681274905),(73,42041724009311366460901188060210077794),(78,1157557611157856458),(79,1153060609002537121),(80,1080961229026328744),(81,1067476271016558792),(89,10404224894390134603803),(90,1724210337932664095240080878256132),(93,106663500800151),(98,2821372338866451790297986450230818635374125128),(100,954869236425367636),(104,10182836931263069331474),(105,10182981046451145187346),(114,878300893853974677),(115,954848893111279762),(116,4381525416582647063610353536655496),(120,1252017190694215698),(121,105565599031354),(124,129758144315567),(125,86871620378770),(128,4899495972),(131,4464440851152175808532),(146,794703),(154,8892393622247377756318),(157,901257829432726516781994573860),(162,193137990638882247014594314246),(168,981873240057274514),(170,1071985916682657962),(172,123156108132504),(175,56825564720532571981914133),(177,8892402629997261094961),(178,14315177848892333588552),(179,237713202851774108899888726022),(180,1270064574820999191),(186,554662426678488025538321612936),(188,9298239990322901139614),(198,3136239257294674796552),(202,67103463590368790980288686),(203,10625756950164884652056),(204,10625756967207516225564),(212,9334926305739763105938),(213,54431530385428),(219,3800470661087526985763),(226,2271823013599736708748040867020806),(233,10773132750418941878306),(234,71335294173751263377039523),(238,94569275629730),(239,8892389092256921264297),(240,98967590576290),(250,10847144907794861588519),(252,11275657378),(253,128650914357289),(254,11678310562),(258,131952670105653),(260,4464440851153048338457),(264,8633923006041897058458),(266,237713202851742583702027370502),(267,20771276715470104310820699412910620676),(278,49515893021059882311932294552961187875),(285,8670897547437199876254),(294,562984042241605677),(297,8389410861),(303,138553499222189),(313,139104127639708),(315,30789480030244),(323,1080970574069645437),(329,7084364968206871494804),(335,2535494338749956387997075355254788),(336,18776927656597554358921924727409786884),(340,11215908654132681343016),(341,11216124826914795126824),(342,11216124835161333678124),(343,11216124835161333661736),(344,23112682199993973066121103187529542314727893098569),(346,15704498296),(353,92367030673511),(354,1080987069898670284),(362,53881573171235),(363,14462675240287337824262),(369,64080005230593712703373458),(387,3959734294),(399,292763116193030185),(402,237713202851774099552966148102),(405,9335110967618874163263),(413,7859177769894965215396),(416,106663500767381),(419,139103993340097),(421,1080992568462663776),(425,534984366271775571828079940298935676510252),(426,8707723493685574607012),(431,9298217479471321538707),(440,37783101236977822825758724),(444,16913375352),(457,112162871140533),(466,1153060609002479789),(468,1135012671898730661),(469,1135019818724311220),(471,56629211389993),(483,12886466746),(484,131957302050973),(495,72846562344924367744917689),(499,77379554431527874224160944),(503,65289410679062857581273236),(515,45084607799346),(519,14352066847730554765318),(526,62266099906761065011060857),(532,11953868503918762827842),(537,66527366176809),(538,128107333345477),(539,77380144655277889911382176),(544,1468216364308684866),(548,113263121064130),(550,8389533799),(554,30789882634260),(557,12483084382),(560,16108044382),(561,8892344075503913148569),(564,8560212598639050645640),(568,128655746875502),(580,14351918195407746891782),(591,1067481766225600674),(594,9445818464106941358256),(600,495452590436917327),(602,61028600242249),(611,119860459299015),(614,8560293671679284551816),(615,8855500134098818072771),(616,9445818463006825767088),(620,132507057873052),(624,508967237542584389),(626,12396644407632502292552),(627,12396716465226540220488),(628,131953878491230),(637,1058466322579816597),(638,14228693186),(644,14757800629119163580434),(646,3136320322089578283044),(653,554663031731783739946193559688),(676,6107414559),(678,7527140881267734954138),(720,9335110967619680190651),(723,53881573171253),(726,39216992784188253439277847416856191096),(739,58829979541554),(741,85232627959588627222331413),(761,8265069193209423577184),(762,131956428628064),(763,90069069184355891866329122),(767,817073675336435017756311044138),(768,12818718823),(770,72846488553452171605598395),(775,130857655943341),(778,8389533803),(785,8389533773),(786,68727060471853),(795,77380587593332631719747760),(797,138554573168874),(798,7382818854),(799,4027015194),(800,8855504637149427892396),(820,15101288620),(821,102262970974273),(827,101553901355202757373001760),(834,8707921669113622519971),(837,1062978717293699247),(854,8389140525),(864,58829979639870),(872,14351864145614343290884),(873,103366643761262),(874,14499438098204019703812),(875,15704399966),(876,14647012050793696116740),(877,14794631044877875544068),(878,15089787958356128956422),(881,3252489),(882,10140227016895845920811819837317568344313110331398),(883,1058450378654703789),(884,14610163604140780027908),(885,14794640053176776130566),(886,14942204997467551956996),(887,15052948534298516406290),(888,255039224581416696507137130500),(889,1062978718233223341),(890,14610172612439680614406),(891,14315105791298295660616),(892,14499546212087229857810),(893,72844901930781155104465056),(895,3219733),(896,3252501),(898,3186967),(900,3252503),(902,8389140509),(903,3219739),(906,15786022664454862723915522857144205316),(908,1053947873505157184),(909,1724210330074572507794143667339268),(910,3219749),(911,1541591888941272553707278082113540),(912,3252519),(914,3219755),(918,309516143240296373425484644356),(921,3219773),(924,106663500726277),(925,29017540363932835590045702),(926,3219781),(927,7584145473),(928,7248453700),(930,6510043167),(932,3252551),(934,3187019),(935,3219787),(937,544967994061987881),(938,3318091),(943,3219821),(944,106663500726289),(945,16980336812),(946,981891382267494490),(947,3187039),(948,1139539913039397051),(950,873800593164091450),(951,77380144799411770624581785),(952,3136315825087020687397),(953,68725181620297),(956,1917027),(958,106663500726374),(959,277330609097560008754959876102),(961,873787398353469464),(962,873797294629208116),(963,900826588974825544),(964,1053948976305422442),(965,14027071585),(966,12080996517),(967,292764765661798420),(968,463924093101023257),(969,1724193003750057850334886584434692),(971,210470662604424519479910858758),(973,272379151208929035988723376144),(975,5192893616666457123424463413010607),(977,139104395944129),(979,103366442524829),(981,1987886613936826252221249971339268),(983,102266259726501),(985,14647124667723489001476),(987,1957947),(989,66524480446500),(991,631459258498280589405553856296831634508014407986920341508),(993,1067456478129332397),(995,3136239257296285614109),(997,1135013769598091388),(998,113262516822174),(1000,954869784503271508),(1001,59380540481577),(1003,8633913994991197044797),(1004,72846082535912671397879968),(1005,1769969080590188548),(1007,828761848514101396),(1009,1071986469458288813),(1011,118761551593629),(1013,5704925251),(1015,131957099831405),(1016,842274297536159913),(1019,139101912703165),(1021,12886425694),(1023,8389484612),(1025,7181492262),(1027,1085498367852232860),(1029,927837191354384408),(1031,62129588052009),(1033,927840490963058740),(1035,35738087784486),(1037,59380540809289),(1039,8892402629444485013660),(1041,7181492286),(1043,139104395894977),(1045,1459212463790161989),(1047,72846082585455016682102953),(1049,524942193923181557990164701330),(1051,16980385964),(1053,123709353328730),(1055,16980287660),(1146,105565196853305),(1147,123157785346142),(1148,828761848581218452),(1149,16108044399),(1150,14462598659850004201478),(1151,794655),(1152,1582191371073917402547305542893572),(1153,4464440855001540362265),(1154,1008922878186094661),(1155,68727060570165),(1156,901179),(1157,869299194237984922),(1158,139104396091548),(1159,2271830445472209030955562512285702),(1160,130307833209004),(1161,1541626551262151142884897198227460),(1162,72846082666532455566549145),(1163,1062978719374139562),(1164,131404525985950),(1165,116555816755284),(1166,14499483139698522718212),(1167,1582216129875072045039775274549252),(1168,9335137974922652352688),(1169,7584178244),(1170,463904850238128169),(1171,869298094726176922),(1172,8264952076524132671509),(1173,61026653847599),(1174,14228717765),(1175,60480320782378),(1176,16118816470942442617270201544165425158),(1177,68726859587658),(1178,62129789820970),(1179,1071985917487964323),(1180,2711877),(1181,12212095882857438904326),(1182,53882177364018),(1183,544971293200793622),(1184,1153060608599883932),(1185,7248601124),(1186,53881774612516),(1187,14228742341),(1188,562982392772861988),(1189,1153060608667033781),(1190,72846562326919315621159088),(1191,116554340130821),(1192,6107602949),(1193,58830784970802),(1194,62129789788217),(1195,98959805005829),(1196,14647174186978827886626),(1197,6912770084),(1198,843781),(1199,495452590436900937),(1200,5),(1201,7584145470),(1202,1071985916682657955),(1203,72846340790327503503016072),(1204,77380144655277889508679840),(1205,6510305342),(1206,138554573144261),(1207,129207314800794),(1208,8389140539),(1209,1139515171880214682),(1210,77380144655278989221634208),(1211,59378191736873),(1212,647230),(1213,122608432963758),(1214,113261375971486),(1215,663631),(1216,6510207008),(1217,534852968530378137405884260450),(1218,1058459725174702275),(1219,7584145446),(1220,6912786470),(1221,7382818886),(1222,7584145478),(1223,62128917176382),(1224,6912983119),(1225,508960089911664648),(1226,8120606725),(1227,1024113),(1228,309508586679016412410730823684),(1229,869297544769216676),(1230,696325),(1231,77380144655278989020307616),(1232,138551351476344),(1233,770113),(1234,596758131408012368989993623650),(1235,901185),(1236,128651249950725),(1237,1957982),(1238,70124486727690471777525896),(1239,76473450290568017609162921),(1240,123156108107928),(1241,5704851492),(1242,1139516820946329748),(1244,68010047216050380687458440),(1245,9740241199025571037208),(1246,2693476858882863341588),(1247,3959881750),(1248,1153060608600088769),(1249,92369178271801),(1250,113261375897751),(1251,139101912670389),(1252,959372835851509917),(1253,59380205264969),(1254,117111142949012),(1255,8389140533),(1256,1024107),(1257,9445602257235134496829),(1258,8892344075503443386521),(1259,46734747541529),(1260,14315015698961427202052),(1261,62129588314185),(1262,7584145425),(1263,265743167897444377),(1264,7181492289),(1265,34088618991638),(1266,508967238280945737),(1267,35737886408742),(1268,6577340475),(1269,8389484604),(1270,7181344845),(1271,954868682508107829),(1272,56631426072617),(1273,53881573171219),(1274,68726054035529),(1275,959370086870974617),(1276,2292152470062705267505270049783812),(1277,1139513522209980564),(1278,7181492294),(1279,7248633892),(1280,53332421386299),(1281,7584178270),(1282,8389484580),(1283,1564766),(1284,131398552535110),(1285,5704925257),(1287,252230719546662932),(1288,7969930299079092404295),(1289,1085497268340482223),(1290,1548413),(1292,94015828377707),(1293,6577340469),(1294,292768064599400474),(1295,7382818851),(1296,9445602264932790042749),(1297,59380540547113),(1298,1080969472074637376),(1299,8781713157803979694253),(1300,62128917299273),(1301,60480052543529),(1302,7382818857),(1303,3136198723250170396697),(1304,7584145502),(1305,118760544583775),(1306,128107803091042),(1307,65289853013548929068187684),(1310,9445818463007429746864),(1312,8389042205),(1313,8389091381),(1314,1941629),(1315,1058450378654703779),(1316,6912786473),(1317,463901551300517910),(1318,9445818464105330507901),(1319,7382769755),(1320,138552693104724),(1321,77378373745326615895974041),(1322,4161003543),(1323,105561505710139),(1324,770107),(1325,7181492318),(1326,9445818463005818880111),(1327,58829375422499),(1328,35738289086502),(1329,7584178212),(1330,7382507579),(1331,6107603017),(1332,1153060609002922172),(1333,6912884786),(1335,113261375897720),(1336,6510305345),(1338,508960089911664710),(1339,66524614664214),(1340,58337681405927365620793497),(1341,5704851476),(1342,34088820342822),(1343,58830785093723),(1344,98967321780281),(1345,1153060608667033787),(1346,6912884789),(1347,14647097636781016793092),(1349,918840439003775129),(1350,884741),(1351,65289632134584929007206536),(1352,77379554359468630784475293),(1354,123709756580034),(1355,7584178238),(1357,7584178235),(1358,65289410679062857581273238),(1359,1252017190694215701),(1360,463904850439503913),(1361,14227890260),(1362,5704925261),(1364,118780098097457755651620868),(1365,18444620622986284244504678298051280902),(1366,1468225710895726663),(1367,981897980142665818),(1368,62129789739085),(1369,14462526603905435041798),(1370,7181320242),(1371,6510329873),(1372,9445872493555956514922),(1373,1582216135013560243774555336785924),(1374,14351949740946371952644),(1376,68726389317673),(1377,486421748863377444),(1378,7181492265),(1379,62129789821002),(1381,62129789821008),(1382,3758506015),(1383,53332622811209),(1385,495452590437032015),(1386,53882177216562),(1387,50033483751449),(1388,30830486434547406045691932),(1389,139104395993275),(1390,6510305339),(1391,6308765755),(1392,7584145467),(1393,2515296122368746694291070814126084),(1394,2693476862731758125081),(1395,3800466178381506019334),(1396,382838407678042141),(1397,12885803110),(1398,1071986469458256035),(1399,1080992566315180096),(1400,131954281144384),(1401,59379332751396),(1402,115708965801159593283899495581450191814660),(1403,544968544220520489),(1404,752701700098635905929279029288),(1405,53332622712861),(1406,5704687635),(1407,105565599539302),(1408,15704457315),(1409,14124629597067598885097520321049706500),(1410,7583785007),(1411,6107603012),(1412,14499523693536048365572),(1413,1053965465556934752),(1414,14124629597067599032680482858759929860),(1415,9445818463005819003055),(1417,1080992565509873716),(1418,131953475838004),(1419,128654940856372),(1420,683372221236001323004608028690),(1421,14462598669197799194630),(1422,1801489334609272867),(1424,15704457327),(1425,1967581912344453783094773048983556),(1426,9298158932676165722259),(1427,10182981046451346538517),(1428,927837192025522216),(1429,131955623321684),(1430,7969822188495894118536),(1431,309514329740724337111914823684),(1432,2251500987497013088345595953938438),(1434,123159329726664),(1435,8389042221),(1436,8389091373),(1438,8389533713),(1439,9777116656828877504516),(1440,794641),(1441,53881573204007),(1442,1342130966160039973),(1443,3578961117264740810777),(1444,13624737989),(1445,60480052076579),(1446,123157383282747),(1447,46734747295763),(1448,2515206977083842388215272709423108),(1449,752701396169895885061033869320),(1451,8389091357),(1452,7584047183),(1453,14315236413278399889412),(1454,7583703087),(1455,7584202769),(1456,52232104517640),(1457,46734747738185),(1458,1070565090953529531326796545373653565565878276),(1459,77380144857966262831554733),(1460,2271830445472209030954462866440196),(1461,752701396169895883961522225160),(1462,51683154108442),(1463,846777897163497635),(1464,13422329873),(1465,481941791085076530),(1466,6912958543),(1467,3578961118364319547421),(1469,30789681405974),(1470,112162938249370),(1471,14462675234789779685392),(1472,111064164892867),(1473,869297544567750809),(1474,2089281327770965555271218149588996),(1475,1927017100693637863179502787624964),(1476,5503361059),(1477,8744810636617775857818),(1478,1342104577746755623),(1479,79791760677940109869613080),(1480,103366643761309),(1481,382851052867067929),(1482,918837140670292132),(1483,1062978718233223331),(1484,131954281152575),(1485,7181082669),(1486,1724175665335251888982071854546948),(1487,1751954682080706564),(1488,57732997009081030029770888),(1489,1004406083547381919),(1490,59380205002793),(1491,8855491096660711178348),(1492,53331682893849),(1493,831929559901744427205965094937),(1494,445903097857089556),(1495,382851051658977300),(1496,68725181661234),(1497,128655344074810),(1498,8855500134099958923459),(1499,3578961118364051087389),(1500,3758506031),(1501,292768064398008357),(1502,292764765661839405),(1503,508967237542551600),(1504,7584096335),(1505,292768064398032925),(1506,846779540793155666),(1507,72845197051658138817970329),(1508,6107602964),(1509,1139515171880214698),(1510,4464494904794943995929),(1511,869299194237984938),(1512,77380144857966264442167465),(1513,1139516821349032106),(1514,1541621604640814286542195166150660),(1515,306275564543836180),(1516,12175256455500821782597),(1517,7584071727),(1518,77379554359467530467483801),(1519,1024077),(1520,986391685037899923),(1521,490928097672495149),(1522,53332622434329),(1523,7822248249101095469207),(1524,62129655504975),(1525,4611978786491785912361),(1526,6912745519),(1527,970564638131973385152243040262),(1528,901167),(1529,925743),(1530,562985691307679776),(1531,50512935650458584662560384324313751572),(1532,13624737991),(1533,117269973957713831009583108),(1534,11073658953),(1535,6308765727),(1536,6510092319),(1537,11216124833512066236456),(1538,59929893904416),(1539,490928097269751840),(1540,7248601156),(1541,959372836119945369),(1542,62129655521359),(1543,7382818863),(1544,843823),(1545,7248076835),(1546,116561924366499),(1547,752701396206807393104721936416),(1548,1071986469458370723),(1550,6936804533557734703141),(1551,11476992165),(1552,4362510374),(1553,959366237774971033),(1554,6913007695),(1555,382838957232504857),(1556,72846562151259686955204774),(1557,3959881766),(1558,927847088032825408),(1559,113261375897702),(1560,70125113957525223174865049),(1561,70125667485961969869537416),(1562,1135020367473262716),(1563,1067459227311104173),(1564,131956429430987),(1565,76171182081805395611517137),(1566,1080969475765805168),(1567,67103463635404787455312028),(1568,16108044350),(1569,837768498012176421),(1570,12483723315),(1571,2271892349728392386031920189931526),(1573,5192893617573520432040601749684385),(1574,1080962875004870708),(1575,18777333304790534197420618382187823108),(1578,633901773564607956040913002689),(1579,77380144655277889710039200),(1582,77380144848943669944123561),(1584,10773362438398252736549),(1585,7181320251),(1586,128654940954676),(1587,72846562340426815028764842),(1588,1827007),(1589,7637866384454172639403),(1590,1153060608600137909),(1591,927843789497942074),(1592,8707921659766498492578),(1593,7382745153),(1594,15101239468),(1595,1139541563380416668),(1596,2367765),(1597,869298094323474580),(1598,869298094323507353),(1599,1067456477927940244),(1600,103915929772194),(1601,14698586284),(1602,9335137999664885350570),(1603,463901551501918253),(1604,255041340828965965948392701956),(1605,2210970833029067331860461986643972),(1606,626463553862685261213461602450),(1607,4362412067),(1608,139102516650171),(1609,139101912670395),(1610,112163139592379),(1611,65893504672012992762839186),(1612,292766965087748138),(1613,1085497818096607445),(1614,139102516650165),(1615,1153060608667197621),(1616,105563317805113),(1617,1139539911093215405),(1618,112163139592373),(1619,77682376290325531360313508),(1620,16107700318),(1621,104466222637213),(1622,837761897788293177),(1623,56826302738952798155849876),(1624,999917878425231510),(1625,1080961229026295973),(1627,58337459986447837458366600),(1628,9335137998014544044134),(1629,117111143178393),(1630,6936804533563641110676),(1631,9335011869184880877721),(1632,108314848895157),(1633,941365035351441603),(1634,999919527357014173),(1636,130857656082637),(1637,20771398409923192490702219710784651268),(1638,1080992565509521460),(1639,427872753006354440),(1640,4058747619760654729232),(1641,7822176154119836434485),(1642,64080005230591513344573586),(1643,15704031268),(1644,64079931439102266050035762),(1645,58830785069118),(1646,15704457278),(1647,954862085169905721),(1648,900818889641361465),(1649,1135006073419169829),(1650,60480321019945),(1651,62129588461609),(1652,1135039063197548668),(1653,128657088340052),(1654,60480321019942),(1656,837756402512601234),(1657,1080966173539754042),(1658,72846562344933714600403120),(1659,129758144225455),(1660,633893007081312119729128022171),(1661,138554573144173),(1662,5111761493605915818486710765117598),(1663,128107333427397),(1664,16913399928),(1666,76473450493255290950525104),(1667,105565196329013),(1668,72543150109230114912059504),(1669,138550948364351),(1670,1013430326172106902),(1671,846776247090618516),(1672,138554169589871),(1674,128655745876030),(1675,138554572800064),(1676,138554169950332),(1678,1062978718233256111),(1679,918837140468826260),(1680,131953878499438),(1681,918840439205175444),(1682,138554573144189),(1683,76473450493255290950525101),(1684,954868686601961556),(1685,13893099706),(1687,1062978717495017630),(1688,1053947878404079679),(1689,12148048029),(1690,128657088217150),(1692,8855392020768249675860),(1693,128655343607866),(1694,544992183921819689),(1696,102266662002808),(1697,15033155601),(1698,71335294173757310892351652),(1699,113262516879511),(1701,756688308402659385),(1702,62129789599789),(1703,846777897163530409),(1705,1071986469458575557),(1707,7158174459200237707329),(1708,71335294196275858717909156),(1709,131957436039327),(1711,131957100331102),(1712,16107651166),(1714,8855491099960051826794),(1715,1080966177231274096),(1717,999917877552496786),(1718,900825491073204287),(1719,131954281005115),(1720,1080969476168458352),(1721,62129319714875),(1722,6641584531752889368628),(1723,1062960574142906404),(1724,1135039060513144978),(1725,1080993668713267402),(1726,2089281330793464594269274963492868),(1727,1053947874310463552),(1728,959372836052836505),(1729,110514274582674),(1730,1058450378587398298),(1731,12885737535),(1732,1058458075168858268),(1733,128655746220095),(1734,128654135648296),(1735,1053934678694412328),(1737,128655746195550),(1738,53880633597987),(1739,105564391546937),(1740,12885884991),(1741,954862088324022309),(1742,1053944575775580218),(1743,138554169589859),(1744,12175278980096028401733),(1745,77378373754336014912389295),(1746,20771155063102444179231957740838502404),(1748,14499519186090680950850),(1749,1835025),(1750,9298167925029462835294),(1751,17780513774477388746491190569148137476),(1754,1139543211573559359),(1756,122060287819799),(1757,68726054101069),(1759,16118816488277834296944699454183751684),(1760,122060286779415),(1762,35738289111057),(1764,8670956115124821655739),(1765,2535541389236641121068690826117124),(1768,6913015815),(1769,463901551166300168),(1770,56628607262737),(1771,131398552535081),(1773,170159794620039183687831321404183922393092),(1774,101553901355193411524165664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d21dec9091115 0x25145b8850f035e 0xa0425d83bd084a 0x1aec2ef863d02e2) (w 0x25742b189a50562 0x15ec2dc80931ba2 0x57a05ac557018a 0x1a8405f834d06c2)) (q (w 0x9fc0e0850f0a2e 0x20b42f786b70efe 0x36d435d40c58fea 0x22443388945018a) (w 0x3162c084251972 0x235c062869d0a1d 0x22cc46084250aae 0x21ea05ac55d016a))) (q (q (w 0x2d2062c88f0592 0x2d62f3862d0016 0x57e1b1832307ad 0x2d601f80b50019) (w 0x18b430283970b59 0x29404242b1857a 0x15440958a6f090a 0xd34091836712de)) (q (w 0x89411882cf06a2 0x76c3d18ca71152 0x225c29e89c7074a 0x2aa42eb41238562) (w 0x220c16483d18d46 0x109440087c50246 0x179c45c855d118e 0x23f438982b1112e)))) (q (q (q (w 0x1adc3308aed0dd6 0x20e4400862d0c8e 0x16042bf85610b72 0x15ec3b1855711ba) (w 0x1d8c15888971212 0x239401f800d0af6 0x2bec01540b5816a 0x350c4478887159e)) (q (w 0x1bfc3af83528057 0x2c6c450889d0247 0x1e8c6b6802b15be 0x1ae435e89910cc2) (w 0x9142f786a50ce2 0x24c2ab8d430ec6 0xae2dc895d1ba2 0x13543238d270655))) (q (q (w 0x235c2ce86b90d7a 0x18b43b185570056 0xfc00685e70aba 0x191c307402b816a) (w 0xac3b1854b0d72 0x1faa015c0b5007e 0x1b743a58441155a 0x200c2bf85810502)) (q (w 0x22c4456882313fa 0x26ea049c81d116a 0x3341e884dd0dc2 0x145c46c887f0f56) (w 0x19643cd40b5884a 0x1a844fd80b50503 0x145c28781c1017e 0x2574212894516e2))))) (q (q (q (q (w 0x208414042b19ba2 0x24c158832b9186 0x2fc68f42b19ba2 0x145c0e0887d06a7) (w 0x27b421289450f56 0x1ee445988e11182 0x21fa1e8c82d0fea 0x1eac28b81c106a6)) (q (w 0x230c5678425128a 0x350c52d88b511b2 0xf444ae8dd10562 0xb643df42b18ef2) (w 0x224c05a857f0b02 0x1a846e8895d11b2 0x25145b8850f0502 0x3744049832b084a))) (q (q (w 0x345418489e68127 0x36d417a81af0f46 0x1c6c05f86a1138e 0x145c28781c110fa) (w 0x27b421289450f56 0x1ee445988e11182 0x2d60ff882d0fea 0x230c44981231635)) (q (w 0x1af44c888b511b2 0x37440498d4314b6 0x7fc338853d016a 0x157412282b10d4a) (w 0x14f42b087630aae 0xfc015877903fe 0x862006c00d0bce 0x39a015c33303b6)))) (q (q (q (w 0x1434351403f802e 0x32541e183f88127 0x13643338a26816b 0x6be00a85f28247) (w 0x329a140c29106b1 0x1d8a148c23303b2 0x18bc34242b1872e 0x2af44f986d08657)) (q (w 0x262425e844086a7 0x3421e8c1e71696 0x2b406944398a06 0xf0c67c835888a7) (w 0x2f8466a4477871e 0x19a41c981db046e 0x2322257c5590aaa 0x19a225ec8c5089a))) (q (q (w 0x4c407344dd83b6 0xeb419b8b2506b2 0x31041c98b951a3e 0x17ac25784dd0aaa) (w 0x35cc44c44af801a 0x35c2286c8f11156 0x12bc006850d089a 0x14364cb88e6895f)) (q (w 0x34257851991c6 0x14d62268c3c895f 0x261c35d82150d71 0x23c441e864f131a) (w 0x166429e8dd10a6a 0x856257800d0b72 0x239c43e89071145 0x34257821511c6)))))) (q (q (q (q (q (w 0x23c4129829e842b 0x2bc43278661106a 0x25742dc86b90d7a 0x8562c48214853f) (w 0x852257ca3111e1 0x264414f42158aa6 0x1ff445388db0e5a 0xa7e22688350f82)) (q (w 0x22ac29ac73f11e1 0x85428c829f0a97 0x8fc0df4215801a 0xc140eb889503c6) (w 0x26e40908341137e 0x14bc19981a70096 0x1240658b3e837f 0x2154667810504a6))) (q (q (w 0x20d422581ff037e 0x33f20dfc16f0f82 0x8ea14fc9370906 0x33c4183896f03c6) (w 0xd040eb829f112a 0x12c4dc812101ea 0x8ee2978333034e 0x8ec14fc31d10a9)) (q (w 0x5840b7800f037e 0x166429e8035064a 0x197c35b87fd106a 0x6fe22685b90c8e) (w 0x2204192816f14ed 0x334432f86b7037e 0x2f7c4748a351822 0x17a42f5853d13a2)))) (q (q (q (w 0x16e42cc82151a02 0x12f422687fd106a 0xbdc31e41bf801a 0xd7c6bc423b8d76) (w 0xd4274835f92ca 0x118435e83ad0c8e 0x6fc2dc8a350d72 0x8620dfc00d0bd2)) (q (w 0x154c0df44e98f1a 0x226426e899a837f 0x23c432783331212 0x29dc0f9816689bb) (w 0x166429e8d0d01d6 0x1374442883d100a 0x26344c3843b0976 0x85468085e90bd6))) (q (q (w 0x59e00681bf11e2 0x12ba26ec1f7196d 0x59e00681bf02ce 0x14620dfc99711c5) (w 0x376a0b3c00d02ce 0x1f0441a8bdf04a6 0x238c2dc88f10ffa 0x32ec6608c0a895f)) (q (w 0x236c60884ae8be7 0x30ec50844af91c6 0x112c2578a35131a 0x12be2dc85330af6) (w 0x14622fec44d11b5 0x12be02585f3095e 0x12243ac8bab13b1 0x16045ef82531822))))) (q (q (q (q (w 0x236c42a85b90afe 0x1f043fe88f111c6 0x107c2204605906a 0x1bd402d8749189e) (w 0x16e450f81f3161a 0x23243f88c828c1f 0x261c484860f1132 0x15fc2c08ab1131a)) (q (w 0x201441e88df10b2 0x7fc327844d0f92 0x143419982d90896 0x12be22584af0c0a) (w 0x20d416c8bdf1b95 0x236c1e787fd0f82 0x28c428c450d91e2 0x353c037450d8a1a))) (q (q (w 0x183e51888e68c0b 0x12bc2864685932e 0x2f7c59b8216895f 0x1f0441a857f0b02) (w 0xd7c44a42178ffa 0x2aec3238035075a 0x1ae423086bd1322 0x2f7c51a8b371482)) (q (w 0x23c43fe87c1106a 0x23c410b88e30b72 0x85e46d888111c6 0x26341afcaad0d45) (w 0x18f40f986f50e92 0x193c2bf8581058e 0x239c46f88850b72 0x112c4cb8805107a)))) (q (q (q (w 0x59c25782170d0a 0x342f585e9042a 0x85616e85d682cf 0x23a210bc1db00dd) (w 0x12be47188a713c2 0x310423883ad1795 0x1d8c4e386b504c2 0x1b3c63688fb0ac2)) (q (w 0x59c2ab8167001a 0x3740d183ee88e3 0x59a286c53b066e 0x353c3b146858aae) (w 0x342f58333073e 0x225a238c16708e2 0x242444b472394ca 0x1e6e4c78dbe8e5b))) (q (q (w 0x1d8c2b182691281 0x340b385570d9e 0xd8c1648c988f53 0x2c5463b8891044a) (w 0x1eae3238af10c9e 0x287c63981f30f35 0x221c445863d0766 0x24243ee8891111e)) (q (w 0x158c4a0479b96be 0x340b385570d9e 0x2c245f7815e8f7f 0xb2404986a30392) (w 0x22542dc83230762 0x238c4538881118a 0x1f3e41a87c10ffa 0x78c4c347ab8f56))))))) (q (q (q (q (q (q (w 0x228c53288908fab 0x8643e787ab0faa 0x1eac3cd47d58096 0x1f541848c4512ae) (w 0xd841cb82650f9e 0x155c12287a90f7e 0x17ac2ae87630ac6 0x11c40b3800d0bd2)) (q (w 0x24244d3888684cb 0x193c51a89828f37 0x19e426a87a98b72 0x17ac02587ab8c9e) (w 0x342f4853b0fab 0x1f3c1b188948fbb 0x17a23e7c8a71102 0x9ca3eac00d0faa))) (q (q (w 0x193c39147e18ac6 0x22a43df82b10e47 0x3413288e511de 0x1d345ec426582ce) (w 0x12cc27285f90eb2 0x248c33c86b90926 0x1d3635085108563 0x12c3dfc5330f55)) (q (w 0x1a1436786b50c22 0x17a413284af02ce 0x23ec575800d0bd6 0x224a3f2c00d04ca) (w 0x1ea453284f31926 0x59c3ee8613114a 0x99425788fb0096 0x17a429d87e50bd6)))) (q (q (q (w 0x184c15847dd801a 0x14f42cc87dd11c2 0x9943bc84af11f6 0xac600685e90896) (w 0x1efc64986131125 0x23ec2578a650ac2 0x14cc3ea47bf8096 0x59c3df88a50c26)) (q (w 0x17ac2f48265095e 0xf623dfc00d0fca 0x19e435c859b1b0e 0x21f447083230c26) (w 0xac43df88a311ae 0x11c425787e506c2 0xac6006826511f6 0x23ac4728d991045))) (q (q (w 0x99615882650b37 0x16942138581121d 0x2fc0c385170b3e 0x72158c11d023e) (w 0x2c158803501ea 0x1d8c462863515da 0x1ff441a844b0aba 0x155c46d83390096)) (q (w 0x14cc330865f0c8e 0xb14262860a8563 0x864233878d1872 0x18f42ef81e30876) (w 0x16e42b087630576 0x25bc16247bf8016 0x28d42ef843b08ce 0x9cc0d0812102a6))))) (q (q (q (q (w 0xce402587bf0c66 0x14cc15885570b72 0x296c1888dae8563 0x1ff43e088350b72) (w 0x1efc2ae88c48f7f 0x99415888e91102 0x17ac2f4816708e2 0x1e3430542b1801a)) (q (w 0x30e41628219098a 0xaec4c387a903c6 0x11c42b087630c6a 0x9942ab83390096) (w 0x342f585e902ce 0x342f485330562 0x236430987aa8f7f 0x12b413a89308f57))) (q (q (w 0x1354162867d0b3a 0x2d7c6e889870f52 0x7fc2b08763048a 0x1eac32785b9079e) (w 0x9942ab804b0a66 0x342f585e902ce 0x24a158c7bf0562 0x30bc6ac81c10622)) (q (w 0x14444b7869d0d42 0x47c05f80b9033a 0x7543be80f5023a 0x1d8c46087f70576) (w 0xd419c855d0ac2 0x14cc3f0804b0016 0x1ea650c826e8efb 0xaec53187ab8382)))) (q (q (q (w 0x1efe2b087630fee 0xaec1fa83ad1881 0x1efc3b186b30d5e 0x238447d88e30672) (w 0x11c4158887d0efa 0x17ac2f4816704ca 0x16b439642b1801a 0x15843b187f70576)) (q (w 0x2c01a88ef0c9e 0x23942f5816704ca 0x1f8400685e90562 0x2ed42d6477d82ce) (w 0x16b61c787630576 0x6f614781bd03f9 0x250c0e0826f0432 0x1fdc15d86130096))) (q (q (w 0x99419c85610ec6 0x23942f585e902ce 0xac4477877d11d6 0xaec1fa428f801a) (w 0x225c1c787630d5e 0xa3c4118909075a 0x23bc327877d11d6 0x99419c82b111ca)) (q (w 0x9960b3800d0bd6 0xa3e2b08c930d69 0x31141b0890919b1 0x1f3c32782650d6a) (w 0x15742ab86cf051e 0xac6006847102ce 0x9bc4ef82371129 0x24c28b81c10f2e)))))) (q (q (q (q (q (w 0xca406689d70d42 0x1ff44408855118a 0x8dc5f0477d906a 0x231457e877c8f9f) (w 0x1a84517477d9102 0x70419487d593ae 0x1f3c13787830f0a 0xaec0ea82370192)) (q (w 0x1e0e484887084df 0x7bc35d81710db9 0x1cf42148afd0daa 0x100422087470e96) (w 0x112c4a185d70c3e 0x261c2dc8dd112ba 0x263425d864f16be 0x223c0f98dbe8e7b))) (q (q (w 0x7241de864f1212 0x257425d87830e7a 0x2d7c4c685b91ba2 0x9bc35c89870c9e) (w 0x1fdc15d877d0c9e 0x17a42f580350562 0x2c1328471001a 0x155c2b0855d0b72)) (q (w 0xd60b38763048a 0x30e416284c50c0d 0xdb43cb851684df 0x1a8c04982e70a06) (w 0x225419480cd0592 0x1ff44408855118a 0x63c08542b1906a 0x109c37089d90092)))) (q (q (q (w 0x115428b8b09157a 0x91446b80cd13ae 0x15743b185571182 0xca43dc87f5105a) (w 0x11c41dec87d10a2 0x112c0b38265006a 0x342f581ff0bd2 0x1b3c15d87a8806b)) (q (w 0x21fc53186b50382 0x278442944c59102 0x1d1c55646e1908e 0x275c22a8b090dae) (w 0x230a39ec329019a 0x1b8439e889d13c2 0x12bc4ae8dd1131a 0xca46d786b8895f))) (q (q (w 0x1f043fe885511d2 0x9ec38a46e1906a 0x208c57e8c13083e 0x184c491893514b6) (w 0x26344c3873d10a6 0x9ee4ae8b5f1ba2 0x131425780c90dc2 0x36a2262c8fb1926)) (q (w 0x30342028b1b0926 0x248c4a989630cf2 0x230c44586130592 0x9ec45f87e91042) (w 0x23ec26282b10f06 0x228c3e387968563 0x298c57e89230d42 0x230419489d70f7e))))) (q (q (q (q (w 0x238c43e885111c2 0x155c158882d0fea 0x17ac2ae85610ec6 0x11c40b385e90896) (w 0xd447d877904ca 0x1b844624035801a 0x1d3c5bf42b191f6 0x208c5e08bd916ba)) (q (w 0x2b1c33d898d08c2 0x21fc43b874113da 0x23ec440881110f6 0x13844ef891c898b) (w 0x248c60689631636 0x230c06483291116 0x212c3f488210f5a 0xac4257827b117e))) (q (q (w 0x1de41de88fb098a 0x1d8c2ab82450c6a 0x18440ff853d0aba 0x59c2388265006a) (w 0x342f585e90896 0x9ee2b68272806b 0x1b3c454828f0e45 0xd447788e502ce)) (q (w 0x1cb2147c685001a 0x59c2f5828f0b5a 0x239400688ef0c9e 0x59c3f080350016) (w 0xa3e35087c68017 0x250c4eb8afd0f2e 0x157446383210e82 0x22a4158c8391002)))) (q (q (q (w 0x23ac30988e510ae 0x23bc23888830016 0xd4006816704ca 0x239432787aa8643) (w 0x23942dc85d511d6 0x1fdc15d88eb0c26 0x17ac19085610ec6 0xd4477800b02ce)) (q (w 0x1d543974321801a 0x33e41ad872c877b 0x1abc35986bb075a 0x22a43b1826104ce) (w 0x184c472864f0562 0x2c190868511d6 0x11c4441826510ae 0x17ac0b3803511de))) (q (q (w 0x187c3c9400b801a 0x18f413a867a801b 0x3d401e40358ca6 0x986009841c82cf) (w 0x9962f182fb0d45 0x7a133cdc51031 0xe44148401f89b2 0x204c1b78c6e8523)) (q (w 0xbee1d788e48563 0xbba190c2bb07e5 0xccc691436f8666 0xef61de82a8883b) (w 0x2292238c5b910f9 0x298c45344af862e 0x138662286a2898b 0x16b646c819310a5)))))))) (q (q (q (q (q (q (q (w 0x220a342cca505d9 0x1964461430d861a 0x1b8632c88b48d67 0x2a8238ac3b91115) (w 0x3422391c3b90632 0x12ac322473d8026 0x1df60468d5a8c8b 0x7f23c1c64f11e1)) (q (w 0x16e42d34785852a 0x231421288b68f53 0x203c42e47ab8ba6 0x9ac35a47bf9aca) (w 0x1f3e2b08763138e 0x1e9a3eec61310fd 0x128c34d47a7873a 0x54c07347e18956))) (q (q (w 0x17f446b40e78172 0x104454a45fd91be 0x16c62d8846f08da 0x1f9607c87af0c19) (w 0x27923f4c1c105e9 0x7bc2f047f38c26 0xce461841ef8ca6 0x18e13680628ffb)) (q (w 0x2f620a8c17302a1 0x23c6354801891e 0x201616c8d069007 0x1902247c48f1b41) (w 0x18e469346418956 0x6de2e281b69043 0x48a015c2bb0055 0x1b2462a412380d2)))) (q (q (q (w 0x7be2e281ee905b 0x5e22d5c5ab1895 0xf0c6d14179802a 0x1c6e012871a920f) (w 0x16c20e2c0990389 0x32340a045af8b5e 0x11de15b84768283 0x1b922d8c0991565)) (q (w 0x2adc59746e5897e 0x1b0c1d28836921f 0x1b0e27f8546874b 0x31f2498c337197d) (w 0x1664000439d873a 0x50600b81408003 0x254e31081d11285 0x24744b7c0cf0a21))) (q (q (w 0x18da4c1caa512a6 0x4c3c3463789ea 0x1fca3c3c011002a 0x33cc44c47f38c92) (w 0x1a640518692931f 0x1a664d188a08147 0x88c10f828b03f9 0x120c662801e8517)) (q (w 0xeb43238964803f 0x228a4d2c6bd0d72 0x12140ca49b7939e 0x26ee0c7859e832b) (w 0x276402381cb0419 0x4c410849f38dbe 0x1ba108c39300de 0x12f44604a0d9992))))) (q (q (q (q (w 0x199c11e8c66897b 0xd7419583929423 0x319c3328013026e 0x1b62195c23f1422) (w 0xc2c4f14a1185a6 0x1f763ee88808617 0x236c45889db11b1 0xc044df80f293c7)) (q (w 0x11ac25082c4942f 0x361c35e42c588da 0x22ea513cd930943 0x185c43f4a35928a) (w 0xa06140835c9473 0x247a51dc30f145d 0x247e3de87f91062 0x2212359c6b31181))) (q (q (w 0x30ba51fc87d189a 0x31bc594880b0e46 0x22c04681948e47 0x2c946c28084832b) (w 0x228a536c195026e 0x113442a4a25944a 0xb1c6134a7390a2 0x263e4c788909513)) (q (w 0x362a0f0c26b03c1 0x39c1774a938c2e 0x29ce5398858952b 0x2b1a370c6e11165) (w 0x8cc1ae4a998c96 0x8dc31886089543 0x2aa61d988aa954f 0x1f7a559ca7d1129)))) (q (q (q (w 0x9741ae48339066 0x23ca55bcd1f0722 0x29e255dc8eb0c2e 0x205c4504a79833a) (w 0x22145d2886e902f 0xaf40ed8222957f 0x276421f8488857b 0x18f455885df04ea)) (q (w 0x138c6a68bbf0b72 0x2ac64cb88b684eb 0x2002564c4930b39 0x27e2415c82b1272) (w 0xce454e41898312 0x27e608a84669273 0x2a76188831d1085 0x201640288f51105))) (q (q (w 0x31fa47ac98b11cd 0xaec19e4ad180c6 0xfe210fc21d043e 0xafc349415982b2) (w 0x278e4f188be867b 0x236443d880f10c9 0x205e40b888e95d7 0x2472576c2a7171d)) (q (w 0xd941eb4b0d86ca 0x2c466e282a1123a 0x222258dc9db1111 0x29d6445888f14ea) (w 0x27ea58fc4251171 0x2c9628981c1017e 0x22dc2dd8425128a 0x19363268aca965f)))))) (q (q (q (q (q (w 0x90a58dcb1b1125 0x2fc6874b3384ba 0x2d5618888809677 0x2d7e3fe81b903f9) (w 0x30d41308cc90af1 0x194c607426194da 0x29d653a88948ca7 0xa9c0f4803307b5)) (q (w 0x217c19888468067 0x440098788908f 0x5439e4789802a 0x217e55386688e7b) (w 0x1f8e31887e30d25 0x229a18ac31510ad 0x2c7c4634b799346 0x2e3e0878526963f))) (q (q (w 0x159c446857d111d 0x15ac4e34b958aba 0x2ac0a789129757 0xb3406082e89227) (w 0x14841f74bb58652 0xce4290c04b022e 0x129429282c4977f 0x44c0fe808f052e)) (q (w 0x14cc08e41138096 0x12c0d383eb0226 0x83c0eb82ef083a 0x44e5df833905e2) (w 0x44c11083e90a41 0x44e19c804b05de 0x83e6528cbd00dd 0xadc11087cd07e5)))) (q (q (q (w 0x882178c08f0116 0x1ba178c2f103fa 0xbc2252cca50642 0x10ac652806f0576) (w 0x111461942f18682 0x6c0eb89ad0026 0x1496221846a8a43 0x434290834105e2)) (q (w 0xce402580e101ba 0x44e07b81130a66 0xbc60eb839f19a9 0x26b627984fd08cd) (w 0x10ac5dfc4a308cd 0x23441a98b5a97b3 0x23543f688250f62 0x263c34e84ff0a02))) (q (q (w 0x1b2c1fb83890a26 0xd040d684bd135a 0x2fc06e84a50856 0x14cc19c804b07de) (w 0x10d420c800b0bce 0xf21a0c5f30226 0xac037435391f2 0x6c21581fd086b)) (q (w 0x13721a9c08f06a6 0x83c215803d03ae 0x4340d08353138a 0x3d419c804b0682) (w 0x13ac342434181ee 0x13744e2844508ce 0x12921a9c03d03ae 0x129619c80dd021a))))) (q (q (q (q (w 0x12941f781a1041d 0x119c66185330672 0x12c1a083530886 0x3dc07a85330672) (w 0x1264260848a8683 0xfba24cccff082e 0xce406e83ef8342 0xac1aa81fc894b)) (q (w 0x10ac652806f03b6 0x6c221849908ce 0x17cc089800b0096 0xd4a275c533094a) (w 0x12c31d84eb12da 0x3dc07a85e70672 0xd4e1a085330226 0x1bc01e842b151d))) (q (q (w 0xe241ae8237047e 0x13ae4e283cd088a 0xf4215847d1701 0x86401581d700de) (w 0x12c27582b7052a 0x14cc252813d0672 0x3dc07a81130016 0xade1a08353052b)) (q (w 0x119a1a0c4ab0ae5 0xfcc21582950932 0x4340ed821300de 0xf422189b505da) (w 0x129415b839f05e2 0x44c00585f301ea 0xf619c804b0a66 0xe7c5ec82e300dd)))) (q (q (q (w 0x38425282f10352 0xce401e811d01aa 0x110c0d441138096 0x35407084a505e2) (w 0xf40258339023a 0xa560ed828a8427 0x85a089c2130225 0x165c005828b08d2)) (q (w 0x179c14342138036 0x35407087cb1866 0x12c19c803d023a 0x137400942178226) (w 0x84c10b428783ae 0x67414389b9094a 0x12c19c803d1272 0x47406a82871b06))) (q (q (w 0x24e40ce804b0672 0x167c2fe4213807a 0x15ec10984cd0bce 0x24e40c3804b1372) (w 0x32c2089c113007a 0x35aa109c113007a 0x84c14385270886 0x24e406a819d0226)) (q (w 0xf419c804b023a 0x12c5af8220807b 0x14cc01e41138672 0x84e0318c9e807b) (w 0x85e35a8397106d 0x32c2143c2c71279 0x80438f428b8b1e 0x250c33d8c13049e))))))) (q (q (q (q (q (q (w 0x10f421f89008403 0xb8e30f8bfa856f 0x223c4448a291129 0x22841d9830a85e3) (w 0x2634448435390f6 0x15f45144397912a 0x12440a48c8a8857 0x227a24cc6a70d56)) (q (w 0x109445d44a58766 0x235430b88ce89bb 0x3ce1dc80f289d7 0xd741ab817d1231) (w 0x22fc482850e8d0b 0x1f7c05b88328fdb 0x16b62d688a4816f 0x2c323efc4ff0fd9))) (q (q (w 0x193c52747ed86ce 0x20ce25b8478904b 0x1405486c316da 0x1b0e0558bb0800b) (w 0x34416d8b9f0d45 0x276436d87030d86 0x143c12c814f092e 0xb6e27f86ab0d4e)) (q (w 0x2e12361c3330fe1 0x29dc17f85070a0a 0xb9a3f8c2c70d46 0x144247cc6a10652) (w 0x148402049018196 0x12c19b80f701ea 0x193c61740f58a66 0x1aac0928cca8a43)))) (q (q (q (w 0x23fc1df80670d4e 0x1d8439c80310d7a 0x24160088013002a 0x347a130cc8304c1) (w 0x1ac0a986fb183e 0x242c1c4813d02a2 0x24646648dc89233 0x193c32c873d0f12)) (q (w 0xe241ab80110c8e 0x4c45be4919985e 0x8dc50683ad00d6 0x29a24b6c3ad02aa) (w 0x8dc63b49ad8d8a 0x13e423349b980d2 0x37c0d18118941b 0x204c3ea880a8347))) (q (q (w 0xc2419983390382 0xec4be8221043a 0x1f5600a80130022 0x253616085e71299) (w 0x29a627c85e708d9 0x30bc5348a310039 0x271429785270af6 0x5400880410076)) (q (w 0x33453d4a8f8026 0x4400981a91026 0x202c3e88d79002a 0x15ec6b585310a52) (w 0x5400980111462 0x30bc54787870ce2 0xfe450a8c34961b 0x1e241d685ab068e))))) (q (q (q (q (w 0x1ae452d86bd0c8e 0x1cf436482c10af6 0x2aba2d5cc2f161a 0xb043ea800b14ce) (w 0x2a3c3c38b0d0e7a 0x16ac6b585290fa2 0x16ae00980150022 0x27644138b371869)) (q (w 0x28c456784890e7a 0x14ac617878716ea 0x2b5c4dd87d10a4e 0x1d8439c8031138a) (w 0x4c00a80110082 0x25ac2be86b9050a 0x167a586c2c7159a 0x29040a2c125028a))) (q (q (w 0x54c08b4b5b8afa 0xe3c1ac8151027a 0x202c19c8b5b0f96 0x2b3452c876d161a) (w 0x1ae41d68285058e 0x14f42be896b0b2e 0x4401d8031138a 0x6bc1e780150026)) (q (w 0x191c5f841518b56 0x18441bf86071646 0x1ce401886a70d56 0xb1c5668a410ec2) (w 0x6bc00a80130022 0x16ac6e4848d08fe 0x4440981510eca 0x18fa246c013002a)))) (q (q (q (w 0x4c008876d0562 0x97410c4b0d802a 0x12341218b5b8576 0x4401d897d06ae) (w 0x202c19c80150026 0xb9c0548b30891b 0xac458689090772 0xb1c566848d0eda)) (q (w 0x4c00887610062 0x1f42158c813002a 0x14b461785db0052 0x149c16382ff1556) (w 0x1af44bc857b0b02 0x271415883ad0d76 0x4402087610062 0x6bc4098013002a))) (q (q (w 0x1a8a158c80b0b56 0x2aac0588c2f0bb6 0x1d8401886bb12f2 0xc0400a80130022) (w 0xeb4246c2c705fe 0x2c362d581af11fe 0x16041e085210d7d 0x1e243b4876c9663)) (q (w 0x1d94246864b0772 0x26bc00e8b3102a2 0x544058339161a 0x16ac0d780130022) (w 0xd5c5ad8762891b 0x2c3424689090eda 0x5443b2803b12fa 0x1f2c40583391026)))))) (q (q (q (q (q (w 0x4c00a80110562 0x8641f481168563 0xb9417381c1017e 0x202c158833906c2) (w 0x5401d89c512fa 0x204c16380110026 0x18fc125822a822f 0x5a441181f106a2)) (q (w 0x23f43878725185e 0x277c53e892b12f2 0xc448489bf0772 0x5400980110ec2) (w 0x2762158c2c70122 0x704172837f17be 0x197c10e8a410912 0x1e8c617800b186a))) (q (q (w 0x25f4290873d0582 0x1d8401d87390062 0x4c0a887650122 0xb1c49580150022) (w 0x90c12e821e87d3 0x1aec1d683570016 0x3f401d897d0bde 0x544158876d0eca)) (q (w 0xfa400a80110026 0x1f4210fc813022e 0x8dc1608c830faa 0x444b683570cda) (w 0xeb400580150026 0xfa410f87890d76 0x45c158876d0eca 0x44009881302a2)))) (q (q (q (w 0x320c3e8421f802a 0x87c1c583611512 0x1d9408b82b10eda 0x54009801102a2) (w 0x29bc40983111026 0x2c4b38178822f 0xec4be857d0eca 0x16ac0d781a90666)) (q (w 0x540098011022e 0x6a44828c3482a3 0x4408b85ab035e 0x45e0a880150026) (w 0x54608b89a71859 0x1db20bcc9a31859 0x1cf41b487e304c2 0x278432786ab0f12))) (q (q (w 0x1d9400583cb185e 0x1b340bc857b0afa 0x540098011186a 0x191c2cc8a6f185a) (w 0x1ebc12d821c82f3 0x182423f85a10482 0x1e2439e862d0c0e 0xf2c61789e10c9e)) (q (w 0x25f42be87650016 0x5400980110076 0x5440bc8647185a 0x45c61689a3022e) (w 0x54639f8c2c8077 0x2b3413285071555 0x17742ab8aaf0fe2 0x29dc35d865f0bb6))))) (q (q (q (q (w 0xe9440982c714c2 0xecc61781510e7a 0x1d8439c8031062e 0x30b400a80130022) (w 0xec0d78a6f022e 0x45c1d98c2c82a3 0x5e44118c2e82f3 0x1aac12c8b6482f3)) (q (w 0x14a42c287d10d4e 0x2a3c2938aaf0f0e 0x1ce401889c50cd2 0x5400880410ec2) (w 0x25e401d81af0026 0x30bc33086bd0af6 0x54461a870d0d76 0x1e240ef8117185a))) (q (q (w 0x30d44e7881302f2 0x355c08b8c2d02a2 0x30d400a80130022 0xee08b8c2d02a2) (w 0x1aec01d85210039 0xecc00980150022 0x29aa00ec117185a 0x2b14594403b89fe)) (q (w 0x1adc69e4117803a 0x546350869d1456 0x5e6537801d1652 0x246411281b71025) (w 0x1bd43b686d902aa 0xeb418d8acd14b2 0x264435e86470cc2 0x1ce401881790d72)))) (q (q (q (w 0x5400980110ec2 0x2ca408b87890d42 0x292a08bca6f003a 0x2ca453780b10636) (w 0x27c20aac6a1003a 0x1a740aa81170816 0x179208bc01d1652 0x5564c8865f0976)) (q (w 0x35aa08bc11714d5 0x1e1c295891918d2 0x1a7c2f18a2b087a 0x204c00e8b2903da) (w 0x45c167876d058e 0x5e600a80110026 0x1bd41e080ef0609 0x360440581790db2))) (q (q (w 0x28ac409876d0cc2 0xb1c16782d305a2 0x7b40aa81170d3e 0x1d8439c80310636) (w 0x2ca400a80130022 0x1d92077ca6f003a 0x16042c281af10be 0x19843c4873d0dea)) (q (w 0x208c4bc86470c9e 0x1d8401886bb0d7a 0x45e00a80130022 0xefc1e081550de9) (w 0x443b0803103da 0x7459480150026 0x149c298872282f3 0x1db437a8745035e))))))))) (q (q (q (q (q (q (q (q (w 0x25e408b86610af6 0x27140bc86bb0d7a 0x4402087610062 0x45e00e8013002a) (w 0x170c1818b4f0db1 0x544515869f02f3 0x1adc5a5831b03da 0x7459487390062)) (q (w 0x4407787d114de 0x6a608b8013002a 0x1a7434f85c502f1 0x5e63e887390062) (w 0x2a1c0d7c4010a1d 0x178c39c80310d46 0x5400887d103da 0x6de00e8b290026))) (q (q (w 0x82410581c30389 0xc0c22080f10086 0x6dc3508b090a02 0x1ce40bc85e30052) (w 0x1c2407787d1079e 0xc6c51881170e92 0xc41e088fd03da 0x5400980110ec2)) (q (w 0x6a44c886b90cc2 0x5e6537801d1652 0x1a7c54381af04c9 0x7b469e830502a2) (w 0xc40bc86bd0636 0x29bc00e8b290e72 0x5400880ef0fa2 0x1f42077c1170026)))) (q (q (q (w 0x10043c3852b0a1e 0x23f429386d5087a 0x178c2bd816f0cc2 0xb4c4d181550d76) (w 0xc144f3869f0d42 0x27140f683b3191e 0x1043b087390062 0xcb400980150022)) (q (w 0x7459480ef185a 0x2d42008cc2f14de 0xba4172814f04b2 0x5630988b48027) (w 0x2f2a00ec4cd0589 0xf2a018c395192e 0xce44ba4041811e 0x1ae414286bc81df))) (q (q (w 0x3d622180f4822f 0x54629d804b14d1 0x24720bcc25b0141 0xfda0d4c8fd17be) (w 0x216a0d7c6c70fee 0xf141fc41b79492 0x21c00841c3992a 0x329430240878112)) (q (w 0x21a044c3331392 0x298c4684085810a 0x192c4774087919e 0x87e1e280108413) (w 0x772120c3c506ad 0x192c429424384d6 0x986216846484b7 0x1aea142c5c315a9))))) (q (q (q (q (w 0xd72158c6610776 0xb1c51d42c5847e 0xfa664a83588777 0xd6461b815700dd) (w 0x12365428842887b 0xf2a1e4c3c90d69 0x5f61ae835702fa 0x22dc45d844d1165)) (q (w 0x254c31082008a43 0x1824265860c8403 0x10604680408b43 0x12c632884b10cf1) (w 0x16ae33286670021 0xfdc1fe828d0141 0x36606c80848bc7 0x2cb2328c57d1405))) (q (q (w 0xe9c1e4466781ba 0xd061a086b4874f 0x6262cf81890b39 0x22dc45a8d6d152d) (w 0xb8617085128793 0xe8641b83a118ad 0x10f625580630879 0x190a391c61710d1)) (q (w 0x190e255826b09b2 0x1ce60d386c907f9 0x1d5403e8585091d 0x123e25b82290e4e) (w 0xd7405c81530061 0x336a05cc39513f6 0x2f404241538772 0x227c1d8888c817b)))) (q (q (q (w 0x234045866e896f 0x218c27f88608e7b 0x1d562b587f68e7f 0x1d8646c861311b5) (w 0x235a3b2c3b310e5 0x3840ba47699616 0x1e403d866282eb 0x1e1e2b889408edb)) (q (w 0x6e40fc47899922 0x1ebe1468cb28373 0x1afe1df892b0d7d 0x12ac48886410ae5) (w 0x5743e7826b04e6 0xc2320c39f0d6a 0x20fc2ae80db04ba 0x1d34462403182ba))) (q (q (w 0x22520aec0bf0062 0xbb44da815d059e 0x5761638881073e 0x1aea145c52f0515) (w 0x1ebc1fb47cb8f06 0x15f446647af87fa 0x22ac0c988588f9f 0x124c28747d191be)) (q (w 0x13fc5b1449389fe 0x13b422284648fab 0x1114299852689db 0x3ee00b80fa8fc7) (w 0x4f200bc0170279 0x29404240198032 0x4e609c8084814b 0x21206ac0d50109)))))) (q (q (q (q (q (w 0x4cc04240d781ae 0x4be09780848267 0x244a042c0db0109 0x16e425840db8046) (w 0x80602f8200827b 0x1fc2258cae90dc9 0xc4c01946e58622 0x1a7435080928067)) (q (w 0xb3406382e88fe3 0xb6e16d8bc89017 0x2f92409c14f0a2d 0xed435d485f8b02) (w 0x74456149058cae 0x35f2310c62106ea 0x18e4488491397be 0x13e42f3869b0c5a))) (q (q (w 0x1ec23c49118582 0x150c2a080050252 0x9e4244400589fe 0x279433f8be900f7) (w 0x12fc03d491989c6 0x7243f88b8880f7 0x84e109878692cf 0x32b4438803d1089)) (q (w 0x221c44b8311063a 0x3ba3c3c897062e 0x2ffa4b6c1a70d92 0x197c4af49758b0a) (w 0xc441638acc92bf 0x1164066804492fb 0x1b7c4ec84950a2e 0x73c0e881c9157a)))) (q (q (q (w 0x109434e85d71396 0x264432f8ad2935f 0xb8c0e885d89323 0x5ec00c49c593b2) (w 0x5ec00b40bb8176 0x185c42940bb8176 0x272618d8aba82f7 0x185c45a49f190de)) (q (w 0x292e30b88c29477 0x18a4418891311c1 0x185c46c4a698c2e 0x27c44e4872294df) (w 0x185c314891e9393 0x297e1688a5e93e3 0x329406e8ba107ed 0xafc63a4a87866a))) (q (q (w 0x2a3e30b88e09513 0x19be3498a3d0cdd 0x28f62ca85930021 0x20c43de89991125) (w 0x2b4e30b86270ff2 0x4256ac11713e1 0x2b52585c58f0b22 0x24ea56ac62711fe)) (q (w 0x12e42f884790ff2 0x5242a28543081a 0xd62206c0530d56 0xf6a2a2c3c5026e) (w 0x299c27545f18556 0x19a43fcca3b0d4a 0x191c4848d9c9277 0xafc3378693016a))))) (q (q (q (q (w 0x1fe4005893b00da 0x1fbc36486110ede 0x26ac34940b5834e 0x16342c580110572) (w 0x1fbc36486110016 0x10344f8458b8af6 0x2db42a0816b0972 0x189c35c86bd022e)) (q (w 0x162c275816b89fe 0x2d605a857b0d4a 0x69c2bd8a0701dd 0x68a077c7ef0d92) (w 0xae403780110306 0x17b40288693057e 0x1b2427b84f909e2 0x2d9c63a41838a6e))) (q (q (w 0x1ae432381830347 0x15ec05a8a4b01de 0x3be30887ef0d92 0x19bc1b0829907f1) (w 0x18442f686ab0d26 0x28545ee41838fde 0x1dbc63a82bf0306 0x69c05a8a4b01de)) (q (w 0x28e205ac7ef0d92 0x1aac372836112d2 0x2c41888e109d6 0x25e43238bd10c2e) (w 0x1de44d486110d76 0x1a9405a817b0d92 0x1b2451083ad0fde 0x27c2077c7ef0582)))) (q (q (q (w 0xccc51c83bf0702 0x1aec355836107ea 0x1ae427585830b0a 0x33d434d86470016) (w 0x1a9436486270c22 0x29a20c1c7ef0582 0x2644355838112fa 0x13dc4178a391ba2)) (q (w 0x2a3c3bc89a90306 0x1f5c35541838fde 0x443e683c30056 0x33d427b84f100de) (w 0x13c35d88230c8e 0x2d454786110896 0xae1d687ef0582 0x28ea206c4f918b9))) (q (q (w 0x6940c1840d0056 0x184416080ef033e 0x1a4a015c7ef0d92 0x1fbc36486111bae) (w 0x374a077c779151e 0x10c2f680ef053a 0x1c8c05a817b0896 0x3be35289c9151e)) (q (w 0x32c5e4855509d5 0x292c352814300de 0x26a4534418398ea 0x12e63bc8a8f1ba2) (w 0x13ac323800b0d21 0x5c42c286bb0a6f 0x5ac29b458b8c22 0x60c25c858b0d72))))))) (q (q (q (q (q (q (w 0x1b243088c751496 0x2a3c4c880b502f6 0x28ec27c86a50ef2 0x2d63f7802b01de) (w 0x13e405a8dd716cd 0xac39180ef1476 0x1b2454787790c22 0xb04206402b8fde)) (q (w 0x2da42d140b58d92 0x1d646ee40ef80ce 0x309407785810912 0x53435540ef9822) (w 0x20c4077800f1226 0x1fbc33886170c52 0x309422589a90c4e 0x37440158a6f151e))) (q (q (w 0x1672077ca8f0ef2 0x10fc26b85df097e 0x5ae5378a8f0ef2 0x177c227831d0215) (w 0x1c8c4e489bc8307 0x60c32386950582 0x1aac2d2814f09aa 0x13ac534800b031e)) (q (w 0x1fbc308857d0b02 0x5ac3bc8dd11352 0x1a940158a6f1476 0x2b520c1ca8f01de) (w 0x28ec0b5818300ce 0x5ae077802b14de 0x29a401588ff14dd 0x19c3bc8dd11352)))) (q (q (q (w 0x257c547802b14de 0x2a3c0778a3b0ef2 0x36044a28a4a8307 0x2dfc51c871d18c2) (w 0x27c456988311482 0x160435d86170c52 0x17842ef843f1822 0xac5378a3b0c4e)) (q (w 0x5ec3bc8a8f01de 0x292a0c7c18302d6 0x36740a78d8114f6 0x29045ab86ab1472) (w 0x189c608858113e2 0x3bc0158a6f1476 0x12fc0b5817b151e 0x1a9455d8183031e))) (q (q (w 0x1c345f1891e8057 0x257c4f08acd1772 0x2a3c3bc86271526 0x1a9455d83170d42) (w 0x27c2077c02b1afe 0x257c313816b8e1a 0xac6bf8bed0ef2 0x282c525417b951e)) (q (w 0x16042758a6f0aa6 0x5ec1db86bd0b0a 0x1a94077802b1afe 0x5ee221826081df) (w 0x60e01583171afd 0x17c20c7c02b1525 0x27c43958261801e 0x37143868be3123a))))) (q (q (q (q (w 0x26a431387ef0ce2 0x2a3c0158d7f17da 0x2a3c3bc8991031e 0x30040b5418f83fe) (w 0x35fc5f68627184a 0x63a0b5ca8f0056 0x1c346bf41838306 0x191c0b1418f8056)) (q (w 0xedc00786bb07b6 0x27240c789910972 0x1de430886a50306 0x13e40158d7f151e) (w 0x28ec3f7816b14de 0x1c3425c416381de 0x2c4c884eb12ea 0x2a3c3bc86a502c6))) (q (q (w 0x5d20b1c02b1afe 0x58c55d416b866e 0x67c00841758d4a 0x63e14c8d468307) (w 0x10361cf87af05d9 0x175a06cc0d90179 0x1f7c45f443f883e 0x12e61a58908889f)) (q (w 0x263a1cbc909072d 0x1e0c47344d79212 0x234432588ce89d7 0x162e06a80bc8a6f) (w 0x182430684cb090d 0x16360cf81c28997 0x4622d1c68b0cd9 0x15f446d411988ba)))) (q (q (q (w 0x56c037445d91a2 0x6c265415b84d2 0x5340a7810a84d3 0x1b8c57683848be3) (w 0x19b637686e90e6e 0x2041288b9f13e5 0x2060e783270cda 0x1c4c36c84030b95)) (q (w 0x1d02336c6db0dd2 0x136c326400d801a 0xb562df82d489b7 0x2140378443177d) (w 0x32ec28f87e7009a 0x2c237464d8a56 0x3b418146e58a66 0x10b4072851e8e47))) (q (q (w 0x143c4b78b9c81cb 0x172c28a473795fa 0x1b403485768edf 0xfec0318b0e8faf) (w 0xae436481a70e72 0x1f9e36389c08fbf 0x1ba203c405080d 0xccc4cd47ef8576)) (q (w 0x247e19a87388ff3 0x67c2d985ab19e9 0x19de33b859e8b67 0xaa249dcd1111e9) (w 0x26c22b42a996ba 0x1fdc4d649a9812a 0x27860ba86a69357 0x2b624f8c57d08c1)))))) (q (q (q (q (q (w 0x1d402980571baa 0xc6c038807300aa 0x15ec4ea4a219072 0x28ee0ed8c749473) (w 0xac3544a4b9846 0xfd40cf83610b56 0xb0435d83ad133e 0xd1c418402b8d92)) (q (w 0x2cf433f883d0c26 0x26641a80990136 0x12ae2558a5d0d75 0x247c1d68ca509ee) (w 0x26416086c912da 0xc5c40888091032 0x28844068311063a 0x2cf441a40999b56))) (q (q (w 0x29762128458933f 0x85e363843d042d 0xfe440e85b301dd 0x2cf441a82c1016a) (w 0x2884406843d0d4e 0xecc40c8217107a 0x85c59e883c81df 0x206407786c9106a)) (q (w 0x2d45b840ef8766 0xb9430e85d1106a 0x1aa44088611058e 0x20f407783610712) (w 0x264510880d042e 0x3be6d583b31032 0x18cc317899f1079 0x4be097806e887b)))) (q (q (q (w 0xdba319c0991b89 0xbfc16388110712 0x2b6435d84570bba 0x26c02a810b017e) (w 0x1c402b809700a6 0x203404a807500e6 0x267a04bc0991442 0x20f404b880912da)) (q (w 0x20343198819042e 0x25e6d5881d1442 0x258c323894d1069 0x20345a086bb1052) (w 0x99c04b810b9442 0x14c02b8ad90132 0x1c4039805500ea 0xce45e3409781de))) (q (q (w 0x99e319881881df 0x13643018c951721 0x13c467a84d3087a 0x20c42d58dab0b1e) (w 0xb0422b88230876 0x15456c89dd106a 0x1c402b80530136 0x203404a807500e6)) (q (w 0x4431988191442 0x18cc40c83c3078a 0x42c40c4095875a 0x14c02a8ad90c66) (w 0x1d4039807100ae 0x25c04a881d075a 0x29f42ee89a8812b 0x2b641dc80991212))))) (q (q (q (q (w 0x15403a805300ae 0x36aa04bc07100e6 0x20344848647129a 0x20744ee88351442) (w 0x14c02b8ad9012e 0x1c4039805500ea 0xee41338095102a 0x3ba029c095102a)) (q (w 0x274c35440558582 0x14e029883880af 0x14c0108b3f0091 0x1e340f0860880e3) (w 0x1d62f38bd080e7 0x252c44187a911c9 0x270446384ff0c5a 0x225c3d188d30d8a))) (q (q (w 0x18b436286b5071e 0x25e045817c812b 0x4cc096847d00dd 0x226204cc23f046e) (w 0xb44508409b8d56 0xdc01c898881df 0x10c428f40378fea 0x14e40708c0b194a)) (q (w 0xe7c50a886e8073 0x1cfc288410b807a 0x272435341e190c2 0x298c43587a310de) (w 0x90c0f0891710d2 0xcd417681c1183e 0x2fc01e810b0072 0x42c19a82ef01aa)))) (q (q (q (w 0x1e6416d886284cf 0xdbe029803710c2 0x58442e83731225 0x18440b181350656) (w 0x1e6435586a704b2 0xdc029844d10d6 0x219c2dc836f1322 0x99c01c803d01fa)) (q (w 0x1d8c01e81e082c7 0x26d417680bf03b2 0x42c133816310de 0xe601e8039066a) (w 0xcd436383a10819 0x2c2a085c1a7007a 0x58e27c89150fbe 0x786605839b18e9))) (q (q (w 0x352133ca0707ed 0xc6c01c436f83b2 0xd440a481688073 0x2f1445e4169869a) (w 0x19c0a2443d8a22 0xd020a2c037022e 0x5e2319c6c5073a 0x17ac23241798512)) (q (w 0x21a144c533088a 0x7046bd84610afa 0x23641a58ce4810f 0x35ec043886511ae) (w 0x128c253849d0512 0x26d417680dd0ae6 0xf42f9839f066a 0xcd4357840c810f)))))))) (q (q (q (q (q (q (w 0xe5a043c087007a 0x2f2c144c29b0c8e 0xfc40dc80d50376 0xd0421d844307ca) (w 0x14cc2cb80110a4e 0x6740d0803d0be6 0x26d4086839f05da 0x13321cbc087066a)) (q (w 0x4341cb87e30bd6 0xf419a89b5022a 0x17cc31980870a66 0x245c6204087873e) (w 0x7641f980d5075a 0x10343b186af04c6 0xbb401e8c1f0f46 0xcd44da839f066a))) (q (q (w 0x14cc291801c872f 0x307c1ab8288803b 0x19040dc83e507e2 0x149c17680110876) (w 0x434005801d0fc6 0xe5c0ce89b5022a 0xcd41cf80870f46 0x241a00ec533007a)) (q (w 0xcd46b080878712 0x28f42bd801d0d96 0x2d5c1268b228373 0x13ac3538c05133a) (w 0x135c2c082cf0772 0x358425e85fd131e 0x441388053006e 0x6740c385f3088a)))) (q (q (q (w 0x444236424d803a 0x44629985270016 0x111412680870021 0x1b2c0dc8c3b0222) (w 0x67400e85f3066a 0xd5c11c8138810f 0x111400883c30502 0x11a2126c3890886)) (q (w 0x8446578139022a 0xd5c117823d0472 0xf419a83c30502 0x13bc08842118712) (w 0x844088ca3d0022 0xbba108c19d049a 0x8e62998527021a 0xa260d085f30af1))) (q (q (w 0x12a434d83eb05dd 0x13d42368465022a 0xcd408882b90512 0x446005819d0a66) (w 0xae417783eb0fc1 0x2c19a84450022 0xa2619a8d23033a 0xe5e03781d905d9)) (q (w 0x1edc5d943eb994a 0x1b9425481350d2a 0x45406a83eb09ea 0x111400882b90512) (w 0x2c10881110886 0xcd40d0819d010e 0x17da043c01d007a 0x1a8c31f83510496))))) (q (q (q (q (w 0x1f405880af0e4e 0x2ee456684bf1556 0x242452c83b9137e 0x2be0298037059e) (w 0x4464488a4910b9 0x2b3425f80031555 0x242452c83b9015e 0x14c01b8111059e)) (q (w 0x4d625384648223 0x84607e81110876 0x1194125c43b0221 0xe401e82108513) (w 0x84627a800b0a66 0xe242a2824d0269 0x14cc00584f50422 0x1ac24e8c3e826b))) (q (q (w 0x3540b3811a8423 0xe24125821087d7 0x4d436581b90bc6 0xf419a80fd00da) (w 0x21c00e85330072 0x4442a2824c810f 0xe401e80fd0876 0x6e60578bb2826b)) (q (w 0x742f9825f1515 0x1b2c1334087810e 0xfdc34683f28423 0x99e1088a07049b) (w 0x2eca1f8c3350af6 0x1a041808609059e 0xfcc1fe835d075a 0x9ac13180bb0bd6)))) (q (q (q (w 0xbb454580dd04ba 0xfc429380eb05de 0x14cc01c803d066a 0x1b2a1f8c087003a) (w 0xfcc1fe83550d0e 0x4403782b303b2 0x47c09080f701ba 0x110c222845f07d6)) (q (w 0x74299833507e2 0x8bc0fc829a8243 0x111408880110522 0x2eca0fcc6810876) (w 0x9743058a5906ae 0x15ec2cb84c905da 0xf9434081f90472 0xf419a80fd0d0e))) (q (q (w 0xafc01c8087033a 0xbb413584d083f3 0x92a117c4450472 0x165c00882390786) (w 0xafc0fc83f5045e 0xe401e833501fa 0xf42f5819d010e 0x48609081a100de)) (q (w 0xe5a0fccc1503b9 0x1b2a117c11b01ba 0xf0c1fb83f30572 0x44411780f70022) (w 0x8be19a80fd07d6 0x1bc177836f05d9 0x110c222822f0342 0xe401e83350876)))))) (q (q (q (q (w 0x335a0d0c01d0a66 0x10644a383cd1a3a 0x2ec23583f306ba 0x70412e826b04c6) (w 0xbb454580dd021e 0x8e429380f705de 0x4842f98533066a 0x34aa117c1a1010e)) (q (w 0x2ec1f9826b86ba 0x21c034826304ba 0xbd40fc833505ea 0x1334261810f08ca) (w 0xf419a80f70b2e 0x21c09085f30a66 0x165a05dc22f0342 0xfac0c2801904d6))) (q (q (w 0x98c12e81d907e6 0x46c06e82ed00de 0x21c29983350176 0x45417740bb845e) (w 0x2ec0ce8597099a 0x14cc19a8121045e 0x349467440bb810e 0x904125852681bb)) (q (w 0x48629980fd01ee 0x17ac126862f1a5d 0x10ec293810f1866 0x14cc07e81b90222) (w 0x44421d82388343 0x48400b835d0342 0xe401e833501fa 0x2ec03580870be6)))) (q (q (w 0xbbc0dd81ad0036 0x3dc08d406b866a 0x126c6bb4111833a 0x842090c4190952) (w 0x11ac232811509ea 0x99c27a89f8822b 0x14cc09081150bd6 0x1ac63d85230af6)) (q (w 0x7401e83350376 0xf40ee81c10176 0xcd417680bb00da 0x239c167803a80d7) (w 0x1aac04d88d51192 0x21c035838906c2 0xec5f3003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,92365486776373),(2,449219581772658368276835742474102397698069),(4,15089733908562725355524),(5,1908955),(6,2292122755573011759050357804679172),(7,270367),(8,13825851550),(9,168798166265849651090648259019180498616324),(10,1053952271551668296),(11,981874339568910491),(12,981891931754954907),(14,8265046674662000631929),(15,8892389111500925165755),(20,6577365011),(21,4888652517828029609239880886362222),(22,831929559864841930209755471897),(23,3800358079344857653273),(24,9335011870834148286613),(25,1260122785107169316910862937662926802619858950),(26,62129655570479),(27,7),(28,7416460411875393216569),(29,56630956433458),(30,905329640121639065),(31,954852741670437013),(32,13893107903),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(41,17),(42,8892235973167320187033),(43,77378373691270222805057644),(48,15089778950057228369924),(49,1941693),(50,46732801286169),(51,68725987065885),(55,13691617436),(56,2804229382568962916361),(57,1071985916011389090),(58,77380144857966262361792681),(59,46734814511125),(61,117572131562575955409108998),(62,14942214005766452543494),(63,508966136890007593),(64,760208341541619637821832916851340792060327974621495214084),(65,46734747705364),(66,959373385405841557),(68,959378883769442473),(72,30789681274905),(73,3615944675205281366052),(74,1139543212648046712),(75,864794495098896543),(76,8670884048183659585691),(78,1157557611157856458),(79,1153060609002537121),(80,1080961229026328744),(81,633898146676441619514552549552),(82,13020446739),(87,32439351394328),(89,10404224894390134603803),(90,8892393616748611903657),(91,64079857656638373778096279),(92,9335034388832285180068),(94,873787398487720084),(98,1008908583192756275),(100,954869236425367636),(104,10182836931263069331474),(105,10182981046451145187346),(106,873797844385079445),(107,959373384130699413),(108,7158151941202839290006),(109,1541626556400713137611967782060038),(110,138554573144232),(114,65289853477496115269173400),(115,116558635663509),(116,4381525416582647063610353536655496),(119,1787965339372404740),(120,1252017190694215698),(121,12886425663),(122,574468258713343456373684510871),(124,129758144315567),(125,89620802109591),(128,4899495972),(131,4464440851152175808532),(133,9335065921727063564441),(136,7969862735736350122132),(137,70125113998057620156784793),(139,770095),(140,534850852836411352306643288212),(145,1085496716369977517),(146,794703),(151,7527145383217088184475),(153,873801142920011931),(154,542278493072105634952570413177),(156,986394983572717723),(157,901257829432726516781994573860),(158,62129655570511),(160,9335034398176925941915),(162,4612122919272584560664),(168,8892344063958369771673),(169,58830785069115),(170,6912860198),(172,633893007081312119729127932056),(173,112162870960277),(174,9335133471322823065651),(175,4464404833902310891568),(177,72846082639502610458411161),(178,14315177848892333588552),(179,106663500783767),(180,85232590976020240381853719),(181,4543794605697329718690700487499912),(186,15704498285),(188,131953275003048),(189,8560262144832692625603),(190,864794495098929322),(193,1013423178809458849),(196,2292152473991714181251715154624516),(198,3136239257294674796552),(199,131405465510039),(202,8670969634170376511647),(203,10625756950164884652056),(204,10625756967207516225564),(209,633898146676459634463287673025),(212,2535494333006857696486395681488900),(213,54431530385428),(215,76472860044298904206246048),(219,810740298816208948),(222,1400999),(223,16107151462),(225,77378779596215884910428319),(226,277322145214811609954594832390),(233,10773132750418941878306),(234,71335294173751263377039523),(238,94569275629730),(239,8892389092256921264297),(240,1013427027100213401),(247,62129319567395),(250,10847144907794861588519),(253,128650914357289),(254,11678310562),(256,279807698138767307039261720580),(258,131952670105653),(260,131949449306219),(263,61662338072320388378099860),(265,1153060608600088757),(266,441390150434840597),(267,1139534413736427707),(271,927847638929727662),(278,49515893021059882311932294552961187875),(285,7382818873),(288,869298094726267039),(289,130303403532450),(297,8389410861),(301,1053925883272618008),(303,138553499222189),(304,6166129837726239951291276721455135),(306,463924643192422423),(308,8707921668563799457955),(311,8855500134100294574284),(313,139104127639708),(314,18777576760563305625786658455459774468),(315,30789480030244),(317,139104127639777),(320,103366643802266),(322,56630956286002),(323,53882177364021),(324,4706053881015717916520659865239576),(325,123708951306390),(327,3136320327037581959197),(329,7084364968206871494804),(330,70124486754714268900540552),(335,1080947481573720121),(336,18776927656597554358921924727409786884),(340,11216129338760961032232),(341,11216124826914795126824),(342,11216124835161333678124),(343,11216124835161333661736),(344,6912696367),(346,15704498296),(347,17115291237433247915540746219387142148),(350,72846340749793457857699976),(353,92367030673511),(354,1058449279075770522),(362,5503410211),(363,14462675240287337824262),(365,37782289553197740387778564),(368,3136315825087289139237),(369,14315182367881767813124),(376,8855446071660761563194),(381,65975060226089),(387,3959734294),(389,35738289086486),(390,98964100030505),(394,83570937307193),(399,292763116193030185),(400,58337681405931763935813792),(402,237713202851774099552966148102),(405,8892389109849510027427),(413,7859177769894965215396),(414,77380144857966264442167469),(416,77380587516763741741351068),(419,139103993340097),(421,1080992568462663776),(425,1008911881727639574),(431,12027718541053744701490),(440,37783101236977822825758724),(444,16913375352),(457,112162871140533),(462,106115020071065),(464,77380587593328782422245536),(466,139104395993269),(467,9445872508402115453085),(468,1135012671898730661),(469,1135019818724311220),(471,56629211389993),(477,46732801245209),(478,12212032834112997130280),(483,12886466746),(484,8855491107657438675016),(488,12027741046407094935587),(495,72846562344924367744917689),(499,77379554431527874224160944),(500,918840439607877786),(501,65289152424652422851592345),(503,534850852614991881575043637396),(515,4631060530),(519,14352066847730554765318),(526,918840439003750548),(532,11953868503918762827842),(533,62128917274697),(537,66527366176809),(538,61662338058802992224895112),(539,77380144655277889911382176),(540,83419017873729301931819029),(542,65894279435264083664453652),(543,53881774563364),(544,1468216364308684866),(548,113263121064130),(550,8389533799),(551,1008922878186094683),(553,10182981076687983411221),(554,30789882634260),(557,12483084382),(558,1080987070501879903),(560,16108044382),(561,8892344075503913148569),(568,12080406580),(571,77380587516749996168175785),(580,14351918195407746891782),(582,810731502723285016),(583,15786103801519406409080031750452805638),(585,50033483980877),(588,309507679541907321824131284996),(591,1067481766225600674),(592,12885737566),(594,119859653066815),(597,9445818447612454764606),(599,1053947874042003513),(600,151101157320973956529621990269296633315334),(602,61028600242249),(603,981890284366020671),(604,1080992568462540859),(610,1080969470866358308),(611,119860459299015),(613,8707921668563799654570),(615,8855500134098818072771),(620,132507057873052),(621,62129588412495),(622,1135017065582338117),(624,102266661781586),(626,12396644407632502292552),(627,12396716465226540220488),(628,55617229322867031479206024),(629,138554572243055),(630,8560302678878539292868),(637,1058466322579816597),(638,14228693186),(644,14757800629119163580434),(646,8301940156211544694937),(652,16913399910),(653,554663031731783739946193559688),(656,138554572865608),(658,8560262138234817503368),(666,1135039055815041089),(667,1080992568060010586),(676,6107414559),(677,1135039060378615911),(678,7527140881267734954138),(709,7158151941202637955222),(710,77379554409009875885883551),(717,15705047160),(720,129758144356522),(721,72544367783523702149710011),(723,53881573171253),(725,132507192090782),(726,8634085138375918829601),(727,9482671412710016098440),(728,1765445142078300166),(729,72846488553453819128053921),(739,58829979541554),(741,85232627959588627222331413),(760,274750365541539848),(761,117110941851801),(762,131956428628064),(766,138554573062240),(767,817073675336435017756311044138),(768,12818718823),(770,7527118359970660556956),(775,138546787524702),(778,8389533803),(784,508942495779299373),(785,8389533773),(786,68727060471853),(795,77380587593332631518388400),(797,138554573168874),(798,7382818854),(800,77380587588807589803368597),(801,1135039613154664604),(802,138554573168812),(806,64382716368401679103885474),(808,62129588412507),(809,7584145455),(819,7969822201690302128264),(820,15101288620),(821,102262970974273),(822,8313204996329955414749904254949291283363586424836),(823,77380144848957965675659438),(827,12396716474022498992160),(834,1076465876675813546),(837,1062978717293699247),(844,123158187999326),(854,8389140525),(857,128657088438356),(863,51680805011503),(864,58829979639870),(865,869297544567824553),(872,14351864145614343290884),(873,103366643761262),(874,14499438098204019703812),(875,15704399966),(876,14647012050793696116740),(877,14794631044877875544068),(878,15089787958356128956422),(880,128656283131976),(881,3252489),(883,1058450378654703789),(884,14610163604140780027908),(885,14794640053176776130566),(886,14942204997467551956996),(887,15052948534298516406290),(888,255039224581416696507137130500),(889,1062978718233223341),(890,14610172612439680614406),(891,14315105791298295660616),(892,14499546212087229857810),(893,72844901930781155104465056),(895,3219733),(896,3252501),(898,3186967),(900,3252503),(902,8389140509),(903,3219739),(906,116560715481151),(908,1053947873505157184),(909,210474893807931214330339803142),(910,3219749),(911,1541591888941272553707278082113540),(912,3252519),(913,252229069473783827),(914,3219755),(918,12483231854),(921,3219773),(923,210474591613369795520520830980),(924,72846082535912671599263897),(925,29017540363932835590045702),(926,16040935583),(928,7248453700),(930,6510043167),(932,3252551),(934,5704671252),(935,3219787),(937,544967994061987881),(938,139103321989309),(943,3219821),(944,1080992568462647392),(945,16980336812),(946,105565196378164),(947,3187039),(948,128657893744736),(950,13503521126143666995231),(951,698225688355666536243392888860),(952,3136315825087020687397),(953,68725181620297),(956,1917027),(958,16108085407),(959,277330609097560008754959876102),(961,1135039055815106663),(962,12819161250),(963,110513401315385),(964,1153060608600088763),(965,14027071585),(966,12080996517),(967,292764765661798420),(968,463924093101023257),(969,1724193003750057850334886584434692),(971,210470662604424519479910858758),(973,12886425710),(975,5192893616666457123424463413010607),(979,106115221594269),(981,8855392028460267176034),(983,633897842784581568847011946656),(985,14647124667723489001476),(989,66524480446500),(991,594281947880429523477740339253),(993,1067456478129332397),(995,3136239257296285614109),(997,1135039055815041086),(998,113262516822174),(999,119853613326431),(1000,9298167925029462835233),(1001,59380540481577),(1002,50033483948105),(1003,138553096569005),(1004,72846082535912671397879968),(1005,1769969080590188548),(1006,1080992565509857332),(1007,72846082603469414788882585),(1010,1062978718233215141),(1011,1139539913442238657),(1012,846777897163325477),(1013,5704925251),(1014,118779765975004035110010884),(1015,918840438735315100),(1016,382851601817575460),(1017,508965588677959753),(1019,139101912703165),(1020,869297544567791780),(1021,12886425694),(1022,70125113998057619821199513),(1023,8389484612),(1024,1486237360290619461),(1025,932356736383549611),(1026,12886376505),(1027,1085498367852232860),(1029,382836758209134611),(1031,62129588052009),(1033,46733808082973),(1035,8265006138411358552102),(1037,59380540809289),(1039,8892402629444485013660),(1040,9335137999663073337517),(1041,7181492286),(1042,62129319977051),(1043,139104395894977),(1045,3320792278522405650501),(1046,76473450493255292561400001),(1047,72846082585455016682102953),(1049,12175328522440708546626),(1051,16980385964),(1053,123709353328730),(1055,16980287660),(1059,7084306412612870471737),(1071,6509813785),(1146,138546787500102),(1147,123157785346142),(1148,4464485897595689050132),(1149,16108044399),(1150,14462598659850004201478),(1151,794655),(1152,46734747344921),(1153,4464440855001540362265),(1154,7583834159),(1156,901179),(1157,869299194237984922),(1158,139104396091548),(1159,37782510954678263807524868),(1160,77380587593328782959190185),(1161,2535556239680228522417174035349508),(1164,7890137142913954516684994110423046),(1165,116555816755284),(1166,14499483139698522718212),(1167,72846082535912671397937305),(1168,9335137974922652352688),(1169,7584178244),(1170,463904850238128169),(1171,869298094726176922),(1172,8264952076524132671509),(1173,61026653847599),(1174,14228717765),(1175,60480320782378),(1176,1139527815861182617),(1177,68726859587658),(1178,62129789820970),(1179,1071985917487964323),(1180,65289410719595254227607702),(1181,138554169589830),(1182,53882177364018),(1183,544971293200793622),(1184,1153060608599883932),(1185,7248601124),(1186,53881774612516),(1187,14228742341),(1188,562982392772861988),(1189,1153060608667033781),(1190,8892402623947866644649),(1191,116554340130821),(1192,6107602949),(1193,62129319616557),(1194,62129789788217),(1195,98959805005829),(1196,14647174186978827886626),(1197,6912770084),(1198,843781),(1199,56631426146377),(1200,5),(1201,7584145470),(1202,1071985916682657955),(1203,46733002711075),(1204,77380144655277889508679840),(1205,6510305342),(1206,8892344059559786389657),(1207,46734747541533),(1208,8389140539),(1209,1139515171880214682),(1210,6107439135),(1211,59378191736873),(1212,647230),(1213,122608432963758),(1214,8120606751),(1215,663631),(1216,6510207008),(1217,973055026833125139580924854276),(1218,1058459725174702275),(1219,7584145446),(1220,6912786470),(1221,7382818886),(1222,7584145478),(1223,138554572750906),(1224,6913015887),(1225,508960089911664648),(1226,8120606725),(1227,1024113),(1228,309508586679016412410730823684),(1229,869297544769216676),(1230,696325),(1232,138551351476344),(1233,770113),(1234,129205166956638),(1235,901185),(1237,1139543212648136897),(1238,1139543212648046780),(1239,210474894582734991224308023300),(1240,123156108107928),(1241,5704851492),(1242,1139516820946329748),(1243,105561505710133),(1244,1139541563380555949),(1245,53332622417945),(1246,2693476858882863341588),(1247,3959881750),(1248,1153060608600088769),(1249,92369178271801),(1250,960675625444070579713356201988),(1251,139101912670389),(1253,59380205264969),(1254,117111142949012),(1255,8389140533),(1256,1024107),(1258,8892344075503443386521),(1259,46734747541529),(1260,14315015698961427202052),(1261,62129588314185),(1263,265743167897444377),(1264,1917053),(1265,8855491120852920500320),(1266,508967238280945737),(1267,35737886408742),(1268,6577340475),(1269,8389484604),(1270,7181344845),(1271,954868682508107829),(1272,131957099602011),(1273,528130862587728608763308392004059899494404),(1274,68726054035529),(1275,959370086870974617),(1277,1139513522209980564),(1278,7181492294),(1279,7248633892),(1280,53332421386299),(1281,7584178270),(1282,8389484580),(1283,1564766),(1284,131398552535110),(1285,5704925257),(1286,72846082639502610794053768),(1287,252230719546662932),(1289,1085497268340482223),(1290,1548413),(1291,864793386795024406),(1292,94015828377707),(1293,6577340469),(1294,292768064599400474),(1295,7382818851),(1297,59380540547113),(1298,131954281259072),(1299,15705047134),(1300,62128917299273),(1301,60480052543529),(1302,7382818857),(1303,3136198723250170396697),(1304,7584145502),(1305,118760544583775),(1306,9298059801251386400804),(1307,65289853013548929068187684),(1308,8892344063958034096223),(1309,1013427026294808741),(1310,14967070894),(1311,138554572701748),(1312,8389042205),(1313,8389091381),(1314,1941629),(1315,1058450378654703779),(1317,1013427026294808729),(1318,9445818464105330507901),(1319,7382769755),(1320,138552693104724),(1321,77378373745326615895974041),(1322,4161003543),(1323,105561505710139),(1324,770107),(1325,7181492318),(1326,46734613487624),(1327,7181320227),(1328,35738289086502),(1329,7584178212),(1330,7382507579),(1331,6107603017),(1333,6912884786),(1334,76170997605355808047456415),(1336,6510305345),(1337,138554572472344),(1338,72543814273095857009639482),(1339,66524614664214),(1340,58337681405927365620785305),(1341,5704851476),(1343,58830785093723),(1344,98967321780281),(1345,1153060608667033787),(1346,6912884789),(1347,5192801996408205302106557800194184),(1348,1085491219550183601),(1349,918840439003775129),(1350,884741),(1352,77379554359468630784475293),(1354,7822266265150013268120),(1355,7584178238),(1356,7584178250),(1357,7584178235),(1358,98966248038457),(1359,1252017190694215701),(1360,846779545894019226),(1361,14227890260),(1362,5704925261),(1363,1085498367852109997),(1364,138551351017535),(1365,18444620622986284244504678298051280902),(1366,1468225710895726663),(1367,981897980142665818),(1368,131954818129992),(1369,8855274886488088051750),(1370,7181320242),(1371,7527113854721228750996),(1372,9445872493555956514922),(1373,138554169557101),(1374,14351949740946371952644),(1375,9297969753449839820898),(1376,68726389317673),(1377,486421748863377444),(1378,7181492265),(1379,62129789821002),(1380,53332622811205),(1381,62129789821008),(1382,3758506015),(1383,53332622811209),(1384,130304276013204),(1387,50033483751449),(1388,30830486434547406045691932),(1389,139104395993275),(1390,6510305339),(1391,6308765755),(1392,7584145467),(1393,2515296122368746694291070814126084),(1394,2693476862731758125081),(1395,3800466178381506019334),(1396,382838407678042141),(1397,8634085131779922862176),(1399,1080992566315180096),(1400,131954281144384),(1401,59379332751396),(1402,115708965801159593283899495581450191814660),(1403,544968544220520489),(1404,752701700098635905929279029288),(1405,53332622712861),(1406,5704687635),(1407,105565599539302),(1408,15704457315),(1409,14124629597067598885097520321049706500),(1410,7583785007),(1411,6107603012),(1412,14499523693536048365572),(1413,15101321390),(1416,4382250252102630294481007007933782284495273988),(1417,1080992565509873716),(1418,131953475838004),(1419,128654940856372),(1420,683372221236001323004608028690),(1421,8633977048683709636666),(1422,1801489334609272867),(1423,116561655300165),(1424,15704457327),(1425,1967581912344453783094773048983556),(1426,76471457988107129974194213),(1427,10182981046451346538517),(1429,131955623321684),(1431,5132043901395920478018744649162834),(1433,1053937981793280162),(1434,123159329726664),(1435,8389042221),(1436,8389091373),(1437,846776247090618389),(1441,53881573204007),(1442,1342130966160039973),(1443,3578961117264740810777),(1444,13624737989),(1446,123157383282747),(1449,752701396169895885061033869320),(1450,1080962874736508985),(1451,8389091357),(1452,7584047183),(1454,7583703087),(1456,52232104517640),(1461,752701396169895883961522225160),(1462,51683154108442),(1463,846777897163497635),(1465,481941791085076530),(1466,6912958543),(1467,3578961118364319547421),(1468,131954281152606),(1469,30789681405974),(1471,14462675234789779685392),(1473,869297544567750809),(1475,1927017100693637863179502787624964),(1476,5503361059),(1477,8744810636617775857818),(1478,1342104577746755623),(1479,8191327255108472971401),(1480,103366643761309),(1481,382851052867067929),(1482,1139527816196120634),(1483,1062978718233223331),(1484,131954281152575),(1485,7181082669),(1486,1724175665335251888982071854546948),(1487,1751954682080706564),(1489,1004406083547381919),(1490,59380205002793),(1491,8855491096660711178348),(1492,53331682893849),(1493,139103321956533),(1494,445903097857089556),(1495,382851051658977300),(1496,68725181661234),(1498,544964694386090003),(1499,3578961118364051087389),(1500,3758506031),(1501,292768064398008357),(1502,292764765661839405),(1504,7584096335),(1505,292768064398032925),(1506,846779540793155666),(1508,6107602964),(1509,1139515171880214698),(1510,4464494904794943995929),(1511,869299194237984938),(1513,1139516821349032106),(1514,1541621604640814286542195166150660),(1515,306275564543836180),(1517,7584071727),(1518,77379554359467530467483801),(1519,1024077),(1521,490928097672495149),(1523,7822248249101095469207),(1524,62129655504975),(1525,4611978786491785912361),(1526,6912745519),(1529,925743),(1530,562985691307679776),(1531,50512935650458584662560384324313751572),(1532,13624737991),(1534,11073658953),(1536,6510092319),(1537,11216124833512066236456),(1538,59929893904416),(1539,490928097269751840),(1540,7248601156),(1541,959372836119945369),(1544,843823),(1547,752701396206807393104721936416),(1548,1071986469458370723),(1550,6936804533557734703141),(1551,11476992165),(1552,4362510374),(1553,959366237774971033),(1554,6913007695),(1556,72846562151259686955204774),(1557,3959881766),(1568,16108044350),(1569,837768498012176421),(1570,12483723315),(1571,2271892349728392386031920189931526),(1585,7181320251),(1586,128654940954676),(1592,8707921659766498492578),(1594,15101239468),(1596,2367765),(1600,103915929772194),(1602,9335137999664885350570),(1603,463901551501918253),(1604,255041340828965965948392701956),(1605,2210970833029067331860461986643972),(1607,4362412067),(1609,139101912670395),(1610,112163139592379),(1613,1085497818096607445),(1614,139102516650165),(1616,105563317805113),(1617,1139539911093215405),(1618,112163139592373),(1620,16107700318),(1621,104466222637213),(1622,837761897788293177),(1629,117111143178393),(1630,6936804533563641110676),(1638,1080992565509521460),(1639,427872753006354440),(1641,7822176154119836434485),(1646,15704457278),(1647,954862085169905721),(1648,900818889641361465),(1649,1135006073419169829),(1651,62129588461609),(1653,128657088340052),(1654,60480321019942),(1658,72846562344933714600403120),(1659,129758144225455),(1661,138554573144173),(1664,16913399928),(1666,76473450493255290950525104),(1669,138550948364351),(1670,1013430326172106902),(1671,846776247090618516),(1672,138554169589871),(1674,128655745876030),(1675,138554572800064),(1676,138554169950332),(1679,918837140468826260),(1680,131953878499438),(1684,954868686601961556),(1685,13893099706),(1688,1053947878404079679),(1689,12148048029),(1690,128657088217150),(1692,8855392020768249675860),(1693,128655343607866),(1694,544992183921819689),(1696,102266662002808),(1698,71335294173757310892351652),(1701,756688308402659385),(1702,62129789599789),(1703,846777897163530409),(1705,1071986469458575557),(1711,131957100331102),(1712,16107651166),(1715,1080966177231274096),(1719,131954281005115),(1722,6641584531752889368628),(1725,1080993668713267402),(1728,959372836052836505),(1730,1058450378587398298),(1731,12885737535),(1732,1058458075168858268),(1733,128655746220095),(1734,128654135648296),(1735,1053934678694412328),(1738,53880633597987),(1739,105564391546937),(1740,12885884991),(1741,954862088324022309),(1743,138554169589859),(1746,20771155063102444179231957740838502404),(1750,9298167925029462835294),(1756,122060287819799),(1757,68726054101069),(1760,122060286779415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f425385eb0511 0x742798533007a 0x1f5c54540398072 0x17cc00e810b0072) (w 0x1ae29981628073 0x443238d5309d9 0xfcc1d683c50d76 0x191406e868b0142)) (q (w 0xe41c487d70bd6 0x69c2f98533007a 0xcd400e806b0216 0x43c2d787ae8073) (w 0x4d468682ef05da 0xe40058555194a 0x7403581a7007a 0x2424446401d866a))) (q (q (w 0x24244474039949e 0xb3c44b40398072 0x23246cf8a3480d7 0x2a9c63a4087940a) (w 0x28602986f08137 0x247205dc05313b1 0x14c37440dd80a6 0x18602980608217)) (q (w 0x1b6a087c0530dd9 0x14c03e411580a6 0x14c375407d806e 0x14c36e4121806e) (w 0xdc2444135806e 0x14c37a416380a6 0x14c47e419d806e 0xdc36841a1806e)))) (q (q (q (w 0x7e601b86d88373 0x22108c0370da9 0x14c5554009806e 0xdc487422f806e) (w 0xdc0298b228473 0x14c01b8b028497 0xdc0298af4849b 0x14c01b84b084bb)) (q (w 0x99e01b87da84c7 0x2c22135c0371579 0x14c5c34289806e 0xa6e0298b7e8523) (w 0x1e5a159c03705ad 0x16c216bc03700a6 0xdc3d942f5806e 0x14c01b8ae686ab))) (q (q (w 0xdc0298c4686df 0xfc60298c88872f 0xdc21f9c0531915 0x103a1b8c053006e) (w 0x2e7a206c03700a6 0xdc3bf440f806e 0xdc3c9445f80a6 0xdc6d2446580a6)) (q (w 0xdc192446980a6 0xdc38d432580a6 0x71601b81c488d7 0x2662236c05317a9) (w 0xa82244c053006e 0x27ca150c03700a6 0x14c571449b80a6 0x12f602989828963))))) (q (q (q (q (w 0xce02980370065 0x1c7a261c0371621 0xdc13a44c980a6 0x14c009427580a6) (w 0x126602984988027 0x133601b80531739 0x36e01b805301b5 0x6a601b80530351)) (q (w 0xade01b8053056d 0xb8a0c4c0370311 0x14c3f642e380a6 0x806029820089a3) (w 0x123e01b8053091d 0xb6e01b805305b5 0x135e02980371225 0x1ee029803700f5))) (q (q (w 0x13b601b80531231 0x13ce01b80530e75 0x26ba27ac0531389 0x202291c03700a6) (w 0x19b2040c053006e 0x322a2c03700a6 0x1cda006c053006e 0x3ba029c03700a6)) (q (w 0x58c05d4037806e 0x174c12b84c881df 0x2ea2bcc425128a 0x296424c45af8372) (w 0x67224cc5430a82 0x27c4b4454383f2 0x1ab438680ba813f 0x2a04186886c8b63)))) (q (q (q (w 0x178e03586a2861b 0x4a104c20911d5 0xc4443f45eb8c32 0x75c3fc45f791d6) (w 0x1ee432c87bc8c17 0x21e45e5888c8c33 0x18fe0b186f68c67 0x20fc35883371979)) (q (w 0x2e8c2cb464581c2 0x112400d81fc8cdb 0x672046c08d0116 0xc6449244498e92) (w 0x1a1e5d589408d03 0x28a346c4471af5 0x105434640a3851a 0x105632a81a0851b))) (q (q (w 0x13c427b858d0021 0x1ec42d8458d99ea 0x16c402f81a88b63 0x1c343d8811702c6) (w 0xc945f688cc8353 0x3420d4c5990352 0x80c16985110212 0x323c182830104d6)) (q (w 0x1c0c05d832d07b6 0x5bc0078bdf022a 0x1ec438689cf0d7a 0x234c19683b717d6) (w 0xd5435141a98352 0x16c6087872e8407 0x12c19b866702d5 0xfbe19c83ee82d7)))))) (q (q (q (q (q (w 0x9a2333c327141d 0x15bc41f855d046a 0x324c0a08aa0846b 0x5062b7883f0aba) (w 0xfba134c5711219 0x1f9c5a640df81be 0x35c221851a87df 0x47421681668a37)) (q (w 0x8d4137851b139a 0x12c06f82730ade 0x15743f383ef0672 0x146e0b380bc87df) (w 0x1f942f481bd0435 0x4fc28d84130c1a 0xaec19c89cd0222 0x111e22389848827))) (q (q (w 0x29e40c2828d0a4d 0x434293428d81ee 0x33dc07c8321098e 0x111c14680110b2e) (w 0xaec209851d01ae 0x20fc2b782350d62 0x15743f389c10ae2 0x28c444840f98672)) (q (w 0x2254446888f0afa 0x14b41f787e70aba 0x19b45c78466821b 0x110c22389cd04de) (w 0x46a137c52d085a 0x59c1ab83e507c2 0x8d411b826f01ae 0xe3c41f856f0aba)))) (q (q (q (w 0x14b435787e7021a 0x12042d140d79382 0x8dc37989b90996 0x223c5ca8a28821b) (w 0x3e46b38b4d1112 0x15bc2ae86b1021a 0x14b435780d7107e 0x234206bc9c10fce)) (q (w 0x1f3a07cc8db149e 0xe42fa810d8c9e 0x46e3f388271ac2 0x22ca137c82701ad) (w 0x2ea2146c8b1104a 0x232c457884d09c6 0x157408d43218aba 0x225456e88d08237))) (q (q (w 0x1f9c2ae811b11b6 0x1984077411b904e 0x2b3c42f8b751376 0x238c22e88d101f2) (w 0x1f0445b88db10aa 0xa36215828c81f3 0xc84327885f04e9 0x22bc466884d0f62)) (q (w 0x20fc12280f9051a 0x209c3f3826f0aba 0x3e42fa86d281f3 0x1f9c413883f046e) (w 0x26d207cc11b071e 0x328c05c83e10062 0x27042ae883f046e 0x17d4086845c8173))))) (q (q (q (q (w 0x3e405c811a821b 0x9be18b88a68237 0x16ba13ac61d11b5 0x682067c0c7019e) (w 0x304133428d8e4a 0x5960b181648183 0x592190c40f0bad 0x299c464416592fe)) (q (w 0x25d408b81a087df 0x2a40a381288827 0x21d406688488253 0x117623c85ca828f) (w 0x131e01380230a29 0x44278858f08c5 0x29e05383008997 0x214a180c1f90ea1))) (q (q (w 0x58a28ac87f019a 0x219a28dc97516ea 0x2eec4a1458f9b1e 0xcf43b1459797c6) (w 0x233a005c6c50016 0xcf647088c306de 0x296469d8a071955 0x1964466857d00c6)) (q (w 0x1da42b18269067a 0x18e47d890d0ada 0x9a661581e5015d 0x23822d1c2c117b9) (w 0x108406785c90b8a 0x33ac2878511080e 0x2304466893d0d3a 0x20da210c619124a)))) (q (q (q (w 0x171627c85af9042 0x34143b482c10001 0x3194251856b1a76 0x191c1cf87f7071e) (w 0x14a000c06311f6 0xcf45cd89670fe2 0x18646328327039e 0x2c843b486b31b1a)) (q (w 0xc9e362894a80a7 0x2c193882700a5 0x14e47d864700c6 0xce434b878b07f9) (w 0x191c3b480530582 0x403188fb0d8a 0xeb4163842080a7 0xcd437083f918ca))) (q (q (w 0x363412282bf0612 0x168c41b83a10b8a 0x402981a7104e 0x191c36280630016) (w 0xce4529400191f6 0x14e23985408017 0x2dea031c07d0e5d 0x2442794327858e)) (q (w 0x223418e83b9059e 0xcc4572433d909a 0x84012820c8843 0x11ce0f6893e8043) (w 0xb4c2e2c70901e1 0x2fb42398d3d033a 0x10d2169c3b312f2 0x25a40bb81a50f9a))))))) (q (q (q (q (q (q (w 0x13dc364882f194a 0x253c1aa417789e2 0x17266a58846886b 0x4a2336cb73118d) (w 0x12541f9468d8e1e 0x167435386ab0472 0x106c2e9423980ce 0x51647f81448837)) (q (w 0x107c2e780370d45 0x1a6e135850e8b9f 0x1ec412b80bb0ba2 0x1b4639482aa8ba3) (w 0x28740c88193164d 0x1dac2c382e704c6 0x1ec13c86fd0242 0x25e41ec83d7001e))) (q (q (w 0xf3c25b8a6515be 0xb241a188d30646 0x53c23644b786c6 0x1b564ac819c8da7) (w 0x234a36cc2c10e71 0xb7c35446db8622 0x1b6c43c42df8baa 0x5ae29c816a8db7)) (q (w 0x1b762dc899109ad 0x38435583611a1d 0x234c18e884d0dc3 0x1fa403b46e58db6) (w 0x1de2878517017e 0x22bc01e831d1099 0x1aac1b08077084a 0x22f446986db0612)))) (q (q (q (w 0x19da374c89f0dca 0x1dc03084250eba 0xc241b0837d07a6 0x1a9c30e86270d56) (w 0x1b6c3d886e90d5a 0x1de46586e5117a 0x234c03b831b10c5 0xae323802a80ef)) (q (w 0x1b2436d8309149a 0x13dc43182c100ee 0x265c46887d9194a 0x227c4268863034e) (w 0x234c18b831d0636 0x22203bc0770db6 0xb3c5dc43d38aca 0xcf644688d3067a))) (q (q (w 0x1b9646a83a511a1 0xccc4318ce71199 0x1b944a588370f86 0xd1c1cf86c7119e) (w 0x1ba64cb86e591aa 0x136230ac615119d 0xb043ec858d034a 0x1b2446681ed10c6)) (q (w 0xe2418286bb0c8e 0x5bc03b89bf111a 0x23441e086bd011e 0x2332375c6e50dd2) (w 0x30a2376c8cf1046 0x1bac00883c3047a 0xc1444681e30dda 0x191c0b08077137e))))) (q (q (q (q (w 0xf0435e816f0d76 0x1bae37286e911a2 0x233c23d844509a5 0x67c562806f0022) (w 0x14bc2db88cd034a 0xafc36484f91616 0x234416088630572 0x189c06e44d38dd2)) (q (w 0x73438b86a70ddb 0x424083814b0332 0x10840f484f305fa 0x118c42689030086) (w 0x1bac1e785990f62 0xa7446986e500ee 0x134c45782c110c6 0x1ba446882b91616))) (q (q (w 0xcf40968926820f 0x3294037819f150e 0x166427884f70022 0xafc37280770d92) (w 0xb0426980510572 0x41e08386e911a2 0x1aa427b861119e9 0x233a0ccc361194a)) (q (w 0x33d20f4c8cd158a 0x1b9437488d1148a 0x16a46dc8108853b 0x163421b81870b6a) (w 0x115c21d86a70c22 0x13c0bb88630086 0xa7426a84f9115e 0x66448f884d067a)))) (q (q (q (w 0x1b9403b8599020e 0x41e37488d10d92 0x4260218b610649 0x16da0ccc5ab03d1) (w 0x6640cf81e98a5e 0x166408488af09f2 0x1ae42bd86eb0d92 0x41c32386bb077e)) (q (w 0xaa084c6e911a2 0xcd41fb402b8666 0x664084819f109a 0xeb4364802b10c6) (w 0x1b9437488d10d76 0x191c484888d0712 0xccc1fa402b820e 0x265c46a41078582))) (q (q (w 0x6661e1821e8213 0xb1c566892b09e5 0xac43c85990d76 0x2b34279421f875a) (w 0xbf613386a2853b 0x87e01586db043d 0x6bc1fa81a50fdd 0x4ba0d7c6c70fee)) (q (w 0x264008847b1006 0xcf204cc23d046e 0x2352097c3090672 0x6ba19ec997068e) (w 0x265c46a821f0ad6 0x6bc2cc812e835f 0x4bc4078862825f 0xcf4467802b10f2)))))) (q (q (q (q (q (w 0x87c4cb88d5042e 0x20b434783e6825f 0x1a2454841af8d92 0x1b242d781af121a) (w 0x87c09788d10eaa 0x4bc35588d4825f 0x291446a41af86c2 0x2641ac4217825e)) (q (w 0x85c1ab8a470c0e 0x87c521888d035e 0xac43c812f11aa 0xae09788d513c2) (w 0x282097c2c71771 0x6be4df809101da 0x16e460889910649 0x1ae446686bb02e2))) (q (q (w 0xae01586470b32 0x4f401a83bd1001 0x184c49185f90cf6 0x21e210bc953101e) (w 0x39c4fd421f874a 0xef62528962867b 0xac44f89711119 0x2a9c11b868487cf)) (q (w 0xf9c355836113c2 0x22f44688c750056 0x223425b821e87cf 0x23441f388d515b6) (w 0x20ea10fc02b113e 0x87e45e821f132e 0xf9e01589cf113d 0x22341f38adb11a9)))) (q (q (q (w 0xac44f88d1096e 0x161c03c826087cf 0x2ec06e87670e56 0x16643d881a917be) (w 0x1aac1bd89791346 0x87c18b83b30e1a 0x1e6015889f11a6 0x21e403c83a511a9)) (q (w 0x144a03cc8d107ce 0x76c41b41a9842a 0x1e41de88cc842b 0x2ce426b402b8056) (w 0x1d1410fcc2500f3 0xe6400b426196ae 0x25945238d850efa 0xef631682348733))) (q (q (w 0x234457083991119 0x26921ccc8cd077a 0x290444684d70b02 0x30943d88b371486) (w 0x1aea1f3c02b1196 0x8fc3238bcf094a 0x2d5c26b43f592ca 0xfd44468b390e8a)) (q (w 0x235461283e710f2 0xac46587b10732 0x2d5c03c4399919a 0x1af42c0857f00f3) (w 0xf9e01588cb0f62 0x1aec0868827078d 0xf9c46a802b0d7a 0x23341cc83ad111a))))) (q (q (q (q (w 0x14ac07d8526821b 0x46c05c80d70876 0x1b3c4c6857b078a 0xac1de88d10d7a) (w 0x4343c48399075a 0x9544a140fb919a 0x50c30886a909ae 0x191c2c0881f0c12)) (q (w 0x234435d89a512f2 0x8fc07d88d512c6 0xac46587b1021a 0x3ee1cc83ad119a) (w 0x26b2086c5710281 0x17bc30a4141873e 0x18ca1ccc8d111aa 0x2a5c54d83ad1432))) (q (q (w 0x23442f782d90a6e 0xe7c04f43998732 0x2b14466409f8d8a 0xe661cc809f10c6) (w 0xe661cc89d111a9 0xfc21dec3331369 0x213421e885f1322 0x261c4a288af003a)) (q (w 0x2e44cd88bd0382 0x234c3d885b90072 0x193c01588cb073e 0x233c0a088d1119a) (w 0xef405f83330732 0xe451688628073 0x50446888cd0c9e 0x19da01cc399119e)))) (q (q (q (w 0x1e21dec517084a 0x233401c88d50f62 0x2abc096880680f3 0x2f3c485823d0132) (w 0xe644678199148e 0xccc0ee412d8712 0xf1e1c482f305de 0x223447f8c2500f1)) (q (w 0x1e6466802b1196 0x1740a7814d0779 0x96439887590706 0x22f435386ab0707) (w 0xef646a802b1196 0x21448583df05dd 0x182426084810132 0xf1a04cc3890c0e))) (q (q (w 0x2a9c04c84d901c6 0x233c07d8079025a 0x7b439140998732 0xffc4318211006e) (w 0x242c4d881330df6 0x19942d58a1f0332 0x360442680990c8e 0x6840ce83bd01f6)) (q (w 0x23fc6128c1102c6 0xf3c01588cb0f62 0x1dc1cc88cf05b2 0xd0c466803911aa) (w 0x1e633880790712 0x1e446880390211 0x181c59a86948073 0x2cdc47f84d680f3)))))))) (q (q (q (q (q (q (q (w 0x1ec404cca41184a 0xac01c88791196 0x3ee2248aac81c7 0x296c1588745184a) (w 0x19642e086a30bbe 0xe443c888d0592 0x85a084c02b1196 0x2342096c5b90c92)) (q (w 0x38c46a882715c2 0x3ec4c64133911a 0x28c41588745184a 0x1104504807481f7) (w 0x23443a586c50c5a 0x309407d8501026a 0x2d342d382b10e8a 0x38c46a803910f2))) (q (q (w 0x233c45785b9111a 0x232c09988bd0212 0x72400640fb8056 0x10942dc894503a2) (w 0x116424a8464801b 0x7240e889cb084a 0x148a084c5b9128a 0x1141948b9313be)) (q (w 0x25140e784250212 0x1a6c36f41098b72 0x1ec44a281c90212 0x16e4446803910f2) (w 0x42607d842511a6 0x233c41387f311a1 0x112c08488bd01f2 0xe401588cb01f6)))) (q (q (q (w 0x4b207cc0e311aa 0x209c46888cf079e 0xe443c80e311aa 0x17942e1844081f7) (w 0xd7c2ef41098bc2 0xefc0ce87490b72 0x1ae40b8857f058e 0x21e401588cb12c6)) (q (w 0x209c468864f0072 0x235407d811b0896 0x32ac1a040fb81c6 0x682096c6c5071e) (w 0x17840f983f1097a 0x1ec42c0857f0b72 0x1ae4327802b1196 0x21e409688d10c9e))) (q (q (w 0x3ec45e80f90072 0x38e07188d50056 0xfc44b78c8704b9 0x7c40f98a070b02) (w 0x12b4163831105fe 0x22f407183ad0332 0x232c3d880f901f6 0x234c01c88790056)) (q (w 0x7d40b44039919a 0x16043b686b881c7 0x3ee16681f881f3 0x4b61ab8237107d) (w 0x343a004c0090ddd 0xf54106413381c2 0x7d64d98677008e 0x232c0fa81c70ba1))))) (q (q (q (q (w 0x42c37180770056 0xdf431380610eba 0xe444f837b0f62 0x2ec406d851080ef) (w 0x36e353862704d6 0x6b4299852507d5 0x12c2f3818701b6 0x109420f88af0cee)) (q (w 0x1d7405d88d10832 0x1ec41be862700c2 0x1dc431833706f6 0x232c01c889f0d4e) (w 0x21e407e89970056 0x143c21c851680ef 0x189c085870100ee 0x1ec41bd837d0d4e))) (q (q (w 0x3f445e8039113e 0x36e115816880ef 0x227a0c3c69d1759 0x23320d6c03912e2) (w 0xd9c03d80bb0f22 0x64c5a383db06ca 0x2b7c53283b10f62 0xac01c889f1196)) (q (w 0x24c4134886283eb 0x21e447f81f5109a 0x227c01588cb096e 0x6b60d688d50072) (w 0xb3c0578003045d 0x299447f80af92f2 0xe444f88cb0762 0x30143a041f58056)))) (q (q (q (w 0xd9c03d80bb084e 0x64c5a383db06ca 0x22f41d887b103ea 0x6b456f8a6511fe) (w 0xe444f802b1196 0x234c01c889f062e 0x235403b86aa835b 0x7d616988cc80ef)) (q (w 0x4cc43186bd0b02 0x223465d84a70726 0x227c25280fd035a 0x234c01588cb0072) (w 0x8ba03bc2d900ee 0x14443a682178a06 0x85e35082168593 0x58c54f82830609))) (q (q (w 0x2ac05342838e0a 0x3440a78b76814f 0x29e14186fd014e 0x25e4055c2170a22) (w 0x22f460080d18d76 0x227c18b802b1196 0x7d210bc8d30072 0x85c09988631802)) (q (w 0x3f42528077072a 0xac4658039113e 0x6b444682d911a6 0x19d45fb84e680ef) (w 0xe1c02e814f0b4a 0x94439487310eb2 0xf6c1ec827900f6 0x234c19782d90d4a)))))) (q (q (q (q (q (w 0x227c01588cb0326 0x301435341f58072 0xf6c13c821788d2 0xcbc3d886ab06f6) (w 0xac465819311a6 0x235213cc039113e 0x1aec4bc827903ea 0x1dc42681ad0d7a)) (q (w 0x232c01c889f1802 0xe425240778056 0xe42528076835b 0x7d610b859e80ef) (w 0x175c10884011315 0x165c0e882cd0d6e 0x85e2dc8323190e 0x99413cc0b1045d))) (q (q (w 0x17743c882c70616 0x6b45db86bb0176 0x58c19187b1042e 0x30045f68c250342) (w 0xe444f807710f2 0x232c46988cd0b72 0x259c37c42838056 0xa0c00180071712)) (q (w 0x2fb461281a10646 0x227c03b88791802 0x233401588cb0072 0x125c258400391a6) (w 0xc0d686bc8057 0x227c03b88791842 0x53c17140038072 0x73c5d2866705ca)))) (q (q (q (w 0x1de1918bbc8073 0x2e320d6c68b02f9 0xa3411442838e4e 0x6ee0dd8b32851b) (w 0xea200ac015116d 0x4cc61189310726 0x1332169ccbb094e 0xbbe28785110196)) (q (w 0x2f200fca3d003d 0x6140c0855109f6 0xca609a8780860b 0x17ec4348ba510fd) (w 0x206c46343418ef2 0x1ac535435f9172 0x328418a88a886cb 0xe6623c8546862b))) (q (q (w 0x15042a3816d0165 0x4dc0ca83048167 0x9c400f801114da 0xcac12f8bdf08d2) (w 0x1aac441889706f6 0x23cc3e289cf12e2 0x23742be80030af6 0xc74428401f9346)) (q (w 0x65630788f082db 0xa138c6690005 0x32b444b43058aa2 0xea666f88c68657) (w 0x23aa1decce11171 0x243432143d5895e 0x9be13788ee87bf 0x83a1f3c9950f89))))) (q (q (q (q (w 0x1b1c488420f8666 0x5ee295817a87d7 0x2ada06fc53901bd 0x9426443f580da) (w 0x10e601384cc8843 0x25a1d0c6c70741 0x8c06740978482 0x90619889bc819f)) (q (w 0x1f0a029c4ff00a5 0xc8c310443d84da 0x11261a18d608647 0x4ba22bcbdf0911) (w 0x1c1e8412f8622 0x86010849a87a3 0x12aa02cc0590401 0x8c2a242018946))) (q (q (w 0x11e623f800288b3 0xa23dc4850005 0x120c001447f8b26 0x120e2a980028903) (w 0xa242c5550005 0x156400144898aae 0x128e2c480028937 0xa252c5950005)) (q (w 0x157400144ab8ac2 0x4de09b8002895b 0xa098c1310005 0x158c00144af8a9e) (w 0x12f62af8002896f 0xa260c55b0005 0x14f409f40038272 0x4fe29e84868273)))) (q (q (q (w 0x62243c53d0915 0x14f400b40198a7a 0x122e29e8572802f 0x15d2264c53d0aed) (w 0x1a8405944cd8a7a 0x21e2f780868167 0xaba02cc05b00b1 0x124c19242a98552)) (q (w 0xc4c43642af8966 0x7bc09a4313862e 0x11043a3874b0422 0x23ac30988ee83df) (w 0x12ce38c88a68927 0x62e0c8818b01dd 0x22a20bfc17f0271 0x287c23544d394ca))) (q (q (w 0x23ac0a988e488d7 0x1ad425587f682a7 0x4227dc6c509ab 0x134a252c4a508fe) (w 0x23742be8b2109f6 0x124c55d861102a6 0x17fc20489fc82a7 0x6843a785bb125e)) (q (w 0xb0423b866e89a7 0x25e40d044778d8a 0xa040dd45139802 0x12ac03741bb86ba) (w 0x166c3628a828a4b 0x2aec2498153112e 0x15f411c41538c22 0x14f607381ba8a6f))))))) (q (q (q (q (q (q (w 0xa32292c4b70a49 0x8945e7427d84fa 0x15160f88306851b 0x153e0a985671575) (w 0x54c55d83a50925 0x220c58085a68aa3 0x231c27f88970aa2 0x2aec0a984890a9e)) (q (w 0xc3e18788568a9f 0x154665284f708c5 0x5d44798adb02a5 0x82a0a9c4930a9e) (w 0x1322105c0430632 0x225a18cc06d00d2 0x2f24244449386ae 0x153e0fc875a8993))) (q (q (w 0x179c16082970225 0x16040f7429780aa 0x28c428085030976 0x154e32785df0d46) (w 0x20da2aac57d0289 0xaa22abcbdd0576 0x19f46a68b5d00c6 0x18e2c0857f0d6e)) (q (w 0xaa627183cf1452 0x2a2abc6c70aad 0x9b45ee400b8746 0x14cc49c426d8576) (w 0x156652288848747 0xd1c589455b8622 0x1b1c13688368abb 0x156c186880504db)))) (q (q (q (w 0xea40228a5c8abf 0x1af427680d70dbe 0x2c4c15484e311fe 0xef42ad861113ca) (w 0x3f42af887b16aa 0x201418681ff0622 0xef61b7887c8553 0xea41a3887b096e)) (q (w 0xc44402827301be 0x21f2154c2a9061a 0xc4454b82f7130e 0x28fc5aa82a90bee) (w 0x29ac47242a98622 0x12dc16384ed89fe 0x220c13980df0752 0x201418682a906f2))) (q (q (w 0x724180880081bf 0x4f460485d51532 0x1f14281850111ca 0x4f425688c6827b) (w 0x2c0450d86510c22 0x23741bc80df0bee 0x37e15488ef1106 0x3402136c26d0c75)) (q (w 0x201406f826d068e 0x2bca06fc30d0552 0x35c1d48b1f05c2 0xb1c30886a31602) (w 0xaa406f88b91106 0xb861548d01100a 0x9b2180c2a91a01 0x8244f2426d84f6))))) (q (q (q (q (w 0xc0413688dd0c22 0x22e44778805061a 0x174a136c2a901be 0x9b406b827b963e) (w 0x2014170869d0602 0x37e06f82a90c22 0x9b654e830f1105 0xb0448686c50015)) (q (w 0x37c40283790017 0x1082154c30d04da 0x174c2ec85bf04aa 0x37c005855885c3) (w 0xc34188880504da 0x1aac44240df8552 0xc4440287550553 0x1af42be84aa8603))) (q (q (w 0x1fdc1c788710772 0xc0443d86ab110a 0x21c2180c311100a 0x1b1449084d515ba) (w 0xc3e160873910f6 0x201418483010552 0xc3418880df04da 0xc443528a3f0553)) (q (w 0x2be417b81088603 0x1cbc43e8b150d76 0x23fc0ce807d0e92 0x7fc40283cf1782) (w 0x2d54186831117e6 0x21c41c783f68213 0x157435d8909075a 0x42443d81a70d8e)))) (q (q (q (w 0xaa413688050612 0x4261888301110a 0x1ba154ca4f0959 0x181c553830188f2) (w 0x50c1b9887106f3 0x15663ce86290176 0x8ea17bc2f70d75 0x58c35385590c8e)) (q (w 0x2f7c6088c2511fe 0xf3c41388850aaa 0x1ce443d80df01fa 0xc2413688050582) (w 0xc34188810906c2 0xdce1b983828477 0x23fc31481630176 0x2f7c3538c11184a))) (q (q (w 0x8ec1d4830f110a 0x19c43ce80df079e 0x2014160873910f6 0x4241b0830904da) (w 0x33b2084c30d0622 0x4242fb8c6505ee 0x2552084c31110fa 0x21f40848b55162a)) (q (w 0xc0430341098622 0x23fc20a86b88477 0x195c20a42f797e6 0xc3e31288f28603) (w 0x2fcc35c82b30d75 0x1aa41c080dd0567 0x22e43e284df061e 0x187433c88f30c3a)))))) (q (q (q (q (q (w 0x42447988ef1106 0xe0632788e4861f 0xc3e08488ef061e 0xada20acd4111e5) (w 0x287c2f085df03e6 0x137e3aa855683e7 0x155e06f86b5061d 0xe3c44b8ae111dd)) (q (w 0x239418788050aae 0x18c35d45578212 0x7fc40283cf1452 0x2374271864f061a) (w 0x201447285570d8e 0xc3c08488b911de 0x664257854c80c7 0x225a187c2370de6))) (q (q (w 0x13b41d444af9536 0x220c163856f0956 0x3a41d144e38212 0x13a2074c5330096) (w 0x168418743a3837a 0xf945e9872c861f 0x23941d1864f0d6a 0x12dc03782bb01d2)) (q (w 0x220c163830909da 0x37c031804b11de 0x1fdc084830d04da 0x18e1d4880509c6) (w 0x15f447780d70dad 0x137c46e8063095a 0x424402830d04da 0x124a031c1091a02)))) (q (q (q (w 0x1b144798c811486 0x1ff40de81f70f0a 0xa5c02a80750226 0x220c06f826d0bce) (w 0x201403182c10212 0x170416f40e9861a 0x23940a985f71106 0x248447942978212)) (q (w 0xc341608309052e 0xa5e0848063100a 0x17040a9882704f5 0x201447985f711ca) (w 0x225c521810900c6 0x4240748883052e 0x23fc08b80ee852f 0x15f45ef8c25166e))) (q (q (w 0xb7e47987c51482 0x23721d4c47b0c0d 0x23cc44187c50132 0x18c14b88e5012a) (w 0x86a04cc109100a 0xeac0ad808d0d06 0xf14088852708c6 0x16ac332818f0b22)) (q (w 0x14c44b686d90582 0x6742e28306811b 0x32546a041118142 0x1b640468cf509ee) (w 0xa5c04a88f30132 0x42406f826d0612 0xc3440280630582 0x207c001406381d2))))) (q (q (q (q (w 0x1832046c1310752 0x2dbc042409988f2 0x86c2f3804e81bf 0x16cc1fe40e98432) (w 0x9c465282bf0c62 0xe345c84109890a 0x12b20adc81f047e 0xe7c605418f92d6)) (q (w 0x86e25985d28433 0x9b61898d971151 0x88a14bc3151262 0x3212111c04f0bd2) (w 0xc414943078b56 0x1ac441f81df0676 0xc3631682350426 0x6f62f481bd0439))) (q (q (w 0x3cc4b587690f35 0x22c24f80968627 0x6e00d8b8b0032 0x22e68f81330485) (w 0x90e17981db0525 0xa4e4508769134d 0x289a1c6c0a11311 0x159c25682930afa)) (q (w 0xbcc0ec82428757 0xf96079896a8487 0x6ba121c243107d 0x205c46b8979059e) (w 0x25ac079884f111e 0xa5c18680f312c2 0x159c10986cf095a 0x18d411a808507fe)))) (q (q (q (w 0x8d612183ab107e 0x10400c813f060d 0x328c11b83f5012e 0x2d243f289f6852f) (w 0x8d407082971976 0x15c425685670d9e 0xeac31a82130ade 0x25c00b4307907e)) (q (w 0xa4a00bc2331542 0x105a119c8fb149e 0x110c0bd84ef090e 0xc419d80850bce) (w 0x1474256856f021a 0x159c25682330626 0x3ca018c243060e 0xa4a042c3ad1796))) (q (q (w 0x307c256808512d6 0xc42b3813313ee 0x149c0b981188063 0x59c05e817f0272) (w 0x76428f8297085a 0x20fc2b8856f0d9e 0x14e41098567095a 0xc1c01880e105e6)) (q (w 0xa140504031846a 0x2f61d888948143 0x223a086c1b30841 0x327401841198762) (w 0x4ce13e89348063 0x23604681370b55 0x228209bc3ad0259 0x15f414941198232))))))))) (q (q (q (q (q (q (q (q (w 0x5ce53888a88273 0x4bc61080a108bd 0xd4c07682c70766 0x1614427887b1142) (w 0x17bc256857d0b06 0xeac3c486cf0ce2 0x286018856712c2 0x1af41d686b10259)) (q (w 0xeac3c480a1025b 0x6740e483548143 0x16e46088a370d46 0x1ed443d88d7058e) (w 0x14b42be85830b0a 0x4b6096878882f7 0xc440280a102f6 0x2861d58567095a))) (q (q (w 0x2842b3817311b9 0x99c2d340a1895a 0xf64093853f05ea 0x4641b1834f02be) (w 0x314450888f10f6 0x1fec402857d0f6a 0xc42b380a1095a 0x159c1f288dc8063)) (q (w 0xc605084ad0062 0x1af2050c4090a81 0x7bc1c640c5826e 0xb1c14286a30a0e) (w 0x49e0c585a48233 0x2e2a07dc2cb01f5 0x4ca09bc03f01ce 0x2a5c3258be902e2)))) (q (q (q (w 0x272c46141339406 0x7243d58133116a 0x20a0afc5d503a2 0x1a8c00a894505ba) (w 0x251400a415f82be 0x2cbc47440158baa 0xc4462848909fe 0x23a42dd815e82e7)) (q (w 0x13fc0b98881118a 0xd0c01888c50912 0xc44d3889c82bf 0x269c44d41738c96) (w 0x57c325817313b6 0x5ce0e4813282bf 0x22d40bdca670911 0x57e018815f1186))) (q (q (w 0xc445b817b1189 0x192c4ed8d2882ff 0x57c018817f0792 0x7be336848882ff) (w 0x57c0bf8d311881 0x5fe194866282bf 0x165c31587d509e5 0x1f40bf87751812)) (q (w 0x1a845054213884a 0x1222119c8b71256 0x12d4109423592ea 0x16643528233046a) (w 0x231435d88b70bde 0x2e640af803104de 0x84e139823a82bf 0x22cc2128b0709e5))))) (q (q (q (q (w 0x8ce32b864f0b32 0x8ee27282a10cfd 0x8ea121c4ff1549 0x52c288427d85c6) (w 0x90c26884c307b2 0x8d4119414b89fe 0x1aec0af80311236 0x5ec44e415f8766)) (q (w 0x57e0af889b0062 0x25120bdc4ff0911 0x3082119c6a30ee2 0x25e448289750daa) (w 0x23944b188ee850b 0x9f63ac827c852f 0x5c00d80d5026d 0xe5441b848915a2))) (q (q (w 0x2ad40d98132802f 0x259c099401b94c6 0xa862de80ce8367 0x248c4bf84270c7d) (w 0xa940e942dd8cf2 0x176203fc67f00fe 0x2a3413e8427164a 0x107c0d4427d89fe)) (q (w 0xa9627f86a301f6 0x37417184271811 0x1fa17ac1a102c6 0xabc2ec85d30b7e) (w 0x1d64171823b084e 0xfc4351407f82c6 0xe1c53082c70477 0x1cbc15583d71786)))) (q (q (q (w 0x165c0d0807d0e66 0x7fc47186610b72 0xabe5cc83430f82 0x2624654843b1465) (w 0xc1e23981ed01d6 0xc361ed8c0307b1 0x238c18382af10d5 0x57c29786a5046a)) (q (w 0x8d65cc8031118a 0x8d611a8b990d75 0x122411a858316f1 0xb3c566823a846b) (w 0x8ee44a87c11566 0x2314157c8e30b72 0x8d405e89790062 0x214205ec26f114e))) (q (q (w 0x1fc0c685111676 0xb6427f81a10e3a 0x67437181ff0092 0x193c5ac890512ea) (w 0x2f0c171827c80ff 0xe5403f8867054e 0x24145ac897502c6 0x1fe35b864f12c2)) (q (w 0xa1413380ed0065 0xa943e3830b1842 0x1fc43e82c712ce 0x6843278b2b0d6e) (w 0x2d644828975033a 0xc465489a712c2 0x57c05e844b0b32 0x52c18040338912)))))) (q (q (q (q (q (w 0x2cac1678acd09e6 0x24142cc889112c2 0x3cc3cd896312f2 0xce0198031017a) (w 0x2d0c4c3407f95e2 0x13fc35d88a30b72 0x227405e807f0912 0xbb2019c0330062)) (q (w 0x1fe3cd8395042a 0x1fa05ec3170065 0x20141848d9715e2 0xa5a019c033017a) (w 0x318a019c0331b32 0x2b6c019407f89fe 0x13fc4f48d3a817b 0x1de40798d350f36))) (q (q (w 0x2f624480bd0062 0x25d40a5cbb908bd 0x176c21a826482bf 0xbfc0ce81f10bba) (w 0x25e44ba8bed142e 0x3cc622815f0f36 0x17bc338803115b6 0x122405e83a500c6)) (q (w 0x13fc54240bd8066 0x22744518873031b 0x12241d28031017a 0x50c16b40338066) (w 0x184448685d50ba6 0x85627f896e817b 0x10e211ac6b31a51 0xb345cd85d7042a)))) (q (q (q (w 0x13fc2dd8ab50596 0x10e40d44265839e 0xe5435a41a9859a 0x9f60d988d884df) (w 0x68412e828912dd 0x24146008bc112ce 0x194443d42858646 0x200454c429790fe)) (q (w 0x6841448ab4854b 0x2c1435d8349044e 0x221c26d89350e8a 0x228457788a5114e) (w 0x23ec4d342278f4a 0xa961528922854f 0xd0c0da8249091d 0x2b1c26280350bc2))) (q (q (w 0x86c1138461126a 0x229445384b31146 0x23ec01882a7113a 0x250201ac7790066) (w 0x6d625b84ab138e 0x104a10dc3e70f39 0x15f45e48b6d0d1a 0x89e0da8c011402)) (q (w 0x8c0128bd70f39 0x12dc1094023804e 0x17d44d340259372 0x89a153c0330493) (w 0x2cac5274227824a 0xc40da82a7044e 0x89e01a80330d9e 0x259c5db859704b9))))) (q (q (q (q (w 0x198432f85810d6e 0x35bc0128894854f 0x2584471836f054e 0x191c01a88050492) (w 0xcc58a80311656 0x2cac58a8285044e 0x89c402824912c2 0xa42012c0310066)) (q (w 0xa2410b896f154a 0x259c35d8bed0536 0x269a10bc5b90bbe 0xa3c4b74025804a) (w 0x1aec17c8552844f 0x3600689870b72 0x228c1b781b510e6 0x227445088a715e2))) (q (q (w 0x1b3c01880250f4a 0x23ba012c0350066 0x2502124c0250702 0x324c01a80330d9e) (w 0x299444b84ab096e 0xcc46e88a90afa 0x92435c80250492 0xd60198292804b)) (q (w 0x92630d8bbb0ba9 0x139c1ec84251025 0x92405d81270316 0x269a093c75913da) (w 0xc5c093418b8d66 0x16042bf865d081a 0x18ac40d41278d6e 0x214c2d687910cee)))) (q (q (q (w 0x4d43ae807d0eea 0x9262cb857f0b02 0x198412480fd0155 0x15fc09383d511c2) (w 0x1de430c86b70b02 0x89426940ab85b2 0x362c1da8d87010a 0x9433880ab0d76)) (q (w 0xc4019818b0d4a 0x21601a857f0b02 0x2e6c03e828309a5 0x18f41a186bb076a) (w 0x2304359823510ee 0xa9c47040ab9186 0x49e10d8c65024e 0x1aec6c382170ec9))) (q (q (w 0x2ac10d8779024e 0x214402857f0b02 0xc40128671006a 0x2ae1f88b42810b) (w 0x228c32c8ced1a2a 0x2143d2889d114a 0xd42bf85810ef2 0xd601981390062)) (q (w 0x289a042c1cd0ba9 0x23fc0b24035806a 0x4a45b641278b3a 0x186c04241398a22) (w 0xd42cd40858b76 0x64c394830c806b 0x22fc538889c82cb 0x73656e888a8317))))))) (q (q (q (q (q (q (w 0x13fc09c4217917e 0x293a112c70f0273 0x362211ac8bf0d66 0xe541ae84b70956) (w 0x592124c62d011a 0x1d1425f80af02c6 0x34a452c83af0562 0x23041d983171116)) (q (w 0xa720b2c8bf113a 0x235c18b82cf1822 0x16040a54283911e 0x224418b82cf14b2) (w 0x1a843f580368297 0x1a8c1f889e6806f 0x15fc2c0819d006e 0xc5c2dc8c110d7a))) (q (q (w 0x64c05742858f42 0xc5c69e82ab07b6 0x15fc5f681630e52 0x71c4a2428f8b02) (w 0x914147429187a2 0xb3c25584b700de 0x17bc0a582850f36 0x9240b280f30506)) (q (w 0xc40128671006a 0xd412487fb0066 0xc746154285804a 0x140428183f10222) (w 0x1af4351857f0b02 0x228c2dc82cf1822 0xa3e3d288a1110e 0x9240b280f3050a)))) (q (q (q (w 0x9433880330062 0x12dc1bc4285806a 0x2fb44be84f28527 0xa6e46b887b0766) (w 0x2c406e8791045d 0x2edc35186bb0a26 0x165c61282c70616 0x2a8c43b83b317da)) (q (w 0x8be600821b1182 0x18b435d86470525 0x74421f80fa8527 0x259c144825d0d46) (w 0x6740d082270b72 0x361c1da8765184a 0xa6c600822f0526 0xcc14288050436))) (q (q (w 0x89e01a80250062 0x1a8c117c2890341 0x9762dc8c2512ce 0xb1c14983bf0782) (w 0x227445088731146 0x86c01a8025044e 0xc40198285100a 0x1a8c1f882fe844f)) (q (w 0x30044bc814b0b72 0x20141418c450436 0x1d1461283f08297 0x228c2dc82ff0b4e) (w 0x52c4508873110e 0x89c0798c4502ca 0xc414288050436 0x17bc01286710066))))) (q (q (q (q (w 0xd9c1ec414b806a 0x12dc03742278322 0xa0e649835d046e 0x109c28783f11855) (w 0x2992142c1630176 0x91411382850cc2 0x160425584b700de 0x237445487c50afe)) (q (w 0x366401888c70066 0xd4124889711ca 0x366435e814b004a 0x12dc30242278296) (w 0xc2413684ab138e 0x2341414227844e 0x1ec36842498c5a 0xf5c532827f048e))) (q (q (w 0x225c17d8363069a 0x19c42c084ab0492 0x23744548035004a 0xb1c0318d990066) (w 0x1af40a582271106 0x1a8a012c14b1b32 0x16e4608819d006e 0x1ed445f84ff11ae)) (q (w 0xc42be85830b0a 0x128201ac0250066 0xc40c5869906de 0x9601a80250066) (w 0x13fc1b788ff072d 0xce38580f08063 0xc201acc1f0359 0x318c47440318afa)))) (q (q (q (w 0x52e2b6868680f7 0x243469981570375 0xe620ddc39504de 0xdc38887510252) (w 0x254412186a3059e 0x13fc287841f0a22 0xb140eb833c8253 0x61c1744227872a)) (q (w 0x6a43514187819e 0x8b60f8822c848f 0x1c1c0d080f1064d 0x1efa124c21101e3) (w 0x5c1374205840a 0x15b401283470d8e 0x9b61dc84f2802f 0x9213fcb05159a))) (q (q (w 0x1c5454b4283868e 0x2fcc16e42859186 0x224c325861313b6 0x19ec127801a8527) (w 0x21fc58987dd14c6 0x13d42e7880a8037 0x6840b1819d04ce 0x324669424f8d46)) (q (w 0xe1214dc8c310ee 0x31c40582e704aa 0xa9e01283cf0d4a 0x5c27f807b1129) (w 0x1ee2b388c50912 0x2204163817b1569 0x159c46288e900f6 0x16141dc829280f7)))))) (q (q (q (q (q (w 0x5c1428d611882 0x159c03d85990912 0xd0c50d801a8527 0x13843bc807b0526) (w 0xa6a00dc2930ef2 0xa12155c02502f6 0xa4c00d82ab02f6 0x103a00dc56700f6)) (q (w 0x109404184f5018e 0x28c40b880aa80f7 0x11c458a85e112c6 0xd1c00d40c790fa) (w 0x2a6c438401b804a 0x1c544b1417b90fe 0xaae46282939182 0xb764348a2b11c1))) (q (q (w 0x20fa17cc48d10a1 0xc1e01282fb8d86 0x12b2185c4b9111d 0xc4e6af830b0afa) (w 0x372183c01b060e 0x15f40d089bb159e 0x2e6c09784ad024a 0x215445b88db12fa)) (q (w 0x6c10d88e91102 0x1d840b98a628647 0x22d20b9c64b149e 0x9140b988d90856) (w 0xd0c256883f052e 0xc1c19183130036 0x353c41f43078036 0x63a191c39f0666)))) (q (q (q (w 0xc9e46d88950772 0x46e012811b060d 0x328c46b860111b5 0x6c41f80c50afa) (w 0xc1e2568025071e 0x236446d817310f5 0xd0c41f824513e2 0xbec18384ad0036)) (q (w 0x99c08c4173804a 0x2c1443d88d70342 0x2d642c28b950afa 0x3940ea80a51ac2) (w 0x20fc2b886af0576 0x112c295856f0fee 0x5cc193821b0236 0x39601289c10036))) (q (q (w 0x3946af857d0615 0x92072c1730036 0x12b407281198646 0x2204215887481cb) (w 0x10ac424411b90f6 0x46c56b8855109e 0x22fc06481cc8237 0xc3a08dc11b02e7)) (q (w 0x12ac139806f046e 0xbc20e6c025096e 0x11ec26742458892 0x236c13f888e85e3) (w 0x259c5f982b684ff 0x29d444588891122 0xade031889510e2 0x191c0f180730439))))) (q (q (q (q (w 0x160415b89091856 0x311410d806304fe 0x91417880a50bd2 0x754496804f039a) (w 0x1bc13987f70576 0x39408d84ab096e 0x882039c0250036 0x242c1f185e90f0a)) (q (w 0x89c4da80e70c82 0xccc072804f1336 0x22220eac02500e6 0x113a10ec88b14ce) (w 0x6c072821d15ba 0x272c44441d583aa 0xfc14a421d9116 0x12dc255820f00de))) (q (q (w 0xccc072804f0bd2 0xfe0ea802500e6 0xe7c25b8d4f0425 0x6f2039c0250666) (w 0x31041d68bd30f1a 0x12dc255806f0576 0x39408d803f009e 0x2c6a08dc0250036)) (q (w 0x23ec1558d211212 0x46e072803f0236 0xe7c4cd853d1369 0x76c11141bd804a) (w 0x12dc255806f0576 0xccc0de8d5f0afa 0x9401f89e30236 0x28ba01fc01b01ca)))) (q (q (q (w 0x21ec49482c7175e 0xc0208dc063109e 0xc409c86b90e1e 0x13fc08d857d11fe) (w 0xd0c06481cd0273 0x17bc072801b004a 0x22fc27f811a83ab 0x46c2be8d608237)) (q (w 0x88e0ea8d608427 0x21c4448864f0019 0x259c1154227912a 0x1adc131835106d6) (w 0x31c03e87271212 0x89c2bf8581160a 0x18c10d8c4504fe 0x4bc12e422b8036))) (q (q (w 0x18c10d888111c6 0x1c4c57e812a848b 0x31c115812115d2 0xaac1138245160a) (w 0x17bc11185810afe 0x754622821304fe 0x6c07280630436 0x45c02981268257)) (q (w 0x4e408d857d1406 0x21ec5cd827c80a7 0x49e46d88d90ec2 0x28bc4dd82550311) (w 0x21fc16386bf179a 0x86c0318a0310a6 0x95432d824c8313 0x24451789bb0d72)))))))) (q (q (q (q (q (q (w 0xb1c35f80cd179a 0x624474888110aa 0x23820eac21b00c6 0x2e6c0d9400d801a) (w 0x23ec00681b38c26 0x9406481270436 0x394031812b0686 0x1d3c159400d8036)) (q (w 0x2c4c43f8acb054a 0xfc2258053001a 0x32409381d50afe 0x3940958343004a) (w 0x8ba006c01b00c6 0x334351812f08aa 0x220442a85bb058e 0x15fc006806311d2))) (q (q (w 0x32409381d50b02 0x18c10d80250686 0x3609580e50036 0x89a01fc2851189) (w 0xc2c01f88fb1212 0x39410d812b001a 0x258c46b400d8036 0x1af42be88db007f)) (q (w 0x39c48583ad039a 0x6c07281bd136a 0x36012800d0666 0x2b8446b40539ac2) (w 0x4ae2be8127911e 0x1641f8890105e9 0x224432786530c7a 0x38a02cc961108a)))) (q (q (q (w 0x30ac4df82cf0772 0x1c8438980e395c2 0x164582819d0242 0x49c2bf85810556) (w 0x164570816c83ab 0x16042bf81d50526 0x39409581ff024e 0x4ae00d800d00a6)) (q (w 0xee418e857f055d 0x231442a88db112a 0x6c07280530256 0x99c01c400d801a) (w 0xb1c5da805382c6 0x212c6cd82f70782 0x4e408d887710c2 0x2d6408b86bd12c2))) (q (q (w 0x39c1e340e59386 0x46e012890b1946 0x46c09c80e51189 0xd0c4d286bd075a) (w 0x3400d812d0bde 0x21ec032886481cb 0xbda095c8bf109e 0x2ed45668bc100a6)) (q (w 0x21844258d9b058e 0x14e5ed896110ee 0x219c0e783bb10a1 0x25845188bc1018e) (w 0x4b409589c300a6 0x2a52029c01b001a 0x8dc651835d07c2 0x6d425b84ab00de))))) (q (q (q (q (w 0x215209cc025071e 0x21ac462888100ca 0x39409c805302db 0x28aa029c00d025a) (w 0x218459588c11546 0x219a072c00d060e 0x258442d82c704ba 0xc1c09585811386)) (q (w 0x756029801b001a 0x2fcc0ea8065018d 0xc1c095857f12c2 0x394029801b001a) (w 0x73c3f882f88257 0x270c09588431082 0xc1c0b680e5001a 0x291c08d40e5801a))) (q (q (w 0xfa08dc025071e 0x15f446d811b075a 0x14c18380e50272 0x30401c403f8036) (w 0x58c12d88690cce 0x293c50182f7058e 0xefc2be829716b2 0x63c01184ad0782)) (q (w 0xfc4e1801b15d6 0x1944294039801a 0x123a029c1b310d2 0x17542fd8085038e) (w 0x216c58b8bf30bf2 0x2c4c3ee887f199a 0xe414d818900a6 0x2bac1a189c3004a)))) (q (q (q (w 0xe6006801b007e 0x2e9c0ae81cf0bd5 0x1f04474886b1102 0xf3c352833f0072) (w 0xd0c00689c3004a 0x27944154039807e 0x248c3098bc10afa 0x21a4501864b1532)) (q (w 0x1de416e405390ca 0xa3449a406591f6 0x21654b864b075a 0x192060c4ff1789) (w 0xfc012800d010a 0x2b1447140398072 0xfc01c88e910d6 0x2e546b04039801a))) (q (q (w 0xe4093818f0772 0x89417b403f8036 0xa2417e406591fe 0x68443381e501da) (w 0xb3c1dc8909015e 0x2c145708c2b137e 0x16042bf82ab00b2 0x270c09389611ac2)) (q (w 0x3400d8039007e 0xee469e88e2807f 0xfc4358895059e 0x93a006c039001a) (w 0x160c121821509fe 0x7344be82c717e6 0x3243da85f50d72 0x9406b801b004a)))))) (q (q (q (q (q (w 0xe6006801b10f6 0x7344588a670191 0x6c01c801d0172 0x31201cc025001a) (w 0x941c784ad0afa 0x1662be8064807f 0xe402c803f0191 0xe60e68343004a)) (q (w 0x13fc0608a0b1161 0x18c00e80b90192 0x3400d81cd0072 0x8201cc025071e) (w 0x83433f897708a2 0xe1412882e300be 0x58c3dd814f0e62 0xb1c4be81cf0cce))) (q (q (w 0x2fcc01283cf0d4a 0x22c45fe88be8043 0x9400e80b91706 0x19e430f8012807f) (w 0x73c010865512fe 0x219401f887b058e 0x941e786a50f6a 0x4b201fc34301fa)) (q (w 0x8443b405f8afa 0x16402f806590c2 0x8c1a180fd16b2 0x196011806480bf) (w 0x25bc35182a704cd 0x21616389670512 0x58c0d080c70e62 0x2f045f988ff00ca)))) (q (q (q (w 0x3f402f84ad0046 0x3401c803f0686 0x16840cc403f8036 0x9cc60f8bcf00bf) (w 0x196012839d1706 0xfe01c800d007e 0xe401f806500c5 0x6c40994039801a)) (q (w 0x21ec5cd893513fe 0xfe46c834b0ec2 0xa9443f406593e2 0x6843988757010a) (w 0x2fcc47f8163026a 0x324062c0231782 0xfc0128065095a 0xe4031801b0686))) (q (q (w 0x19634e8082807f 0x2fc53188b5002a 0x36044da81c10192 0xce401f801d1706) (w 0x5601c800d004a 0x18c14b8b590041 0xd0c2858053095a 0x312010c0630046)) (q (w 0x2bac010829b00b2 0x861a1802500c6 0x22d446180651289 0x26d40e080bf14c6) (w 0x7419a8b831b02 0x6c01280150042 0x5601c800d01fa 0x9406b80311189))))) (q (q (q (w 0x7342f7801b11b6 0x2512010c015001a 0x70421280bf0356 0x2e0c45b88c5136a) (w 0x8400e83350172 0x8600a800d004a 0x14b401cc1c9146d 0x1a8c28388ff0492)) (q (w 0x3f435c865b0b8e 0x15f416385bb0f82 0x23a400d84ad11b6 0x23fc122403f9102) (w 0x2204163803f118a 0x6c46d800d00c6 0x2312029c0150042 0x360445b81c1128a))) (q (w 0x16ec029801d1706 0x9400a802111d2 0x35c0124015801a 0x2bc4844021801a) (w 0x223c56680538772 0xcb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139539361538449519),(1,873801142919979098),(2,449219581772658368276835742474102397698069),(4,27203930368168594872877060),(5,9335137999112310694041),(6,139104328286329),(7,270367),(8,13825851550),(9,20605244905499224986651398806052306948),(10,139104328573049),(11,1139534415011471541),(12,878288799226093659),(13,16980508897),(14,905329640121507961),(15,76171219024834237972807745),(16,9335133494414513963129),(17,12080054277),(18,2072768),(20,6577365011),(21,307042983687591145357162283012),(22,831929559864841930209755471897),(23,3800358079344857653273),(24,504461438892073045),(25,1801456345233416210),(26,71335294191772259895804069),(27,218258762784772),(28,65289853013548929068187683),(29,56630956433458),(30,905329640121639065),(31,626470204061614889032454373432),(32,13893107903),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(41,32439351361560),(42,8892235973167320187033),(43,77378373691270222805057644),(44,508960090314416186),(47,8707921654819031834794),(48,1842014031989407748),(49,1474617),(50,8264979067332886675480),(51,68725987065885),(53,12483231795),(55,13691617436),(56,2804229382568962916361),(57,9335124487213111648346),(58,77380144857966262361792681),(59,544971292596912173),(60,596759038729742039198996168880),(61,2292157423033116538353135162458116),(62,222656339492894),(63,58829979689019),(64,11327987038219267693487300229837608219092011073540),(65,46734747705364),(66,973116385352493790930468773892),(67,1135023667752558628),(68,959378883769442473),(69,4807458500184335080863055276613780),(70,8892393622245230207066),(72,30789681274905),(73,3615944675205281366052),(74,1139543212648046712),(75,103366643761311),(76,1062978718434410586),(77,8892402629447035560123),(78,1157557611157856458),(79,1139543209829376169),(80,423388398255398979),(81,5192893617573409747063214486053039),(82,13020446739),(83,18445006028385555409308001761549811733),(85,255045269911666702982792331268),(87,4095456439979768791064),(89,10404373525824100786204),(90,8892393616748611903657),(91,64079857656638373778096279),(93,1747438439814627332),(94,76473450488675816765300754),(96,846779540793155669),(100,954869236425367636),(103,25692477869176789232009237),(104,240186059693386567749346770968),(105,10182981046451145187346),(106,873797844385079445),(107,76473413586243699258851481),(108,7158151941202839290006),(109,405663438806768332667537969678156092948503),(110,1769956437951479812),(111,64382458077957500022628501),(113,727993976539455950061675331624),(115,116558635663509),(116,72844569826326987182211224),(119,23576857594774246886965252),(120,118477608266539876015603730),(121,12886425663),(122,574468258713343456373684510871),(124,13503521123394619449375),(125,1787965339506991108),(128,4899495972),(131,77380144655278989490167977),(132,633898146565729612830996865114),(133,1783467236833591300),(134,22971509263769393049149468),(135,1823999633479925764),(136,2089281327771703519613607399800836),(137,70125113998057620156784793),(138,1805985234970443780),(139,770095),(140,139102516584617),(144,220457316237342),(145,1085496716369977517),(146,794703),(148,3911151146423391207454),(151,8120606767),(152,102814874558554),(154,224855362748446),(155,586854308603983972906508157077),(156,76473229015205876277117018),(157,901257829432726516781994573860),(158,2434168959532024121044806128001077),(159,927853687049044059),(160,1139543212648046773),(162,563003286044016664),(163,7379508360985335889941),(165,1153060608600187061),(168,8892344063958369771673),(169,15704457325),(170,6912860198),(172,633893007081312119729127932056),(173,8892402629444887863459),(175,277330609097690623591661895730),(177,213860246470686),(178,67707668182699877791039572),(179,106663500783767),(180,85232590976020240381853719),(181,67707705116723724418359449),(185,8265096214257095893076),(186,15704498285),(187,72846082607973014214877320),(188,131953275003048),(189,1053944579466600500),(190,864794495098929322),(191,33854018603831621241389086),(193,1013423178809458849),(195,2008169023540219681743914255351842),(197,1008922877649182804),(198,56630956433461),(202,138554572243038),(203,10625756950164884652056),(204,113262651236539),(206,217708537167902),(208,215509513912350),(209,633898146676459634463287673025),(212,242661940399106091659307532316),(214,8707921654269074694314),(215,2089281327771703564660599796473860),(218,1153060608599826522),(219,810740298816208948),(220,1751936541212688388),(221,9445872508951871316149),(222,76473192121717729059578008),(223,16107151462),(225,77378779596215884910428319),(226,33852800929542432855785502),(230,139103993028698),(233,10773132750418941878306),(238,94569275629730),(239,8892389092256921264297),(240,1013427027100213401),(244,9445746397715199762592),(247,76472860080287563480096818),(249,33249260510074384142188548),(250,37782510824066728862154756),(252,1787965338231652356),(253,128650914357289),(254,11678310562),(256,1153054009516752958),(257,14647156197320001077252),(258,72544183090872744565153845),(260,131957099790447),(261,328789163828887577),(263,7527140876318724554900),(264,1769950939722170372),(267,1008922877246529620),(268,1139527816666587289),(270,7822320309440153927738),(271,37782732329117947338653700),(278,49515893033451372258148164271476080675),(281,3615944689500274851893),(282,1053965472334831700),(284,4612122919272584740868),(285,4868238852424738483097901803749432),(288,4464440851152645595156),(289,6107603021),(290,594265624983481712592437002270),(291,29621818896375254859661340),(293,29319255237943735466819588),(297,8389410861),(302,2089328375235483358305293873430532),(303,138553499222189),(304,563006584780185604),(306,481935193612394537),(308,32439351451672),(309,1751946989861617668),(310,432395046210617374),(311,1153060608666984629),(312,15100903514),(314,1080987064260730976),(315,30789480030244),(316,2251552987628197921163255975444503),(317,954873080219271266),(320,103366643802266),(321,16980467937),(322,1053958873520414804),(323,53882177364021),(324,1769961388371099652),(325,123708951306390),(327,67706930285879595100536894),(328,12027741060702021165091),(329,116560715718740),(334,3542180220207316221998),(335,1080947481573720121),(336,29924050324257314389114901),(340,139102516002913),(342,11216124835161333678124),(344,6912696367),(346,15704498296),(350,72846340749793457857699976),(353,92367030673511),(354,1058449279075770522),(356,274848381272992561361494147092),(361,959372285894271129),(362,5503410211),(363,3136257270044453732370),(365,562999986904825860),(367,9297699501736257609781),(368,32643801340972504824741916),(375,25692699131016035308814340),(386,122059347935322),(390,752701396206816400304110895136),(393,9335133493865496617146),(394,12886147129),(396,138552693596251),(399,292763116193030185),(400,1751937640858533892),(402,3542202753600092225566),(403,9335133488367200059504),(405,102265856147513),(413,7859177769894965215396),(416,8633886966795356438570),(419,139103993340097),(426,1787979085415464964),(431,954873080219271271),(434,102262635290706),(440,563012081935671300),(441,64470093374100391902198507508867694621),(444,72846562344939210748952666),(449,7869852257732455685363212359254068),(457,112162871140533),(459,33853834118372088462589982),(462,106115020071065),(464,9335137992515241050272),(465,6789212563826541928584),(466,139104395993269),(467,9445872508402115453085),(468,1071986469458436186),(478,810701265348239412),(483,7121285485099551572116),(488,1468230108203786275),(489,1013427027100213417),(495,132507057299612),(500,918840439607877786),(501,9335137992515777994921),(503,1135023662652153929),(505,269893900516243570783747801092),(506,842272647731691668),(515,4631060530),(519,213861655527428),(522,138550948823160),(525,59380205166659),(526,918840439003750548),(532,11953868503918762827842),(537,66527366176809),(539,77380144655277889911382176),(540,3136257265096450080786),(542,130304477405357),(544,1468216364308684866),(547,129206509404355),(550,8389533799),(553,10182981076687983411221),(554,30789882634260),(555,562992838603137028),(556,15121631797828659573042212750714118162),(557,12483084382),(558,449219581772650937916258681642505426141205),(562,25692477878183988486750212),(564,309514329777694406795977916420),(565,272377941618959057069006979109),(566,188186231035255650212670308356),(568,12080406580),(569,4464575972337619640342),(571,5132046388158065648999045136867497),(572,129206375243866),(573,129206240960602),(575,14966972506),(576,129206509461594),(577,15101239386),(578,15101173850),(580,16980385882),(581,1008922878455021659),(583,235231277369251942769885536290),(585,855787294702895162),(588,37782400260715669468119044),(589,15100780634),(593,15101321306),(594,14966702170),(597,16980222042),(598,16980287578),(599,102262635372651),(600,307042983687591149205452980228),(603,16979828826),(606,14295474266),(608,14295867482),(611,5704925189),(612,139103321104404),(613,8892344059558712557721),(614,1135030265091162203),(618,1153060608667033690),(619,37782732243541308081405956),(620,132507057873052),(622,1135017065582338117),(629,138554572243055),(633,432395046411943966),(637,1139543212715155546),(638,14228693186),(644,14757800629119163580434),(646,8301940156211544694937),(650,8633886957998994792469),(652,16913399910),(653,1751956886003392558),(656,138554572865608),(657,3136320331435426938884),(658,16979951706),(666,1135039055815041089),(667,4612122917623317299204),(673,23576488659887275137712132),(674,56628808540182),(676,6107414559),(677,1135039060378615911),(679,1517749360589422596),(680,72846082666519809907663001),(682,563003285842690072),(700,1987886613936826247715452528852996),(709,7158151941202637955222),(710,5192893617573557325512256091717806),(711,128654135509032),(721,77380144799395826833367193),(723,53881573171253),(725,132507192090782),(728,1373639670742876164),(729,72846488553453819128053921),(739,58829979541554),(740,864783497633407033),(741,85232627959588627222331413),(753,102262635249746),(760,274750365541539848),(761,117110941851801),(766,138554573062240),(767,817073675336435017756311044138),(773,869297544567791779),(785,8389533773),(795,77380587593332631518388400),(798,7382818854),(802,9482765981702570713241),(806,64382716368401679103885474),(821,102262970974273),(823,77380144848957965675659438),(827,12396716474022498992160),(832,463904849835401241),(834,1076465876675813546),(837,1062978717293699247),(854,8389140525),(857,128657088438356),(864,58829979639870),(873,188186231035255650212670251012),(876,72846082535912671599206553),(878,4612149913380276371460),(880,959366237774880893),(881,3252489),(883,1058450378654703789),(886,14499703851815465615364),(889,1062978718233223341),(895,3219733),(902,8389140509),(903,3219739),(906,116560715481151),(910,3219749),(912,3252519),(926,16040935583),(930,6510043167),(932,3252551),(937,544967994061987881),(943,3219821),(946,105565196378164),(951,698225688355666536243392888860),(953,68725181620297),(956,1917027),(961,1135039055815106663),(962,12819161250),(963,110513401315385),(967,292764765661798420),(968,463924093101023257),(973,12886425710),(975,5192893616666457123424463413010607),(979,106115221594269),(989,66524480446500),(997,1135039055815041086),(1000,9298167925029462835233),(1001,59380540481577),(1004,72846082535912671397879968),(1007,72846082603469414788882585),(1010,1062978718233215141),(1016,382851601817575460),(1019,139101912703165),(1020,869297544567791780),(1021,12886425694),(1022,70125113998057619821199513),(1023,8389484612),(1027,1085498367852232860),(1029,382836758209134611),(1031,62129588052009),(1037,59380540809289),(1041,7181492286),(1042,62129319977051),(1043,139104395894977),(1047,72846082585455016682102953),(1049,12175328522440708546626),(1071,6509813785),(1146,138546787500102),(1147,123157785346142),(1148,4464485897595689050132),(1151,794655),(1152,46734747344921),(1154,7583834159),(1156,901179),(1157,869299194237984922),(1177,68726859587658),(1179,1071985917487964323),(1181,138554169589830),(1185,7248601124),(1186,53881774612516),(1187,14228742341),(1188,562982392772861988),(1190,8892402623947866644649),(1192,6107602949),(1195,98959805005829),(1197,6912770084),(1198,843781),(1199,56631426146377),(1200,5),(1201,7584145470),(1203,46733002711075),(1204,77380144655277889508679840),(1205,6510305342),(1206,8892344059559786389657),(1207,46734747541533),(1208,8389140539),(1209,1139515171880214682),(1210,6107439135),(1212,647230),(1213,122608432963758),(1214,8120606751),(1216,6510207008),(1219,7584145446),(1220,6912786470),(1221,7382818886),(1223,138554572750906),(1224,6913015887),(1225,508960089911664648),(1227,1024113),(1230,696325),(1232,138551351476344),(1233,770113),(1235,901185),(1237,1139543212648136897),(1240,123156108107928),(1241,5704851492),(1242,1139516820946329748),(1243,105561505710133),(1247,3959881750),(1248,1153060608600088769),(1249,92369178271801),(1254,117111142949012),(1255,8389140533),(1256,1024107),(1258,8892344075503443386521),(1259,46734747541529),(1264,1917053),(1266,508967238280945737),(1269,8389484604),(1271,954868682508107829),(1274,68726054035529),(1275,959370086870974617),(1278,7181492294),(1285,5704925257),(1286,72846082639502610794053768),(1289,1085497268340482223),(1290,1548413),(1293,6577340469),(1295,7382818851),(1297,59380540547113),(1298,131954281259072),(1301,60480052543529),(1302,7382818857),(1308,8892344063958034096223),(1309,1013427026294808741),(1311,138554572701748),(1312,8389042205),(1313,8389091381),(1314,1941629),(1317,1013427026294808729),(1319,7382769755),(1320,138552693104724),(1322,4161003543),(1323,105561505710139),(1324,770107),(1325,7181492318),(1327,7181320227),(1331,6107603017),(1333,6912884786),(1336,6510305345),(1337,138554572472344),(1339,66524614664214),(1341,5704851476),(1343,58830785093723),(1346,6912884789),(1348,1085491219550183601),(1357,7584178235),(1361,14227890260),(1362,5704925261),(1363,1085498367852109997),(1364,138551351017535),(1366,1468225710895726663),(1368,131954818129992),(1372,9445872493555956514922),(1375,9297969753449839820898),(1376,68726389317673),(1377,486421748863377444),(1378,7181492265),(1380,53332622811205),(1382,3758506015),(1388,30830486434547406045691932),(1389,139104395993275),(1392,7584145467),(1403,544968544220520489),(1404,752701700098635905929279029288),(1405,53332622712861),(1407,105565599539302),(1408,15704457315),(1411,6107603012),(1413,15101321390),(1420,683372221236001323004608028690),(1421,8633977048683709636666),(1422,1801489334609272867),(1423,116561655300165),(1435,8389042221),(1436,8389091373),(1442,1342130966160039973),(1444,13624737989),(1446,123157383282747),(1449,752701396169895885061033869320),(1451,8389091357),(1461,752701396169895883961522225160),(1462,51683154108442),(1466,6912958543),(1473,869297544567750809),(1483,1062978718233223331),(1490,59380205002793),(1496,68725181661234),(1498,544964694386090003),(1500,3758506031),(1504,7584096335),(1506,846779540793155666),(1508,6107602964),(1511,869299194237984938),(1519,1024077),(1523,7822248249101095469207),(1526,6912745519),(1529,925743),(1530,562985691307679776),(1532,13624737991),(1536,6510092319),(1538,59929893904416),(1539,490928097269751840),(1540,7248601156),(1541,959372836119945369),(1544,843823),(1547,752701396206807393104721936416),(1548,1071986469458370723),(1550,6936804533557734703141),(1551,11476992165),(1554,6913007695),(1557,3959881766),(1569,837768498012176421),(1570,12483723315),(1586,128654940954676),(1592,8707921659766498492578),(1594,15101239468),(1596,2367765),(1600,103915929772194),(1603,463901551501918253),(1610,112163139592379),(1613,1085497818096607445),(1618,112163139592373),(1620,16107700318),(1629,117111143178393),(1639,427872753006354440),(1646,15704457278),(1649,1135006073419169829),(1658,72846562344933714600403120),(1661,138554573144173),(1669,138550948364351),(1672,138554169589871),(1674,128655745876030),(1675,138554572800064),(1676,138554169950332),(1679,918837140468826260),(1680,131953878499438),(1685,13893099706),(1692,8855392020768249675860),(1694,544992183921819689),(1698,71335294173757310892351652),(1705,1071986469458575557),(1711,131957100331102),(1722,6641584531752889368628),(1728,959372836052836505),(1731,12885737535),(1738,53880633597987),(1739,105564391546937),(1740,12885884991),(1741,954862088324022309),(1743,138554169589859),(1750,9298167925029462835294),(1757,68726054101069),(1760,122060286779415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac52c80590e29 0x21444540598afa 0x1c3c39080e310e2 0x58c0d0819d0e62) (w 0x8c5e08bf3159a 0x8402c808583fe 0x3407e8c4500ca 0x2e600d801500c6)) (q (w 0x25bc351807b0101 0x1eec3f8880b154a 0x310c69c885d10e2 0x8c35280b9169a) (w 0x3f400a8063188a 0x86010801b001a 0x12b40bd80850409 0x1940108d5f0afa))) (q (q (w 0x3f400d8063188a 0x192010c015001a 0x2702011c88f059e 0x1ca032c0250c8a) (w 0x22fc484864714ce 0x8c18d886500ca 0x3f400d888f1162 0x34010801d002a)) (q (w 0x8640124023804a 0x222c4c9888880cb 0x1c84071804500e7 0x58c0ce870f0dbe) (w 0x2f0447f8bf30342 0x282c0e3828880f7 0x1e8444588891366 0x2fcc03d81a100a6)))) (q (q (q (w 0x2f0407e805911fe 0x540328025003a 0x14e011800d0042 0x2b8414989931165) (w 0x58c36f804500e6 0x3f418d88ff17e6 0x740328bc100a6 0x540108025001a)) (q (w 0x6c18940238046 0x2382022c023002a 0xa1458d8a9b15c2 0x8400e8023008a) (w 0x8600a800d004a 0x231452c85810489 0x3401280d70047 0x8444a82cf11b6))) (q (q (w 0x32022c01b002a 0x840228063007e 0xb3c00d88db0046 0x8e0108015112a) (w 0x1a8c01485010221 0xfe16785b90562 0x12ac28b80bf041d 0x109418d886b096e)) (q (w 0xc9c69088c5015e 0x22dc35e857d0b02 0x22541dc8023003a 0x3f400a802111b6) (w 0x3600d8025001a 0x1b4306848b08f5 0x5660f80d503ba 0x860ce83550649))))) (q (q (q (q (w 0x8e46089d710a1 0x23bc472864f0551 0x225a022c00d11ba 0xb1c01d81cd15c2) (w 0x220c00688ef11ca 0x14e0068045118e 0x3446e8a7f0959 0x3402988eb11ca)) (q (w 0xec09e8a1a80b3 0x54c44182c711ca 0x23ac02c88c71602 0xee00688ef00a6) (w 0xb1c0f740598ace 0x239401d88eb1106 0xd1c02cc00d00b2 0x178a01dc03b004a))) (q (q (w 0x231c00b806589fe 0x5e0a58b010912 0x225c039cae111c9 0x239441281cd00f7) (w 0x3400d88dd11de 0xf40de807a8103 0xccc47789e51172 0x8240a9801b11ba)) (q (w 0x3404080250076 0x149200dc03b0232 0x51a01dc4d50c72 0x13fc264850f084a) (w 0xbfc36081ae80f7 0x212c4458c450b8e 0x32446187151182 0x12244b0807b00c6)))) (q (q (q (w 0x6c01283eb0506 0x69c19c83a080f7 0x209c03d4081804a 0x1ee012801b0102) (w 0x8e23885b90045 0x8c1438a6710e9 0x21ea011c17309fe 0x1ec0114081877a)) (q (w 0x18b426a8023804a 0x216012801b0d8a 0x1b1426a80290179 0x2e63bc80250036) (w 0x319401488ff03e5 0x2e443d887510fa 0x2e63bc807b12c2 0x230c46087151045))) (q (q (w 0x21401180b90192 0x18dc4d54023804a 0x9416085e70d8a 0x20416680bc810b) (w 0x943518c4508ee 0x1ec00d84ff0ef2 0x2142f3807b046a 0x562040c01b0046)) (q (w 0x1d4337873d0532 0x179c36286370fee 0x149203ac0250582 0x21403a86390102) (w 0x8e00d807b0046 0x1d643d818d11ad 0x2c27d40818062 0x2040b94085804a)))))) (q (q (q (q (q (w 0x21401285ef0ce2 0x20600d807b0046 0x426a8a4f00e9 0x2c04080250d8a) (w 0x1ec012801b0046 0x22fc52784d480eb 0x20403d800100ea 0x6c36280230016)) (q (w 0x6c0128827004a 0x2c04f80248017 0x209c012400b8036 0x94362803a8037) (w 0xee52c88928047 0x1d65278bc90d65 0x22fc27f8a8510f5 0x99428a407b91ae))) (q (q (w 0x8d42c78c650002 0x942be8a4f00ea 0x2b2400940018016 0x366c2ea85d7058e) (w 0xc45a688771546 0x941e786a50afa 0x1ec00085ef0ce2 0x2c0318961001a)) (q (w 0x2a423a85428003 0x2db42a088ff14be 0x196c08b84ff1792 0x8a03ac57d0d72) (w 0x34413800d0002 0xa1c4414001804a 0x1ee5808023118e 0x203c47740818002)))) (q (q (q (w 0x204475886d010b 0x20600088830016 0x204029c09500a5 0x212040c001004a) (w 0x21b404088eb0036 0x14c00088830016 0x2ae2000c001004a 0x6ea00dc827010a)) (q (w 0x14e01281410d8a 0x22fc46c807f111d 0x1c543d080748103 0x15f44b58a590076) (w 0x14c0a080230102 0xee0128001001a 0x4011805300c9 0x9ba029c03b118e))) (q (q (w 0x25cc1f083a7026e 0x2e0c17682f301ce 0x941cf85d50382 0x402988ef095e) (w 0xec58088eb02a6 0x231c06088dc80a7 0x401d8025073e 0x76400a89b480cb)) (q (w 0x149425b83351706 0x1940da81390d5e 0x14c000800b004a 0x25403988ee8003) (w 0x14c0008897004a 0x209c00640018076 0x209c0224015804a 0x21c2000c0250002))))) (q (q (q (q (w 0x230201dc87700fe 0xee01d8265158a 0x90c3a982a105d1 0x73c27f89670b4e) (w 0xec461887f1126 0x456d8063188a 0x440cf83f68077 0x16ec14340458332)) (q (w 0xec434885b10c2 0xd1c03d80230016 0xd1c02c80250002 0x54011c0250002) (w 0x21b400d8882802b 0x1b1c0058023002a 0x32005c0250002 0x360058001074a))) (q (q (w 0x436380170015 0x42b3800d004a 0x2e17086a88003 0x202c05d84390641) (w 0x259c59b8a4117be 0x2784442400d839e 0x95c08640158002 0x354a00bc5d71812)) (q (w 0x119c20c8c090c22 0x6dc6ba843b0c8e 0x13e443e8471009a 0x66c02b401b8a5e) (w 0x184426c86470b56 0x1b2405a82c1129a 0x1c466784d68047 0x21cc4d186ad0e1a)))) (q (q (q (w 0x5400d81ff0046 0x2f7c225879d1086 0x2214031887d1322 0x311200dc00108e2) (w 0x13cc3238acd06f2 0x126c3b284d90d76 0x18c2cc84a313aa 0x21cc51c8498804b)) (q (w 0xee000879d110a 0x14e386851b0175 0x1aac35382590076 0x6c00a802509fe) (w 0x22143ce8c1117be 0x29ea00dc00110fa 0x1a8404884d70196 0x1e7442180631416))) (q (q (w 0x1094604894504ae 0x21d4238888512be 0x59a012c00110fa 0x21c42938c190752) (w 0x35d4134843b0c8e 0x18c07e885b036e 0x1b2450a85a28077 0x13cc00b8acc80af)) (q (w 0x15c43987650e1a 0x128c031803b03fe 0x9407e853105b6 0x302430886271822) (w 0x6c43a8425002a 0x22143ce847110fa 0x91a00ac0010b32 0x29046dd80bb04d6))))))) (q (q (q (q (q (q (w 0x1a7c5d84017966e 0x25844b380170d3a 0x17c416b85168037 0x9ac0e786df0092) (w 0x24c4b3802911f2 0x3342dc82c70d46 0x43e4885911ce 0x54031844b0036)) (q (w 0x964b380168037 0x140c144897d01e1 0x259c4c882c70d46 0x16e43e4831101fa) (w 0xee00088e70002 0x544237844309f9 0x13e443385e70096 0x25f426b40498a76))) (q (q (w 0x1662dc899100af 0x2cdc520800d0092 0x33d2006c31112c2 0x3401d40498c8e) (w 0x1192006c0150036 0x744119852300ba 0x16e400dc9450392 0x1f2445d84dd11ce)) (q (w 0x2cdc067403b8002 0x16fc2de80830ee6 0x22cc212801b0d3a 0x18c4b3401b8f72) (w 0x6c2dc8961002e 0x3600a800d0076 0x5609884d90119 0x1d0c0dc84291b29)))) (q (q (q (w 0x15a00bc0610176 0x264459b801b9482 0x1eb443b88c91182 0x360068aa30002) (w 0x1a8c59b8a410351 0xb1c441403b92ce 0x42c4b381f880af 0x1f1453585030a02)) (q (w 0x16e46dd88831482 0x23cc59b800111e6 0x145a032c0011106 0x192038c5030872) (w 0x3446388e500ae 0x259c067400d80c6 0xdca02bc6290c4e 0x21f460884d702c6))) (q (q (w 0x18a447f879d0ce2 0x444281250d56 0x1ce26b887c80cb 0x1aac092806506fa) (w 0x21ec35388ff0c52 0x19600088850f3a 0x16fc2de8aa5030d 0x23fc12e40758d3a)) (q (w 0x239c46f8c11058e 0xea03dc0010f92 0x9201dc69f0d42 0x2cdc01d895700ea) (w 0x19401dc07b004b 0xb1c2034065801a 0x2ed420785d7002e 0x21846cd8b6b008e))))) (q (q (q (q (w 0x290c44583cf0192 0x1cac08586e30176 0x2f7c3d68b3701ba 0x446488771482) (w 0x21dc225867113de 0x18c00080651192 0x4940a78072802f 0x23fc31486ab0a2e)) (q (w 0x21ec43a86a7084a 0xec00088850f3a 0x5e031800d002e 0x366c13b88ff0495) (w 0x290c44580c910c2 0x2cdc52087ad17be 0x27bc00088c910ee 0x21dc464800d117e))) (q (q (w 0x21dc1888001002e 0x10e4287400d802e 0x1a8416582cd1482 0x16e456081cf0126) (w 0x290422a8070802f 0x447986ab06fe 0x11e06689d70077 0x70464089490925)) (q (w 0x1ff41d181f70f0a 0x12c02a83390226 0x179c160804710ae 0x23cc441801710da) (w 0x34463800111ca 0x140402b803a802f 0x220c472881b1416 0x231c00b88b911e6)))) (q (q (q (w 0x268200bc001001a 0x18c00b8001001a 0x5e0008a3f001b 0x16e40b884bb0155) (w 0x18f435d88f50d72 0x44b084eb11ce 0x3400b8063004a 0x23140008a50802f)) (q (w 0x3600b800d004b 0x23bc000899711e5 0xee15c8010802f 0xe5a023c57d00cd) (w 0x7940d083550b06 0x185c0e7820712fa 0x1cbc156810b01ba 0x18a45208627021e))) (q (q (w 0x1b243cf8b0a80ab 0x65c63c80d280af 0xc7c17583dd059a 0x19602d81cb0546) (w 0x2bda033c0430be1 0x3444515407186da 0x1ce00088e70b72 0x1f2403887530961)) (q (w 0xb1c00940718002 0x19c403887c9079e 0x338c4ad84970bde 0x4442886f11ce) (w 0x194081820c8027 0xdd41518c070f1e 0x19609a87770c56 0x22ac03289750905)))))) (q (q (q (q (q (w 0x166428586710026 0x16e44c88c11110a 0x21bc671895b092e 0x4e00085ef11ce) (w 0x1cc00984eb1455 0x16e4437800d157e 0x68a009c00111ce 0x1c664d806589f2)) (q (w 0x1942d981c30b55 0x31d42b28631057e 0x1aec1a2848e80e7 0x30243e986a91266) (w 0x1ae41a081eb03ce 0x21fc42d8c650c7a 0x21a203ac17510fa 0x5d43bc8ba513a2))) (q (q (w 0x1c203ac01300ea 0x10cc42d40718d92 0x191c04d407b90fa 0x3443e84711aea) (w 0x1d451f807b10e2 0x154353407b8002 0x219c0e782770906 0x1561e7867112c2)) (q (w 0x1a4434984f10075 0x135a01dc6c90b56 0x2cdc0b0807f9482 0x17b4522803a8103) (w 0x264404085ab00e2 0x1564b080550b72 0x2cdc02cca4100b1 0x3402a89b700e3)))) (q (q (q (w 0x258402c405592c2 0x2060df8059966e 0x4c03a807b00aa 0x1562f6803a8027) (w 0xc941638a1f0405 0x1aec03ac171033a 0x26443e48d110d72 0x18aa03dc00111ce)) (q (w 0x326c05a4083990e 0x1a8c20d80fa810b 0x6743bb83550c56 0x239c2dc87c9026a) (w 0x23600081d10392 0x169c05984910ba5 0xd5402e84230d46 0x4840ce808d0e26))) (q (q (w 0x16e43e481c912fa 0x433885ef11ce 0x1ddc07d8082811b 0x43e48135033a) (w 0x175c080849712fa 0x2644608808d1286 0x19c42f788e70b72 0x21445d84830002)) (q (w 0x1d435c40838002 0x20c47884eb12c6 0x304403d89910f92 0x42cc88e70b72) (w 0x175c0a7802a80eb 0x115403b82e51286 0x16e43e482cb0392 0xd5450d402b8002))))) (q (q (q (q (w 0x22143e48975033a 0x22ac2dc89911822 0x19c401584830002 0x445585ef110a) (w 0x1ec03a88ab0a6a 0x4c2cc800d1822 0x447385b9110a 0x72409d89428057)) (q (w 0x3ec3518c8706aa 0x1f2409a819d0eee 0xaa03ac0010b72 0x159464a407793c2) (w 0xd5203dc6c90b46 0x1ee416386a30072 0xe63dc89f50216 0x173405d8bb5081d))) (q (q (w 0x14a401c86a70c4e 0x2cdc3dc80231166 0x224403d88511482 0x1dc009800d1486) (w 0x34241802b10fa 0x20e1dc85488073 0x2ce42dc899109ae 0xf0435e408596ae)) (q (w 0x1bcc63a408d8b0a 0x414075852717f2 0xd840a7814d00ae 0x24664d85290d56) (w 0x210c048808d09ad 0x2644011887100f6 0x264400d80850b72 0x258424185b904a6)))) (q (q (q (w 0x1dc009802b001a 0x26dc43e40138072 0x21ca011c0130056 0x2f7c12980530036) (w 0x6e2dc89911822 0xc3201cc70d0db9 0x3c1db870d0b62 0x2f7c2dc82530072)) (q (w 0x6c241400f9822 0x34009802312c2 0x20451f40138056 0x4e000802b0026) (w 0x6e0008a8511cd 0x36a011c50500e9 0x26fc411896b03e2 0x1c4c3938d0b1856))) (q (q (w 0x22643a2812100fa 0x30442dc899111be 0x239c00d86a1190e 0x23fc011402b8002) (w 0x16e44c888df14fe 0x17fa011c0011822 0x23b4688893b0816 0x1adc53b40758002)) (q (w 0x30142ce898b01fe 0x2b422980090816 0x17424a838505ce 0x1c0c64387c90c56) (w 0x1ddc0908b1d0e6a 0x30443508acd026a 0x2600085b91322 0x8f423d84a50609)))))))) (q (q (q (q (q (q (q (w 0xeb4162835b014a 0x2c41738a7706c2 0x30242028509015a 0x1d42f780150012) (w 0x2c743ab87270452 0x2b34090813500fa 0x321c01583430046 0x2644608801b0d42)) (q (w 0x221447388df0b72 0x19c4009800d0a16 0x2b62004c001079e 0x2cdc5ef8a41024a) (w 0x6c4e880f88037 0x2f7c52080dd0ef6 0x19c40978b370f72 0x24009887d11ae))) (q (q (w 0x2f7c23686aa8037 0x16e412986dd0e8a 0x1204182402390f6 0xa040cc84a50057) (w 0x2f1403ac01506b2 0x21c44f086ab06c2 0x241e7802316ae 0x4c43d801b12c2)) (q (w 0x102c058850880ef 0x216c0db81ed0606 0x15ec182407b8d42 0x1424052823908f6) (w 0x7fc0e985d7080a 0x48403d871d163a 0x541628acd0342 0x27843558361008e)))) (q (q (q (w 0x1a840118b5710e2 0x21ec4c88c1100ee 0x25841e7800d0a16 0x6c2dc801304a6) (w 0x13041f440238012 0x1640114077802a 0x29da004c0090036 0x1a841d986bb04f2)) (q (w 0x1e442dc89911436 0x264460081a101ba 0x301a00dcc110b72 0x1e3c56182cd1632) (w 0x6c1ba81d1190e 0x30040d086ff0a16 0x6e60885b91322 0x18ac07d840113f9))) (q (q (w 0x73c511895b05ca 0x1741bb8191182e 0x6843af819d00b6 0x264460081630e52) (w 0x22ac00d8c110b72 0x4338807111be 0x94c60080388037 0x6c442887b10e6)) (q (w 0x344b080010b72 0x239a00dc0090026 0x6c43e8001136e 0x2be455640098012) (w 0x1d2c1638a2b0d46 0x16040b181350e52 0x1e0c47886b911ea 0x28fc2fe83cf00b2))))) (q (q (q (q (w 0x2460885b91322 0x1fa00dc0010026 0x345c600854b166e 0x17f42dc89910036) (w 0x240098961147e 0x400485190002 0x1c9c0e4822c8013 0x16e4085810f06aa)) (q (w 0x18a43764013858e 0x8e00084148037 0x540cc847f0055 0xb7c46e402b80ee) (w 0x220c011802b0002 0xae00088f3056a 0x21ba02cc0011131 0x445d405b8002))) (q (q (w 0x1c600088de80bb 0x23c203bc00111cd 0x4464407b8002 0x206000885880ff) (w 0x23ca048c0011155 0x436640938002 0x26e00086ca812b 0x1f2204fc00111d9)) (q (w 0x468540a58002 0x2b60008cfa8153 0x3442058c0011a31 0x412f40b38002) (w 0x2f600085188173 0x263a05fc0010bf9 0x46cf40c18002 0x31e00084dc818b)))) (q (q (q (w 0x345a065c0010a41 0x455440cd8002 0x34e00087d0819f 0x29ca06bc0010f95) (w 0x427540db8002 0x21e000808681bb 0x36b2071c00107dd 0x400f40e58002)) (q (w 0x39e0008194803f 0xc62078c0010999 0xac47240018002 0x2400b8009001a) (w 0x22a44e780928057 0xae01580091106 0x54c07cc6a70125 0x16e400986a281f7))) (q (q (w 0x1f145208c11058e 0xd0c47285ef0126 0x189c31488830046 0xac00480930906) (w 0x2407c400d801a 0x2407d400d801a 0x19942c64009801a 0x1304037400d811e)) (q (w 0x12f40374013897a 0x13e42c881e88047 0x2c2a015c19f0d92 0x1b244ea81a7086e) (w 0x159454481c2811f 0x1dba07cc19f0d92 0x68424b84910e1e 0x18c00440fb80a6)))))) (q (q (q (q (q (w 0x2d5c3a286dc8013 0x3fe11b827080c7 0x12080c99d0f59 0xe2c37340059066) (w 0x41616c80088207 0x1e9444382611141 0x19c4007410b9146 0x43606088910f42)) (q (w 0xbb404484790fc9 0x136402380090666 0x50c35589e106c2 0x94c4c888ff09ae) (w 0x22443d0888f0b72 0x83a023c0c1110e 0x2407084bd0982 0x4465dc8ad8821f))) (q (q (w 0x44e00484c10111 0x21446b857d08b5 0x42c0898961022f 0x25c40864047808e) (w 0x175a023c1ff008e 0x1c4c2038169168a 0x48405781af0e4e 0x1d1461589bf00fa)) (q (w 0x25ac35d89791046 0x2a42dc82cf1822 0x29403b805900e2 0x2114120867680fb) (w 0x5340a788871816 0x1d64355836106fa 0x23fc61284d702c6 0x19c46088ac117be)))) (q (q (q (w 0x304448885d111e 0x2192057c00912c2 0x42e59c80630866 0xb3c5dc857f01dd) (w 0x116c5ef8b570e8a 0x258459c810b11ae 0x11e03e8047015e 0x16cc3ec40af8906)) (q (w 0x1a9c4f0839b0c22 0x3c44382c118ea 0x30444887a10ce2 0x228a077c00903fe) (w 0x57a08cc00907a6 0xb3c1dc836913d6 0x2bc1b880850232 0x2be4b0804701de))) (q (q (w 0x82077ca3b0011 0x30ac56686a303e2 0xac44c882cf14b2 0x16e402c80a50b32) (w 0x8602380af00ee 0x16ac01d80650bd9 0x1b24562889309b2 0x15a4060889110ba)) (q (w 0x3044560805280cb 0x224442e888717be 0x82c444405392c2 0x5840158845038a) (w 0x30445ba81ed1582 0x2174032867103c2 0x120c1e780c11122 0x171c10840658012))))) (q (q (q (q (w 0x5fc0f280ed0342 0x30ac4df85831772 0x116c13482cf1212 0xdc4041808510ce) (w 0x2584023848300ca 0x21457f40658042 0x11c032848300a6 0x34f2023c02112c2)) (q (w 0x16402d80a9059e 0x86010804700ee 0x1aac1c188ff02c5 0x19c460886a7184a) (w 0x304448888b111e 0x16ac34b4047820a 0xbba029c61102ea 0x13fc5e482d50186))) (q (q (w 0x20e566832480cb 0x45c03188f7059e 0x30441298991008e 0x11e01085b912ba) (w 0x2f7c09282cf0221 0x235c59c8b5711fe 0x11e1e780471122 0x16dc02983ed0211)) (q (w 0x1b2429784f90056 0x2be00484a302ea 0x2436483350211 0xbc2a7802c81db) (w 0x124235402d838e 0x217450582c102ee 0x3b4422804f005a 0x2bc4448425128a)))) (q (q (q (w 0x5d430885b90b32 0x2f22016c009020a 0xbe08286ab0da6 0xa4017802d0d4d) (w 0xf3c01080c11116 0x16e41298961008e 0x1c54167829c805b 0x5d419981088093)) (q (w 0x9b2088c0090d92 0x4442f6803b02c2 0x5d43088c11015e 0x16644b080850d4e) (w 0x2bc1dc823a815f 0x264401680850092 0x11345ef89611822 0x11c2cc80210b72))) (q (q (w 0x2ee44bc8082805b 0xee4167845b0093 0x19416d40839122 0x224446080831672) (w 0x1664010802d0f72 0x12452c402d808e 0x13fc023c3b9059e 0x16e42cc82cf0d46)) (q (w 0x1dc02c807d00fe 0x295436e40218042 0x43456084730e1a 0x3cc44887a1110e) (w 0x21403180468093 0xb402489611672 0xb40248a570042 0x10f413840218042))))))) (q (q (q (q (q (q (w 0xb60048333016a 0x472023c1050a6d 0x8c4138404981aa 0xc9424081610022) (w 0x191c33086090c0e 0x16643cd87fb12f2 0x1964a882da80c7 0x231203ec2db1095)) (q (w 0x22041c7c105b6 0x1b4c28b40858112 0xe0a057c1050d56 0x23fc445821d02c6) (w 0x30442aa86ab021e 0x1e1c42285b9184a 0x2244447832b063a 0x4141e786710042))) (q (q (w 0x2242538cba821b 0x15fc22b40898012 0xc140ab8806822f 0x11ec06a841c8233) (w 0x31c206ac00908f2 0x3543d380b909b2 0x285417640b98012 0x8418480b903ae)) (q (w 0x2e64f080090226 0x2d5c4288795043d 0x213a06ac31d0e8a 0x85a06ac0d5063a) (w 0x2e44b082db0112 0x43401080d501fa 0x2e608b86ba8113 0x1bc26c82bf00f1)))) (q (q (q (w 0x191c08c839d08f2 0x5142bd89e10172 0x17b407e810d079e 0x844e1801d12c2) (w 0x235a03cc0090112 0x4344b080790216 0xc6c43240798112 0x2e42aa80788173)) (q (w 0x8404489c301fa 0x154436c4079879e 0x44435340898012 0x13dc3ef40b980f2) (w 0x2240c283cd194a 0x226004896d0db2 0x212a06ac3d30011 0xc7403e410d863a))) (q (q (w 0x43427f850f004e 0xc2405c808901aa 0x80205cc0790042 0xff41fd8ca5075a) (w 0x47c07b84cb0572 0x7429881a700a2 0x8418480b91386 0x14600480790d92)) (q (w 0x1f6469582990305 0x1e60048ca5105e 0x1fa05cc01d0011 0x1af42c0810f007e) (w 0x2940388c2512d6 0xc6c02d808901fa 0x1dc01083090152 0x20202cc05100b2))))) (q (q (q (q (w 0x1440108059063a 0x166169800880a3 0x226048832d00b5 0x8418a80591b2d) (w 0x59418b828e81ef 0xc5c048410d8042 0x19c407b810c8223 0x436525800881ef)) (q (w 0x1a9c68a861100c5 0x1e94451889d05b6 0xc54088810d063a 0xc5c01080f71b2e) (w 0x14602880f30042 0x18e02d83310101 0xb6c079c047117d 0x45e18d805a81ef))) (q (q (w 0x2f206cc0d90011 0x43c0128961007e 0x1af44b5857f0b02 0x3f406080bf0772) (w 0x2a406b403f80a2 0xc7406d40a980ee 0x144010803f021f 0x84086810e807f)) (q (w 0x15e2086c03f00a2 0x16e45ef816f0a8a 0xee45ab82b109e6 0x4660828a6714b2) (w 0x188c212861d0015 0x2d5c08c810511c6 0x32c054800b92c2 0x3040878025007a)))) (q (q (q (w 0x16640ff80510042 0xf6004810d007e 0x270c01fc5f30011 0x2f2054c03d0042) (w 0x8408b81010216 0x2a402880c1007a 0x32c18d800a817b 0x304012801d022e)) (q (w 0x2a401e80510042 0x270c00480bd0b32 0x212a005c03d0042 0x33201ec8610662) (w 0x840058051062e 0x33419780da8017 0x241c480748043 0x21a03ac00b00a3))) (q (q (w 0x1eb2054c09f183a 0x278403a80f712a2 0xf1426540bd879e 0x69c364843707ee) (w 0xcd41c480fd017a 0x2f6004800b1b02 0xe2407180750151 0x2402e807f0016)) (q (w 0x2f403f80b9018e 0x240058d81066a 0x189c21280ae8153 0x1a9c12c800b0686) (w 0x30440b140af8d56 0x2c1a188e30706 0x187405cc105024a 0xf3c4b080ae817b)))))) (q (q (q (q (q (w 0x360400e80251562 0x2a600480a90016 0x1740638c1d1365 0x1fc19a8389003a) (w 0x240058d810152 0xc5c00788c0803b 0x5ac0ff889d0f5a 0x262054c009003a)) (q (w 0x8fc16283930c5e 0x180c06c83788133 0x11a457d40af88f6 0x257c6008c1109ae) (w 0x2a8c46086ad17be 0x258444e88ad117e 0x60432380ae8183 0x25ec1e586bb060a))) (q (q (w 0xd741408359075a 0x2be0058015142a 0x26600480150131 0x278400580af815e) (w 0x9c2065c01d018f 0x1fa06cc00903be 0x25e405380590592 0x300408880cf0d76)) (q (w 0x7404880fd00e2 0x10ec4fe40e3820a 0x1da07bc15100ee 0x40604f80cf1046) (w 0x2c06580e301b2 0x19405440d9803a 0x2a606c867101fa 0x302071c6e10011)))) (q (q (q (w 0x7407e806580ca 0x2a605480d901c6 0x23044ba86ad0071 0x3f44b082db113a) (w 0x245258039803a 0x25aa054c0d90152 0x36400e80c1819e 0x1c2071c0a900e2)) (q (w 0x3d402440c18182 0x27c4a384a9172e 0xaf4237806f0822 0x13e4286815101ee) (w 0xcdc02585e70a76 0x2c0718a4b0152 0x282c02e40498012 0x292c03f84ff0092))) (q (q (w 0x2406c80a901c6 0x76400183f48093 0x1304216806f1a3e 0x38429c851f097a) (w 0xb140ee40038012 0x3c468f806902ae 0x32ec21889e10726 0x12e005800901c2)) (q (w 0x62a02ec37d0db9 0x7407e896105b6 0x12e02480cb0096 0x5f434280410145) (w 0xd844fb8c1f06ae 0x7404a800b0d56 0x24024804b0bda 0x3f402580cb00ca))))) (q (q (q (q (w 0x3fc1ae404b803a 0x27841b08065802a 0x4fa034c00b0d56 0xd7402081230032) (w 0x8dc1ab817d012e 0x15a42b289e10722 0x12c004800b18ea 0x17200cc01d0196)) (q (w 0x1a2020c8c112ea 0x6600c804b0072 0x2c001801d0182 0x31d455380b08007) (w 0xc06786bb0c8e 0x7400c80490016 0xde41c9808a8007 0x12f426080b1126e))) (q (q (w 0x1aec3238cbb1692 0x2c03880cf12d6 0xc070801d0092 0x175a001c0090032) (w 0x347c0e08aa7018a 0x32ec63a85650832 0xc06786bb0c8e 0x7400c800b01c2)) (q (w 0x33c06840038012 0x24407e80711802 0x1fc00e80490112 0xe608280190006) (w 0x541d480eb0b15 0x2c4239809909b2 0x74048800b00ee 0x191c24d800900b6)))) (q (q (q (w 0xa4019404b8d76 0x2fb42dc84730242 0x25e4025897500ee 0x24407e8039019e) (w 0x1fc00e804900b6 0x3ea001c0190006 0xd0c1da8d8716ea 0x96427f84c70016)) (q (w 0x1c344ba86a70d56 0xa619980088033 0x22019c1db0011 0xe4400440398712) (w 0x12e48580088093 0x2202ec0e10011 0x2f9c004406992d2 0x22e1c980088113))) (q (q (w 0x2204ac10507e5 0x347c00440978676 0x28e3ec80088133 0x22054c1df0011) (w 0x1fe400440b7816e 0x32e3268008818b 0x22068cbcf0011 0x78400440d98c16)) (q (w 0x38e1e3800881c3 0x29a075c1070011 0x37c00440a7820a 0x26084800881bf) (w 0x2b404580350131 0x273435384a70c22 0xc005805d00b2 0x29c1644035803a))))))))) (q (q (q (q (q (q (q (w 0x3f418b83b30d76 0x2fc51288ff024a 0xd4001801d004a 0x8dc02481ac80b3) (w 0x17630880ad04e2 0xc02c80998d4e 0x20a02cc00b003a 0x16400180fd0c3a)) (q (w 0x135a01ac6a7006a 0x1da02cc8e30c52 0x20e03d80cf12c6 0xe01a801d0006) (w 0x4e00580a90025 0x843e0800f114d 0xc00988e30226 0x882009c17503fe))) (q (q (w 0x66402780eb013a 0x105c0fe84470886 0x37c509842f08fa 0xb0406c808501c6) (w 0x2a400180390052 0x31d4450401d8016 0x2a40ff800f008e 0x235a010c00b02ea)) (q (w 0x844518a7118ea 0x2a40098611003a 0x864b081750016 0x84001801d0629) (w 0x236a010c1750c22 0x229c02380c501de 0x7fc005829f001e 0x3a01ac7c10006)))) (q (q (q (w 0xd4471400f865e 0x4e30e80130042 0x76042862f0039 0x1aaa009c0130d4d) (w 0x8613a885f0172 0xe401982bb1a89 0x9c44cb80208067 0xf3c001805101b6)) (q (w 0x184401980130192 0x125c01740218016 0x1aac2878259004e 0xbe27f800b0686) (w 0x4c06483cf0042 0x8f406840218016 0x8435340338786 0x69426c800c8043))) (q (q (w 0x3603482c1008a 0x1a9a010c02113c1 0x84057402f805e 0x3c46040358016) (w 0x3e001884b113a 0x30c17782d11761 0x1a9c12c82db1792 0x258400784ff0d56)) (q (w 0x4c0ff8671006a 0x19cc2d2400f8042 0x15fc35d819300b2 0xecc05f870d0b02) (w 0x2c02e8a251952 0x2584353800301b6 0x117201ac021001e 0x1d5c3898979000e))))) (q (q (q (q (w 0x18408a801908b2 0x2404061837b092e 0xbc35586a7160e 0x258401a84ff1792) (w 0xd0c00780db004a 0x8400980030016 0x12003c9e10bde 0x1d5c38985cb0806)) (q (w 0x1a9c24b8061022a 0xdf41bd80271792 0xd0c01786ab0a1e 0x1ca002c4ff0016) (w 0x2e5c065400f8d92 0x3c4036849d094e 0x3e400780548027 0x660238864801f))) (q (q (w 0x11c42780671161 0xd0c3538627012a 0xc4e180190016 0x189c04a81430026) (w 0x1a9c3558611001e 0x25841e7834300a2 0x3a009c0070016 0x8dc011400f9936)) (q (w 0x130400a808b06ba 0x5f460f8096802b 0x1aac30883610d16 0x66003800b0d4e) (w 0x1eb407940138026 0x17c426b4021800a 0x22b40b08b750086 0xec01e88c110c2)))) (q (q (q (w 0xc2f6800500fa 0x17bc00983cf0042 0xfb405b4023800e 0x14c2db815b0516) (w 0x13e429785ab0022 0x184412c80230056 0xcc00186a70d56 0x14401080570d92)) (q (w 0x1c2f78013079e 0x864b0800b0072 0x10444e4023818e 0x1a9c3558259000a) (w 0x17bc01089610046 0x8dc02f40138026 0x12f403780218206 0x2c35384c10c22))) (q (q (w 0x2fb448288e28047 0x2fc0c98bf503ea 0x9e066800301b6 0x8c2e489610906) (w 0x8e00980070006 0x36c05f885f0179 0xbe00186a7079e 0x1844017802104e1)) (q (w 0x9400586ab0d4e 0x9a010c0130046 0x258401085c90132 0xc009800b000e) (w 0x141420485468043 0x82c35584410292 0x71400d81ed1312 0x1134353825310d6)))))) (q (q (q (q (q (w 0x4d43a581a10b72 0x6fc0468b751822 0x1c001896101b6 0x640098021079e) (w 0x1c0028024800f 0x27842f780130042 0x1e00a800a800b 0xf4422083550141)) (q (w 0x2d4c03880430afa 0x58c3a48729001e 0x26240aa808d033a 0x19c404080a51822) (w 0xc03183cf000e 0x16c03b800b03da 0x31d2009c005003a 0x1c060800b0152))) (q (q (w 0x1c42be80e48033 0x15ec6e08988803b 0x33c4d181ed08e6 0x16c00e80910a52) (w 0xc03b80130032 0x16a003c007000a 0x2cc03b8113145a 0x242009c005000e)) (q (w 0x1c0598013134e 0x293c0384013800a 0x3bc0624019800a 0x2cc00c80b10016) (w 0x4e0098005000e 0x40200ec0b3134d 0x1e0038013000a 0xfe41fb802902f1)))) (q (q (q (w 0xeb4068804b1362 0xe4001809b01ae 0x28ac02d40138016 0x1dc24180128043) (w 0x82009c005000e 0x1c06e801901aa 0x1403b85b90026 0x1e00280070106)) (q (w 0x1fc038803100e9 0x19c42f78005000e 0x2dd404681288027 0xe403285b90bde) (w 0x14003800b00fe 0xe4014800c8033 0x4a006c6c90066 0x2ac4c340138032))) (q (q (w 0x35c2ef81710976 0x29403d80e701ba 0x1dc2dc800700fe 0x16040554019800a) (w 0x264431e8a5b1046 0x1c03f80a500e2 0x2d2010c0050b72 0x70404389430c22)) (q (w 0x78c01482c101d2 0x1c001863d0162 0x4c04f80b30042 0x4e00280770032) (w 0x2440ff80cf0619 0x2ec60387d28033 0xa441448901154a 0x1ca43a5801900b6))))) (q (q (q (q (w 0x30440b181350342 0x300419780a50b72 0x24403880d31302 0x1fc00180810026) (w 0x1403b8005000e 0x12403240038ce2 0x29401b401984e2 0x30444c8819d0d46)) (q (w 0x6427f89750b72 0x4c04880030016 0x1dc002800700fe 0x140098083000a) (w 0x140098091003a 0x1a02002c0930007 0xfc42b40078772 0x2394089886d000e))) (q (q (w 0x1e001806b112e 0x25845ab8b390175 0x1d146128163000a 0x142dc8dbb1822) (w 0x239444b8007118e 0x12003c00311ba 0x1e003805113c2 0xa4004400b8906)) (q (w 0x1e2004c0070d92 0x16e413d894d090a 0x54c005800711ca 0x215a004c0030012) (w 0xc1dc80ed0d02 0x21b400188e503f6 0x1c44b806b0012 0x2c7c3ff40098006)))) (q (q (q (w 0x23ac0018005005a 0x23ac16180030032 0x1c00580090032 0x2372003c00311ca) (w 0xc0028961008e 0x21b2004c007079e 0x1ac1dc80d50d02 0x38442b889711ca)) (q (w 0xd92005c0030012 0x22e2009c00309fe 0x7600188c71416 0x23940018013118d) (w 0x2e00180070016 0x2d414583df0111 0xc1af40138052 0x6940cc80d50026))) (q (q (w 0x28c2d180eb02a6 0xe436488e5001a 0x3c0fd400d8006 0x3400188e510da) (w 0x2832007c0090016 0x11140d2806f094e 0x15c00885b70002 0x13e401c86c90066)) (q (w 0x1340fd852f0056 0x23944368039011e 0x13fc00e40018006 0x340008003118e) (w 0x1c00780090016 0x433588a88003 0x6a003c003000a 0x1a9c4b080050e1a))))))) (q (q (w 0xc66e40098342 0x2c00a801e8017 0x445480071b32 0x22a446e8a710006) (w 0xad2005c0030002 0xc00580070032 0x240024007800a 0x268c2c285831822)) (w 0x447280031152 0x5a000c003000e 0x10006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3973 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z952,(R u1 Z1644 1),Z2730⟩,⟨⟨(R u71 Z302 71),Z4059,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),Z1890,Z2890⟩,⟨Z532,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u57 Z2072 57),Z3415⟩,⟨(R u71 Z729 71),Z1500,(R u63 Z2392 63),Z3825⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3993,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1704,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4094,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨Z579,Z1387,(R u123 (R u107 Z2206 107) 123),Z3501⟩,⟨Z777,Z1522,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R Z1768 u43 43),Z2803⟩,⟨⟨Z424,(R Z4117 u115 115),Z424,Z424⟩,Z1207,(R u71 Z1988 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R Z631 u69 69),(R (R Z1426 u91 91) u124 124),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3639⟩,⟨Z845,(R u63 (R u27 Z1553 27) 63),(R u57 Z2499 57),Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4037,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),Z1837,(R u63 Z2824 63)⟩,⟨⟨Z463,(R Z4153 u115 115),Z463,Z463⟩,Z1283,Z2025,Z3352⟩,⟨Z686,Z1481,(R u110 Z2363 110),Z3699⟩,⟨(R Z896 u114 114),Z1620,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z975 u52 52) u148 148),(R u1 Z1653 1),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z310 71),Z4078,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2901⟩,⟨(R (R Z552 u44 44) u140 140),Z1375,(R Z2086 u43 43),Z3425⟩,⟨Z746,Z1508,(R u107 Z2409 107),Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3999,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),Z1715,(R u50 Z2771 50)⟩,⟨⟨(R u1 Z373 1),(R Z4099 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1184,(R u70 Z1950 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z601 u5 5),Z1391,(R u107 Z2250 107),Z3545⟩,⟨Z787,Z1531,Z2470,Z3915⟩⟩,⟨⟨⟨Z164,Z4020,Z164,Z164⟩,(R u6 Z1063 6),(R Z1795 u115 115),Z2807⟩,⟨⟨Z433,Z4121,Z433,Z433⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z3310⟩,⟨(R u6 Z641 6),Z1439,(R (R Z2302 u61 61) u173 173),Z3645⟩,⟨(R u50 Z854 50),(R (R Z1583 u91 91) u127 127),(R u57 Z2506 57),Z3935⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4043,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),Z1848,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,(R (R Z1293 u58 58) u154 154),Z2035,Z3375⟩,⟨(R u7 Z697 7),Z1485,(R u110 Z2368 110),Z3752⟩,⟨(R u27 Z903 27),Z1627,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u65 Z1670 65),Z2753⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4084 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u6 Z1915 6),Z2906⟩,⟨Z558,(R u27 Z1379 27),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3445⟩,⟨Z755,Z1512,(R u107 Z2415 107),Z3901⟩⟩,⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1034,Z1730,Z2783⟩,⟨⟨(R u1 Z383 1),Z4105,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1190,(R u7 Z1965 7),(R u110 Z3200 110)⟩,⟨Z616,Z1395,(R u107 Z2256 107),Z3598⟩,⟨(R u1 Z798 1),(R u63 Z1538 63),(R u110 Z2475 110),Z3921⟩⟩,⟨⟨⟨Z190,(R Z4026 u115 115),Z190,Z190⟩,(R u6 Z1071 6),Z1812,Z2812⟩,⟨⟨Z442,Z4136,Z442,Z442⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),Z3317⟩,⟨(R u70 Z661 70),(R (R Z1454 u61 61) u157 157),(R (R Z2328 u105 105) u125 125),Z3665⟩,⟨(R u50 Z863 50),Z1595,(R u50 Z2560 50),Z3942⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4049,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,Z1852,Z2859⟩,⟨⟨(R Z496 u43 43),Z4163,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1319 u89 89) u122 122),Z2045,Z3382⟩,⟨(R u7 Z706 7),Z1490,(R u110 Z2374 110),Z3811⟩,⟨(R u27 Z913 27),Z1633,Z2703,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1693,(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4088,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2910⟩,⟨Z575,(R u27 Z1383 27),(R u110 Z2154 110),Z3472⟩,⟨Z763,Z1517,Z2435,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4009 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R Z1745 u114 114),Z2794⟩,⟨⟨(R u65 Z399 65),(R Z4110 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u7 Z1974 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z625,Z1418,Z2264,Z3613⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1547 27) 63),(R u57 (R u50 Z2490 50) 57),(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4030,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1077 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u63 Z2817 63)⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,Z1269,Z2017,Z3321⟩,⟨(R u110 (R u70 Z674 70) 110),(R (R Z1477 u89 89) u125 125),(R u110 Z2359 110),Z3689⟩,⟨Z876,(R (R Z1610 u64 64) u160 160),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4054,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R Z1875 u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u107 Z513 107),(R u27 Z1333 27),Z2054,Z3388⟩,⟨(R u71 Z721 71),Z1494,(R u110 Z2381 110),Z3818⟩,⟨(R (R Z948 u91 91) u115 115),Z1637,(R (R Z2721 u61 61) u181 181),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,Z957,(R u1 Z1647 1),Z2736⟩,⟨⟨(R u71 Z303 71),(R Z4060 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),Z1892,Z2891⟩,⟨Z538,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2074 57),Z3417⟩,⟨(R u71 Z730 71),Z1502,(R u63 Z2396 63),Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3994,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,(R u50 Z1705 50),Z2767⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4096 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1174,(R u110 (R u70 Z1946 70) 110),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z580,Z1388,(R u123 (R u107 Z2213 107) 123),Z3517⟩,⟨Z778,Z1523,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3912⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,(R Z1053 u69 69),(R u107 Z1774 107),(R Z2804 u114 114)⟩,⟨⟨Z425,Z4118,Z425,Z425⟩,Z1210,(R u71 Z1993 71),Z3304⟩,⟨Z633,Z1428,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3641⟩,⟨Z846,Z1562,(R u57 Z2502 57),Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4039,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1095 70),Z1839,Z2829⟩,⟨⟨Z466,(R Z4154 u115 115),Z466,Z466⟩,Z1286,Z2028,Z3353⟩,⟨(R u7 Z691 7),Z1482,(R u110 Z2365 110),Z3703⟩,⟨Z898,Z1622,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),(R u1 Z1655 1),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z311 71),Z4079,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R Z1902 u69 69),Z2902⟩,⟨(R (R Z553 u44 44) u140 140),(R u27 Z1376 27),Z2117,Z3427⟩,⟨Z749,Z1509,Z2410,Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4000,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),Z1720,Z2777⟩,⟨⟨(R u1 Z376 1),Z4100,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1186,(R u110 (R u70 Z1951 70) 110),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z602 u5 5),Z1392,(R u107 Z2251 107),Z3546⟩,⟨Z789,Z1532,Z2471,Z3916⟩⟩,⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u6 Z1065 6),Z1799,(R u63 Z2808 63)⟩,⟨⟨Z434,Z4132,Z434,Z434⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u6 Z644 6),Z1440,(R u110 Z2304 110),Z3651⟩,⟨Z856,(R (R Z1585 u91 91) u127 127),(R u50 Z2547 50),Z3936⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1849,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z474,(R Z4159 u124 124),Z474,Z474⟩,(R (R Z1295 u58 58) u154 154),Z2038,Z3376⟩,⟨(R u7 Z700 7),Z1486,(R u110 Z2369 110),Z3754⟩,⟨Z905,Z1629,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u65 Z1673 65),(R u50 Z2754 50)⟩,⟨⟨Z315,Z4085,Z315,Z315⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2907⟩,⟨Z560,(R u27 Z1380 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3446⟩,⟨Z758,Z1513,(R u107 Z2419 107),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,(R Z1742 u114 114),Z2787⟩,⟨⟨(R u1 Z385 1),(R Z4107 u115 115),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1191,(R u7 Z1967 7),(R u110 Z3204 110)⟩,⟨Z618,Z1412,(R u107 Z2258 107),Z3599⟩,⟨(R u1 Z800 1),(R u63 (R u27 Z1541 27) 63),(R u110 Z2476 110),Z3922⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4027,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2813⟩,⟨⟨Z443,(R Z4137 u124 124),Z443,Z443⟩,(R u57 (R u27 Z1232 27) 57),Z2005,Z3318⟩,⟨(R u70 Z664 70),Z1457,(R u110 Z2356 110),Z3666⟩,⟨Z866,Z1599,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4050,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),Z1860,Z2862⟩,⟨⟨Z501,(R Z4165 u124 124),Z501,Z501⟩,(R (R Z1320 u89 89) u122 122),Z2048,Z3384⟩,⟨(R u71 Z714 71),Z1491,(R u110 Z2377 110),Z3813⟩,⟨(R u27 Z916 27),Z1634,Z2706,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R u50 Z1696 50),(R u50 Z2760 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4090,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u70 Z1938 70),Z2911⟩,⟨Z576,(R u27 Z1384 27),(R u110 Z2156 110),Z3488⟩,⟨Z768,Z1518,Z2444,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,Z1746,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4111,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u7 Z1976 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z627 u69 69),(R (R Z1423 u91 91) u124 124),Z2267,Z3632⟩,⟨(R u65 Z824 65),(R u63 Z1549 63),(R u57 (R u50 Z2493 50) 57),(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4032,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1828,(R u63 Z2820 63)⟩,⟨⟨Z457,Z4143,Z457,Z457⟩,Z1275,Z2019,Z3327⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u110 Z2360 110),Z3691⟩,⟨Z882,(R (R Z1612 u64 64) u160 160),Z2607,Z3948⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4055,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),Z1881,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z521 u91 91),(R u27 Z1336 27),Z2059,Z3390⟩,⟨(R u71 Z723 71),Z1496,Z2382,Z3820⟩,⟨(R (R Z949 u91 91) u115 115),Z1638,(R (R Z2722 u61 61) u181 181),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3975,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z972 u148 148),(R u1 Z1649 1),Z2742⟩,⟨⟨(R u71 Z308 71),Z4061,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),Z1895,Z2892⟩,⟨(R (R Z550 u44 44) u140 140),(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2081 57),Z3422⟩,⟨(R u71 Z732 71),Z1505,(R u63 Z2398 63),Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3997,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,(R u50 Z1707 50),Z2768⟩,⟨⟨Z368,Z4097,Z368,Z368⟩,Z1178,(R u70 Z1947 70),Z3158⟩,⟨Z596,Z1389,(R u123 (R u107 Z2216 107) 123),Z3519⟩,⟨Z781,Z1525,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,Z1057,(R u107 Z1777 107),(R Z2805 u114 114)⟩,⟨⟨Z428,Z4119,Z428,Z428⟩,Z1212,(R u71 Z1994 71),Z3305⟩,⟨(R u6 Z635 6),Z1430,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3642⟩,⟨Z847,Z1563,(R u57 Z2503 57),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4040,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),Z1846,Z2835⟩,⟨⟨Z468,(R (R Z4155 u115 115) u124 124),Z468,Z468⟩,(R (R Z1291 u58 58) u154 154),Z2033,Z3372⟩,⟨(R u7 Z694 7),Z1483,(R u110 Z2366 110),Z3706⟩,⟨(R u27 Z900 27),Z1623,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z977 u52 52) u148 148),(R u1 Z1658 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z4081,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),Z1905,Z2903⟩,⟨Z554,(R u27 Z1377 27),Z2126,Z3441⟩,⟨Z751,Z1510,Z2412,Z3898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4003 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1028 u5 5),Z1721,Z2781⟩,⟨⟨(R u1 Z377 1),Z4102,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1187,Z1958,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z609,Z1393,(R u107 Z2253 107),Z3547⟩,⟨Z792,Z1534,(R u110 Z2472 110),Z3917⟩⟩,⟨⟨⟨Z188,Z4023,Z188,Z188⟩,(R u6 Z1067 6),Z1800,Z2809⟩,⟨⟨Z437,(R Z4134 u115 115),Z437,Z437⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u6 Z647 6),(R (R Z1450 u61 61) u157 157),(R u110 Z2306 110),Z3661⟩,⟨(R u50 Z858 50),(R (R Z1586 u91 91) u127 127),(R u50 Z2548 50),Z3940⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4045 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),Z1850,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u27 Z477 27),Z4160,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1317 u89 89) u122 122),Z2042,Z3378⟩,⟨(R u7 Z701 7),Z1487,(R u110 Z2371 110),Z3756⟩,⟨(R u27 Z907 27),Z1630,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u65 Z1679 65),Z2755⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4086,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2908⟩,⟨Z564,(R u27 Z1381 27),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3469⟩,⟨Z760,Z1514,(R u107 Z2421 107),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,(R Z1743 u114 114),Z2788⟩,⟨⟨(R Z391 u137 137),Z4108,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1193,(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125)⟩,⟨Z619,Z1413,Z2260,Z3602⟩,⟨(R u1 Z804 1),(R u63 Z1543 63),Z2479,Z3923⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4028,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u63 Z2814 63)⟩,⟨⟨Z450,Z4138,Z450,Z450⟩,(R u57 Z1234 57),Z2011,Z3319⟩,⟨(R u70 Z667 70),Z1468,(R u110 Z2357 110),Z3668⟩,⟨Z872,Z1601,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4051,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),Z1869,Z2869⟩,⟨(R u107 Z504 107),(R Z1321 u122 122),Z2049,Z3385⟩,⟨(R u71 Z717 71),Z1492,(R u110 Z2379 110),Z3816⟩,⟨Z921,Z1635,Z2712,(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,Z1698,(R u50 Z2764 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4091,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u110 (R u70 Z1940 70) 110),(R u57 Z2926 57)⟩,⟨Z577,(R u27 Z1385 27),(R u110 Z2161 110),Z3489⟩,⟨Z771,Z1519,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,Z1749,(R Z2801 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4114,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u7 Z1977 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z628 u69 69),(R (R Z1424 u91 91) u124 124),Z2276,Z3633⟩,⟨(R u65 Z830 65),(R u63 Z1550 63),(R u57 (R u50 Z2496 50) 57),Z3929⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4034,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1829,(R u63 Z2821 63)⟩,⟨⟨Z459,(R Z4144 u124 124),Z459,Z459⟩,Z1277,Z2022,Z3328⟩,⟨(R u110 (R u70 Z677 70) 110),(R (R Z1479 u89 89) u125 125),(R u110 Z2361 110),Z3696⟩,⟨(R Z894 u114 114),(R (R Z1613 u64 64) u160 160),Z2613,Z3951⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4057 u115 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),Z1884,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z527,(R u27 Z1339 27),Z2061,Z3412⟩,⟨(R u71 Z726 71),Z1497,(R u63 Z2385 63),Z3823⟩,⟨(R (R Z950 u91 91) u115 115),Z1639,(R (R Z2725 u61 61) u181 181),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3976,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z973 u52 52) u148 148),(R u1 Z1650 1),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z309 71),Z4077,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1132 u151 151),(R Z1900 u69 69),Z2896⟩,⟨(R (R Z551 u44 44) u140 140),(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2083 57),Z3424⟩,⟨Z739,Z1506,(R Z2404 u43 43),Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3998,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1022,(R u50 Z1710 50),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z370 1),Z4098,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R u110 (R u70 Z1949 70) 110),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z599,Z1390,(R u107 (R Z2218 u105 105) 107),Z3524⟩,⟨Z784,Z1526,(R u110 Z2464 110),Z3914⟩⟩,⟨⟨⟨Z163,Z4019,Z163,Z163⟩,(R u6 Z1060 6),(R u107 Z1783 107),Z2806⟩,⟨⟨Z431,(R Z4120 u124 124),Z431,Z431⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1997 71),Z3306⟩,⟨(R u6 Z638 6),Z1431,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3644⟩,⟨(R u50 Z849 50),(R (R Z1582 u91 91) u127 127),(R u57 Z2505 57),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4042 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1099 70),Z1847,Z2836⟩,⟨⟨Z469,(R Z4156 u115 115),Z469,Z469⟩,(R (R Z1292 u58 58) u154 154),Z2034,Z3373⟩,⟨(R u7 Z695 7),Z1484,(R u110 Z2367 110),Z3750⟩,⟨Z902,Z1626,Z2692,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,(R u1 Z1659 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z313 71),Z4082,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2904⟩,⟨Z555,(R u27 Z1378 27),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3443⟩,⟨Z752,Z1511,(R u107 Z2413 107),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4004 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,Z1724,Z2782⟩,⟨⟨(R u1 Z379 1),Z4104,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1189,(R u7 Z1962 7),(R u110 Z3198 110)⟩,⟨Z612,Z1394,(R u107 Z2254 107),Z3550⟩,⟨(R u1 Z795 1),(R u27 Z1535 27),(R u110 Z2473 110),Z3918⟩⟩,⟨⟨⟨Z189,Z4024,Z189,Z189⟩,(R u6 Z1069 6),Z1806,(R u63 Z2811 63)⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u6 Z650 6),(R (R Z1451 u61 61) u157 157),(R u110 Z2311 110),Z3663⟩,⟨(R u50 Z860 50),Z1587,(R u50 Z2551 50),Z3941⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4046,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,Z1851,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u27 Z480 27),(R Z4162 u124 124),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1318 u89 89) u122 122),Z2043,Z3380⟩,⟨(R u7 Z704 7),Z1488,(R u110 Z2372 110),Z3810⟩,⟨Z911,Z1631,Z2700,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,(R (R Z1687 u105 105) u113 113),(R u50 Z2758 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4087 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2909⟩,⟨Z574,(R u27 Z1382 27),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3470⟩,⟨Z761,Z1516,(R Z2432 u127 127),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R Z1744 u114 114),Z2793⟩,⟨⟨(R u65 Z396 65),Z4109,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R u7 Z1973 7),(R u63 Z3231 63)⟩,⟨Z622,Z1415,Z2262,Z3603⟩,⟨(R Z814 u145 145),(R u63 Z1544 63),Z2486,Z3924⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4029 u124 124),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u63 Z2815 63)⟩,⟨⟨Z451,(R Z4141 u115 115),Z451,Z451⟩,(R u57 Z1235 57),Z2016,Z3320⟩,⟨(R u110 (R u70 Z668 70) 110),(R (R Z1476 u89 89) u125 125),(R u110 Z2358 110),Z3670⟩,⟨Z873,(R (R Z1609 u64 64) u160 160),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3946⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4052,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1118 7),(R Z1874 u5 5),Z2875⟩,⟨(R u107 Z507 107),(R u27 Z1327 27),Z2051,Z3386⟩,⟨(R u71 Z720 71),Z1493,(R u110 Z2380 110),Z3817⟩,⟨Z925,Z1636,Z2713,(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z1001,(R u50 Z1701 50),(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4093,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨Z578,Z1386,(R (R Z2167 u105 105) u122 122),Z3491⟩,⟨Z775,Z1520,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,Z1752,(R Z2802 u114 114)⟩,⟨⟨Z421,Z4115,Z421,Z421⟩,Z1204,(R u7 Z1978 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z630 u69 69),(R (R Z1425 u91 91) u124 124),Z2289,Z3635⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 (R u27 Z1552 27) 63),(R u57 (R u50 Z2497 50) 57),Z3930⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4035,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1835,(R u63 Z2823 63)⟩,⟨⟨Z460,Z4145,Z460,Z460⟩,Z1280,Z2023,Z3351⟩,⟨(R u110 (R u70 Z679 70) 110),(R (R Z1480 u89 89) u125 125),(R u110 Z2362 110),Z3697⟩,⟨(R Z895 u114 114),Z1618,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4058,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),Z1886,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z528,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 Z2070 57),Z3413⟩,⟨(R u71 Z727 71),Z1499,(R u63 Z2390 63),Z3824⟩,⟨Z951,Z1640,(R (R Z2726 u61 61) u181 181),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
