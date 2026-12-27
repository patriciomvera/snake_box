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
private def s2466980 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195187) (lf 286739) (lf 286739)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 7315431461)) (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (lf 7084346957107568115856) (lf 1053962173263995074) (lf 8389533805)) (node (node (lf 4093878293) (lf 14362001413) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 6107586627) (lf 1657386792527724592)) (node (node (lf 99517145063587) (lf 16912449553) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 68725718605853) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 12685025453) (lf 128658296356966) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 1071984270166999238)) (node (node (lf 14161191059) (lf 3539313) (lf 14161191059) (lf 14161191059)) (lf 1466531) (lf 14832771277) (lf 1135037413930401964)) (node (node (lf 6375612447) (lf 196615) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 1761367) (lf 679987)) (node (node (lf 127004935774371) (lf 17046683672) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 69825364418639) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 1646665) (lf 1117024664621465768)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 103916265447603) (lf 7449862223) (lf 69826438291535)) (node (node (lf 14966841503) (lf 15436144742) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 8120885321) (lf 16712106216)) (node (node (lf 10920724715757726105608) (lf 117659824472116) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1581121) (lf 140202699612319) (lf 3162395))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 35737416605737) (lf 1663051) (lf 130307900334283)) (node (node (lf 102815008792731) (lf 1106053) (lf 102815008792731) (lf 102815008792731)) (lf 101167016493206) (lf 14027448525) (lf 140203773485231)) (node (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 122610379350171) (lf 139104597409980)) (node (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 869299194036617376) (lf 876643) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 5167980613) (lf 1603340847549022244)) (node (node (lf 1187977) (lf 3391851) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 7315497035) (lf 8389500973)) (node (node (lf 10805813403) (lf 15436128358) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 14430134419) (lf 132507192074449)) (node (node (lf 774711505958748292) (lf 11274616856) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298023808194401697948) (lf 16980353243) (lf 3219847))) (node (node (node (lf 1220741) (lf 3473729) (lf 1220741) (lf 1220741)) (node (lf 15906349229) (lf 139653412798566) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 15906611405) (lf 69826572574827)) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 122609976631495) (lf 2007219)) (node (node (lf 11745419427) (lf 109962437656616) (lf 11745419427) (lf 11745419427)) (lf 12953575583) (lf 14967070927) (lf 3293453))) (node (node (node (lf 237585) (lf 3342667) (lf 237585) (lf 237585)) (lf 16040468655) (lf 128106595147973) (lf 1925227)) (node (node (lf 963857191810515078) (lf 3441021) (lf 963857191810515078) (lf 963857191810515078)) (lf 6936804533563976614036) (lf 16040730831) (lf 140203907735787)) (node (node (lf 10625473221738958618640) (lf 16107233392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311931) (lf 598041) (lf 16712007864)) (node (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779502624) (lf 14967087313) (lf 3522845))) (node (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (lf 91880723694654925561987088) (lf 12175256455500821782594) (lf 1071986469458690218)) (node (node (lf 102815008776339) (lf 196613) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 14027432137) (lf 9372026984762366017710)) (node (node (lf 15235113123) (lf 13422960712) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 122610245066907) (lf 2089087)) (node (node (lf 10994520702001000833058) (lf 119859653066816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 6913024067) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 918844288368394372) (lf 1612349146651181094)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 6241755205) (lf 132507057873069)) (node (node (lf 12684894365) (lf 16107217008) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764072) (lf 6241804357) (lf 1085498367919587536)) (node (node (lf 1368103) (lf 13422362648) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 16980353229) (lf 3416479))) (node (node (node (lf 73735) (lf 3424579) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 139653681234026) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 3556941843) (lf 3375481) (lf 3556941843) (lf 3556941843)) (lf 29140480991253) (lf 5436465223) (lf 62129856897071)) (node (node (lf 10805829783) (lf 12885426183) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 122060220809414) (lf 134155586912434)) (node (node (lf 8486285992611741450374) (lf 128654135607336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325103) (lf 17114587351) (lf 3244303))) (node (node (node (lf 368669) (lf 3342673) (lf 368669) (lf 368669)) (lf 12819226791) (lf 128107132035269) (lf 59930565173291)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 9002857884217955877012) (lf 14966972615) (lf 132507192058063)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 51133398278171) (lf 208915598639164)) (node (node (lf 101716705222793) (lf 105565599039546) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 14899970256) (lf 3277089))) (node (node (node (lf 9961593105864873607174) (lf 3375461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 120410416455883) (lf 1941613)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 2751766563) (lf 14630920282) (lf 2751766563) (lf 2751766563)) (lf 139100906021045) (lf 999920078253867162) (lf 210015244501054)) (node (node (lf 129204361732267) (lf 136352327729216) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 15772475619) (lf 3244331)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 128108608643239)) (node (node (lf 5570256915) (lf 3408241) (lf 5570256915) (lf 5570256915)) (lf 12550840499) (lf 13758980293) (lf 139104396091565)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 761877) (lf 1085498367650955440)) (node (node (lf 10846892702916925472774) (lf 15704342552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823216705583) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 3557007381) (lf 3473785) (lf 3557007381) (lf 3557007381)) (lf 11363464596172608782356) (lf 6375989323) (lf 61030076833871)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 999917328870719638) (lf 138555110105268)) (node (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 122610245099727) (lf 3490067))) (node (node (node (lf 1286289) (lf 3473749) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 8560226109437932765320) (lf 13355938164705535475786)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (lf 12416508055) (lf 1712209) (lf 140203773485287)) (node (node (lf 3422904355) (lf 1187864) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 12765570287955624935450) (lf 139104664527037)) (node (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115288670369) (lf 14899871904) (lf 3326245))) (node (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 129207314800843) (lf 62129722712109)) (node (node (lf 1946378261) (lf 12885426181) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 680003) (lf 1657386792662171696)) (node (node (lf 3557105701) (lf 16107044881) (lf 3557105701) (lf 3557105701)) (lf 106115557138589) (lf 1810525) (lf 140203773386943)) (node (node (lf 102816082649251) (lf 119860189937736) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 15772442787) (lf 3244337))))) (node (node (node (node (node (lf 548883) (lf 3227955) (lf 548883) (lf 548883)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899512387) (lf 195720318304324)) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (lf 8855234388183685070992) (lf 5436448843) (lf 7584194637)) (node (node (lf 6241361941) (lf 14362386518) (lf 6241361941) (lf 6241361941)) (lf 12953526441) (lf 6107586579) (lf 132507192107241)) (node (node (lf 99517413499043) (lf 16912621692) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 8389369933) (lf 3162371))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 15906250925) (lf 131956831289446) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 1071984270166999206)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 1466515) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 4228112411) (lf 1105944) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 6376054855) (lf 203416228479026)) (node (node (lf 11745435815) (lf 98967321215016) (lf 11745435815) (lf 11745435815)) (lf 106115691405471) (lf 69825364418591) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 44535120453701) (lf 1080992019110232232)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 14027448523) (lf 69826438291503)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 5839069209) (lf 136905574121656)) (node (node (lf 10920724719606218145800) (lf 119858847760436) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 96716463925156082222497824) (lf 140202699579599) (lf 3195163))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 1187845) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 14027448521) (lf 140203773452495)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 121510733439179) (lf 139104597278908)) (node (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 811075) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 598085) (lf 195720318058532)) (node (node (lf 1319057) (lf 3441003) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 10537361557) (lf 15704342533) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 14698569923) (lf 132507192074417)) (node (node (lf 810740302977712260) (lf 12080021528) (lf 810740302977712260) (lf 810740302977712260)) (lf 9298010295745849426076) (lf 14832853149) (lf 3227907))) (node (node (node (lf 1351813) (lf 3522881) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 131957099724906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638579237) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 122609976631447) (lf 1859795)) (node (node (lf 127005338427555) (lf 117659019165736) (lf 127005338427555) (lf 127005338427555)) (lf 17114341567) (lf 17114587355) (lf 3326221))) (node (node (node (lf 368657) (lf 3178833) (lf 368657) (lf 368657)) (lf 11745452199) (lf 110514274869385) (lf 61030211084363)) (node (node (lf 3825410069) (lf 3473789) (lf 3825410069) (lf 3825410069)) (lf 9002857885867424759972) (lf 13893198023) (lf 132507192090831)) (node (node (lf 12953329823) (lf 16643981319) (lf 12953329823) (lf 12953329823)) (lf 33539064504365) (lf 991257) (lf 2072701)) (node (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238511067168) (lf 14967087265) (lf 3490079))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 120407194820755) (lf 1089560) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 8338730055520019054755) (lf 14362001425) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 122610245001371) (lf 69826438225983)) (node (node (lf 10994736874783114616866) (lf 126456722931776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 6913024035) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 109964384813188) (lf 1612345298024710182)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 7315497029) (lf 139104127639757)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 6241804309) (lf 1085498367919587504)) (node (node (lf 56627600613411) (lf 14362001432) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 16980353181) (lf 3449251))) (node (node (node (lf 319495) (lf 3457347) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286629) (lf 6376005711) (lf 69826572574799)) (node (node (lf 12819112095) (lf 12886007872) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 122060220809366) (lf 16980582645)) (node (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 12819325087) (lf 14967038111) (lf 3260687))) (node (node (node (lf 630813) (lf 3375445) (lf 630813) (lf 630813)) (lf 16040452263) (lf 128106595131529) (lf 59930564976683)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 9002857885867424645268) (lf 16040714439) (lf 132507192058031)) (node (node (lf 2885984291) (lf 17046683655) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 52232909905947) (lf 1711436585126035516)) (node (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 122060556337312) (lf 3178789))) (node (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 120410282221763) (lf 7584194667)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 1728595) (lf 1974385)) (node (node (lf 3557072931) (lf 15435874321) (lf 3557072931) (lf 3557072931)) (lf 139100906021037) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 15504007363) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3277117) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170915) (lf 14832738507) (lf 1135039063399416012)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 565269) (lf 1085497268139327664)) (node (node (lf 10847144907794593103878) (lf 16107044888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823216705567) (lf 52232909938719) (lf 3383707))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 8486466154191170060422) (lf 132506789159081)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 7449731147) (lf 61030076833839)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 712777) (lf 2039929)) (node (node (lf 31339370061861) (lf 102266661453876) (lf 31339370061861) (lf 31339370061861)) (lf 17114325167) (lf 140202699612375) (lf 3227925))) (node (node (node (lf 1679505) (lf 3490133) (lf 1679505) (lf 1679505)) (lf 35737416622121) (lf 1044945627757707400) (lf 13355938164705535475754)) (node (node (lf 50031738707987) (lf 3539327) (lf 50031738707987) (lf 50031738707987)) (lf 12819161239) (lf 62127843434569) (lf 131407411994831)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 12765561280206010400794) (lf 139104664395965)) (node (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194305118384) (lf 14765654176) (lf 3162407))) (node (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 129207314768067) (lf 8389501035)) (node (node (lf 6241361947) (lf 12885991488) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 679955) (lf 13577312605488510795824)) (node (node (lf 3557138469) (lf 16107315312) (lf 3557138469) (lf 3557138469)) (lf 139101174472885) (lf 6241869901) (lf 17114710238)) (node (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 1053968771877191842) (lf 3309873))))) (node (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 5167947843) (lf 195720318304292)) (node (node (lf 401425) (lf 3539303) (lf 401425) (lf 401425)) (lf 8855301943827497287824) (lf 5167996997) (lf 7584194605)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 16711688377) (lf 14698602707) (lf 132507192107217)) (node (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 8389369885) (lf 3187075))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 12684992677) (lf 136354877866086) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 1044962122311188646)) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 14832738501) (lf 1957999)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 52232641470535) (lf 2007267)) (node (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 12913148743045081579550) (lf 3244301))) (node (node (node (lf 756683911430455428) (lf 3244363) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702695) (lf 5436416071) (lf 1117020816129196200)) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (lf 103915996881045) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 35736342749209) (lf 15704580202) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 8120885273) (lf 16712106168)) (node (node (lf 10920724719606218129416) (lf 126455917625396) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779568176) (lf 140202699579551) (lf 3277083))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 62126769446957) (lf 58829979639883) (lf 129207851638955)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 104465551376534) (lf 132505178595529) (lf 140203773452463)) (node (node (lf 12013854883) (lf 12885426193) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 121510733439131) (lf 139104060407996)) (node (node (lf 58827831894059) (lf 109964048269376) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 811043) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 630853) (lf 1892455)) (node (node (lf 1450129) (lf 3457387) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 6241787981) (lf 139104396091627)) (node (node (lf 12684861595) (lf 15704563818) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 14698569875) (lf 132507057660081)) (node (node (lf 810742502000967812) (lf 12482723864) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298023808193998979228) (lf 139103053766861) (lf 3293443))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 1695823) (lf 69826572574823)) (node (node (lf 86441664369572614550798358) (lf 12482723847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399648939) (lf 118211661586583) (lf 1859763)) (node (node (lf 15503515811) (lf 119858042454056) (lf 15503515811) (lf 15503515811)) (lf 140200686117039) (lf 14967070879) (lf 3162383))) (node (node (node (lf 630801) (lf 3211601) (lf 630801) (lf 630801)) (lf 12819226795) (lf 128107132035271) (lf 61030211084331)) (node (node (lf 2214797321) (lf 3539325) (lf 2214797321) (lf 2214797321)) (lf 9002857885867424759956) (lf 14966972619) (lf 132507192090799)) (node (node (lf 12953329821) (lf 16644104312) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 8120770585) (lf 208915598770268)) (node (node (lf 101716168319113) (lf 138550545711156) (lf 101716168319113) (lf 101716168319113)) (lf 11806208974138999439392) (lf 14966988961) (lf 3522847))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 91882494649641645491191824) (lf 12175328519692063703115) (lf 1062978719843958954)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 16174948557) (lf 9372026984762365821102)) (node (node (lf 1351717) (lf 14362484822) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 120410684874907) (lf 210015244632158)) (node (node (lf 96218878664867) (lf 128655746220096) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 7181459523) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 112163408068740) (lf 1612349146650951718)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 11289668610479358230546) (lf 7315628109) (lf 139104127639725)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 5570600981) (lf 8892402629997261095088)) (node (node (lf 56628003282983) (lf 14630469656) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 1135028616763637916) (lf 3482023))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 1946361877) (lf 3424633) (lf 1946361877) (lf 1946361877)) (lf 31339638464533) (lf 7449747535) (lf 69826572574767)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 118211594469526) (lf 16712114357)) (node (node (lf 26940786663461) (lf 136350717116456) (lf 26940786663461) (lf 26940786663461)) (lf 17114325179) (lf 17114587343) (lf 3293455))) (node (node (node (lf 630829) (lf 3391829) (lf 630829) (lf 630829)) (lf 16040583343) (lf 1044949476249747652) (lf 61030076801099)) (node (node (lf 32437539397651) (lf 3441023) (lf 32437539397651) (lf 32437539397651)) (lf 12819308711) (lf 16040845519) (lf 140203907735759)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 14899970208) (lf 3227941))) (node (node (node (lf 1433735) (lf 3424613) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 712787) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 990912328639266970) (lf 1720444884026638398)) (node (node (lf 129204227498147) (lf 139650862661696) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 15504007331) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 15906480331) (lf 1135039063399415980)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 6241689621) (lf 811091)) (node (node (lf 96218610196643) (lf 16643981336) (lf 96218610196643) (lf 96218610196643)) (lf 11732417495893935505438) (lf 69825364451407) (lf 3178761))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 136904835670185)) (node (node (lf 85771907383428) (lf 3539321) (lf 85771907383428) (lf 85771907383428)) (lf 11363464594523139899412) (lf 6375989319) (lf 69826438324303)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 991319) (lf 25233924152)) (node (node (lf 10920724719606218145828) (lf 105565196386356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17114325151) (lf 122610245099679) (lf 3424537))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (lf 62125695688745) (lf 1044949476249747592) (lf 13355938164155175485482)) (node (node (lf 10404224882845128286226) (lf 1105925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128038) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 12765570287405265141786) (lf 139104127525053)) (node (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118368) (lf 1859683) (lf 3211559))) (node (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 12953526453) (lf 6107619411) (lf 13577312605488510795824)) (node (node (lf 88253503491431971867082756) (lf 16643981329) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 8389369947) (lf 17114710206)) (node (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 7315677253) (lf 3326257))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 565315) (lf 195719646969892)) (node (node (lf 663569) (lf 3359083) (lf 663569) (lf 663569)) (lf 8855301943827363070096) (lf 6241755211) (lf 8389501005)) (node (node (lf 85837127663781805736280084) (lf 15435874309) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 14430134467) (lf 132507192107185)) (node (node (lf 6641602578041397330052) (lf 17046839422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 14832853197) (lf 3195139))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (node (lf 15906218149) (lf 138553901154406) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 15906480325) (lf 62129856929895)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 2007251)) (node (node (lf 15503532199) (lf 105564391079976) (lf 15503532199) (lf 15503532199)) (lf 12953575599) (lf 14967070935) (lf 3260685))) (node (node (node (lf 900799099506311300) (lf 3293515) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819243183) (lf 12101424440460528091144) (lf 1117024664621220008)) (node (node (lf 14429708439) (lf 3416479) (lf 14429708439) (lf 14429708439)) (lf 134702859460773) (lf 14966989007) (lf 132507192090855)) (node (node (lf 35736342732825) (lf 16107044871) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 991305) (lf 136905574121656)) (node (node (lf 128104447402149) (lf 128654940913716) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 9371950412022486253726) (lf 3440925))) (node (node (node (lf 918828892453732484) (lf 3539291) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446953) (lf 58829979607107) (lf 1071986469458690250)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 16174948559) (lf 9372026984762366017742)) (node (node (lf 15235080355) (lf 13422362641) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 121510733373595) (lf 1139544861982818492)) (node (node (lf 58827831861283) (lf 117660629778496) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 7181492323) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 1612349146651181126)) (node (node (lf 1712273) (lf 3178861) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 7315529805) (lf 132507057873101)) (node (node (lf 14832345243) (lf 16107044869) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 680005) (lf 132506789224625)) (node (node (lf 810742502202318980) (lf 12885426200) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 1105927) (lf 3391811) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 138554169589866) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 5436465227) (lf 62129856897103)) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 122609976533143) (lf 1728691)) (node (node (lf 15503581351) (lf 126455112319016) (lf 15503581351) (lf 15503581351)) (lf 140200686117023) (lf 14967038159) (lf 3211535))) (node (node (node (lf 368645) (lf 3244369) (lf 368645) (lf 368645)) (lf 16040452267) (lf 114912455614601) (lf 59930565173323)) (node (node (lf 84626873552489231146975240) (lf 3359103) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002839869819446395028) (lf 16040714443) (lf 140203907735783)) (node (node (lf 864779649745649808) (lf 16912449543) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860085) (lf 1794139) (lf 208915598770236)) (node (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 14832771233) (lf 3178785))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 106114751783085) (lf 113813212455107) (lf 1071985919098699946)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 16174948553) (lf 9372026984762097385646)) (node (node (lf 29139809902627) (lf 14630469649) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 999920078253867210) (lf 210015244632126)) (node (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 7181459491) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 112163609419908) (lf 13208364209366475784230)) (node (node (lf 3422773267) (lf 3375473) (lf 3422773267) (lf 3422773267)) (lf 1482931) (lf 14027432139) (lf 139104396091597)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 761925) (lf 1085498367919390896)) (node (node (lf 56628003266595) (lf 15435874328) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 1826911) (lf 3514795))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 3556974613) (lf 3449251) (lf 3556974613) (lf 3556974613)) (lf 11363464596172608782372) (lf 5302214727) (lf 69826438324327)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 122060220711062) (lf 16980549813)) (node (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 17114587295) (lf 3326223))) (node (node (node (lf 9887797121271134814212) (lf 3424597) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 936859236700815496) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 3473791) (lf 50031738724379) (lf 50031738724379)) (lf 12819308695) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 3422871587) (lf 196625) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 12765570287955625000986) (lf 139104664527069)) (node (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 122060556337312) (lf 3309861))) (node (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 120410416439491) (lf 62129722712141)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 745555) (lf 1657386792662171728)) (node (node (lf 3020234789) (lf 15704342545) (lf 3020234789) (lf 3020234789)) (lf 106115557138605) (lf 999919527894007962) (lf 1720444884026638398)) (node (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 15772442819) (lf 3211569)))) (node (node (node (node (lf 73733) (lf 3309887) (lf 73733) (lf 73733)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 14027432133) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 34638576050203) (lf 1531274456344330260) (lf 811059)) (node (node (lf 11342766243) (lf 16912449560) (lf 11342766243) (lf 11342766243)) (lf 12953575611) (lf 69825364451359) (lf 3211529))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 8486466157489704943750) (lf 1117024664621465800)) (node (node (lf 98966516703364) (lf 3187075) (lf 98966516703364) (lf 98966516703364)) (lf 11363464596172608667668) (lf 7449731143) (lf 69826438324271)) (node (node (lf 14966579351) (lf 15435874311) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 712729) (lf 136905641238713)) (node (node (lf 10920688686960707141640) (lf 109963242962996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9371810785588751483038) (lf 140202699612367) (lf 3490073))) (node (node (node (lf 1417349) (lf 3359067) (lf 1417349) (lf 1417349)) (lf 62126769446959) (lf 1044949476249731208) (lf 131407546245323)) (node (node (lf 10404368998033204142098) (lf 1089543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954128022) (lf 12396576851988690042896) (lf 140203773485263)) (node (node (lf 11476967587) (lf 12080021521) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 122610379350219) (lf 139104597410012)) (node (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305052832) (lf 843875) (lf 3227943))) (node (node (node (lf 927837191354318982) (lf 3408231) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 6241394717) (lf 13422862408) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 5839151123) (lf 1657386792661942320)) (node (node (lf 95119098552483) (lf 16644186232) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 6241869853) (lf 17114579134)) (node (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 7315677221) (lf 3162419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x189251fc1a70c49 0xfcc3334a418342 0x1e4c4644a4387ea 0x1c2523c74d148b) (w 0x23043d74a498f5e 0x292e00380710f0e 0x108c526c47707fd 0x14c2527c7270e4a)) (q (w 0xd643a74a51885a 0x28fa52ac68114a7 0x1a4c0334a3f8e5a 0x21f43074a578d2a) (w 0x1eb445f884a94b3 0x1e8252dc07109be 0x297602b8783117e 0x298605c8a5f800e))) (q (q (w 0x298e2fb847b0cd9 0x2c43c1c783000d 0x1a9c3084a658f0a 0x1e8e3c487a294cf) (w 0x1ebe3d78a6980ae 0x19a535c25102d5 0x19a43378229093a 0x29be1ba8a5694db)) (q (w 0x2972538c58d00cd 0x296252ec00702f6 0x1e1c0034a598f36 0x29d62f8873094e7) (w 0x180c53bc79510ed 0x29ee1d1833894f3 0x220a53ec0ef0ae1 0x231c4594a7f913e)))) (q (q (q (w 0x1dea541c8731503 0x12743af4a858daa 0x2a263948336950f 0x19a545c49d0ae9) (w 0x1972546c49d043a 0x95403f4a8f8bc2 0x221e46888869523 0x294c32c8a939186)) (q (w 0x196254ac5e10cf6 0x1cc254bc5e10cf6 0x1b1c3374a998e6a 0x68431986249537) (w 0x1784339865a953b 0x2a860ff866e953f 0x2a8e37284d300fd 0x7a2548c4d31521))) (q (q (w 0x178c003422f845e 0x2a1a552c7890f0e 0x13dc3914a878936 0x2aa62ef8604954f) (w 0x21f2555c40b0c0d 0xd3c15b4aad91a2 0x1cac29a4aaf8516 0x2ac621686310c4a)) (q (w 0x2ace14b830105c1 0x20e2540ca81100d 0x10b43124839915e 0x2ade2d985d8956b) (w 0x235255cc30b0e85 0x1e5c41f4abb916e 0x2af64398606907f 0xaea55fc3050e89))))) (q (q (q (q (w 0x1fa560c0230042 0x238c46e83b30762 0x20463cd881091c7 0xc143a14ac38642) (w 0x1f7e45787de958b 0x181a563c89f1171 0x1e444398ac98bbe 0x16ec29c4acb9166)) (q (w 0x22d445b889a959b 0x2b4655688b0959f 0x22c4569c8d1119d 0x2b5e53b880a95ab) (w 0x177c15d8ad98c0e 0x1cd4186874695b7 0x2156463885495bb 0x216a55ec7911579))) (q (q (w 0xbfc17047978f2e 0x201c15d485b852e 0x19a56fc8b3118e 0x1e644074ae186fa) (w 0x2b8e3528622901f 0x1762563cac70fd1 0xbf416f4ae589de 0x1e4443f4ae7852e)) (q (w 0x2bae55e87e495d3 0x1db2576c8c71189 0x2bbe402879b119e 0x2bc6319830f0e85) (w 0x1c8c40288d11145 0x2bd63ca87e895e7 0x1c5a57bc3490ea1 0x225c37c4af989ce)))) (q (q (q (w 0xb7a57dc8cf0f36 0xdc419c4afd853e 0x1e6c467877095ff 0x2c0e359876c9603) (w 0x2aa2580cb011009 0xdac19c4b058d02 0x23043e14b07853e 0x1dc4260876e8f87)) (q (w 0x2c2e39385329613 0x1cf2586c63d15b9 0x1cf2587c793116a 0x2c46467879b1162) (w 0x22fc3e04b138ede 0x2c5658887708f83 0x1d0258bc7931169 0x10b429b4b198e4e))) (q (q (w 0x2c7631b87409637 0x1dba58fc6ad0edd 0x21bc3df4b219576 0x2c8e34c80668f7f) (w 0x14ca592c8c710e5 0x2c443b64b278b4e 0x2cae46388069653 0x1d1256fcadf0e79)) (q (w 0x1db2596c7350616 0x2cac41244b5896a 0xc0439a8744965f 0x2cce31587409663) (w 0x188259ac25100fd 0x1b8c3bd4b37885a 0x177c57581c49673 0x23e4487890704ce)))))) (q (q (q (q (q (w 0xc1431b863111da 0x7c3a28741060e 0x188a575c0250046 0xe7c57e4b3b834e) (w 0x177c356861095fb 0x2cfe2ef8612967b 0x1ab45a0c5df0c1d 0x2d1652288089687)) (q (w 0x2c8a573c3ab15cd 0x8c5644b478d2e 0x2d143a84b49804a 0x2d362d8877e9697) (w 0x1f9a5a7cad310e1 0x1b043b647e7916e 0x1fae3cc87ea96a3 0xcfa5a9c37b0ec5))) (q (q (w 0x1a043a64b5581de 0x2d665a4890696af 0x19a2593c505164d 0xd3c1914b5b8e5a) (w 0x1c43c787b696bb 0xb2a3dbc86d0f1f 0x12d2436c29906ca 0x1a043a744b58966)) (q (w 0x179c20d860e96bf 0x2d8e27084aa96c3 0xe743d988931039 0x2ab4438481d80e2) (w 0x2d9e39a874696cb 0x1dea42ec8b710b9 0x2b4c4614b698d92 0x1dda5b6c74d16d7)))) (q (q (q (w 0x21c4356879b119e 0x2dc6459873c96df 0x6443144b738f22 0x201e5b9880696eb) (w 0x2dce2d784290a6d 0x2dde38d82490e21 0x2c8e08984a91645 0x1cf25bcc6a50ed9)) (q (w 0x1fa63f487951172 0x18825bdc5af0ba1 0xdec1664b7d8856 0x2e061d5877e96ff) (w 0x2e0e26784c30e31 0xdf4538c58f14e1 0x1d8a5c2c75f0ec2 0x29c40338b8786fe))) (q (q (w 0x2e265c286990d2e 0x2e2e045808f0bb1 0x10525c6c6d30e31 0x164c3504b8f894a) (w 0x2a425c8c4a900ce 0x2e4e3bd877f075e 0x17525caca8708f9 0xb725cbc14d0b26)) (q (w 0x6ac3114b998606 0xdfc5704b9b8da6 0x2e760d381dc95c3 0x178451286c71459) (w 0x1841c34b9f8bbe 0x126420a43878712 0x22fc420438987e6 0x1dce1c987729083))))) (q (q (q (q (w 0x36c233846314bd 0x79c2ab855501ae 0x21ac44a41e783c6 0x1b1603886c50f6a) (w 0x180c44aca4710e9 0x2e8e05b82b89743 0x1d325d2c3590ea1 0x1e143c14ba78cf6)) (q (w 0x180a3c2c28f0f07 0x291c45a4ba98816 0x1e863d08056916b 0xada523c1a705c9) (w 0x2eae176828b0686 0x225a5d6c67b14a5 0x1c252cc6f714b2 0x101c53947af8f5e))) (q (q (w 0x23043c347898f12 0x29ce33986028f0f 0x19ec3a74baf8bc2 0x19f420686029763) (w 0x19ec3aa4bb38bc2 0x2ede2048602976b 0xf8a5dcc6a50c21 0x1adc3084bbb85fa)) (q (w 0xc0414b82ca977b 0x29165228874977f 0x2ec25e0c1b50df1 0x21d43024bc3948a) (w 0x2f1e4648bc58f26 0x106c5e4c6b70c1d 0x2f3643886049797 0x20aa5e7c8cf0f36)))) (q (q (q (w 0x11fc2bb47998f32 0x2f462f086049057 0x22cc3c888730c09 0x2f3e5e7876c90e7) (w 0x18925e9c5890ec5 0x6b43144bd5835a 0x2f6618382e097af 0x1db25edc50d01e1)) (q (w 0x99c37c4bdd8d52 0x25b429f895897bf 0x2f860bc82ba92db 0x2f8e200841908ad) (w 0x17ea5f2c1791591 0x1c8a5f3c015002e 0xc8a451c79b1146 0x169c2ca4be98686))) (q (q (w 0x1664b6805b00b2 0x199a02dc54b12b1 0x146c3034beb8be2 0x15244ac4bed8576) (w 0xadc56b8aaa97df 0x2fbc4b44bf182f2 0x1ccc3a0863117df 0x2fd645b888097e7)) (q (w 0x2f8c3074bf791aa 0x1e4c42988810a3e 0x1db446788d50f36 0x23c0448959016e) (w 0x2ba445240898d5a 0x1bcc044864290a7 0x2260d989750bbe 0x216428f80b712b1))))))) (q (q (q (q (q (q (w 0x102c55588770f2a 0x2244bd863712d2 0x2264ba85df02f2 0x2244ae863d17dd) (w 0x1d045f98b3112c2 0x13dc02d897f0e66 0x165c2bc85a712e2 0x1664c3805912da)) (q (w 0x180a02dc0b70575 0x23543b640898ce2 0x1e4e44087930f2b 0x1664b685b100b1) (w 0x1cc243bc1791551 0xa7c19b496997ce 0x25c62fc8aa092db 0x23224bac179056d))) (q (q (w 0x261e3a8897b961e 0x1db2550c8b50e79 0x2dac3a84ae996d6 0x2f8e14c8338961f) (w 0x233c5f7c8d1112d 0x2fce55688c2919f 0x2fe639e86811169 0x1e463c888c50e99)) (q (w 0x1d325fdc1630405 0x1e6e43e879b1186 0x1cf25fec6390e81 0xd3c3a84bff85da) (w 0x300e18283e09803 0xada602c8c90ea1 0x1a043014b4b9696 0x2a4e549865a980f)))) (q (q (q (w 0x20ae00b80ef1055 0x1c5a604c6750e99 0x220c3074c0b8d4a 0x1ec40384883913e) (w 0x30363398bd08f63 0x2272607c3930edd 0xe3c16e489d913e 0x1db455d88a69823)) (q (w 0x2aee2ef86ad0e46 0x1dba609c6cf0ef5 0x1a045d44c15871e 0x29c0784ba98bbe) (w 0x3066332833e982f 0x2d0260dc6810ded 0x1e6c5a14c1d8d4a 0x220c46b479b8d02))) (q (q (w 0x1ef645b87bc9107 0x1d3243ac8b710e9 0xa7c3984bc7978e 0x1bdc3c88898983f) (w 0x215e45b88568f23 0x1c02603c5df180d 0xa2c15b4c2184ce 0x309613287009847)) (q (w 0x2d963078b650c05 0xada613c3f308fd 0x29e44544c2995ae 0x1eb645f87ac94f3) (w 0x106c39188530c1d 0x178451048538516 0xfec23f4c2b8bbe 0x14e2616c5710ae6))))) (q (q (q (q (w 0x30a443b4c2f827a 0x17143bf4c2982f2 0x102c53c8aa69863 0x2a9e1de877e94f3) (w 0x30ce13a86d70e31 0x1df261ac5c31509 0x2cd261bc6d7076e 0x4f42994b358076)) (q (w 0x30ee17387449873 0x1cc2452c8a50e45 0x1ccc3a04c3d8512 0x276c1a489ec987f) (w 0xb2c08a80bc9883 0x1941c24c43859e 0x164c0334c4580c6 0xecc5484c478b22))) (q (q (w 0x99c1c983c49893 0x220659088809897 0x220e38f88830edd 0x1dc2590c5f517a9) (w 0x18434f4bd58b46 0x6b41724c4d80c6 0x31463948746989f 0x20d2629c1a705b9)) (q (w 0x2a44b44835917e 0x1a6c032869c8153 0xcdc0868a6c8d37 0x2bb444c469d867e) (w 0x315637c89698e9e 0x117262bc5df0c21 0x13bc38c4c5989b2 0x317631e874898b7)))) (q (q (q (w 0x315243ecbef10f9 0x136422b4bef8d02 0x3186084833898bf 0x1cc262fc41918bd) (w 0x10942984c638a0a 0x319e2cb853098cb 0x14ca634c34107b5 0xa6419b4c6b8a0a)) (q (w 0x31be0ff833698db 0x1d3a638c6b70ed9 0x31ce1a088c7118a 0xcda436c73510d9) (w 0x6320b2c16502c6 0xdac3b04c7582be 0x31e60fe833698ef 0x1fda5adcb5b066d))) (q (q (w 0x1a3d1c0570f46 0x18ec62d47878f0e 0x5341ef4c5b84fe 0x31f6319874898f7) (w 0x1d224b4c9690ded 0x128c38c4c7f8c72 0xc3c3a44c818e26 0x321633a874e9907)) (q (w 0x231646388c516bd 0x1ea602b886b0f51 0x80a643c1030571 0x1eb40384c89843a) (w 0x322e39b87608f5b 0x19a646c1f7066d 0x1d8a647c68f0d22 0xce2591c7611646)))))) (q (q (q (q (q (w 0x4241ee4c918276 0x222646388889927 0x15d2404c8b71011 0x2b4c5ee4c958cc6) (w 0x32662168454992f 0x14c2446c89f1119 0x11e426b4c9b8a0a 0x17c436d8666993b)) (q (w 0x1ccc63b4c9f88f2 0x110e22186f698ef 0x1c6a650c7270add 0x1c62651c7130992) (w 0x1d82652c4d5098e 0xc3c63f4ca78d1a 0x32a6467876e98ff 0xe32655c4350c51))) (q (q (w 0xa7c6294cad80ca 0xe260168388995f 0x61a613c499184d 0xac0c541878056) (w 0x62601581888317 0x105a0c6c02b0319 0xb42084417805a 0x105601684148823)) (q (w 0x63a0d8c03b0361 0xa405f418f8056 0x32601c80c8817f 0x8ba548c03d1521) (w 0xdc0234207840e 0x11601b8044808f 0xa1a0a7c08b029d 0x234142422f811a)))) (q (q (q (w 0xa060468280850b 0x2f2046c08d0505 0x23c27840bd8052 0xa1e01684128507) (w 0x10f2209c03d0871 0xf421d4439807a 0x10de01e84368877 0x2e3a21ec03d087d)) (q (w 0xc2c436443f805a 0x21b610c8c7489e3 0x10a05dc0210175 0x17d454e401f803e) (w 0x137e04384de8087 0x66a210c0350841 0xcc0cc419b8066 0x5f6011817c8333))) (q (q (w 0x522134c08504d1 0x21413541498106 0x2a6e2f88a9a84d7 0x2a8a136c08504d9) (w 0x17d45cd4a9d807a 0x2bfe14c8afe9547 0x31225c7c2a1189d 0x1cdc5a94b9b807a)) (q (w 0x2d863538b6096a7 0x20aa5c9c03d1725 0x29c054482b8a1a 0x2a60458b22814f) (w 0x29e2591c5df16c9 0x1e2c0034a798bc2 0x1e3c680068f17 0x15a3c6c7a700ad))))) (q (q (q (q (w 0x1eac02b47a58f4a 0x1e9e3d9807080af 0x26a038c7b500e1 0x1f1c083409b8f72) (w 0x41e3e481068f57 0x4b23d9c7cb0259 0x200c14a412d8f9a 0x1ee63ff82948f6b)) (q (w 0xfba14ac8010529 0x20bc1f747c79062 0xfbe41983ee8f93 0x1c8a3e5c8a90e45) (w 0x22ac39147cd914e 0x1c8e45687228fff 0x21921f7c89f07dd 0x21bc04d480190de))) (q (q (w 0x1ece43787b28137 0x41a401c82d1031 0x20b40964107905a 0x2066468885e825b) (w 0x2182409c8c71025 0x231c3e4482d918e 0x20be46388a48f93 0x1f323e3c8b70f8d)) (q (w 0x22fc3ed47cd916e 0x1fb645f87ec8fb7 0x1fba3dcc8bf0f71 0x230442147ef9182) (w 0xa5646082949063 0x1f523ddc8af0f75 0x22bc3c547d5915e 0x1ed645787b48f17)))) (q (q (q (w 0x1e9a3c6c8930f19 0x21ac41d47a79126 0x20ee43588469067 0x1c2003c86b000d) (w 0x20843f1407190d6 0x1f6641087d88fc7 0x15a3fec8210ff9 0xe400d40579042)) (q (w 0x1de03b801a8073 0x6a410c8dd0035 0xdc00d402f805e 0xee01d801a806f) (w 0x6a01ec03d0035 0x1d400d407380e6 0x210e48f801a80eb 0x6a423c92f0035))) (q (q (w 0x250400d485f924e 0x2196491801a90c3 0x6a435c92b0035 0x251400d486f926e) (w 0x227e4aa801a9127 0x6a452c94d0035 0x24cc00d48a792a2 0x22ae49d801a9153)) (q (w 0x1fa00dc9490035 0x4403f400f801e 0x4e009807e8023 0x7a03fc8e100fd) (w 0x11a00fc0810062 0x9c0224047804e 0x21b6015886c808b 0xba410c01d1041)))))))) (q (q (q (q (q (q (q (w 0x9c01b402f91be 0x210e4728842806f 0x2c1a03fc8e700fd 0x23dc42348ad873e) (w 0x217e477885e908f 0x2192430c90910c1 0x23cc435486591d6 0x21be47f886e90d7)) (q (w 0x227a449c90d1125 0x2454452489f923a 0x229e48c88a6914b 0x22aa454c8fb1151) (w 0x244400d48ab9206 0x22be0bb8aa88037 0x19ba0c3c219030d 0xffa45bc667043a))) (q (q (w 0xba44ba48bf88f6 0x8940c448c18516 0x2aba463c2cf059a 0x57c0c348d182f2) (w 0x199c45b86a2830f 0xf401d862891bb 0x239e03180f091c3 0x234447bcb450e9d)) (q (w 0x19a2481c34f0d02 0x2341118909842e 0x247e06282de921b 0xa6c39881610595) (w 0x249e2f986209247 0x1cc2495c13f0191 0x28aa497c5f90536 0x180a499c6810cf6)))) (q (q (q (w 0x24ee44989378bc2 0x30ac4a0c67b0c05 0x252649b8a30928b 0x19624a6c13b01e1) (w 0x19ec51849518d4e 0x2ef24a4c94912ab 0xe429a49758bce 0x22dc1004b07807a)) (q (w 0x2d9603e84cd0cde 0x19a25decc8f0ccd 0x28b2624c1ff191e 0x6ac3144c4f9762) (w 0x93c129816a98eb 0x32ce0ff869c9963 0x32d658383f90a69 0x32de26384d108b9))) (q (q (w 0x32e62e185c50025 0x23020f8c1f10cd5 0xbc44de48c18686 0xbb44d14cbb934e) (w 0x230265dccbb05ee 0x2f82580c3931602 0x12943af4be1816e 0x32f654383ff094e)) (q (w 0x6c265fc82f11a5 0xdfc52b4cc18542 0x20ba1bfc75f0ec6 0x20144604cc38516) (w 0x295c5708760998b 0x33263188740998f 0x263a665c0db14bd 0x1d0a666c745060a))))) (q (q (q (q (w 0xbc439e4ccf8c56 0xe6c1cc87ae99a3 0x292433e8a6899a7 0xba41e24cd58c0a) (w 0x1e6446d4cd784ce 0x336e42087a099b3 0xada66ec2670dfd 0x337e1a5817582ea)) (q (w 0x28ca670c2670789 0x2ca266bc9b519ae 0x64c5254ce38d6e 0x14044174ce5832a) (w 0x1eba674c5ed19cf 0x1cf2675c973127e 0xbdc58a4ced9976 0x140c3c54b158726))) (q (q (w 0x33c605b898899df 0x33ce27c84fb0f05 0x33d638e85150c0d 0xa2c66f4cf78576) (w 0x188267cc2f119bf 0x13346134cfb8d8e 0x33fe52b876099fb 0xdfc2c6858f198d)) (q (w 0x34060bc860a998f 0x201e0bc88071845 0x33562f086bf19a9 0x1784681c67d0cb5) (w 0xc9c04980de9a0b 0x1f0e3e187ef03d6 0x341e009800f0075 0xae2684c13507bd)))) (q (q (q (w 0xa2c1a68d0b8172 0x343e27a87cc9a1b 0x17b627c85ed0f99 0x2e1a688c0b711d5) (w 0x1aa44f74b878b1e 0x1ab44f54d1393da 0x345e205860a9a2b 0xc8a68cc5ed03d5)) (q (w 0x6f268dc34101a2 0x28b268ec235047e 0x2140e24d1f8bc2 0xcc0e04d218102) (w 0x228c5e64d238062 0xaec2f08af2979b 0x349e27a8a129a4b 0x1e1a694c1630401))) (q (q (w 0x66a695c4f909f6 0x17945524d2d8bca 0x181c1488788954b 0x2cda3c4caa51146) (w 0x1aa44e44d2f8c5a 0x1ab44e24d31938e 0x177c5f84d339392 0x34de53f87ca9a6b)) (q (w 0x201a69cc0b90579 0x2b0c4024d3b85e2 0xaf2561ccdf0416 0x18ac3a44d3d8162) (w 0x350632881ea9a7f 0x91413e81ad0401 0x17c438986230cd2 0x2d443528a250c5a)))))) (q (q (q (q (q (w 0x1adc5124d438eda 0x351e522874e9a8b 0x2292561c28b1585 0x4442f4d498022) (w 0x35361a788069a97 0x21aa6a7cb6b0ee1 0x258400780130022 0x3546344874e92c3)) (q (w 0x1a244574d5386a2 0xe6c1cc8a489aab 0x1d3c10583209aaf 0x7843344d5986a2) (w 0x35760b782ba9ab7 0x29246afc7ef03d5 0x358e24a8a689ac3 0x321e145834d190d))) (q (q (w 0x7026b2c1a905b9 0xc6018803302f2 0x1f426b3c1af0c51 0x4ec2ba4d698f4e) (w 0x35b62fc87309ad7 0x19dc37b4d6f8542 0xa8c39844dd89ba 0x35ac2b746778a1a)) (q (w 0x35c6265847e9ad7 0x35ce1f884490821 0x1dc26bac94d0ae9 0x19cc4f64d778726) (w 0x35ee41b84209af3 0x2d7a6bec631166d 0x8c15e4d7f869e 0x2d1415c4d818042)))) (q (q (q (w 0x36161778ba29b07 0x234a6c3cb451801 0x36261a788c5918a 0x362e52486a91abd) (w 0x1dbc0b781250476 0x34f45524d8d9612 0x23143b84d3d82f2 0x363e0ad8d40918b)) (q (w 0x201a6b4cd690291 0xd3c69d4d918686 0xfcc24c84109b27 0x6f469686049b2b) (w 0x98e131868502ee 0x34b62f581930c21 0x9b410783510e9d 0x1a045e08aa89b2f))) (q (q (w 0xa846b24bc1967a 0x27c41a18cd69acb 0x36661458be099af 0x27ba6cdc15503d5) (w 0x364651982f11b22 0x2f826cec6710ecd 0x27c439e88b31656 0x367e177828b0726)) (q (w 0x33826ccc2ef1b31 0x2cac6cc4da18686 0x36341904d999166 0x2b4c66f8c230646) (w 0x209441188091026 0x335c1a18d8d904e 0x252c4be89f11b47 0xbbc6cf8d990e7a))))) (q (q (q (q (w 0x263a6cfcd910516 0x23044f84da58726 0x1cf466b4da78e7a 0x1e646d0898e9b53) (w 0x367c6d28da7117a 0xba44f84d919b22 0x20946d44da785e2 0x36a64078b2b117a)) (q (w 0x36ae23c84750505 0x28e46d6c5471405 0x36c658a89ee9b5f 0x15344f24db39466) (w 0x1dc26dbcb151b6b 0x33661c98da119b2 0x33644f88db7131d 0x37a6d9cda71b66))) (q (q (w 0x1fcc3e281eb19d2 0x1c43d38a490f0e 0x49404980f90476 0xc84584876f02de) (w 0x337c5d582b90646 0x22c4595881315a6 0xe4c1a1873d1166 0x251c487897913de)) (q (w 0x33a66d3828b1466 0x36d26dbc3931b69 0x22f43cc8db71b42 0x4946c54db58e7a) (w 0x2c243b7816f047e 0x70c66f83230642 0x20244098ad3038a 0x209c41288230fce)))) (q (q (q (w 0xd0c133804119ae 0x25f44f88a010726 0x369c1458db51296 0x151c4f24cd799d2) (w 0x1e646d28da11b17 0x368a6dac73d117a 0x252c4be89f10726 0x36cc6748cd71b6a)) (q (w 0x33a62a5899a99af 0x366439e4da39466 0xd341934d9985de 0x2a9466981eb01aa) (w 0x3404302840d0bca 0x18a40c881bd0dea 0x98c29f8a0f085a 0x201453b8af51022))) (q (q (w 0x2dc0bc82bb1016 0x1ec42f887ef0fbe 0x1acc5168a251aae 0xa2c35286a90d5a) (w 0x25f44a5891305de 0x2f8206ac3990736 0x1db4131c8d51012 0x3664177828b01aa)) (q (w 0x354131877081ab 0x355a06ac28b05de 0x33d40588d230f12 0x1acc0bc8d210576) (w 0x2b4c56087710eda 0x22c45928b2b15ea 0xbc439e88b31172 0x1a0c68042638516))))))) (q (q (q (q (q (q (w 0x29943d04be1881a 0xa2c66f8d0d0576 0xa2c1a68d3894cb 0x16242d385d49a47) (w 0x354131899c9a73 0x179c41740d59b46 0x704118826c9aaf 0x1fdc00f8d99838a)) (q (w 0x22c43c48af50f3e 0x2dc67a80b11172 0x33e40bc82bb0e7a 0x11041458b251656) (w 0xbc448789470782 0x2dc651982f116e2 0x14c26d9c6a90edd 0x36c04d4db58e4e))) (q (q (w 0x26e27b828b0162 0x52c07880a3164d 0x33fc1be8c469b6f 0xcc532437d86fe) (w 0x7c2f185e50382 0x2dc67a879f105e 0x2f8469082bb14d2 0x2c942208d0d02f2)) (q (w 0xa2c56088b915ea 0x1cf44598b2b19f2 0x1784451479f85e2 0xaec52b8805145a) (w 0x2b8417780b70eca 0x2e5c2e884e9133a 0x13d40bc897f122a 0x165c2cc8a1b0b12)))) (q (q (q (w 0x34e46db85709b73 0x34e65cb85890a0a 0x34de2ef8d371685 0x36de20c842d144a) (w 0x28b42f086731799 0x13dc6db8db506fa 0x2e5c0bc8d391436 0x25fc51c8db9141e)) (q (w 0x165c5b8879f122a 0x356145831301aa 0x201c1a68be119a5 0x33e43b8876d0d66) (w 0x22c45928b2b15a6 0x23e44b289311166 0x369c6d88cd90e7a 0x28cc66c89f08f3f))) (q (q (w 0x36a23cfcda70f3e 0x1e7c6cf8d911b4a 0x299206ac0d51b4e 0x27fa3cfc5e30bca) (w 0x2f365198b718a8e 0x22c04780590bb5 0x14ec50040599716 0x28042a4899c8117)) (q (w 0x2e2e177899c811f 0x3482131c263011d 0x102c5d74d9182f2 0xe6435a876e9b3f) (w 0x21c04286fe9b4b 0x33d43cf882e9b53 0x24d40bc8be10576 0xa2c5958ac1164a))))) (q (q (q (q (w 0x2bd46c888b30a8e 0x1e7e178873d1172 0xdfc3938dab0add 0x1f2c44e86f69b57) (w 0x28b435485e10ce6 0x13d42e884d91b56 0x165c2cc8a1b0b12 0x1d926d8c97f122a)) (q (w 0x11d40a68ae114ae 0x14146d5856f0bae 0x29dc3e54dab8b12 0x2c45f08aa51b6f) (w 0x337c68682bb14d2 0x6f26dcc1790516 0x29dc57a8d010dea 0x6445248db91016))) (q (q (w 0x1ad451285f10c46 0x244c35284c10d5a 0x36e60bc897d1296 0xa2c15d80b71339) (w 0x35041934dbb82f2 0x334c3f7834d01ae 0x1dbc2f286851492 0x228c5f08d011b4a)) (q (w 0x201453b881115a6 0x36e42ce8dbb1016 0x36ac50d859f09ee 0x25fc48a89130b2e) (w 0x36c4507897d1296 0xd36500840b0516 0x2b4c54f83170edd 0x2aac5f88871110e)))) (q (q (q (w 0xd3451686a90bc2 0x28045c5864702f2 0x36bc14582630f3e 0x3682131c0d5179a) (w 0xa2c66b43179b1a 0x35606a82631b4e 0x98e5d78b4f17b9 0xd362d985af1a0d)) (q (w 0xd345cb8db506f9 0x17c431481af035a 0x1a9435689af085a 0xdf21a6c8ef12ba) (w 0x26221bfc37f0b26 0x2c5c39e879f85e6 0xd361a6876d11aa 0x20bc43a850f175d))) (q (q (w 0x2f742f088d511a6 0x14f44d5834d1362 0x26ba1a6c9b30516 0x2f3620c842d1a6e) (w 0x296a66bc84b09bd 0x21c437b8da51766 0x20bc451889911a6 0x26c435485e10ce6)) (q (w 0x13dc5e68db506fa 0x34e44d6859d0b3e 0x165c29e89ab172e 0xa2c1898441069a) (w 0x2494477895d12b6 0x3544db89b3136a 0xd342a389a8869b 0x35821a6c0d5136a)))))) (q (q (q (q (q (w 0xc8c0b9817b024a 0x2cac4098bab0642 0xd0c145873d1166 0x36943b78b090d52) (w 0x32ec1c98b110ee2 0x26d44d9834d134e 0x35606a895b124a 0x28d41a6c733157d)) (q (w 0x2c460bc8c0c86fb 0x5341c5821b14d9 0x243648683e107b6 0xc1451382dd035e) (w 0xe3c35286ad145e 0xc4c3b8876d17ba 0x1ca439289831232 0x260e177899e9233))) (q (q (w 0x20bc30385150576 0x260c532451582f2 0x2f8428a85e30bca 0x235446988751012) (w 0x253c1458abf1232 0xdf40bc89171302 0x27ba1bec0d5069a 0xba466c45159602)) (q (w 0x340437a81c49233 0xaec4058a7715ea 0x279402080b70816 0x1db435689eb1992) (w 0x299617781790e66 0x299446a880900b5 0x24640bc828b05de 0x24643998ccd0a2a)))) (q (q (q (w 0x24644f945158a2a 0x3541be8515146a 0x14561a08c2286fb 0x2c423dbc7b70b49) (w 0x14ec501491990ea 0x2e5e29f899e94cb 0x10b45e6c5491405 0x202c53f8b43144e)) (q (w 0x267c17780b70576 0x284455f8db50832 0xd3451a8179172e 0xe125cbc5970516) (w 0x1d8c0888c0d8452 0x33662c485d50ebe 0x292432b815b1abd 0x154c11d82611146))) (q (q (w 0xc84191876f078a 0x2cac4088ad3104a 0x16742cf88c1100a 0xa2c1898cd91432) (w 0x25e44a387330b2e 0x27bc17483430726 0x292435487c284c3 0x36943b7816f01f2)) (q (w 0x308c15c8cdf0646 0x208c404881315a6 0xba46d08827104a 0x24f44b783930686) (w 0x168c2d0859913d2 0x2dc66640f98516 0x230414581790576 0xe4c6d045538e66))))) (q (q (q (q (w 0x1d7c34982828caf 0x332421a85790ba2 0x3044f5855b0a6e 0x26c06d85df08d6) (w 0x2f843c488a30006 0x2c4441889ed09ee 0x16742cf8a4902f2 0x259449889e913ce)) (q (w 0x20946d2865711f2 0x2cac53b881915a6 0x154c4058805101a 0xc4c66c80f91876) (w 0x98439985970516 0xd0c17483168137 0x260451a89f30726 0xdf45cb809b129e))) (q (q (w 0xae204dc0d50516 0x1ccc61d80f999e2 0xa2c3b888d51012 0xd344d383430726) (w 0xc5e1758ba284c3 0x3e61a1828b01f1 0x292435482651abd 0x36943b7815b078a)) (q (w 0x2b4c45188250642 0x3e44028b2b1022 0x26b42ce859f09ee 0x33641c983431876) (w 0xa2c189834d134e 0x165c399892512b6 0x26c4db89b304c2 0x364c519409b81aa)))) (q (q (q (w 0x230c40c855481ab 0x240c1788b8a81f3 0x283a06ac09b01aa 0x160c3d1415b8b42) (w 0x1d3c1078d970b0a 0x2bd446681bd1802 0xd3c468880b101e 0xbbc4cd426182f2)) (q (w 0xb740c8826106fb 0x27bc1828abf0e52 0x243c1c783990726 0x146415e426192f2) (w 0x20245768c0102f2 0x9843b888d511a6 0x18122a9c34f0516 0x29240bc86811a7a))) (q (q (w 0x360443a83990736 0xa2c1a788c91012 0x230c569876d0d66 0x240c17789211afe) (w 0x1a0438046578aa6 0x1f0e04380850f47 0x35fc465889d0cae 0xd3c2a988c50aa6)) (q (w 0x49411d8a488aa7 0xc84191876f1612 0x2344402881115a6 0x160c2c28ac314d2) (w 0xd3c1458c010e9e 0x1e2c3f98d188caf 0x49411d87b100e2 0x1dbc584816f0162))))))))) (q (q (q (q (q (q (q (q (w 0xae466f83210646 0x20244088ad3155e 0xa2c32b88c91186 0x243c4a3837d069e) (w 0x5be2a9826112f2 0x12d4205884d09bd 0x146c15e423b94d2 0x232443a88090c16)) (q (w 0xa2c0bc86810e9e 0x26c06a816f069e 0x1e7c4bd8d7e81ab 0x26aa0b7c9b51366) (w 0x24344d842618a7a 0x26a420586030bc2 0x26bc31881af0c3a 0x232443a8bf5167a))) (q (q (w 0xb740c886810e9e 0x1d143a487250e52 0x26cc477895d0e96 0xe4c4d3816f060a) (w 0x5be1a78313071e 0x8260a9820903d5 0x1f321beca810571 0x2c406f84f7154a)) (q (w 0x1fcc10482bd1a46 0x1e9c0388a490f8a 0x20441908323024a 0x35fc46488c31012) (w 0x36943b78b090d52 0xd3c1458d890ee2 0x154e49288ed12b6 0x154a32bc2090641)))) (q (q (q (w 0x26c06a89b302de 0x66c13681bc8137 0x66e2d38d3882df 0x154e1ef870d0bb5) (w 0x155a411c27d0e2d 0x177c0b748c589ee 0x20bc3ee87f70bca 0xc40588cf50f12)) (q (w 0x2cac57a8ac10576 0x22cc45c88b1164a 0xbc414581790e7a 0x2d1c0a6855282df) (w 0x5ba2a9c0590eca 0xe4c1cc86f30696 0x176a0b7c2f1100e 0x5e4692434b89da))) (q (q (w 0xdfc50d8a2d09ee 0xbbc4bf89151712 0x1c5a3c4c99d016e 0x20142e788a3173e) (w 0x9f415d84f707be 0x1d5c62381791436 0x2dc3c485530b12 0x25fc48a899d05de)) (q (w 0x1a945778d848aa7 0x165c1eb8717133a 0x13b434b85d10bb6 0x154c1a08ae10b22) (w 0x24544bf8a3913e2 0xe3c04d828b02de 0x16743b6416f8726 0x5e42058ada8aa7))))) (q (q (q (q (w 0xbbc05b863713ca 0xd344f58ccd0e82 0x1ccc1c9828b1666 0x176c1ea87448f13) (w 0x1d2431b8bcc8fbb 0xe4c4f9899f060a 0x5be04d816f0f12 0x15362a68543141d)) (q (w 0x23423c4c4e716f5 0x366c193480785de 0x1fdc3f68a6901f6 0x7040e28d970fea) (w 0x1040bc8bb10d12 0x3534489897d1402 0x2334600874f092a 0x20144078af51022))) (q (q (w 0xbbc1a7828b1016 0x3ee36386228083 0x350a0e0cd3b1339 0x1a242e88cd30b2e) (w 0x15e42c185850ce2 0x13bc600874f189e 0x203c0208ad3119a 0x252c4be89f1100a)) (q (w 0xc4c2a58d851226 0xe4c1cc86f30516 0xd3c04d81c1069e 0x16745a8404182de) (w 0x44009803882df 0xe662f38a668383 0x1a1c344840314bd 0x1c7c14686050c0e)))) (q (q (q (w 0xafc15b80b3015e 0xd64175880910ea 0x69c18381da815f 0x12f40958a488feb) (w 0x17cc2fa8892921b 0x2cf443e86f8927b 0x1ab4340823d0466 0x226c43a8ba890fb)) (q (w 0x29a4486495d9b52 0x1024082887d12ff 0x1d343a7876f0422 0x2b4c55486031692) (w 0x226444b887515da 0x1ab42ef86811136 0x111437b4409806a 0x257435686810812))) (q (q (w 0x110c30144098d5a 0x235446b8875113a 0x177c34084090eda 0x294c0be44098d5a) (w 0x1ea43fb87d704d2 0x1244118810514d2 0x36a437c821102a2 0x2cf45e0874d0e9e)) (q (w 0x227455486031692 0x235c43a8bf515da 0x177c34088d511a6 0x122c26f44438d5a) (w 0x123426f4445897a 0x180c53b88cb0e9a 0x1bdc3d6884b088a 0x4ac2ef86811b52)))))) (q (q (q (q (q (w 0x102401a876f10fa 0x1ab4221876d097a 0x111601a897e8813 0x1d32246c30105b9) (w 0x21d457686030a2e 0x1a04204889b1132 0x84411d44098bbe 0x1d3c6d486f7020a)) (q (w 0x2c94576889b1552 0x21fc5fa80250922 0x10243078b230f36 0x1a042ef86ad0886) (w 0x1794146882e8477 0x110e1af8d508813 0x30423cdc5f119f5 0x5cc52e47f78322))) (q (q (w 0x179414687cc90fb 0x46424d806692bb 0x25fe39385710aee 0xcda52ecdb70c05) (w 0x4d40a74a67876a 0x1dcc4678bde9503 0x2b0e38f82b6919f 0x21d44048aef8c0a)) (q (w 0x17846db8b1096f7 0x2e5e59288989717 0x1aa43018b9f97be 0x5e45bd4ba38bc2) (w 0x32225e0c35905d2 0x313e5f1833d049a 0x55611b815503d1 0x1cf211bc12f0ba5)))) (q (q (q (w 0xcfa66cc6f7159e 0x26e266fc3390436 0x43c19e4cfb82f2 0x34966db88769a33) (w 0x232469bc8750c05 0x34f627785da9a73 0x11726a0c3f10879 0xe0c0334d4389de)) (q (w 0x107c5254d4d8702 0x18dc22f4d51883a 0x18c03086a09abf 0x35860bd8bd08d43) (w 0x230a6c0c7290e89 0x1a0400d4d899146 0x364e2038a5e9b1b 0x366e05c8d97881a))) (q (q (w 0x10da6d0c63d0e8d 0x188c3148dab8c62 0x36c614b88f29b5f 0x17414f83050709) (w 0xf1202ec2c100be 0x5e41338b7b104e 0xb0611d886080bf 0x1d3a6c0c2e71b01)) (q (w 0x23dc15c4db79192 0x50e0a185d291ef 0x21926dcc7290e81 0x3400580090a92) (w 0x36f617387469b77 0xaea160c2c10035 0x21ec688c80f1a22 0x6c0bc86811552))))) (q (q (q (q (w 0x18c431b885f10c2 0x36046dd886f0c7a 0x3400580091b72 0xa246884d818512) (w 0x99c0de4d1185ce 0x19c402e87609b7f 0x5e4688887b10ee 0x18c43a2885f10c2)) (q (w 0x360445387290c7a 0x176004800b001a 0x1d0402e8dbb11fd 0x5e456d405d8e52) (w 0x178c2f2878291ff 0x17602e8db095b7 0x169203fc5b700fd 0x16963d388690a7a))) (q (q (w 0x21a6452854b11d5 0x34005800900ba 0x34462da8a8480bb 0x5e4439c8730e79) (w 0x36c60fe86689b03 0x37060d183a705c5 0x1dfa475c2f311d5 0x37161d28dc38b56)) (q (w 0x3f61e580fd0789 0xcda6e3c365066d 0x16dc3bf4dc986d6 0x206c1b14dcb875e) (w 0xfa423443638f1a 0x206e2a5886487d3 0x34046e6c4910e99 0x1af43d64dcf8d0e)))) (q (q (q (w 0x374e12586229ba3 0x1d226eac6a9153d 0x18c41604dd78c6e 0x2c00486370583) (w 0x1d8c4534dd9801a 0x2c004834106b2 0xe3419c4ddb801a 0x377e31987469bbb)) (q (w 0xf12685c3571a15 0xedc19f4de186b2 0x92c3344de383fa 0x379e25e860e9bcb) (w 0xf126f4c1fd067d 0xd540ba4deb841a 0x37b62be875082eb 0xb4203fc5b500fd))) (q (q (w 0x8c41e24def86e2 0x55c0a882b69be3 0x37c611e8df09be7 0x20726fac5790e99) (w 0xa3c4174df78256 0x37ee57688249bf3 0x31526fec3c50e9e 0x21fa6ffc26706b2)) (q (w 0x1774308833718e6 0x380612881b098e7 0x1762701c0790191 0x4843b84e05829e) (w 0x1354333411f823e 0x18cc3fa41218ade 0xac39a82ce8feb 0x1dc2014c05d0052))))))) (q (q (q (q (q (q (w 0xe5c3d7402b8b32 0x1dfc129807e9c0f 0x1741da877d05ba 0xa3c146878280bb) (w 0x181a03fc8df003a 0x1dba201c4030bc6 0x94c6f24e098d6e 0x8ec00d4de58362)) (q (w 0xd8405982be9c17 0x38362cf87708167 0x124c203807f0f41 0x30a203fc8e5003a) (w 0x38461a18e0f8516 0x384e0a380b5020d 0xaec10a835700fd 0x2cac43b8ac9057e))) (q (q (w 0x357a03fc179164a 0x1a04437891109de 0x202c53b88771556 0x1ccc4538359057e) (w 0x9c006800b0012 0x24460bc85df005a 0x4b606c83910259 0xafa70ac4130a71)) (q (w 0x116a70bc35502f6 0x18c40168027085a 0xb609b80c8804f 0xd6e344835b0e9d) (w 0x36c270cc6d90ef9 0x2aba70dc5f10dba 0x365c28f4d879b0e 0xa341ab8ddb0af2)))) (q (q (q (w 0xafc70b8721051e 0x21ec3cb880f0576 0x239446f801d10f2 0xd643b088a6803b) (w 0x3400580090682 0x71406683cc91bf 0x237c58e801b04ce 0x209400e88770ce2)) (q (w 0x218403f89110fca 0x2dc43788ab004e 0x219447d85490a7e 0x340058009060a) (w 0x174423401d82f2 0x376400d891d1206 0x1d246dd886f0c6e 0x743a28733114e))) (q (q (w 0x76006800b0012 0xc1c6dd8c5d10dd 0x2c004801d11de 0x2c0048869001a) (w 0x3174477401d801a 0x21946dd82ef10de 0xb9c006800b0012 0x7600e88eb122a)) (q (w 0x2c004802910d1 0x9e00e88f3001a 0x9c180881b1149 0x2c004801d11e6) (w 0xeac5a64009801a 0x3606382de8017 0xaea00ec30305c5 0x32ba013c173051a))))) (q (q (q (q (w 0x297a014c303073e 0x1fe0bb805d82e2 0x206e0ca8d1d0c21 0x29240de820f14d1) (w 0x22bc02e486999ca 0x206c434405d9552 0x1762ef807f00ba 0x21a6206840710f9)) (q (w 0x21f62d183970ee9 0x2c1a1bfc00906fd 0xc340c448df8e5e 0x2182472c2cd05a2) (w 0x23ae35286ad11c2 0x23aa477c10f01e5 0x1a9431448eb8012 0x23ee08680f091e7))) (q (q (w 0x1db246fc00911bd 0x43c19d49038b32 0x2453749118232 0x24760048a56922b) (w 0x19a52bc00914d9 0x2454640678012 0x29b60048a7094bf 0x2b82537c0091711)) (q (w 0x245a34a718012 0x2b860048b90951b 0x323a5a3c0091885 0x2434e4b898012) (w 0x2e460048c468d3b 0x32d2054c0090151 0x244704c438012 0xf6004803c91c3)))) (q (q (q (w 0xea583c009160d 0x2403b403b8012 0xe6004803880ef 0x2ef2039c00900e5) (w 0x2403a4bbd8012 0x311e0048cb280eb 0x341a624c0091891 0x245c24c8f8012)) (q (w 0x32be0048cc6970b 0x702659c00919fd 0x246a641c18012 0x26004897e996b) (w 0x2d1a4bfc2650f5d 0x271a050c2cf0142 0x4f40644cc78d4e 0x33fe39782dd05c2))) (q (q (w 0x44009800f10c9 0x294495495992b2 0x2dd63528b74814b 0x2ebe39e8a83175d) (w 0xf2683c5ff1585 0x188c3108427035a 0x23a44ab87a89a3b 0x94011860a9a9b)) (q (w 0xb4c39482c89b77 0x47c11a8a488593 0x1df2169c76f1612 0x1dfa6ecc6e5075a) (w 0x19543e64ddb875e 0x23242ab8555063a 0x2eda32ac8c31032 0x13bc2e84bb78d0e)))))) (q (q (q (q (q (w 0x202456186069c3b 0xe0c3b14ac390ea 0xdd45464383923a 0x1d8270fc7630ebe) (w 0x164c5c88a8d06e6 0x4240794e219c3e 0x33be2808cee9c47 0x3896254811900cd)) (q (w 0x99c39e8acf0df1 0x389e2ff882e959f 0x2b72714c30d0089 0x29ac34e4add8c66) (w 0x29ae2fc865f044e 0x38ae1b6836f00cd 0x2f2716c1ff0cd9 0x380416f4e2f802e))) (q (q (w 0x19cc32c4e0185c2 0x31b61b88c6c9c63 0x117a3a1c3070e85 0xaea719c45d1a82) (w 0x357271ac6070e3e 0x3bc2ba4d5d851a 0x38e61fa84149c6f 0x1d326fdcdfb078d)) (q (w 0x1a045d04e3b8afa 0x38fe33d86049c7b 0x181a720c0ef0679 0x83c1e24e439506) (w 0x391e1fc843c9c8b 0x2d1a724c3f90825 0x3672725c2cf013a 0x15ba6cec3710e6e)))) (q (q (q (w 0x1aa46074e4d88f6 0x12cc26086f69c9f 0x394e05e82d09ca3 0x1dba72ac3490e9d) (w 0x29f272bc3950d86 0xc0c6294a7d8a1a 0x396e05b82be9cb3 0x39765298bc11191)) (q (w 0xcfa72fc50b0e61 0x33041714e6182c6 0x97c4bf4cc185be 0x398e2c2875092ff) (w 0x1bbc3344e6586ba 0x39a614c87309ccf 0x1d7a735c0ff078d 0xfdc2094e6d8d1a))) (q (q (w 0x1aa46548bde9cdf 0x39c634287a09953 0x622739c2f70e79 0x5b41654e7582ba) (w 0x17845d886050682 0xc046674e778cf6 0x141460f4ccf8e6a 0x123614b848c9cf3)) (q (w 0x117273dc3970ee1 0x10526a0cd5f1a82 0x2c3c3b74e7d87e2 0x1dbc11e8c569cff) (w 0xeac5cc4e818d86 0x3a16399875e9d07 0x3a1e2f281510c09 0x2d1a744c0190829))))) (q (q (q (q (w 0x9aa745c01502ba 0x8ce1e383cd0466 0xb72135c30f0e89 0x14145664e8d833e) (w 0x1cdc1b88766959b 0x3a460af81889d1f 0x1d3a571c19115c5 0xd3c47b4e93869e)) (q (w 0x392c00a8e009d2b 0xb7274bc297168e 0x1d8a74cc2fd0756 0x446474e9b86d6) (w 0x2cd602c8b34991f 0x3a764da81a71449 0x238274fc13f05c9 0x16400780130022))) (q (q (w 0xb6051802c9d43 0x1b8c54e8b350c49 0x2df47504a9d80b2 0x3c00988a896fb) (w 0xb82751c0590022 0x3c59a873f0382 0x1ca439286e3153a 0x2a7602c83bb077a)) (q (w 0x44007801310c1 0x17c449e4ea580b2 0x39be2658e6e927b 0x363a694c24b1a51) (w 0xa7c533420b8416 0x363e1818dc094cf 0x31d26e0c5f91c59 0xd44864c758bea)))) (q (q (q (w 0x2ae639a8ab8921b 0x2f22621c72b1885 0x13545b24bc98bce 0x5d6174817496cb) (w 0x38c2708c2e91c21 0x241c6754e2d8bc2 0x36061788d8099d7 0x3392472c73511c9)) (q (w 0xaa404d4ce58066 0x354601a8d508137 0x1fa434c02310d1 0xba402f407f8046) (w 0x1060d9804080bf 0x1b9e373807d0dd1 0x1ba602c810b00cd 0x358248fc2a3123d))) (q (q (w 0x19244a24d618cfe 0x2e8e3398ba2928b 0x10206ac1b301a9 0x2f044d740418552) (w 0xec01c82e49c63 0x32e4008800f1d4f 0x323a754c0590b8a 0x31c2994c8f80b2)) (q (w 0x3ab61298c8e9d57 0xd6434082e91851 0x3abe4f38a0d1356 0x36d4758c13d1521) (w 0x1c9c2d885330ef6 0x1052759cb4d00b2 0x3ad622d845d093e 0x150c00b8a03087a)))))))) (q (q (q (q (q (q (q (w 0x1cfc022899f1256 0x1ca416e82e5060e 0x3ade02c87331422 0x44009800f114d) (w 0x3ab475b4eb980b2 0x1df43bf85b50b6e 0xeec75c4eb79d66 0x3aee39985b50282)) (q (w 0x115275ecaf31181 0x102c5018ebf8c7a 0x384452e89b70802 0xed44f989e10516) (w 0x28bc51a86730756 0x3ae436f86d50992 0x1dec12a83bd1522 0x284427a8eb71d76))) (q (q (w 0x177c39a89cd1d66 0x3ade02c8733144e 0x1baa75dc4291b69 0x1b843be4ec184aa) (w 0x3b1636f877a9d87 0xeec7614ec78b86 0xcfc0b181b09d93 0x7f434e4ecb860e)) (q (w 0x3b3602c87290e4a 0x12aa767c1a305b9 0x2712225c44b089e 0x38f2663c9c9198e) (w 0x177c3014ed18bbe 0x16400781c09da7 0x27145d489be9dab 0x3ac43bd4ed79392)))) (q (q (q (w 0x3c276cc0590efe 0x1a044ee4edb8146 0x3b7e34089ee9dbb 0x15dc2b7810f01e1) (w 0x2692771c7271dc3 0x36243a64ee582f2 0x3ba62168db49dcf 0x1152775c49b08fd)) (q (w 0x106c5914eed8c6e 0xfc421f4eef8816 0xc3c0228d5f08ba 0x18dc2778dd70ba2) (w 0x14ec4df4ef180b2 0x25062f089409de7 0x1cd477ac53f1315 0x3be65b58d769def))) (q (q (w 0x19a44e34efb9caa 0x2bb43a68ba70ce2 0xe3c126877111a6 0x1cd439989cd0e4a) (w 0x26f439f83da9dfb 0x26ec1218af70e26 0xd044e48ecd0cd2 0x37b43388681138e)) (q (w 0x15f4392874d174e 0x3bfe39a8733139a 0xc7406d8aa51dcd 0x3b3433389bb0ce2) (w 0x15f447889290e4a 0x36e39a8733139a 0x26ec3158dd3067d 0x1adc32a89c9138a))))) (q (q (q (q (w 0x292406d89c70d52 0x12ec23080d10246 0x1dc43b685550aae 0x3bfc4618ad31032) (w 0x1ca4392857d1dfa 0x1ccc4e6895f1252 0x295a06dc22d0e6a 0x9141ed83e10222)) (q (w 0x26f418282dd0496 0x26ec39487251aee 0xc7602c87351d9a 0x149a25dc6b71645) (w 0x49e2d18771024e 0x7aa293c20500cd 0x3bdc4e0465582b2 0x35f64df8d7d11e3))) (q (q (w 0x222c43a8dd39b3e 0x270a77ec7350e4a 0x1c9c2bc857d0ade 0x3c0639a8733139a) (w 0x2e9c4658a771ba5 0x3bf454b84611e02 0x1ccc4e687250d52 0x1dec4e74dd38e6a)) (q (w 0x27026e9c7351ba6 0x15f477b89c30b4e 0x3c0e2058e3d1dfb 0x1ccc4e68631137e) (w 0x2732782c7350bc2 0x1cd42f087331e06 0x1cd43928d7d1e07 0x3acc4784d7d9ba6)))) (q (q (q (w 0x8ec4e78dd38e6a 0x1cd439989cd138a 0x3afc4d14d7d9afa 0x11542008e3c9d7f) (w 0x1bb426784c91e02 0x1784392862504a6 0x1b9c3188733139a 0x1cd43248d7d0de6)) (q (w 0x161c29381e89e0f 0xcfc2b787ef021a 0x26ec4e18a49066e 0x56418d85990b42) (w 0x1dbc3b6812708c2 0x22345698a97153e 0x232446588c310ba 0x1ca43938ba71dce))) (q (q (w 0x19ec2f0895f1252 0x1ccc4e68d7d0d4a 0x49e02c873509ea 0x3c0423f84970ba1) (w 0x93c12a81270af2 0x134c21386ed045a 0x3ba44e08f070832 0x19246be86f30dce)) (q (w 0x2a5a093c735139e 0x221c780852788c2 0x102c6cf88711c7a 0x1ccc4e68127137e) (w 0x35f435287350bc2 0x15c409c8960824f 0x15f478089c3099e 0x1ccc4e687270af2)))))) (q (q (q (q (q (w 0x3b0242ec2550e6a 0x100475f4a9d953a 0x315c71e86f9036a 0x132437189c5160a) (w 0x367c4df8a9d09a6 0x232c43a8bf5113a 0x1dfc42e8ba71192 0x19ec2f08649024e)) (q (w 0x1bcc39a8733139a 0x23c2093cd7d0d4a 0x3c0c31289bf085a 0x1b9c3768f0504a6) (w 0x35f409384d51ba6 0x192439a87250de6 0x3bdc2d989c0824f 0x2ba45d3485d8e6a))) (q (q (w 0x1ccc77e89cc953b 0x234c3bb4d7d8e6a 0x2a7277ec82f1d7f 0x1cd439989cd0d4a) (w 0x2582780cd7d0b2e 0x3bdc42e89c10b5e 0x13dc06d485d8e6a 0x3bdc4e085a71386)) (q (w 0x273c2cb8f0110ba 0x15244c540db8e6a 0x34bc781c9bf1e03 0x1cd409389c90e4a) (w 0x3c162058b229a5f 0x1c64388827115c1 0x13bc2e8863700b2 0x271435b8f05137e)))) (q (q (q (w 0x270429884191a5e 0x19ec32487271dee 0x36c4e78733139a 0x34be39a81271392) (w 0x230c4dd8ad3181d 0x2b841148ba7066e 0x174438d89bd0af2 0x1ca431b84ef1de2)) (q (w 0x273c3248733139a 0x1cd409389c901b6 0x14c44e04f0780b2 0x26fc78284190836) (w 0x95436989c51e0e 0x34bc3528249049e 0x1ccc4e6867b0e4e 0x36c39a81271392))) (q (q (w 0x3c1e39a8f009a5f 0x3c266078b6b1ca9 0x1cd4783cf07137d 0x25840988ae49e17) (w 0x1c9c2998db50852 0x36c39a81271392 0x1cd44788f0b1a5e 0x78432d40db9ba6)) (q (w 0x13341268960824f 0x271c39286670cd2 0x23c60a0873501b6 0x2e6206ec09701b9) (w 0xc7442e4b998346 0x230c5698771071e 0x165c06d89c70e9a 0x27346e989cf1afa))))) (q (q (q (q (w 0x1c5a697c7350e66 0x1642e6814d1712 0x270c5768efe9afb 0x270418e85a711a6) (w 0x165c06d89c71dee 0x19c44788dd3139e 0xc7642e87351a5e 0xb7a478c2170501)) (q (w 0x34be394813f0282 0x273c6e9c23b1391 0x1b7437086cd138a 0x3c3644e86f89dff) (w 0x273418e8eff10b9 0x1cd406d89c70e66 0x217614185d0863b 0x273a77acef51381))) (q (q (w 0x3bfe4e2823b1d66 0x270418e8ee91e0d 0x270477f87351dee 0x1cd439989cd1dee) (w 0x3c1e27b89c29dff 0x3aaa787c0c712c1 0x21aa788c727063a 0x3c444b081fb018a)) (q (w 0x14cc39a80db138e 0x2b92788c727063a 0x1c9c2c585710212 0x10a4212868f08fa) (w 0x19a45c4866f1b6a 0x36c4e387250d9a 0x1cd418e8eff1392 0x162c2b840db80b2)))) (q (q (q (w 0x109478880da95cb 0x3c3c18e8db50852 0x3c2c2998db50852 0x36e39a831d0e4e) (w 0x74602c81d10089 0x36c4e0431d9a82 0x2b9206dc7351dee 0x29c43b240e381c6)) (q (w 0x1c4413e84ed1722 0x26fa572c0590e26 0x14f44e04d418a8e 0x3bfe2a5898a9def) (w 0xf7a785c0db1396 0x18ec38d4f0f8b96 0x3c4e3f687a09e23 0x14c278ac6b7138d))) (q (q (w 0x39c19e4f178852 0x4dc76d4f198e52 0x3c6e37287809db7 0x1f421b80170191) (w 0x18d455a4f1d80f2 0x3c7e3198622956b 0x16423a80e300cd 0x132c1fb847c81c7)) (q (w 0x1641c1875e9e43 0x17e412682008707 0x211a791c6670cd6 0x164008800f0026) (w 0x199c1278200908f 0x27446342018cda 0xa8c00a8ab30602 0x32460a08c909e4b))))))) (q (q (q (q (q (q (w 0x2b342b7810f1db5 0x2b3626785050aee 0xb843128eb10c45 0x4c6a54eb180b2) (w 0x24743344d4b80b2 0x17d442f4f2780b2 0x1647154f298be6 0x176425082829c57)) (q (w 0x3ab417244a18baa 0xa340ba4f2b8efa 0x35220bac78714d2 0xb426a4c0590026) (w 0x32d43b08f2d844e 0x178471f4f2f80b2 0x3cc6346866a9c7f 0x4c008803d0c4d))) (q (q (w 0x3cce02c8c8f001e 0x18b4368842b0c4d 0x2aa410a82b69e6b 0x39c0334f3782f6) (w 0x1ca419b833903ee 0x4e44774f3980b2 0x2452477c33d066e 0x16448e491580b2)) (q (w 0x295e02c8a56923b 0x2a42033c05900cd 0x1640234a9180b2 0x11602c8044808f) (w 0x29b252fc05914bd 0x1645374a6d80b2 0x29c602c8a7094df 0x2a325c9c0591725)))) (q (q (q (w 0x1645704a8d80b2 0x2e2602c8b8895c3 0x2e4234ec0590d39 0x1645cd4b9180b2) (w 0x32e602c8cb89737 0x3a009c0590025 0x164008400f80b2 0x2ef602c8bbc8023)) (q (w 0x3122623c059188d 0x1645c24c4980b2 0x32be02c8cae970b 0x702659c0591965) (w 0x16465a41c180b2 0x2602c8008996b 0x387a1bfc05906fd 0x1647104e1f80b2))) (q (q (w 0x38a602c8e289c43 0x29aa712c0591c49 0x1b2c6a5405980b2 0x29ae333866d049e) (w 0x29ac2fb85f910bd 0x1b2c366800e94d7 0x1cf456a8c0e9e77 0x3cf60f9833695ab)) (q (w 0x39126f5c2111bd5 0x2c243624e45842a 0xe7c16e46c58ede 0x2ec433d8a929e7f) (w 0xdcc0334a938bc2 0xd9c0334f4186ea 0x1b943be4f4386d2 0x3d1e393875e9e8b))))) (q (q (q (q (w 0x1c9c0c1838105a1 0x7ec0084f498e5e 0x23042ef8af283f7 0x1d7c34b8cb49e97) (w 0x1e4c4ba4f4d8ec6 0xeec78d47938d6e 0x3d3e39987309e37 0x3d4667f819f0075)) (q (w 0x2a062ed8a810ba1 0x3d4e4cc82f913d9 0x32323a1c63d0e85 0xc1c0224c8d86e6) (w 0xf1459782b69eab 0x142c2868860965f 0xb4c07f8d629eaf 0xf1c5298ba5041e))) (q (q (w 0x209c46488d51bc2 0x11d403340ff86b2 0x83e2b8856f01ce 0xb4e1bc837700cd) (w 0xb821bcc57d0ab5 0x1afc6e84d63834e 0x23434682029ba3 0x244419c8243054a)) (q (w 0x12a41118067021e 0xa9c2c480f29223 0x87419d8337025e 0x24441ef811300ce) (w 0x16b407149118952 0x135c1c4845681c7 0x1cdc5bf4de189c6 0x1b8c3728ed496ff)))) (q (q (q (w 0x3d6e26284369eb3 0x2d1c05e80610311 0x17d42f980389ebb 0x280c5d889fc9ebf) (w 0xa5c17f8ece9ec3 0x3d96022845c9ec7 0xffa7b3c1170179 0x11be23784d7093e)) (q (w 0x22aa786c6751e19 0x3da6009800f0022 0x32aa7b5c111029d 0x6b42fa80110dc6) (w 0x3dbe1338c549edb 0x3dc614b82ff18a5 0x1e92093c127066d 0x1b4c76a4f738faa))) (q (q (w 0x1b6c76a4f758da2 0x3b541704f778dba 0x2cd414b82fd074e 0x142429c4f798752) (w 0x9540084f7b818a 0x18127bec4d50282 0x227a7bfc673173e 0x1c5a7c0c00f0026)) (q (w 0x3ac472c4f83848e 0x3e1e53887649f0b 0xce27c4c2830bb5 0x10cc3144f8b873e) (w 0x31c1d482e49f1b 0x3e4675686249f1f 0x3e4e2a585471321 0xf27acc0c71eb1)))))) (q (q (q (q (q (w 0x14bc1724f958866 0x18d42138a3e9f2f 0xeec1de80129f33 0x3e761a78c849f37) (w 0x14da7cfc6d70ef9 0xef47ac8fa19522 0x237a7d1c77f0ef6 0x1de465c8ea91eda)) (q (w 0x3e8c2e185c50dca 0x7046218ea091bf 0x237c3be83bb1eda 0x237e7d185c30b8a) (w 0xa8c00783bb1e55 0x170c2e288df018a 0x19cc5cf48df9f46 0x35c6654cb99622))) (q (q (w 0x3aa614988a29997 0x25ee176897b14a9 0x3e8e36586cd1da9 0x37be39b82991bdd) (w 0x3e961c086991915 0x3e9e24f84a50bb5 0x16bc7c0c0111f01 0x1aec3084fa98b66)) (q (w 0x142c72646bb832a 0x14f42d38a129c9b 0x3eb6153833e9f57 0x2b4662b8ad10e79) (w 0x3ebe03180650715 0x3ec6513857d1429 0x3ece33985e114b9 0x3ed609e8137067d)))) (q (q (q (w 0x3ede03384751779 0xb827dcc4a90ccd 0x24f44304fbb85ce 0x23ae47586ad0d52) (w 0x17427dec37500cd 0x3f0631f8fbf88a2 0x28d451e8263145d 0x3f162d4856e9f87)) (q (w 0x6420a849f0ba1 0x2d3c3014fc78b52 0x235443a860a9f93 0x3f2e2f08d808c17) (w 0x28ac4d98a331392 0x28142a189a09f9b 0x288c20d89fe8a87 0x150e2a18a129f9f))) (q (q (w 0x12ea7e8c5f50e61 0x288c5158a0d1f9e 0x273a25dc933146e 0x28ec4dc89551b02) (w 0x35145164fd3947a 0x390e721873c9a8b 0x2512541ca831291 0x289451c8e09169e)) (q (w 0x19ec6c04b4f945a 0x28b44a08a389fab 0x271c0bc89b09faf 0x30ac7ecc607128a) (w 0x28bc5e58a269fb7 0x2fd47ed8a031422 0xb2a5e5c8d510ea 0x13d45064fdd85fa))))) (q (q (q (q (w 0x3f862f386109fbf 0x27044e38b61137d 0xa2c5ae4fe3938a 0x3f9608580f096bb) (w 0x427f3c23b13b9 0x5aa7f4c3bd0776 0x3c412685750e5e 0x3fae00a8011166a)) (q (w 0x3fb60a081390ae5 0x641434feb9fd6 0x3fc62d585729fdf 0x28ea7f9c01501e2) (w 0x2b4c45c87710e7a 0x28ea7fac87114ee 0x1dc47d54b4f969e 0x165c303887115a6))) (q (q (w 0xe3c6158b4f1fef 0x2fba7fcc75f02da 0x28dc13386a70692 0x28a44f18a3113ea) (w 0x63a7fdc9b9147a 0x31d47fc863d1662 0x199c7f985750e4e 0x4407882550ae6)) (q (w 0x18c7f58065002a 0x100420a83891fda 0x3f1c7f784490032 0x3fbe06a89ca9fd7) (w 0x3fce12a824d0cd1 0x15ba7fcc54b1319 0x10541c480631aea 0x6400a8feb0e56)))) (q (q (q (w 0x26e473989f49aeb 0x28845d189ea9fd7 0x3faa7fec9af1446 0xb2a541ca3d1506) (w 0xcac2ba4feb85ce 0x283c29f899c9fff 0x28bc3398a34a003 0xec400850039266)) (q (w 0x127c2e88141200b 0x35d47e38019082a 0xedc1dc80109aeb 0x401e0fc816a9f8f) (w 0x3fea804c5ab0add 0xfc4143500b874e 0x127c38b44498892 0x114424f8416a01b))) (q (q (w 0x105c00b88e6a01f 0x252451e5011850e 0x405611d8a32a027 0x1d3a80bca451ca9) (w 0x29cc51a50199266 0xf442ed4a73945e 0x142c2868074a037 0x407e084814ea03b)) (q (w 0xe242ba900f0bb6 0x3f92810d01d00f2 0xe9c8104fe5813e 0x14f451d50219aea) (w 0x239c20a50239426 0x1da473c013001e 0x15bc812c50b0a1a 0x239c7f850278b7e)))))))))) (q (q (q (q (q (q (w 0xb827f8c389204e 0x143401c803b2036 0xe242ba872f0a16 0x40947e2501ba01e) (w 0x3fc41df901b11ce 0x2dfa7f8c3891fda 0x40847f84b7f852e 0x1cf47eb4ff19aea)) (q (w 0x404c3b888d5162e 0x2ab45b04fd79fea 0x284c5148a0510e2 0x3fd65188a372026) (w 0x229480dc53d1ed1 0x142c2829025204f 0x40a61c48a7d0ade 0x18ec7eb82f71a95))) (q (q (w 0x3c7518d49050e 0x40a42cb85a90026 0xb9c5d750298802 0xec449801b05c2) (w 0x142c815c039114a 0x40b614f8a7d0ade 0x3c44982630035 0x165c2d48f810026)) (q (w 0x10041cf9029205a 0xed41c48fed071e 0x1c5c1cf8280a053 0x4c032856f09aa) (w 0x18e414384170a16 0xe247f6900f0c6e 0x35d47f890212052 0x229c160889ea05b)))) (q (q (q (w 0x15bc28582c1850e 0x3802817c38914fa 0x1cc4077873f0072 0x227a818c29f0aea) (w 0x14347ab88a71c16 0x18c431e85fb2062 0x4a7abc389050e 0x3fb47ab90338b52)) (q (w 0xed4814902f0712 0x40a6007801a9eaf 0x3fc46ba902d1ead 0x1c9c7ff4f57a042) (w 0x3fc47ab875f0eca 0x2ebc4ee4f578712 0x17a7ffc9db13be 0x1adc513405f86b2))) (q (q (w 0x322816ca2f2043 0x1adc4f5502f8146 0x40de1838744a06b 0x40e6062842f0079) (w 0x16e4009800f160d 0x268440389b8a077 0x3c544e2480793c6 0x3b9677289ba9e2b)) (q (w 0x1da81ec297059d 0x27aa81fcc2707e6 0x3822820c9ed1c12 0xa2c27a85e7197e) (w 0x28b45078a251396 0xa2c5f44cbf93be 0x27ac5b089ee97d3 0x28da821c9e713ca))))) (q (q (q (q (w 0x2f22822ca310cea 0x382420d904797ee 0x275404d89c0a093 0x272c1458322a097) (w 0x3e744e7504d93be 0x27327ceca31146e 0x28f4827c9b701aa 0x1ab44ee505193c2)) (q (w 0x40e464d505393b2 0x34c44e750398a66 0x413e82789e09a63 0x277c51d8fef1369) (w 0x41563768ea09fdf 0x28f282bc5a92035 0x38da7cec9e31f3a 0x3c2668e378a1a))) (q (q (w 0x29f481f856ea0b3 0x229429e88aaa07f 0x41765fb8e08a0b7 0x7c612a81f11e45) (w 0x28ec51c90151449 0x35242dd90569e47 0x141481d5015801e 0x1cac19a866ca077)) (q (w 0x1d282fc56f0ae6 0x15d2830c2551486 0x199c335872b066a 0x18dc31886eea0c7) (w 0x41942d3905aa0cb 0x1354009828700ee 0x417c83090630ef2 0x35d41c48fed1c6e)))) (q (q (q (w 0x3c26bacff11eae 0x29ca7abc10f0272 0x3fb65928aed0e9a 0x3d5c28585ab0aed) (w 0x3d5c2bb4ff1802e 0x35d421f850b002e 0x14f451c4f578712 0x30ac5d050619422)) (q (w 0x282a833d0031743 0x353c81150698a7a 0x169c38b90030e9a 0x9542cb8579071e) (w 0x6dc7fb4d4f848e 0x289c4db87931fae 0x3f0c2f0862d0c76 0x353c5178a3d1472))) (q (q (w 0x289a6a7c597071e 0x419c51a8a7316de 0x18f4318900b1856 0x15e41c78d4f0c6e) (w 0x3d5c0a090330b2e 0x403c1c484011fe2 0x35d42528417087e 0x28ca5b7cd750b12)) (q (w 0x15da7e1ca391c7a 0x4e603d8139184e 0x30aa7f6d0031fd9 0x3e0a7f8c5dd0c52) (w 0xd244de4f8384aa 0x2d940094ff7869e 0x129421f8e390032 0x3d5c2af81f10282)))))) (q (w 0x4a5b2cb6f1aea 0x14f44c94b6f89aa 0x5ac03a4f578a96 0x419e1e885d8a017) (w 0x28d2835c2550ef5 0x280c5088a2716c2 0xb61945e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,9039904515644164767898),(5,17114521793),(6,968378385838784671),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,869299193029902486),(15,145140366901257),(19,1387139475112747028),(20,127006546550953),(21,1720444882751512638),(22,14362566807),(23,106663500726279),(24,1333096279584350215),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,9150157052351189786665),(33,1121523314097201315),(34,1376393),(35,1638537),(43,15089778950057228369924),(44,4807512969243795248667651682418851),(45,11363446580124630417433),(46,2194800032385321308686015562851482927395126465505192361988),(47,37783101313542318113333289),(51,13691617436),(56,14942214005766452543494),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,188186834760201105790816354310),(68,195728975347780),(69,136352864600151),(70,1080961229026328744),(71,16644636792),(77,1080956278068961333),(80,9002961468658854281380),(82,122609909522583),(83,1099006967375159443),(84,1139544862318100641),(87,69953158760140547006117112957791944708),(89,93091900048575592447320089),(93,10182836931263069331474),(94,10470203538),(95,12080873621),(100,117658348609682),(106,8855247873136459685929),(109,16712114228),(110,10404224894390134603803),(113,8670956118424228823199),(124,14056842373115293614154),(125,8892389116999288766630),(126,11806208975238511067165),(127,69787045954232404243156014271750520836),(131,130869614444426742494085140),(143,210015244001311),(144,584378731273521082861757259978),(147,7342702750563246543845719276347490),(150,1072084487135500449676905406486),(156,70730351788228314098294943),(161,122060556337185),(164,1297054836638056472),(167,105563922088092),(170,1342104577746755623),(173,9150548900707237093455),(178,855787295844130979),(183,1720444883556851791),(186,4382515672016318803437522207894360869488869380),(190,10773132750418941878306),(195,98967523492005),(196,94569275629730),(197,98967322140834),(198,98967590576290),(199,98967590600869),(204,1324083581899038754),(205,1139531116677963962),(216,1035923583082487970),(224,927837191354376338),(232,12416589961),(243,470968576149796767899684002923542193684484),(248,8707921659766834151599),(253,1058459173606678686),(256,71335294344902343740719266),(259,1342104578082299938),(260,1342130966160039973),(261,1342132618984276011),(263,71032583247640519694049452),(279,1080969475564863656),(281,6491123774564741343056225133461536),(283,999920077515251867),(285,69827377897575),(304,117659019452456),(305,572019282264440900),(308,11215908654132681343016),(309,136905573802153),(310,11216124835161333678124),(320,864788446912544936),(321,1080978823360118984),(322,1080969475564880040),(323,13423386818),(330,14499402079304820211730),(352,5152356036371811876954225788600466),(356,846777897163456660),(361,112163139592373),(395,11363487116369768890393),(398,41377110003993685955890780302894112945),(421,132505916776608),(422,16980582593),(429,208915598417965),(433,1541621604640814286542195166150660),(444,12765709898993713627162),(446,13909115278344526905364),(447,139104597401793),(449,1139544861915709621),(451,1135012671898730676),(452,1663173),(460,1612350796187099174),(500,12175256455500821782597),(503,128451984265228652957433923),(513,195717969240100),(516,229253677752355),(520,112163609419970),(521,1035941177416278210),(522,13691822274),(523,13691846853),(528,12027664488512367419458),(539,963883583378350274),(540,1035945575865450695),(541,1035945575462789314),(542,1035945575865442498),(543,14832672962),(545,208915598319661),(546,1927017100693637863179502787624964),(548,15637995717),(549,71334740848004541286244489),(567,589327771199949475862355165379),(582,136901949825190),(592,1080985970185666720),(602,210015244394575),(605,5152326321277028183824546329919556),(622,13577312605488443662409),(623,1513254010252525640),(632,1121502422638174372),(650,11364045562174008369188),(659,1630414673927848043),(673,139652339662974),(678,136353803739161),(681,1720444884026613839),(722,299610204816043113297922359302),(758,231454378844210),(773,210563725033508),(810,10994736877532027912235),(811,6369414459848860486064506487029797),(827,134155586986131),(845,138554573168874),(846,71939757254703061325463722),(848,138554371817629),(861,13208350698567593484329),(866,63473212942080005790860637184259653638),(883,1144046262788374758),(884,112161730027669),(913,237501088940082),(929,136905573867689),(953,14093884489946221781051),(961,14351864145614343290884),(962,117570471166459236979884036),(963,14499438098204019703812),(964,132505916858575),(965,14647012050793696116740),(966,14794631044877875544068),(967,15089787958356128956422),(968,4612194985665668808784),(969,572015983461122086),(970,230905965559902),(971,3514709),(972,3547457),(973,1085496718383702214),(975,756671261677363240),(976,14315015698961427202052),(977,1657393389933035568),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,126940605530679197676290068),(982,14351918195407746891782),(983,1582216129875072045039775274549252),(984,14610172612439680614406),(985,129660762420795607546544150),(986,14646976031894496624658),(987,235235811468354868127023104006),(988,14351828126715143798802),(989,3252501),(990,3449113),(991,3514649),(992,3186971),(993,202318529044497),(995,127243058445614023782727747),(996,126034132625999394608021571),(997,233103042428978),(998,231453774987314),(1002,3252517),(1004,3350821),(1005,3186983),(1006,9187577547976674386109),(1007,3252519),(1009,3350823),(1011,3449129),(1012,19932323896),(1013,3547433),(1014,3186987),(1015,3219755),(1018,1121523312151003272),(1019,101167015649319),(1022,3350833),(1023,235302065684530),(1024,3514715),(1025,3547451),(1027,93096659894077789028982837),(1028,3449141),(1031,3547445),(1032,3383611),(1033,3416379),(1036,3383643),(1037,886454532439454422123831173156),(1038,193137991266184144307630505990),(1040,106663500726277),(1041,8892402629995650359469),(1045,70730351788226115544768659),(1046,3416411),(1047,229254751731762),(1048,3219787),(1049,3318087),(1050,3187015),(1052,3252551),(1053,3318091),(1055,3514697),(1056,3187019),(1057,106663500726289),(1059,927843789497942074),(1065,272377942098592433878585532469),(1066,3416405),(1067,3449173),(1069,99517145071766),(1070,8855437075457966178504),(1071,873790697559441448),(1072,1035934577795940454),(1074,106663500726296),(1076,20855925909872747059740678),(1077,873797294629208116),(1078,12080996517),(1079,900826588974825544),(1081,544994935116857380),(1082,3449189),(1083,1603340847884443689),(1086,14093884489945752018975),(1088,197370860912702),(1089,4685968447310783823923),(1091,3383659),(1092,3416427),(1094,3481963),(1097,1053948976305422442),(1098,196271215050844),(1102,3481969),(1103,1144020968852832382),(1105,227055728476210),(1106,1116999371088609400),(1107,1135013769598091388),(1108,873803891698974784),(1109,963876983758012502),(1110,139101174456474),(1111,1603340847884378153),(1114,207266331328604),(1115,1071985919098699949),(1119,71032730817084561135534275),(1120,1387144423317872681),(1122,1558297154291458074),(1123,73751264213560905136619668),(1127,314470926191660839755829436457),(1128,11363757331797856657449),(1134,76171182144862937689981130),(1135,17114652887),(1136,8781690634857503539346),(1137,113262516985861),(1138,75262569062031781549850772),(1139,7600945869761186873499),(1141,7158066364011812626543),(1143,66801195160903945496641682),(1144,864788446912536744),(1145,1040455772025438319),(1147,37782916629923850497703956),(1149,851282594758877330),(1151,31132348864501445294366740),(1153,1720444884026613847),(1156,8781713157805590323373),(1158,14462675234789779685392),(1160,626469296887544765651485155496),(1162,1139541013624758459),(1164,1896077572711030825),(1166,139104127639708),(1167,118210252177555),(1169,9002956967258451517603),(1171,1071984270166769859),(1173,122609909031058),(1175,1099007515789009059),(1177,131957099831405),(1179,195720318378052),(1181,107603031895715890569510980),(1182,127008827916394),(1184,195721459228740),(1186,1603407919570575428),(1188,13135225823437870047300),(1190,1004404981955256466),(1192,109411956125732189210689610),(1194,1144042956669296749),(1196,113261375897624),(1198,231452701007907),(1200,927840490963058740),(1204,4612194985665668710460),(1206,104466222637226),(1208,1071985917487964323),(1210,1612358492768493606),(1213,563016481458626613),(1215,18776927656597554358921924727409786884),(1217,1134975279643926569),(1219,563016480049299512),(1311,1044962120431984809),(1312,8560329705973257412771),(1313,1071986469458452675),(1314,3121509),(1315,1040435979473985686),(1316,14462598659850004201478),(1317,1582191371073917402547305542893572),(1318,68312389428000567644946627),(1319,9039890998249018392771),(1320,1040453574143393993),(1321,1711436585125814325),(1322,1711436585461358645),(1323,8781708649255677542556),(1324,34156213174254881468973126),(1325,200569863221943473470368251910),(1326,486442641329258546),(1327,130305752391836),(1328,12629004730225485405573400152579817476),(1329,1062978719374139562),(1330,138551887888471),(1331,140200350539946),(1332,14499483139698522718212),(1333,596758434229790089760484769832),(1334,139103053766828),(1335,1139544862318354625),(1336,139101912703165),(1337,107603696185707707914534980),(1338,1099007517198532786),(1339,3481957),(1340,486447589735604274),(1341,7121289991998116454554),(1342,999920078253678739),(1343,3481959),(1344,120960239272092),(1345,628949710917549911278720327748),(1346,140203907596495),(1347,139104597156043),(1348,1103486374928408746),(1349,8744747603266966757530),(1350,139104396091548),(1351,1630363545428901930),(1352,131404995747998),(1353,563010433741979690),(1354,4612181473215237333045),(1355,1630371791967707210),(1356,1121520566123536562),(1357,1085496718316355754),(1358,4686036005155968368732),(1359,1630365194897940522),(1360,563016481123303480),(1361,1085495069048692899),(1362,1769969080590188548),(1363,17114579103),(1364,195720318345252),(1365,195719647010852),(1366,3383655),(1367,11363757331797856657444),(1368,9187518998432269516950),(1369,136901345722518),(1370,8523413693780588830886),(1371,118211459940511),(1372,136904768495797),(1373,4685981958111276711986),(1374,229254751617060),(1375,16712106177),(1376,1387139475112869893),(1377,15532464787827211018276),(1378,136905574121665),(1379,3088681),(1380,195719982514212),(1381,207264854605860),(1382,631421661544606689548570247354),(1383,36574175502958527894716457),(1384,544996034964029478),(1385,3383679),(1386,4686017990754640027704),(1387,2924853),(1388,169881123717156),(1389,1751954682080706564),(1390,136904701288617),(1391,4464364296557258113044),(1392,130307833176236),(1393,1044962122310475815),(1394,9335137999664952705217),(1395,140200686035094),(1396,209465488818270),(1397,1121530461123182597),(1398,3416445),(1399,107605761626473150496022564),(1400,1121530463137570985),(1401,169881123831858),(1402,3481897),(1403,1711436584052072507),(1404,1085498367919382704),(1405,1724940787072729136),(1406,106115422945430),(1407,1139515171880214682),(1408,4685896368825286697001),(1409,1720444884227965007),(1410,1603350194404778020),(1411,968389381626019986),(1412,210015244378174),(1413,134705074331798),(1414,136902688022697),(1415,210564866080828),(1416,1603343596931948585),(1417,572023680512016440),(1418,4686017981958547005481),(1419,3449209),(1420,16712007891),(1421,1040453574143320214),(1422,136905574195401),(1423,1720444884228038718),(1424,127558852591779),(1425,495455339551440964),(1426,3416421),(1427,14698602646),(1428,572023680512278584),(1429,3416373),(1430,16711688373),(1431,160950945671164982053787009060),(1432,2039989),(1433,136905574195431),(1434,113262516822174),(1435,8781695141208057897161),(1436,140203236507855),(1437,1071984270166999209),(1438,1612358493171146790),(1439,196819494158374),(1440,196819964190790),(1441,1612358493171146822),(1442,3121461),(1443,9002839869819446395026),(1444,23891599365),(1445,37782326334113491792052260),(1446,17114521790),(1447,628949711434247930611394707518),(1448,1720444883556876367),(1449,139102986444981),(1450,8080529691030267969683),(1451,208915598811228),(1452,23892639749),(1453,71939794188723605458084010),(1454,11585118262331840045082),(1455,208915598811196),(1456,886441239310459122617369034876),(1457,8707854108522142318788),(1458,8707912661913830940858),(1459,136904768422069),(1460,140203907703006),(1461,3137917),(1462,210564866211932),(1463,1076482919575699614),(1464,131954818097264),(1465,118211393167510),(1466,1040455772024987687),(1467,1085497268139327663),(1468,210022760964190),(1469,15532644931812305838116),(1470,71939646596776409353797790),(1471,1139516820946329748),(1472,17114579137),(1473,1085495067438309552),(1474,1139544861982810305),(1475,1139544860841746589),(1476,132507057873052),(1477,4169446090902021226537),(1478,8892375605649106927791),(1479,127006345027734),(1480,16980353196),(1481,140202632339649),(1482,9335151499466705035458),(1483,3023205),(1484,869299193633956009),(1485,131404995748027),(1486,8560329682882036834440),(1487,13171484235866900537385),(1488,8634112123137090617412),(1489,4685981960308554997801),(1490,1711436584052072501),(1491,208915598762076),(1492,1603350194404778057),(1493,11363739320698083385380),(1494,1711436585058705461),(1495,544997684500004920),(1496,208915598762044),(1497,23891632205),(1498,1711436585058926652),(1499,1603350193397932105),(1500,1612420065151172646),(1501,869298094323663008),(1502,8892402629447102578844),(1503,1121530460251791524),(1504,15532721519394854182953),(1505,196271215042620),(1506,231454446207012),(1507,563009333626634276),(1508,1612358492768493638),(1509,521354461551398315233359380390423223353412),(1510,138551887888409),(1511,4685968450061442203684),(1512,195720318378020),(1513,139104597270716),(1514,1720444882482872351),(1515,1071983720075411619),(1516,1121494175092883606),(1517,8080624266071344644251),(1518,1720444884228071518),(1519,13577312605488510672937),(1520,1603343594918682665),(1521,855787295844245658),(1522,1603338096756564009),(1523,128658297348243),(1524,11584848046354197815322),(1525,1071986469458731210),(1526,107605761581434954997710884),(1527,563012083210747952),(1528,29621376075439943899824169),(1529,3121511),(1530,3449191),(1531,3137895),(1532,563016481458847800),(1533,1053937981860438183),(1534,136905574195369),(1535,206716306726965),(1536,1711436584052023349),(1537,1121502422839460000),(1538,230905831194684),(1539,1603350194404778052),(1540,1711436585461702748),(1541,1085497266528452719),(1542,8744621485983115149468),(1543,1720444884026400827),(1544,101167016493119),(1545,140203907670238),(1546,210019539738734),(1547,837767947586076827),(1548,71032767638504118662086810),(1549,1657393389933281360),(1550,196828621234246),(1551,134155586912443),(1552,13577312604387119996969),(1553,11363464597822077575204),(1554,13577312604387119996973),(1555,128656686538949),(1556,32644797429120939409686569),(1557,15705358435),(1558,70730351792736862132076698),(1559,8191322758108935610527),(1560,140202162503839),(1561,9408924972659376513193),(1562,140203907539151),(1563,140203907309743),(1564,999917328870662303),(1565,16712106041),(1566,134155586912307),(1567,16980582632),(1568,8633941019887496151101),(1569,1022435323785953426),(1570,923343489412317364),(1571,71939757254703061325463715),(1572,72846562340430663319314588),(1573,792320012706673068035182886953),(1574,131957302050973),(1575,586854307718535750471763902618),(1576,136904768422067),(1577,1040435979876712617),(1578,4612194985665668546608),(1579,196819964190758),(1580,1044945627757215825),(1581,1085498365570457769),(1582,136902688047273),(1583,905331286368460871),(1584,7010609527555859161245),(1585,1099002568590942386),(1586,999917328870744259),(1587,118211594469471),(1588,869299194036617277),(1589,122060489285782),(1590,1139515171880214698),(1591,8670825501939333480611),(1592,1720444883825385566),(1593,37720698501265059875187144618802995238),(1594,1071983718196175011),(1595,1139547610761666747),(1596,8670825501939333480623),(1597,869299194305052829),(1598,136904701313193),(1599,136905372475561),(1600,1085498367650930864),(1601,136904768495785),(1602,1711436585461702716),(1603,11363613216609780801565),(1604,1067481766225600674),(1605,139104060145845),(1606,9335110951675620638893),(1607,113261375971486),(1608,1004406083547447455),(1609,7121298999747529646235),(1610,71637525772793750729613466),(1611,1860056472676556894),(1612,8560329699926614810820),(1613,122060489285830),(1614,71939757236704607144108230),(1615,1062978720179642575),(1616,1103503969262198986),(1617,1085497268139319472),(1618,1085495068512084144),(1619,1139544862318485692),(1620,38387564223372722646269993),(1621,8781690634858913194150),(1622,9298082356639026282652),(1623,1139544861915701441),(1624,8818561578617231671459),(1625,1139544861915447452),(1626,139101912670389),(1627,1044957722989633672),(1628,4169459615445604016169),(1629,864790095776915513),(1630,76473561119662243826942147),(1631,5030617007165130495180791603986494),(1632,8486358059002342211734),(1633,1878054926186668085),(1634,1855518784564404265),(1635,8855491124149307170868),(1636,136905574113481),(1637,15121510078609214046209153087049875460),(1638,136905572745240),(1639,136905372786869),(1640,206716306628649),(1641,21103076649220553042591711637287256068),(1642,3969705527226055608408041352943449498923876356),(1643,1747441190875791432),(1644,4464621033075992297528),(1645,12212086874558538317828),(1646,13577312605486631624745),(1647,855786745484386458),(1648,96718234826099057001693225),(1649,4686017989107923009592),(1650,2089281327771039405301756061679620),(1651,1878054926790713394),(1652,16107118704),(1653,569483248557709473859642834972),(1654,1693459025088544889),(1655,14647124667723489001476),(1656,92362533830677),(1657,1751945887061426180),(1658,195718640074773),(1659,107605761513880960587153444),(1660,11363739317399145783337),(1661,1144006672784990245),(1662,128657827389637),(1663,963886331083407506),(1664,1603340845535633449),(1665,13355938164155175510058),(1666,1630363545428926506),(1667,11363685296194319745077),(1668,8228117156068765073567),(1669,11363487114170745634845),(1670,1387141124581662749),(1671,231453775028274),(1672,17114734799),(1673,8855491103255029473344),(1674,8486367034861421453376),(1675,195720318099492),(1676,8154307660125851435165),(1677,11585406543835483824178),(1678,8781695141208057782418),(1679,136355146301539),(1680,1333096278779002897),(1681,1387141124380196893),(1682,32644797600272018900926505),(1683,139652339056723),(1684,102266125508775),(1685,1769960285570908164),(1686,1612349146650714147),(1687,134705141186719),(1688,9372026982009962094644),(1689,8855473082259450224692),(1690,31132533349958230368206889),(1691,231454446207044),(1692,209464213651524),(1693,544968544220520489),(1694,132505916743840),(1695,136905372786872),(1696,109963243364404),(1697,1085495067035615368),(1698,9150639029325103300719),(1699,196271215050812),(1700,9150512897751291936888),(1701,7600842277073078861864),(1702,1823999633479925784),(1703,190088386348010894484330378955639822104797322895810628),(1704,2089303612203088261587729672962052),(1705,208915598368813),(1706,1603350193733214249),(1707,1878059875398467634),(1708,114859537981652103437107245),(1709,1071986469458690091),(1710,11363446580124026429460),(1711,9187564030580252770440),(1712,195720250826797),(1713,1040432680939102358),(1714,104465954103459),(1715,1071983720075411631),(1716,193132549993065123368197554182),(1717,990912328639266975),(1718,1099007515788984483),(1719,134156190892195),(1720,1053954476615459010),(1721,128106796474565),(1722,8707912662465063198911),(1723,1720444882952659003),(1724,1053947873505157184),(1725,14462634706242028232770),(1726,72846562340429014454632609),(1727,1711436585461309493),(1728,544994935116832809),(1729,14056689230934203318292),(1730,11363464594523139940377),(1731,4612100382032457539620),(1732,209463542431794),(1733,109964048670784),(1734,8855310942778535420013),(1735,106114617516182),(1736,1333096279584350225),(1737,1541633978902386855166546592972804),(1738,13624737989),(1739,170849024859902946555495235588),(1740,6166585413865649138679527527186440),(1741,1399617497595567998504921670402052),(1742,1139531664554631277),(1743,195720653922377),(1744,1121530461124231337),(1745,16644964464),(1746,1720444884227678255),(1747,1116998264529788969),(1748,202317723713553),(1749,75264229494198190269325506),(1750,138551887888505),(1751,616566079173800140566827647142),(1752,8781713157805590405295),(1753,1720444884228071486),(1754,134705074331846),(1755,230905831325756),(1756,16712007859),(1757,23891640325),(1758,136905574121529),(1759,89464679908407982143356964),(1760,1062978718233223331),(1761,17114554558),(1762,140202430963899),(1763,7121298999197572677802),(1764,9334921800491271078058),(1765,17114341535),(1766,1711436585125912645),(1767,14021128846211247677481),(1768,117572721930475793989894150),(1769,8855247873140889280564),(1770,1630372891680661546),(1771,136905372541112),(1772,140203236270255),(1773,140202632290463),(1774,5111642646526182857584522764189850),(1775,1121530463137497257),(1776,8781650092015966797960),(1777,9408897926320587399322),(1778,71335294362929935181734050),(1779,13208364209366475989071),(1780,8670825501388973662362),(1781,11806208975238511042597),(1782,208915598630972),(1783,1139513522209980564),(1784,11806208974138999431207),(1785,11363464596172608692259),(1786,208922041360492),(1787,235232183879171737600011665414),(1788,1878054926186618899),(1789,14056711752231344865312),(1790,37782916652445147639250992),(1791,37783101322573157069398057),(1792,8486331034105640403094),(1793,117659489460370),(1794,999913479371735196),(1795,172876403910419723494068121908872589918212),(1796,1720444883825385534),(1797,72542707243241762295095399),(1798,1720444882751307807),(1799,32644797429122588878479401),(1800,3984960626420970070057),(1801,130869614466960133793726489),(1802,569519521387309359252769357974),(1803,11363487114170745593876),(1804,140203505017022),(1805,1062978720179380399),(1806,132506051117257),(1807,1139544862318362811),(1808,139104597450939),(1809,981873240057274514),(1810,130306960498860),(1811,1878060973500547109),(1812,136901614280841),(1813,112162871140533),(1814,1630365194897940554),(1815,13087506581),(1816,1042415032511587050742912393269),(1817,70126184003807081819349128),(1818,107605761446326966176481300),(1819,990912328102273171),(1820,15235383493),(1821,208915598770267),(1822,563012082405703748),(1823,195721459228708),(1824,8080520683831013228691),(1825,544989435545452580),(1826,11806407135271785529389),(1827,1035952723227951303),(1828,1035952722691031239),(1829,9002839869819446395031),(1830,1058467972988494019),(1831,14093884491596361637947),(1832,1657386792527847503),(1833,73751411787513494544547986),(1834,1711436585125814331),(1835,1720444883556638767),(1836,1040437629546807465),(1837,11363464596172608667673),(1838,563009331411722281),(1839,1099002568590778546),(1840,7010605019007691284634),(1841,208915598376989),(1842,208915598417949),(1843,5152326321881675633144491138203818),(1844,1099002567986733237),(1845,96717496956336108619628573),(1846,1139544862318485724),(1847,126457461932231),(1848,117269973957713831009583108),(1849,206716306726953),(1850,94569275646117),(1851,940942033257674580739329335403),(1852,1099002568590942395),(1853,1720444882952658975),(1854,13691838661),(1855,4686036005154961473596),(1856,1720571878760570927),(1857,1148524019798319270),(1858,139104932954332),(1859,195720317820963),(1860,13691822243),(1861,9002839869819446419619),(1862,855785096216912035),(1863,1139540462862295221),(1864,94569476980901),(1865,1711436585125765173),(1866,37782916625420250870333460),(1867,9003047037051774238884),(1868,1148524019999719590),(1869,1139544860908855483),(1870,1116984524862701608),(1871,1004407182454997151),(1872,8781690634858308944030),(1873,927847088032825408),(1874,1035941175671111782),(1875,873802793261219986),(1876,1860040527677186067),(1877,122060220809375),(1878,131405465313438),(1879,4868308201247853055022547970990130),(1880,70126220951329077441478822),(1881,17114767575),(1882,1044945627757691016),(1883,1148554810620690556),(1884,1135020367473262716),(1885,1103503968926556361),(1886,29621708139352918076047401),(1887,1873567271357235262),(1888,8855513644349823500479),(1889,140203504681135),(1890,140203504943311),(1891,140203504885967),(1892,17114685615),(1893,5050889501158213557731571614933146),(1894,9039976582034362949807),(1895,855785096216961193),(1896,563012082741248068),(1897,195720318345284),(1898,113261375897751),(1899,107603253418795254672236596),(1900,140202632339607),(1901,102265051635863),(1902,1080966173539803194),(1903,1080969472074686528),(1904,67103463608383188885553298),(1905,74054897792164145543757970),(1906,837768498012176421),(1907,4612172461069388365874),(1908,1103508917198708937),(1909,1053963822665654466),(1910,9187564030580252786884),(1911,495455339551580233),(1912,1121528813266215105),(1913,109963243085876),(1914,14362771508),(1915,117659824758836),(1916,1715941283325288507),(1917,4686036004055584088123),(1918,38387453497865138430525490),(1919,12080586804),(1920,12080193588),(1921,13423247412),(1922,495455339551465542),(1923,119858847703092),(1924,4686036005156035239995),(1925,16443146292),(1926,15680295474736330006576),(1927,8228243258507733205168),(1928,8892393607402762928297),(1929,11031495253841127014404),(1930,8634112153374935605300),(1931,999917328870793417),(1932,9039890987802718191773),(1933,140203236507823),(1934,963880284776161431),(1935,9187550532427431878822),(1936,119860459299015),(1937,9372081032906099441784),(1938,9187577526533513068691),(1939,9335124487216131555484),(1940,1040456319767822376),(1941,9408767323580660957334),(1942,73753219599959565679304852),(1943,76473561020567107294044308),(1944,9335137999664885350570),(1945,8781695141206715383966),(1946,1085494517682479270),(1947,107605761603952953134563373),(1948,74055377407511161772409019),(1949,1085498917607686291),(1950,7010609527555859259555),(1951,869297544769192102),(1952,139101912670395),(1953,112163139592379),(1954,140203236245679),(1955,139104060408019),(1956,9335002860335821774996),(1957,31132865413871204544430121),(1958,1139544862318362805),(1959,1139547610090717362),(1960,7896156829734040576146),(1961,1053947874042003513),(1962,16711622793),(1963,1753209),(1964,1148549312122904727),(1965,963885232645791938),(1966,604170356437490934879188328594),(1967,127008827957394),(1968,14020660531781639405628),(1969,104465752776873),(1970,1044949476249747624),(1971,14832279698),(1972,963883581633183830),(1973,105565801160862),(1974,9408879927314972172446),(1975,37783101322573157069455401),(1976,127006345175209),(1977,10810134324956612395012),(1978,1085498917339250839),(1979,1076489519061254295),(1980,113262651236533),(1981,122060220711059),(1982,131406606360739),(1983,34156213169748530847621156),(1984,1144027566728003710),(1985,1085497266528575663),(1986,574474002033296809599849275558),(1987,1139540462862434497),(1988,8855428060561995792544),(1989,869298094726332570),(1990,8781690634858913095846),(1991,968380034703474847),(1992,72241878051680066983215262),(1993,1638521),(1994,1040449724778561682),(1995,8228216240208503783590),(1996,1040442027928871081),(1997,140201558565055),(1998,940911205944674543591455359102),(1999,140203907334319),(2000,8818543584560760995990),(2001,1085498917607686295),(2002,139104395632813),(2003,13758931104),(2004,1144036915328434302),(2005,1144036915596476537),(2006,855786744947359891),(2007,1135019818724311220),(2008,1135033564565127261),(2009,508965587268436018),(2010,842270998262964375),(2011,72846562340430665466871964),(2012,8781708649257825312970),(2013,97867676172345),(2014,1139522868595876012),(2015,1049460773733605573),(2016,74962256302727561331048645),(2017,76171477301712085788098628),(2018,990912328639307978),(2019,1148531167496462499),(2020,210563725279300),(2021,544994935720812585),(2022,74962256307203669542961260),(2023,8855473093253559672903),(2024,1099005316765728931),(2025,628949711434247903126825713762),(2026,4612231012812748922921),(2027,628949711434247855841114308664),(2028,881484038617951225741583335492),(2029,107603032057855374236033092),(2030,9002880406064584868004),(2031,131955757547603),(2032,1612349146919657510),(2033,886435798775245886824387584052),(2034,102265185853589),(2035,8855274894738653503546),(2036,140201558532259),(2037,9002857884217955876921),(2038,126039814934830801083924548),(2039,76775940211555689762717816),(2040,1071985367463542883),(2041,1062978719843868847),(2042,5152356033651507408390972999974980),(2043,864790092890742843),(2044,12483239994),(2045,5152356033651507408378877432889470),(2046,594281949503797045160649211972),(2047,74962256307206961366515768),(2048,16644751480),(2049,138554573144173),(2050,927846539149467806),(2051,68311208692247067823997091),(2052,1148538865957093578),(2053,559607537227072307414397386898),(2054,8892402629995449065648),(2055,15638077637),(2056,900828239852978331),(2057,13135225833340722462788),(2058,77078171589916297077833886),(2059,1607853793696292923),(2060,1711499815500619836),(2061,963883581633183865),(2062,120410684645538),(2063,105563922088091),(2064,9298194910891220000875),(2065,139654621479038),(2066,120410684907682),(2067,614082944617830351375242084498),(2068,72543150109230114912059504),(2069,614090803668675516791635722308),(2070,9298212981914779746415),(2071,117658348642455),(2072,2776759958602922143915715136312679128167153826),(2073,1004423126514516126),(2074,8486367034861287202880),(2075,16712106153),(2076,8191340775257029599394),(2077,8228234263402032414878),(2078,1098979476296204436),(2079,579423041886100376784526074018),(2080,115461049885357058189426750),(2081,886437612163975308768954900544),(2082,9372026982006338330733),(2083,1724948483452756038),(2084,4685954936513042653246),(2085,72543445221109796183203926),(2086,777501304935034428973220593690),(2087,76171181910645516604006524),(2088,76776087785508279439130748),(2089,8855473085557985108026),(2090,628946084140266739667870007454),(2091,8228234262852276568185),(2092,67405731997299143102152851),(2093,1117010368352501906),(2094,1616862092395864126),(2095,584378731125947130271543845051),(2096,138555109851260),(2097,589330793994158900944882360507),(2098,76775977100566077822804142),(2099,999913479439114425),(2100,128657222738026),(2101,140202632274095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466980,get4 s2466980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40f27f1cfe31391 0x464168506d85fe 0x30244e3506f822e 0x1d480a50719392) (w 0xa6c14e8b06a02b 0xa762c580668537 0x15da825d04b1425 0x11e43775073866a)) (q (w 0x7dc83ac6690cda 0x10fc6ba50779fe6 0x41ee2dd8c9aa0f3 0x16ec83d8a910ef5) (w 0x4e60a08138a0f7 0x135a83ec63b0821 0xee400985bf0daa 0x353c009507f876e))) (q (q (w 0x4a6a7c1410b52 0x353c7f98a430d96 0x105c1fa84010282 0x403c83f8d75094a) (w 0x2d9483c83f307e2 0x420e1998730a103 0x420c6da8f57169d 0x42042bb833514c6)) (q (w 0xfd4285838f0802 0xfcc1f8900f20fe 0x105c3168b6520f2 0x35d283fcd75094a) (w 0x19b283fd07f0b12 0x16fc009508183ee 0x353e6a79083876e 0x1be451a8ba71455)))) (q (q (q (w 0x29dc59288cb1132 0x96480190858c06 0x30ac39c81850456 0x1a9437187310c82) (w 0xcd41db801309ae 0x142c2bb83330656 0x2a0c305876ea10f 0x28cc65489f08c17)) (q (w 0x182c51d8a2d136a 0x378411586a502da 0xec41cf8013050a 0x3f0a305d003071e) (w 0x182a6f0ca2d0bc2 0x15dc19583350c6a 0x2c7a305d0870a16 0x289c51a8a3d11a6))) (q (q (w 0x182c6158ba11fda 0x353c2c58067210e 0x15e41c784012006 0x41fc1fa83f107e6) (w 0x129420b8453201e 0x41e428581391aea 0x114e6ba858916ca 0xcd42bb814116dd)) (q (w 0x142c3368ff31486 0x114c305c3f507e6 0x27ba229cb6520f2 0x1cd40c54a438cea) (w 0xccc033822b0e62 0x15dc08783350656 0xedc1d29083050a 0x135a142c50b0032))))) (q (q (q (q (w 0xec400983338b52 0x18f431882850dce 0x129420b900f0c6e 0xfc41f984531aea) (w 0x182c285813907ea 0x41c209ccb6520f2 0x28aa142cfe317e6 0x28821d2ca230d6e)) (q (w 0xe961d286ad0d52 0x114e3a88ba71881 0x182e21f83892011 0x3c258fc43f0ba1) (w 0x9dc38b4b65801e 0x2e860bc89cc96df 0x27b25f9c1391b85 0x2d3a620c9db0726))) (q (q (w 0x353e4ef89f10726 0x35d64f0839313e5 0x365420884a50add 0x40261c4856e9f87) (w 0x29145d35079887e 0x41fe5188a3d2026 0x3c0e08c8f05c9 0x421e0d782e4a107)) (q (w 0x15064c985411321 0x2ec417e827718d1 0x28c451d8fd31506 0x404c53b88cb147a) (w 0x1db2809cc2b1f02 0x2c9456989452042 0x1cf462088b31162 0x3b5416f4c419fae)))) (q (q (q (w 0x32ea7ebc3d904ee 0x408662082e70592 0x4226398861905c9 0x28ea845c13b1fc9) (w 0x3d5c8004fab9f56 0x4024800c5a71eaf 0x8dc078508d887e 0x16a4809508f8ae6)) (q (w 0x6a476a50138b5a 0x424616f82dd0072 0x2ca469e8fd71815 0xb92605c2e71882) (w 0x22946a481a90192 0x16b42d490911816 0x18c84785972026 0x1cbc05282e49817))) (q (q (w 0x18ec3af8c0a9883 0xa1c80783890c5a 0x1414286843f082a 0x2fcc84687270e5e) (w 0xb92605c1390802 0x3b6c79d866b1a52 0x15d409d894d182e 0xe2403180650ade)) (q (w 0x1b1c5f54f3b882a 0x15d25f5cd950c8a 0x303a7ebc56f2116 0x32ec594501397ee) (w 0x42362d68fbea117 0x3cee60581391e75 0xa1a849c31105b9 0x7d433650958c76)))))) (q (q (q (q (q (w 0x10fc79d50978bf2 0x17e40fd86689e77 0x426e1a78326a133 0x7ea84ec14b1a79) (w 0x19b410086cb211a 0xa1c1c480650cce 0x3cec395843f082a 0x1b243be4c0b9816)) (q (w 0x3b6c60b90889e77 0xe2403185751ad6 0x4226320843f082a 0x4222846c4cf184d) (w 0x1db2844cc0b0272 0x3f2681183a51f92 0x15bc2ba80a71299 0xa1c1c480630c6a))) (q (q (w 0x8ec4f7509f882a 0x428e4f589f32143 0x4226844843f213d 0x16ac3c0908d0add) (w 0x421e39490868f03 0x35ac76d85a916ca 0xe24031856f0aea 0x19048448139082a)) (q (w 0x40bc172508d9816 0x2914749502f8346 0x1ce47b188e6a13f 0x420e8179082a14b) (w 0x16a461390a50ae9 0x10fc84690790b5a 0x3102844c1392112 0x16a482a901d0356)))) (q (q (q (w 0x190484785ab0b5a 0x423628685050e56 0x423c2cb85ab1f91 0x18c84686351856) (w 0x1054143900f0712 0x4224282850d087e 0x302c09c84012006 0x35ac0fd82009f93)) (q (w 0x10541c480650cda 0x42262f88c9f087e 0x6a0bfc17f02d5 0x3ae47528011180e) (w 0x382c7c04c07801e 0x3c75c8ea50022 0x42268448fc89c17 0x4236333824f0cd9))) (q (q (w 0x15d2852ce0b0712 0x42943968389205e 0x169c84486411c16 0x10fc09c90790b52) (w 0x182e6058fc90c16 0x3f0c2b88451046d 0x182e21f860b0b5a 0x3c40fd84d50ae5)) (q (w 0x42262d6908ea0f3 0x199c336820120f2 0x403c1c4806300ca 0x1cac286843f082a) (w 0x1d7a305cfc90c16 0x239c0318edb210e 0x305c84148e7882a 0x105447380630c82))))) (q (q (q (q (w 0x16a42d38c270aea 0x10fc60581392012 0x27401c48e78c16 0x804392875e9817) (w 0x1942ba80f1002a 0x10fc20a838900c6 0x1cf2100c8e70c16 0x8dc2b8437d86fa)) (q (w 0x35ac6ca84510b5a 0x2382100c43f0402 0x4242473cea118ea 0x10fc7a34fc985fe) (w 0x5f2100c60b0402 0x16fc80a460b9ee6 0x1cbc658901c9ee7 0x1cbc0d482e4a02b))) (q (q (w 0x324e0868c92a0f3 0x27420bac1751491 0x8e40f5508f86b2 0xea0f5c3270646) (w 0x1cbc1728c8f20f2 0x3ab480586eea0f3 0x11e47e2500b8cd2 0x42960868c169f8b)) (q (w 0x429e14b82ff0595 0x3a8c4238d771f01 0x345668a89eea153 0x42ae4e782ed13e9) (w 0x482137c26f0455 0x8dc2b9412188f2 0x4dc2b942378b5a 0x27d48228e54a15b)))) (q (q (q (w 0x42b2822c9e3147a 0xe4c4f550ad827e 0x28c01c50af93b2 0x276c04d89c6a163) (w 0x277404d89c8a167 0x42de2869078a16b 0x1be285cc53d13cd 0x3b5417150bb8cea)) (q (w 0x1044e550bd991e 0x15342a289f6a17f 0x16a42e845418a82 0x430660789bc8a9b) (w 0x34566bb8d150ed9 0x430e28285a70add 0x43167fb908f1375 0x3fdc4dd8ba513a1))) (q (q (w 0x14f44ea50c78ea2 0x432e3568c0ea193 0x2dae57b8b6b181d 0x305a77ccef915ed) (w 0x305e39785751ad6 0x2302866c26717dd 0x2b662ef817915b2 0x231a867c6811c21)) (q (w 0xc0481e873102c2 0x23044e2503d852e 0x4242868c9af13d6 0x15cc2ba85a90a1a) (w 0x305c16f90ad1db6 0x403c21f8a80a1a7 0x434a86ac41500c6 0x10fc09c90d5060a))))))) (q (q (q (q (q (q (w 0x80420a80630712 0x273c86789f48403 0x6bc16e50cf9372 0x1dc0398e0aa1a7) (w 0x42b406450d580ea 0x199c84686eea15b 0x43666e0807721af 0x174286dc6c91f6d)) (q (w 0xd9472950dd8b56 0xbdc59450df8532 0x239c80a9054a1c3 0x401e8038010a02b) (w 0x2822871d01d0405 0x16b42b950e58a7a 0xccc7e450e781da 0x437486a8dc10dce))) (q (q (w 0x403c71b82990c82 0xe248738e8f0892 0x416a7e4c2010272 0x398462050e99b82) (w 0x430c14c85d10ad2 0x2a0e5418a3a9883 0x3a9a730ce810f5d 0x310671b82991882)) (q (w 0x43ae00881a9200d 0x31042b785a920b6 0x439c8618e370532 0x80409c8389201e) (w 0xcdc16182dc9883 0xa640c48e7502be 0x59c85682e49ceb 0x43a473a8c410bf6)))) (q (q (q (w 0xa648618fc90c76 0xa1c09c83891c6e 0x310620a80650402 0x1c5a73ac569067d) (w 0x448038cb1048a 0x27cc35b90e09f93 0x438651c89b7144e 0x409a5e1cbc31289)) (q (w 0x38dc64f8dc11c36 0x8041c490e72186 0xb1c2b48730a04f 0x7e4803833f066e) (w 0xa642fa80110356 0x6c5d188a8858f 0x16a4163885f1126 0x18b42008a831f7e))) (q (q (w 0x16a465042c78c6a 0x5940af900721be 0xcdc8738e370bea 0x80a541c29906ca) (w 0xd9419b8a8300ea 0x439c81390dd058e 0x4e41c48e370532 0x18c1008e8f201e)) (q (w 0xa1c620841500ca 0xcfc0b18628858f 0x1ec03c80ed0dda 0x2bb480c4a838bea) (w 0x8bc0d482569883 0x382c0fc833706ca 0x43546e086e70666 0x3a3c14c8dc321ce))))) (q (q (q (q (w 0x1a9c5ef422f9c6e 0x18f4318822e9943 0x112403282c70c6e 0xe2420a8287201e) (w 0x401a117c2010272 0x8ba163c011033a 0x16ac81f422f887e 0x43b60ff833ea04f)) (q (w 0xb1e397872b058d 0x4152877c3591909 0x43c603a807700e6 0x26dc4e68fcb145d) (w 0x2a0c2a690149f97 0x1434397872b21e2 0x80409c8bf321d2 0xe24807850d0a0a))) (q (q (w 0x18d40c7862d0892 0x1054032822f050e 0x6740e582569507 0xccc70582c703f2) (w 0x435486c86e721ce 0x80409c864121ba 0xe24807850d0e56 0x416a0e5ca830892)) (q (w 0x3f22541c50d0a0a 0x1536397872b0a9a 0x15325d0cba1136d 0xe248078a8321ce) (w 0x8bc143863b031e 0x8040e5841500ca 0x1e520e5c7270ebe 0x5e46d386b71586)))) (q (q (q (w 0x1e5631882868a9b 0x1df42df8cb10dd5 0x15a47df4a838efe 0xccc70581f9067e) (w 0x1cbc100813921ce 0x1b9c2248389201e 0x1e54143863721aa 0x1d7c5f9850d0396)) (q (w 0x370475341cb8e4e 0x1cbc28683890396 0x3dca0e5c2010272 0x43c25f9c731054a) (w 0x7cc0b54f73854a 0x401c30e88e69f7f 0x2fca7e4d02b0bea 0x16fc7e4872d0e52))) (q (q (w 0x224c131889e97e7 0x6ac0084fc98036 0x266280ac5f5200e 0xa9480a502b8a96) (w 0x3f2486ec5a9202b 0x15bc0c7859717e6 0x19431a8e371ad6 0x105414383890892)) (q (w 0x72c100822f0802 0x2f743548afa8893 0x5e41788e4295f7 0x21ac449885f0bc2) (w 0x43725f9c401114a 0x2fcc2088065031e 0x35ac117862f1c6e 0x11243168fc31b2a)))))) (q (q (q (q (q (w 0x2ca2208c1cb0402 0x4e470c444991d6 0x38661788b2897e7 0x6c44f885f11d6) (w 0x38da721c8a510d6 0xa1a721ce430712 0x126420a4fc98c6a 0x390a86ec1cb0ade)) (q (w 0x8bc86e85971f92 0x390e2088bf30402 0x2fae316862f17d5 0x447e4c0ed067d) (w 0x2fac72182a503fe 0x4e42088c9f1c36 0xb9c17144118402 0x19a5f5c0390076))) (q (q (w 0x15bc2b8849901ce 0x43a62a589a09c87 0x409e10081cb204d 0x2fac8138ce3113d) (w 0x38dc45288611126 0x4e481f859719fa 0x338e20881cb0402 0x409e5168bc31471)) (q (w 0x1e060e581390f01 0x42879c3a50ed9 0x43d619b81f90b52 0xa942d485a72105) (w 0x33f42ba8d6b0c82 0x4e42088ce31f82 0x401a7e0c2010396 0x1adc54a50f78b52)))) (q (q (q (w 0x28b451c89f1144a 0x2e843034a959396 0x22cc5928c2b1fb2 0x3f4c54a90f999da) (w 0x7cc19b837306ce 0x15bc721863b08c2 0x8bc09c84011f86 0x338c1528c2b0396)) (q (w 0x3f0420887810402 0xd2c1ea9090952b 0xd9c03380150b52 0x15d40738d6b054a) (w 0x43e481343d599fa 0x10041a083d51f87 0x61c0b490f687ab 0x4e41ea833702ca))) (q (q (w 0x3f042088ce3054a 0x72c54a8cfd1ad6 0x28f21eac22f0402 0x15027e9ca311786) (w 0x10041a090272186 0x18ec54a8cfd0822 0x4e487a8fc107aa 0x33f46b58ce3054a)) (q (w 0xf560e58201152a 0x5e44d786b71361 0x30ac8458f150c0e 0x150667688b3164a) (w 0x28b44da854d1449 0xdac7d585411396 0x1d942cb84010682 0x2a542088781045e))))) (q (q (q (q (w 0x3f0484a83d50402 0x33b40bc8aca87ab 0x2294435886110be 0x3bc6f190588a83) (w 0x2aa2a6c5c1054e 0xa948764781827e 0x15d4198866c90bf 0x227c3528e18952b)) (q (w 0x199c53588a510d6 0x1122435ce371ad6 0x229400d889f17d6 0x435c2b58339054e) (w 0x1d473344498b2e 0x2ca2196c2a7065a 0x6c44f8beb0d5a 0x4162535c8a510c2))) (q (q (w 0x19c08a8a6b0f02 0xcb419f81f703fa 0x15ac42f81210b2e 0x53469e4115952a) (w 0x7dc2a08067065b 0x15ac19c833b054e 0x165c200886b0932 0x80411781391e76)) (q (w 0x191486e83d50396 0x2c1c82b45418822 0x32440fe80ef114a 0x150439683370672) (w 0xf540e582010272 0xa946374541a1ba 0x3edc5bc8f808f03 0x1cb4172486ba1b6)))) (q (q (q (w 0x1cf44588ad310d6 0xe403a807717d6 0x38dc6b588a50076 0x41f403180650932) (w 0x80409c87810a82 0x43742cb83d50396 0x21ae1c48a948a83 0x2b2e396856b1831)) (q (w 0x1cb45658e371d4d 0x15ac42f486b90d6 0x72c4354b799b82 0x8041ea90dd16f2) (w 0x11222a0c5410272 0x80486e8b790b56 0x48420885410272 0x29aa224c3d50396))) (q (q (w 0x11245658e370b56 0xf5486e8b790b2e 0x10442a081390402 0x12642d581148893) (w 0x1d7c6034115952a 0x2fac39e88b3164a 0x35ac452807500ee 0x4543928acb1c6e)) (q (w 0x43745bc85410892 0x72c10081390802 0xa1a08ac3d50822 0x43521eac1150c6e) (w 0x365419c8631054e 0x38dc16044118ad6 0x1e0408a84110583 0x370c1ea81390402)))))))) (q (q (q (q (q (q (q (w 0x1ccc3b344118272 0x370c8328d948893 0x1d403b81f716b6 0x104453e856f041e) (w 0x80409c87810892 0x4352208c1150396 0xe2471b8a950be2 0x4e41008b790396)) (q (w 0x1a046a386028933 0x218400d88a70bbe 0x100424c8bf30a9a 0x2de41ea84110682) (w 0x45474281390402 0x17ec8184411a1ba 0x43d224cc62b0c72 0x35ac24c8541854a))) (q (q (w 0x33f4160454d99fa 0x35ac2a685410583 0x1a94591454199fa 0x21843be867b0836) (w 0x153631b862b10de 0x3cf22a0cdc30a81 0x150481f8e43054a 0x72c10081390892)) (q (w 0xb02224c411022a 0x24ea160ccfd0932 0x6c80c8675148a 0xb042dd88ab0a9a) (w 0x38dc2008893114e 0x14fc4cc42c199fa 0x406453944999416 0x2354469887515da)))) (q (q (q (w 0x30ac7e983a50eda 0x165c20083d50a83 0x112420883410f2a 0x18f40c743d5822a) (w 0x1e545418225050e 0x19455f838c850f 0x30dc1438725082a 0xb041ea85bf0022)) (q (w 0xd0408a822f0272 0x15d419780e71ad6 0x11240e5841119fa 0x19cc57d42018402) (w 0x4547428200845f 0x4a08ac1cb2012 0x142c6b58121211a 0x93c80680668243))) (q (q (w 0x42b417141cb83de 0x95c3528b2905ce 0x409c7e982750346 0xa7c0e583370682) (w 0x4e4200864504ea 0x142c2ba80e7002e 0x4541f983f50242 0xd047a18fc28403)) (q (w 0x62c0f782710456 0x804207863b00ce 0x10042d485a70026 0x48407385970032) (w 0x142c2ba8d6b07ea 0x1c5a100c11507e6 0x3d82143c4c709aa 0x1db44698aed0a8e))))) (q (q (q (q (w 0x3f4c24f87170d4a 0xcdc1a08e2b204e 0x16a400982750396 0x165c09c84010c8a) (w 0xa1c00942c18532 0x38ac19b81ef042e 0xa64160840f00ce 0x48407381390402)) (q (w 0x142c2ba8d6b07ea 0x25b2100c11507e6 0xb060098287042e 0x1b4c38b82450c51) (w 0xf5639c8c1e85c7 0x104608a850b07ea 0xb0600c82c10405 0xb040e5c2430395))) (q (q (w 0xa0414342c1866e 0x127c171c2e30026 0xb04715836d06ca 0x80431784110532) (w 0x39c6b583f10272 0xfd4090850b0aea 0x26d2100c11507e6 0x7bc81942c182f2)) (q (w 0x43cc73c90228823 0x400c39c8d3711aa 0x104419b44499856 0x19c1a084490532) (w 0x100431f840f0a82 0x39c6b585970272 0xfd4090850b0aea 0x1046100811507e6)))) (q (q (q (w 0xd9c137c1ef04dd 0x127e28583d48893 0x127c14c8e2b066d 0xfd409c806703de) (w 0xf5224fc5a90026 0x127c20786471ee2 0x35ac09c82010822 0xfd4285857501ce)) (q (w 0x8aa100c11507e6 0x16ac10043d5848a 0x19c1b987648403 0x142c2ba80e70402) (w 0x802208c11507e6 0x169c817449f8eca 0xcbc263c5a90026 0x10442078645093e))) (q (q (w 0x142c2ba8d6b0272 0xb8a24fc11507e6 0x127c317876506d6 0x403c1fa8d6b07e2) (w 0x1941f9850b0402 0x18a2171c1150822 0x80c24fc24b049e 0x15363b38729066e)) (q (w 0xcbc3238d6b098d 0x103c171863f0a9a 0x1044032850b0aea 0xfc41fa83f30242) (w 0x80409c81150032 0xf7c13b80128403 0xd244fa42e38b52 0x10464f18a3d1fa6)))))) (q (q (q (q (q (w 0x5c4a68063082d 0x80428583f30aea 0x40846a744c7822a 0x18b431d84110312) (w 0x6420082e3098e 0x35ac47d8fd70b2e 0x5c4a6810900c2 0xfd4090850b0aea)) (q (w 0x4e408a820107e6 0x131e2d48f888823 0x104426384510bb5 0x5c4a6810900c6) (w 0xfcc28585750402 0x26d2208c5ab022a 0x11464ef8cbf217e 0x15d46b588fb0ec9))) (q (q (w 0x142c00b82010822 0x35d2100c11507e6 0x8042b744119282 0x80608a83f30a16) (w 0x176a263c8091b09 0x2f2c3b6454da01e 0x13c438b85430d4a 0x25b2278cc2b04ee)) (q (w 0x6242788b31071a 0x15342e6841700ca 0x18dc2cb80190802 0x423431585a70c72) (w 0x72c09c8dc307ea 0xfcc285857501ce 0x16b42d480130402 0x14fc4c841cb822a)))) (q (q (q (w 0x40442ba44f18a76 0x16b431b83f30a16 0x3a1408a82010396 0x9dc1ef41cb8402) (w 0x9be13780668a9b 0xd0413746479e86 0x10043218541081e 0x21ae2788a0a84df)) (q (w 0x29744388c971fbd 0x100443585e1126e 0x9bc31887310512 0x400c2cb80190316) (w 0x8640c4426f87ea 0xa641b290df066e 0x9be00c801704de 0x24ee19b824307b5))) (q (q (w 0x250649b8d011361 0x40645178bdd1469 0x21c453b8ad31196 0x36c49d83411282) (w 0x100413787290e7e 0x1f2a137d0030b2e 0x29dc51885e1187a 0x24ea535ca3d1292)) (q (w 0xd0453587290e7e 0x349c53b88cb2032 0x10041378a3d1292 0x31a42a0426f87ea) (w 0x9bc319830f04e6 0x271a137c5970802 0x21d4139c941126e 0x250680188d50a83))))) (q (q (q (q (w 0x15d4073900f1501 0x72c137850b07e6 0x370c2d3857501ce 0xfd409081390402) (w 0xfcc6b585a90026 0x24ea0e5c1150a16 0x9be14c83650616 0xc2e506853f1335)) (q (w 0x191a2a0c5411191 0x640c58643081e 0x252682189ec8c8f 0x29ae2d485ad0025) (w 0x25364a681090bb5 0x15d2539cc2b1a6d 0x142c00b900f129a 0x15bc0e5811507e6))) (q (q (w 0x142c1f982011d0a 0x72e21f8115822a 0x4542af908d14d5 0x337a100c1cb07ea) (w 0x158409c83f3853e 0x454252858b00ce 0x1d441a082e2929b 0x1db44698aed08a6)) (q (w 0x16b42cb906120fe 0x1a944a685ab0b4e 0x4e420082710e2e 0x72c53582010af2) (w 0x162c03385cb0b92 0x28320e5c115094a 0x41fc29e8a0b04c6 0x16ac2d381cb1bc2)))) (q (q (q (w 0x165c08a85790802 0x72e08a85890402 0x2b0a100c24b07a9 0x18dc20b426382f2) (w 0x72c08a84a505c7 0x43cc7f688d287ab 0x4234318907f1856 0x10fc1fa8a6b082e)) (q (w 0x165c25285790802 0xf540e581150abe 0xf563998b848397 0x370c08a85890395) (w 0xbbc6c341cb8272 0x27744e4899b02f2 0x105a2afc9b3146a 0xe429b494d8c62))) (q (q (w 0x2bb48634a83807a 0xcca54acc5710fe 0x106c4fe4b5b89ce 0x27b230acfe10c2a) (w 0xf7a5e5c9c7174a 0x159466f4beb8b9e 0x1d448304bf38e5e 0x80610081b0980f)) (q (w 0x39e260cc1310941 0x38e40e58d731b6a 0x272a61ec115094a 0x3d5a634c9f106b2) (w 0x4bc2ec4c3d987a 0x403c61e8c6f81e2 0x162c1c48577002e 0x129420a850b0396))))))) (q (q (q (q (q (q (w 0x9648424c3d822a 0x21fc308819104ae 0x41fc7f683a51ffa 0x32fe37390031856) (w 0x7bc65f826f0c8d 0x420437384d70026 0x15dc2c580ed00ce 0x72c2bc81390802)) (q (w 0x403c71c83891ae6 0x18f417184150a16 0x4542528417187a 0x15dc2c58c6e8c8f) (w 0x5c80783890396 0x45425284150a16 0x4e609c8dc30c8e 0x28944da8be51395))) (q (q (w 0x4542c481388397 0x4c07685768273 0x12944a646478a16 0x45609c8c3d022a) (w 0x25365128bc91459 0x7bc01e842f0c8d 0x14142bb80ef03e6 0x30f6112838c97cb)) (q (w 0x250c48580ff145d 0x3fc5134cbf92ee 0x38244b9893f120e 0x41043b78f15197e) (w 0x33b44588b1715a6 0x41bc7294cbf9976 0x33f623b801299c7 0x199a2a6c3a10a99)))) (q (q (q (w 0x385269bc4790d96 0x3b326a7c0131daa 0x161c14e4d6b8d9a 0x31e67f98c78853b) (w 0x35226b9c6cd1b61 0xa9c4524d87801e 0x293e52780769b2b 0x2639480090671)) (q (w 0x36c61b381651f7d 0x226f0c29d0ba9 0xa72004c72919be 0x378e0778a7d19be) (w 0x15ba70ac2e705b9 0x11cc0334e1988c2 0x142c2b8856f01ce 0x2db65b6876e9c73))) (q (q (w 0x11e433482530ddd 0x390e6e081ff02d6 0x399e7f981411b0d 0x42720c2a71c81) (w 0xa9419f825701da 0x3a9e1d9900484af 0x2a1279dc37314d9 0xffc03a4a858b7e)) (q (w 0x39c1c64f3d8ad6 0x3dc614f8f8a9ec3 0xd9c7c5c21d066d 0x3ede1d2876e9f57) (w 0x15cc39786630679 0x7fc82d4fc1841e 0x1cbc2858505067a 0xcf43318e370aea))))) (q (q (q (q (w 0x3f0e0a387ae8cc7 0x3f4e17882fb1315 0x3f861a7828b0641 0x3b6a7f6c1631bc9) (w 0x3ff62b785770b16 0x141464d85331cde 0x3fb40d49074a00b 0x2fd45e44de59bca)) (q (w 0x3fb672884bd1136 0x235a7b7c3491edd 0x16b4616488d911a 0x43044dd500980f6) (w 0x404617c8988a01b 0x3de416f502185ee 0x409e7bc83daa047 0x40c651189751455))) (q (q (w 0x40ce4db82fb133d 0x303c1338f0d11ad 0x314212803c9e1b 0x15e4293856ea07f) (w 0x2eb44f54527974e 0x147415f4bad938a 0x3f641ac81792083 0x27b44e389b11796)) (q (w 0x64484950439856 0x32fc1c7905792ea 0x410c5d688b914fe 0x2bb465d8b251656) (w 0x104282ccced1166 0xa7c6ab84530a22 0x41645768b250512 0x2cac8218bad197e)))) (q (q (q (w 0x22cc5768cbb164a 0x2bb4293441199da 0x11a454744539112 0x1fbc41883e702aa) (w 0x149e48686070cfa 0xe546b08d81097a 0x25d45e48ba10626 0x26dc870902d139a)) (q (w 0x289c5178d7513e6 0x222453f84111302 0x33b445988b9164a 0x1046615854f197e) (w 0x114a5d6c1791c7d 0x32fe28286b70b4e 0x2f243b6841918cd 0x141465f887f11a6))) (q (q (w 0xe7c19b4c678d6e 0xab418c89bb197f 0x14440f0882f0512 0x2e9c5d883410cb6) (w 0x2bb44448fd91c7e 0x3d5a18cc67b164a 0xb9c6084c6798ce 0x25d439e8e090322)) (q (w 0x304643f88b311a6 0x319c4d78fd51389 0x4ac3db4c679856 0x2ca4307876f097a) (w 0x22c456988b914fe 0xa742e84fd58e7a 0x13bc2d388231fb3 0x410c3528fd4a087)))))) (q (q (q (q (q (w 0x41a47eac54f0a42 0x22e457a8a7f1036 0x36040bc873d0ce2 0x28844e389b105e2) (w 0x30ac63389771286 0x4ac020881c98cf 0x191282cce09097a 0x2f22633c41118ce)) (q (w 0x65453f8ad320b2 0x2ca456888b91162 0x40b44e682f10e7a 0x26045138a2f136e) (w 0x10441e08c67129e 0x36040bc85268823 0x8f425e8d910082 0x9c0cc45279ac2))) (q (q (w 0x2ecc3d087e10172 0x149c4ad87ad00e2 0x4ac25e80331ac2 0x19fc0aa4c67847a) (w 0xc23486590cba 0x34ac4178295852a 0xe4c5d987ef1062 0x268c4de890d1a5a)) (q (w 0x153c5a48c6712be 0x2cac5928cbb1856 0xcc57a88b31112 0x1adc8458bc9097a) (w 0x22c45698e09047a 0x33b445c8a7f12ea 0x2f242938e08847b 0x222457a8a7f15a6)))) (q (q (q (w 0x22cc45c88b1164a 0xbc439e8b2915a2 0x152c4c445278d6e 0x149e2a7852718cf) (w 0x3c2a82ccfd30e79 0x30ac11e8a6f0a4e 0x25cc3db423d8822 0x162470e4527927e)) (q (w 0x407a830c59720b7 0x41845945065825e 0x41d62c48764a0d3 0x41f608f83c70682) (w 0x1dac83e853d0a4d 0x1e644588ad30a9e 0x1af435f873d117a 0x2e41ab82be8a4f))) (q (q (w 0x149c3b8839719aa 0x24fc4b990690d7a 0x22cc5958b25120e 0x27ac39e88b115a6) (w 0x27144d782f102f2 0x7cc5278ea48a4f 0x3b40778a6d03de 0x243b28a4f866e)) (q (w 0xe3c02089d906d6 0x2b4c594876f0b2e 0x1ca4178873d1162 0x1d941eb85d699ab) (w 0x165c2c484ef0e2e 0x293c19c50698d4a 0x1044ec836b0eca 0x33548348771071e))))) (q (q (q (q (w 0x2b4c2938a6f0e52 0x19fc39e81151162 0x27146c082f10ce2 0x30ac322823d135e) (w 0x34ac6fc423d8822 0x12f4095890d19ca 0x2b4c4598b290ede 0x34b430786111162)) (q (w 0xbc439e88b914fe 0x22e453f8af51036 0x22cc5928607080e 0x149e0bc82f10e7a) (w 0x1ea408f8357078d 0x1a2c44788910f5a 0xa3c02e4a4f9c8a 0x223c34580511e6e))) (q (q (w 0x293a02ec2f10f5a 0x149c360805d072e 0x1e644588ad31656 0x29fc57a881b117a) (w 0x101c6c084931172 0x1cf44598b250c0e 0xaea527c17905e2 0x1ea405c8d5d0f0a)) (q (w 0xbc4345888f1122 0x1e161b587648d17 0x81467c8a6d13b6 0x101c52789ed0d16) (w 0x2c9459586070926 0xbc4338873d1166 0x271c4d88d8102f2 0x25dc4a1890b1442)))) (q (q (q (w 0x1bcc208874b047a 0x1fbc14a423d9856 0x2ec46ba42959062 0x20bc14a8313062a) (w 0x222457680331a56 0xd040938962862b 0xf3414b8c0f0cf6 0x20c04289651302)) (q (w 0xaa42a783151492 0x49e1c788890066 0xc6c67283eb151d 0xbf416e43158526) (w 0x1adc5d98127052e 0x2d240c981950322 0x4ac1c784bd164a 0xfb421041279c12))) (q (q (w 0x34121f6c4bd0a4a 0x104614a805503d2 0xe741f68315105d 0x1c43d8881f1072) (w 0x12f444481950066 0x49c59443158256 0x22f43cc86b715a2 0x22e453f8bc91166)) (q (w 0x49e39e88b115a6 0x303c1f68411105d 0x1ec418a87ef1072 0x65401986b7121a) (w 0x4ac25e88890326 0x38844b143159c12 0x29bc18a8965181e 0x2d245e481270e6e))))))))) (q (q (q (q (q (q (q (q (w 0x22c45928a7f15a6 0x2b4459488b31172 0x1adc154854f0e7a 0x15e43938e18824f) (w 0x22245d38e77152e 0x304418acb2515da 0x38fc8194411852e 0x1a2e4ba81b70a4b)) (q (w 0x1f2c1f5831b0cb9 0x20e41ce83ed0842 0x4ac03887b1103e 0x20da1cec4bd006a) (w 0xfac21084691062 0xe7411c8a8f1a06 0x2e9a1cec4bd0a46 0x40cc32ec9450a2e))) (q (q (w 0xe723e5cb2515da 0x1a2c4388a77110e 0x21fc4698bc91c12 0x30ac220854f0f96) (w 0x14921cec2f70d6e 0x1e4c46a81b710ea 0x26020dbc6b70eda 0x6dc2cb839d0822)) (q (w 0x263a0dbc2e70d6e 0xbec0db873714de 0x30ac220812705ee 0x12440828444824f) (w 0x2f247408e090422 0x38fc4a28ba71762 0x2c945768a7f15a6 0x6de45988b91162)))) (q (q (q (w 0xc5618a872f08a5 0x10642918c9b1355 0xb9c18a887f1792 0x1adc4db81b70e7a) (w 0x6de2cb895b11da 0x6641f68157105d 0x1c43d887e11072 0x382425e83950256)) (q (w 0x22c453f8ad31792 0x1cf456888b31172 0x29bc4d390110d6e 0x256c49281b70e6e) (w 0x12dc66d83e880e3 0x2a5c2488211020a 0x2a7471f89451762 0x222457688d510ea))) (q (q (w 0x269a0dbc76d11a6 0x26dc39b8a6f2022 0x23545fa8bc9036e 0x256c038876d1652) (w 0x153c35b812711da 0x8f461586450882 0x49e25c83e880e3 0x2bb45d385791c39)) (q (w 0xbec4cb439d8b2e 0x86467143ed8e7a 0x39c5468e8f14da 0xdc46368aff01de) (w 0x29bc1c790af052e 0x16247a644118e6e 0xe7451384458e6e 0x19721cec3ed1166))))) (q (q (q (q (w 0xfb225ccb2515da 0x2c5c73943ed9166 0x29bc3b889eb11aa 0x12e451387370822) (w 0x1c44d7839d07da 0x180a038c23d0c8a 0x184a11ec40d0d0e 0xe7600281930842)) (q (w 0x3f543388df50ba1 0x22ba1f6c4ef15da 0x1c481544119c8a 0x12e67328e0680e3) (w 0x3a421f6c5a707d9 0x22409c45258432 0x1a4414e40898802 0x13bc82181398ba2))) (q (q (w 0x1a2e1b08e628cbb 0x1f2e4af82f11b21 0x183c01984bd0b49 0x3a043b5812b18ae) (w 0x22c456988b914fe 0x3fc77f481f8bbe 0x22462a5898e911f 0x2c5c2ef83ed111e)) (q (w 0x3a044598b251692 0x22c456988b914fe 0x33cc6fc878a87db 0x1e942038837073a) (w 0x1a2c3038a690f42 0x22e453f8aed02f2 0x2c9411e8d551692 0xfb2447c5df1166)))) (q (q (q (w 0x223c4e0865d1976 0x2c242cb84410a7a 0x153c40f876f0d4a 0x184a1f6c8b115a6) (w 0xfb4019c0350066 0xd62ef88b914fe 0x197402e85a31421 0x1b044f98493080e)) (q (w 0x360440d86070d4a 0x2e841788527149e 0x1bcc3e58035139a 0x2bd459585970c92) (w 0xcc4598b251692 0xd62ef88b914fe 0x2c943438dcd1da5 0x39ac3a8405d95da))) (q (q (w 0x1e644598aed06ba 0x393442143ed917a 0xce40fb80ef053a 0x258c1a083370f02) (w 0x20c1c78393079a 0x161c2554527810a 0xf240dc68f08ea 0x326c21484252132)) (q (w 0x181406786711326 0x108430981b50372 0x1ee404a80910006 0x20dc1ce8cf3105e) (w 0xf1c53487a10692 0x2bb42208e650796 0x35542ef80331692 0x19744484003964a)))))) (q (q (q (q (q (w 0x7dc03340918b2e 0x19c0a68de0812b 0x6e434888228373 0x2444f3439d89de) (w 0x1e6445d87bf0006 0x22cc45c8a7f117a 0x165c1ce81290236 0x24617d898e8007)) (q (w 0x47c1ce800305ee 0x2c24352853d0b4a 0x165c2a7881f0ede 0x29fc74085df0066) (w 0x1744588ad31172 0x149c1e540039166 0x409a094c0850106 0xb4c1ce870b0d96))) (q (q (w 0xa5c094896505fa 0x149e17d89568253 0x206c00145a58252 0x152c4cf400389de) (w 0x1ee624a86028cbb 0x1e644598b250821 0x1ba41684411917a 0x3ce419c81f70312)) (q (w 0xa6471583370f02 0x315a3dfc38f1aea 0x2eea0cac1950d86 0xc32e481f8296) (w 0xd4154881b0b4a 0x22f459287990112 0x177c2cb80711166 0x2562001c64509de)))) (q (q (q (w 0x176436586cd0296 0x174201ac4ef073a 0xbec4c780350b0e 0x13bc0018e730e7a) (w 0xe2cb80710c8a 0x109406290991505 0x141464d85330852 0x16962fb88be8113)) (q (w 0x10947bc891f2121 0x22be17e82970852 0x31c7d181390111 0x984044c4ef164e) (w 0x1c432280030b2e 0x4e611e8a688007 0x22ee2cb808921c9 0x206e34781151035))) (q (q (w 0x1c432280031175 0xe322859720b6 0x22ee576805d0971 0x1efe3df8a4f1399) (w 0x19245a887711176 0x2c945a488b115a6 0x6542ef80331166 0x22fe1e088b914fe)) (q (w 0x1cf4277881b0de6 0x35543df8410921b 0x206c32486f3121a 0x22cc5928b4909de) (w 0x1cf445c8a7f0066 0x1f2a208c3c10bbe 0x4a6277881b0252 0xce419b80e70129))))) (q (q (q (q (w 0x1f2e7158299012b 0x1a941ce80892171 0x1044277881b1652 0x1c432280030252) (w 0x22f43cc88b915ea 0x35543df41298e7a 0x2b4c3248771117e 0x22cc5928b491162)) (q (w 0x177c45c8a7f0066 0x1046379873d0782 0x27023dfc53d12d5 0xf7c508888f05a6) (w 0x279c7b482771afa 0x1dc4352838f0a7a 0x22c45698b2916a2 0x22e453f85df0066))) (q (q (w 0x35f41ef488f8e7a 0x22fe36682770742 0x16a43df8411111d 0x110409485a70b5a) (w 0x1914277881b0006 0xd44c7412980e2 0xbec80084ef1036 0x1c4322812905ee)) (q (w 0x2d4466987708253 0xd6c45d87708823 0x1b043618aed15a6 0x1cf459488b31162) (w 0x256c49288ed2022 0x152c2d380348f7f 0x1efc4d38261006b 0x4a44db84ef1036)))) (q (q (q (w 0x4a600180710c8a 0x19a412182210501 0xe3c84947bf8e2e 0x1efc3528ead0eea) (w 0x1ca467688b115a6 0x16b42d48a710e4a 0x416c3b28e6d1036 0x1a342c484ef088a)) (q (w 0x1cdc65a87668eeb 0x2546468fbc8f7f 0x13ac2c684aa911f 0x183a255c68d08ea) (w 0x3c6a548bb8962 0x19143ba8128921b 0x181a094c00300e2 0x271468381792082))) (q (q (w 0xd04715874f0ea2 0x1dc41c7829f012a 0x2c945768b2b15a6 0x2c5445988b113b2) (w 0x43923bac2f71ce6 0x289c3ba89eb006a 0x13ae275881a806b 0x35cc4ec4035806a)) (q (w 0xd043928d3b1d4a 0x39b44e285ad0b52 0x1624222905b0eca 0x4a44d780350d1a) (w 0xe03886450006 0xd604180850795 0x1c607383691ee1 0xcf445285671b81))))))) (q (q (q (q (q (q (w 0xa740fb8a631c82 0xcf40768d488253 0x11e42fc81ff1ae6 0x29f4726905f114a) (w 0x38ac3e582990252 0x354420387c68253 0xa4c148846d0f0e 0x13d452488a31062)) (q (w 0x8f40448a0f0b46 0x230c26086c310ea 0x153c3a88b6b1192 0x177c4be894b1226) (w 0x277c1a485970c92 0xc9432a83228eeb 0x29a43f98a49024a 0x2c944098d550f52))) (q (q (w 0x3554522835a928b 0x168c0448a0e86b7 0x2c243b786c31492 0xe4c2cb897d1296) (w 0x2514044815a949f 0x23544698bf5032a 0x16142c18a69149e 0x277c1c983490eea)) (q (w 0x25f44a589130252 0x28e42cb835b0c92 0x3904452415b89d6 0x399c0fe85f90bee) (w 0x4a42d685a91b0e 0x13bc40d8e2b0f96 0x13ae1d88d868253 0x10743e347cb8766)))) (q (q (q (w 0xa4c148878b080e 0x1f1e2ef84f5105e 0x183a044c5a70111 0x1f1c23684b70d82) (w 0x1e944248089141e 0x234c2c28bf500ae 0x35dc77c868711aa 0x56c09489df1df6)) (q (w 0x244c2a789f106b6 0x177c4da897d1296 0x361a094c6491472 0x9f436586cd103e) (w 0x206c16981b9073a 0x1b345b7415b89de 0x56c2d685a91b0e 0x10a464e415b89de))) (q (q (w 0x4a23e3c6cb09ca 0xc512864502b6 0x1b0420f860e8253 0x107e1ca84b882b7) (w 0x5d225cc8c901fe 0x654203828f0172 0x2fd456187cd057e 0x5e42ef84b91012)) (q (w 0x2914603417586b6 0x5d440fc583047a 0x283c2d085a309ea 0x27c46348da70112) (w 0x177c4be894b1226 0x17620bac9cb1472 0x22963668d870296 0x206c0ba839d0d96))))) (q (q (q (q (w 0x5d62cb89b509de 0x3d0a4a2c2a71bc5 0x298e6e0878108ea 0xafc203828f14c1) (w 0x2024561895d0f9a 0x23545a884b894c3 0x13d440f85df14c2 0x25f44a58913141e)) (q (w 0x22440fca390bbe 0x27c46348da706b6 0x5e451c8a250c8a 0x22600189b51396) (w 0x169c82187c71149 0x29ac6ca47c789de 0xe745bc809504ee 0x1dc4352838f0e2e))) (q (q (w 0x13bc40d8f430eda 0xa3c3458d92914b 0x25743e68aed0396 0x244c46a88d310ea) (w 0x28942ef897d1296 0x1044ef41cb9396 0x72a020c771114a 0x235443a8d55047a)) (q (w 0x1f1c50784f50082 0x272c51c85df136a 0xc51281750112 0x311a020c1290c8a) (w 0x19aa044c5f9054a 0x361c23c86cb20e6 0x2532094c3b30762 0x114c64d887f0832)))) (q (q (q (w 0x289451686b70a0a 0x34b414a8a4882eb 0x1f3444489750d76 0x103446a88d317ea) (w 0x25f44a58b4f1c12 0x289451686b70bbe 0xd7443a81388397 0x19ec32d8a931116)) (q (w 0x5646ab887e8273 0x1fbc09c81e91a5a 0x13d40e583951492 0x252c48985a10b46) (w 0x28e41ad85df12fa 0x4e65128a2d0d6e 0xc4c09c8175141d 0x4e651c85970a9e))) (q (q (w 0x4e443b8a4514a5 0x289435b8f0913be 0x4e651c8a2d0cf6 0x1aec70484bd1bed) (w 0x252c43f88d3129a 0x5665168a2512fa 0x56418c82fd0629 0x28b435b85df0626)) (q (w 0x27c42cb8a25136a 0x25d43fb8e0882b3 0xa5c18a887f11a6 0x289451686b705fa) (w 0x427c43b41758b2e 0x5644ef81751396 0x26d4512813913e2 0x4e651c8a2d0cf6)))))) (q (q (q (q (q (w 0x6dc3b68bf71299 0x28b435b897d1226 0x10409cc139144a 0x106001854f1472) (w 0x361a0acc51b0575 0xec41d9872b1a6e 0x12ac14f888f0252 0xc0208645022a)) (q (w 0x418c0fb8a6c8253 0x361c23c86cb1e62 0xa7c44781410762 0x10408a84ab0252) (w 0x272a094c6450006 0x277c0bacb01088a 0x41844da89f10252 0x4a600186450082))) (q (q (w 0x12ac0948a7120e9 0x4a63228041022a 0x165c020905b0c89 0xa561b590748397) (w 0x16b42d484eb20ad 0x289414f844520b6 0x1db446a8bf5052a 0x1adc02086450396)) (q (w 0xc5128129145a 0x1cdc0cd84508397 0x277c0ba89f114de 0x4a40e59061136a) (w 0x10600186450082 0xa746f081111f81 0x5d62cb812981ce 0x66e14c8e2b0cc5)))) (q (q (q (w 0xd6c6348da7103d 0x272c0bc8a3913e2 0x4a42d3819b00e2 0x26d40ba80e7053a) (w 0x1a445c4868f144a 0x153c09c80030082 0x293a038c0031472 0x230c2c18ad314d2)) (q (w 0x27c41ad8e550eea 0x277c4be8913073a 0x3d44da8a390b2e 0x27c414e832c8253) (w 0x1a3c09489df1df6 0x289432286911712 0x28e402087030ce2 0x28e409c800300e2))) (q (q (w 0x1912038c0030a9e 0x1d8a094c07120c2 0x21dc4e58737196a 0x4a43b688d510ea) (w 0x1a5c5168a6d0d6e 0x19c4038868d0d32 0xc51289b50082 0xc31d8f928007)) (q (w 0x1c607385768083 0x175a094c1170591 0x39c14e8fc10222 0x426209cc6911712) (w 0x23a0bac0110d9a 0xe02080030c76 0x1066b08a450885 0x2520cdc4ed1035))))) (q (q (q (q (w 0xa8474641cb9e86 0x1db40db9046852b 0x23f44b389fd0d6e 0xd0c17683c4836f) (w 0xc667a087648593 0x1cc2196c7370705 0x2f21c1cbe7054e 0x33dc417439d802a)) (q (w 0xf7a222cb251656 0xcda228cf430742 0x2f6c2b944ab83de 0x1b346be44eb8ade) (w 0xa2c451466384ee 0x1c0e12683388d77 0xcf23bac1411a11 0x10743e447c7854a))) (q (q (w 0x1fde1528fbe883b 0xe00190e91475 0x206e6798ea90f05 0x207e506823b1421) (w 0x223e2c384e90ba1 0x14c214dcc650535 0x229628285d1089a 0x28d44f990cb13c1)) (q (w 0x293e176898a929b 0xc11d8ce91e45 0x142c2868f5094c3 0x298432e8f2294df) (w 0xe9c8174a618006 0x2a4e2a58996951f 0x29860018a611e46 0x2a7648f829521a9)))) (q (q (q (w 0xc7918a6121d1 0x2c0617989a094c3 0x2c564f582ed1389 0x22643078c5f0ded) (w 0x2aa44388b25155a 0x3c625a4c5df0d5a 0x2d3e39380e7192a 0x26325b7c1f71c81)) (q (w 0x22925bcc9bb05e6 0x29842c48f570b4e 0x2aa001c0030c7e 0xa8c06285330ac2) (w 0x2d3c3b140ab8a0a 0x18fe48e858f122a 0x6623fdc83b0ff5 0x2c443447db8fb6))) (q (q (w 0x315c11886f89077 0x8c653f889d0d62 0xcfa2d2c50b0b49 0x482452c6690e5a) (w 0x1d3a090c5f708f6 0x5342eb4a619fee 0x147628e8606969f 0x41ec2ddc5bb1871)) (q (w 0x3ae25edc77f1777 0xeec3be4bf7877a 0x14145dd8b4c980f 0x26fc27a86ba9777) (w 0x14145ed4c1193ee 0x15bc737853097b7 0xed43bf4c398a0a 0x234262bc5ab188f)))))))) (q (q (q (q (q (q (w 0x2eec7ab4c5f85e2 0x34da001c0031777 0x126c2bb4c659712 0x4bc0848b64992b) (w 0x28425b2c5710bae 0x12a42754c9d8a7e 0x11d47dc4cd580c6 0x3c0088d8c99b7)) (q (w 0x1fee3fd826899c7 0x3b74340834913dd 0x3b52679c74d0ea2 0x16ec2998a91159a) (w 0x23722ddc2550a0a 0x9545fb4acd88f2 0x16ec3bf4bf78efe 0x33de23c88b68b77))) (q (q (w 0x11844a8c5e712a1 0xa74071856e99f3 0x1ec03c86ea81c7 0x133c1ff80769a07) (w 0x33744f64d0589a6 0x429a683ca2b1362 0x177c4e24d09830a 0x124624887b89a6f)) (q (w 0x11fa3dcc0390a65 0x16c4c74d49899e 0x343c5074d4b937a 0x158c66d88dc9a1f) (w 0x2e441d4cdb8e56 0x355609985d89077 0x4c6aec53b10dd 0x3da46b9c011001e)))) (q (q (q (w 0x27f435b8a049aeb 0x363678a89ce9afb 0x282a6c9c53b13f5 0x3f6a6caca130d6e) (w 0x29945084dcd8816 0xa2c1a18bf09bc3 0x2c945768e769bc7 0x38042fb8c0a9beb)) (q (w 0x24bc14b903d0e62 0x4242605c3010e6a 0x274a6fbc2971ef2 0x381e4ea8df98a76) (w 0x2aaa70cc15d0075 0x2fc2722c8a310e2 0xa2c1a78e6385de 0x14ec4d589931382))) (q (q (w 0xaf2732c5df0c72 0xd3c0bc8c010a3a 0x21c446188050516 0x39944d48c11137e) (w 0x18dc8028639165a 0x401470385df0006 0xa28ec0030c6e 0xa2c5f84e659662)) (q (w 0x26ac4f389c105d2 0x3fdc2ef853b17e3 0x33144df4e678c72 0x399c4d489e51822) (w 0x381c2ef86390c6e 0x18dc802851d1cca 0xa2c722451d8006 0x13d459889cd1742))))) (q (q (q (q (w 0x278431c90051422 0xc2ef86371406 0x14ec504451d8a3a 0x18dc662c9fb200a) (w 0x27fa28ec0030a3a 0x405c5d44e078a76 0x399e7f389e29c8b 0x11d42c380e309d5)) (q (w 0x2832071c06300ca 0x39144fa4e079c0e 0x3916340823b140a 0x3bbc4e94e6b9c0e) (w 0x102c7fa4e8d93aa 0x102c25d4e8f940a 0x12ee747823b13fe 0x3a462828c0b0005))) (q (q (w 0x1ec0e38fe520d9 0x39bc2098ab30aee 0x17dc86a8f7b018a 0x18f428e82970e62) (w 0xc39a8505125e 0x24be2058a04838f 0x3aa62998ed90a61 0x40a276ec0391565)) (q (w 0x1a9c5184f158022 0x2a548284f19874a 0x1a940fa816b0322 0x14342858cdb21aa) (w 0x2a562bc872b0e5e 0x2a5486a8227212d 0x158e286850b0ac6 0x15da54ac7450005)))) (q (q (q (w 0x169423d844d18de 0x1cc415082a321aa 0x7c4172444d8a3a 0x2e845a441f18402) (w 0x201c4e74201947a 0x1e4446486ad1012 0x7c43388201218e 0x176426c84e3001e)) (q (w 0x3ff42bb80eb203e 0x273a075c18b070e 0x227414586ff1a66 0x232446584f50f9a) (w 0x414473390c72096 0x8ac22b825909b2 0x11e433086651c8e 0x62c86a80ab01d6))) (q (q (w 0x177439685f70bf2 0x157c05f8563089a 0xc1414e858b070e 0x190c2bc8e651eaa) (w 0x2ae0018a950a3a 0x2fe509853f1341 0x267a075c4a90d45 0x40dc055418b993a)) (q (w 0x7d40bf40ab8006 0x143428590d5033e 0x43520f8c72b0e5e 0x3b9a0fac2a10546) (w 0x8062ef8e451fbe 0x113651a86ad1479 0x3fec2af823b209d 0x804733455f957e)))))) (q (q (q (q (q (w 0x378473382850516 0x157c31e9005157e 0x14748018e650006 0x8ec69342018af2) (w 0x2ac10042859fbe 0x80685a8a368157 0x4144733823b219d 0x2afc00142018402)) (q (w 0x157e28e8e650402 0x17e429c8f7b0071 0x14142b787311cde 0x1e454745639c9a) (w 0x15c47e2828316ca 0x19861838a6f01c6 0x19846f08e6b1ccd 0x18f428e81f50ac6))) (q (q (w 0x29720face4d0006 0x1a045028d270816 0x158e70385df0476 0x1c8c4078d851335) (w 0x19867ef89b30bbe 0x1a044dc8d271a49 0x199614585df0476 0x1982403c8c30ea9)) (q (w 0x399c1a7828b0cca 0xc2af80db0a3a 0x1ddc2d187ac8cc3 0x348c5f08cd30f42) (w 0x203c438819502b6 0x1c8c451887f11a6 0xa2c2ef84f51986 0x28f45088ba1089a)))) (q (q (q (w 0x253c4c08a35136e 0x1984332c9e1122e 0x36c44781b9040a 0x190c73282010abe) (w 0x42420dcc0030a3a 0x31406381c1074e 0x36d475d8b27084a 0x157c18287290372)) (q (w 0x14743218e650402 0x105c05541b98006 0x6e431e81f501c6 0x3f3c78240ab8006) (w 0x38e40f823b13fe 0x7d405581f10539 0x3782055c1b90a3a 0x102c4ff41c18976))) (q (q (w 0x232443a8e450c06 0x3c120f8ce6714c2 0x2afc0f88a03089a 0x70428285310832) (w 0x14740558c2b2006 0xc0dc863d1cca 0x36c14585628157 0x2ac8028de11cce)) (q (w 0xc0dc863d0a3a 0x27fc1d28f048157 0x3c1450241b9946e 0x6e60dc823b1e32) (w 0x230c43a8ba91821 0x1a042ef8a611192 0x27041458eae8383 0x27fc42989c883e3))))) (q (w 0x177c4ee8a0d1fbe 0x1a040e08e8c83eb 0x7066f086a503ea 0x27bc0fac28b1d79) (w 0x27747ef89b31392 0x4bb8bbe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(3,14942159955973048942596),(4,9039904515644231999642),(5,17114521793),(6,968378385838784671),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,869299193029902486),(15,145140366901257),(19,1387139475112747028),(20,127006546550953),(21,1720444882751512638),(22,14362566807),(23,106663500726279),(24,1333096279584350215),(25,196819494387719),(26,1441187619047669777),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,68726657818669),(33,1121523314097201315),(34,1376393),(35,1638537),(43,15089778950057228369924),(44,4807512969243795248667651682418851),(45,11363446580124630417433),(46,229256563843149),(47,37783101313542318113333289),(51,13691617436),(56,8191340772507713495197),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,188186834760201105790816354310),(68,1071985916682657955),(69,136352864600151),(70,1080961229026328744),(71,16644636792),(72,864757653204049961),(74,71032472495102539003814066),(77,1080956278068961333),(80,9002961468658854281380),(82,122609909522583),(83,1099006967375159443),(84,1139544862318100641),(85,628949710880827589610196910183),(87,69953158760140547006117112957791944708),(89,93091900048575592447320089),(93,10182836931263069331474),(94,10470203538),(95,17047404670),(100,117658348609682),(106,8855247873136459685929),(109,16712114228),(110,10404224894390134603803),(113,41875550215046829379265634216939716711),(117,1135039063399309484),(124,14056842373115293614154),(125,8892389116999288766630),(126,11806208975238511067165),(127,69787045954232404243156014271750520836),(131,130869614444426742494085140),(138,129758010237125),(143,210015244001311),(144,1062978719441445059),(147,12175278980096028401733),(148,8154307658476785270941),(150,1072084487135500449676905406486),(156,72846525446940319024808123),(161,122060556337185),(164,1297054836638056472),(167,105563922088092),(170,1342104577746755623),(172,11363505128569255116836),(173,13208440770560141221967),(178,855787295844130979),(183,1720444883556851791),(186,8892393622246505341086),(190,10773132750418941878306),(191,68310876628332994337489059),(195,98967523492005),(196,94569275629730),(197,16913186940),(198,98967590576290),(199,98967590600869),(202,1612358492499599401),(204,1324083581899038754),(205,1085496718450712781),(216,1035923583082487970),(219,4746653360123539170862875938603080),(220,5152326321277028120732918719766598),(224,5111761503580291758629790854578279),(227,345768760240483910166660576525215342174377),(229,71032472495104188405473458),(232,12416589961),(243,470968576149796767899684002923542193684484),(245,6369414459848786694579663816376346),(248,4868308201248295970547196746186811),(250,3615931169354604257321),(253,1058459173606678686),(256,628949711138910850062463860839),(259,1342104578082299938),(260,1342130966160039973),(261,1342132618984276011),(263,71032583247640519694049452),(279,572019282264440880),(280,1914091971288031279),(281,6491123774564741343056225133461536),(283,990912328505049247),(285,69827377897575),(286,195721459155021),(299,4827755765672994872631162500858019),(304,117659019452456),(305,15532464787827211018281),(308,11215908654132681343016),(309,136905573802153),(310,11216124835161333678124),(311,9187347847901594689711),(313,13135135721761327120452),(320,864788446912544936),(321,1080978823360118984),(322,9372026971011154763859),(323,1085497267535339696),(330,104465954054307),(333,8191322758109136855219),(334,14832853164),(352,1116985074618114085),(355,63778437885496107359035550),(356,96718529974004236287385648),(361,112163139592373),(369,1121528814004437189),(389,16107880560),(394,1032509096227498427315477397611),(395,11363487116369768890393),(396,1139540462862434491),(398,41377110003993685955890780302894112945),(406,139103993299125),(409,8781636581767243186374),(421,132505916776608),(422,16980582593),(429,563006582632587305),(433,1541621604640814286542195166150660),(444,12765709898993713627162),(446,4464382312605236477972),(447,139104597401793),(449,9003065076740997472403),(451,1135012671898730676),(452,1663173),(460,1612350796187099174),(462,10940022933),(466,1080992568865448047),(490,1139547610761879745),(500,12175256455500821782597),(502,13909408017268712341533),(503,128451984265228652957433923),(505,104466155413658),(513,195717969240100),(516,229253677752355),(520,519972560238948002586793939903501582778372),(521,1035941177416278210),(522,13691822274),(523,13691846853),(526,1032473126219815922666714988611),(527,517250301749753892078388006708163721084932),(528,12027664488512367419458),(539,963883583378350274),(540,1035945575865450695),(541,1035945575462789314),(542,1035945575865442498),(543,14832672962),(545,208915598319661),(546,15385025941027131113508),(548,8707732500335073534116),(549,71334740848004541286244489),(550,9372081028500267327591),(552,7527140879617729355936),(553,126038708035597594008600683),(567,589327771199949475862355165379),(582,136901949825190),(584,195719647174733),(588,15705227370),(591,1040455772025512107),(592,1080985970185666720),(597,7010609527555859275949),(602,210015244394575),(604,4683329375904596346736868658192375191793876996),(605,594275903472719407414906847335),(611,15532428755181498605593),(622,13577312605488443662409),(623,1513254010252525640),(629,67103500542403732950991004),(632,1638487),(650,11364045562174008369188),(654,76171219015830337924849850),(658,11476992165),(659,66524279021585),(672,14057472925446804701252),(673,139652339662974),(678,8892199941622730186912),(681,1720444884026613839),(722,1058466322244468931),(733,9408915959963302158522),(758,231454378844210),(773,1541591888941272553707278082113540),(778,108207494832516212732911654),(799,1139541013625004219),(803,67103463590368790980288686),(810,10994736877532027912235),(811,6369414459848860486064506487029797),(814,16912449657),(817,8892389112048935887009),(818,345768760341848903163692312197778561736748),(827,134155586986131),(837,208915598319645),(845,138554573168874),(846,71939757254703061325463722),(848,138554371817629),(861,1860040527677186101),(866,63473212942080005790860637184259653638),(883,1144046262788374758),(884,112161730027669),(897,6936818042713390014618),(913,237501088940082),(929,136905573867689),(953,14093884489946221781051),(954,1004408832393609375),(960,1058450378654703779),(961,14351864145614343290884),(962,1139540462862344379),(963,14499438098204019703812),(964,132505916858575),(965,14647012050793696116740),(966,14794631044877875544068),(967,15089787958356128956422),(968,4612194985665668808784),(969,572015983461122086),(970,1121524415823651010),(971,3514709),(972,3547457),(973,1085496718383702214),(975,756671261677363240),(976,14315015698961427202052),(977,1657393389933035568),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,126940605530679197676290068),(982,14351918195407746891782),(983,1582216129875072045039775274549252),(984,14610172612439680614406),(985,129660762420795607546544150),(986,14646976031894496624658),(987,235235811468354868127023104006),(988,8191322758108666937490),(989,3252501),(990,3449113),(991,1139540462862434485),(992,3186971),(993,202318529044497),(995,846779545692692634),(996,126034132625999394608021571),(997,1117005970104868984),(998,231453774987314),(1002,3252517),(1004,3350821),(1005,1751925546499235874),(1006,9187577547976674386109),(1007,3252519),(1009,3350823),(1011,3449129),(1012,19932323896),(1013,3547433),(1014,3186987),(1015,3219755),(1018,1121523312151003272),(1019,8338770589565932830883),(1021,12212032834112997130280),(1022,3350833),(1023,235302065684530),(1024,3514715),(1025,3547451),(1027,1855551773201891388),(1028,3449141),(1031,3547445),(1032,3383611),(1033,3416379),(1036,3383643),(1037,1022656044101540738214270124036),(1038,193137991266184144307630505990),(1039,9298239994716450775126),(1040,106663500726277),(1041,8892402629995650359469),(1045,70730351788226115544768659),(1046,3416411),(1047,229254751731762),(1048,3219787),(1049,3318087),(1050,3187015),(1052,3252551),(1053,2545889393294543290374),(1055,3514697),(1056,3187019),(1057,106663500726289),(1059,927843789497942074),(1066,3416405),(1067,3449173),(1069,99517145071766),(1070,8855437075457966178504),(1071,1058450378587398298),(1072,1035934577795940454),(1074,106663500726296),(1076,20855925909872747059740678),(1077,128657223385194),(1078,12080996517),(1079,900826588974825544),(1081,544994935116857380),(1082,3449189),(1083,1603340847884443689),(1086,14093884489945752018975),(1088,197370860912702),(1089,4685968447310783823923),(1091,3383659),(1092,3416427),(1094,3137899),(1095,122060489203913),(1096,12885893184),(1097,1053948976305422442),(1098,196271215050844),(1102,3481969),(1103,1144020968852832382),(1105,227055728476210),(1106,71939794188723605390835866),(1107,1135013769598091388),(1108,873803891698974784),(1109,963876983758012502),(1110,139101174456474),(1111,7933005284634569121950),(1114,207266331328604),(1115,1071985919098699949),(1117,13208364209366475874383),(1119,72846451605904883659006127),(1120,1387144423317872681),(1122,1558297154291458074),(1123,73751264213560905136619668),(1127,314470926191660839755829436457),(1128,11363757331797856657449),(1134,76171182144862937689981130),(1135,17114652887),(1136,8781690634857503539346),(1137,113262516985861),(1138,75262569062031781549850772),(1139,589329282504779927391449628818),(1141,7158066364011812626543),(1143,66801195160903945496641682),(1144,864788446912536744),(1145,1040455772025438319),(1147,37782916629923850497703956),(1149,851282594758877330),(1151,31132348864501445294366740),(1153,1720444884026613847),(1156,8781713157805590323373),(1158,927837192025522216),(1160,626469296887544765651485155496),(1162,1139541013624758459),(1164,1896077572711030825),(1166,139104127639708),(1167,118210252177555),(1169,9002956967258451517603),(1171,1071984270166769859),(1173,122609909031058),(1175,139651399532613),(1177,131957099831405),(1179,195720318378052),(1181,58337681405933413941526703),(1182,127008827916394),(1184,115763945468106458602471492),(1186,999919526551707795),(1188,886437612311621326649788203072),(1190,945862361195968200433082531943),(1192,13355951675504417628234),(1194,1144042956669296749),(1196,113261375897624),(1198,231452701007907),(1200,927840490963058740),(1204,4612194985665668710460),(1206,104466222637226),(1208,1071985917487964323),(1210,1612358492768493606),(1213,563016481458626613),(1215,18776927656597554358921924727409786884),(1217,1134975279643926569),(1219,563016480049299512),(1311,1044962120431984809),(1312,8560329705973257412771),(1313,8855301915235832389696),(1314,3121509),(1315,1040435979473985686),(1316,14462598659850004201478),(1317,1582191371073917402547305542893572),(1318,68312389428000567644946627),(1319,810714457742712856),(1320,1040453574143393993),(1321,1711436585125814325),(1322,1711436585461358645),(1323,8781708649255677542556),(1324,34156213174254881468973126),(1325,200569863221943473470368251910),(1326,486442641329258546),(1327,130305752391836),(1328,14020390286112150356027),(1329,71335294313372198815359139),(1330,138551887888471),(1331,140200350539946),(1332,14499483139698522718212),(1333,122610244935854),(1334,139103053766828),(1336,139101912703165),(1337,1896144101419352132),(1338,1099007517198532786),(1339,3481957),(1340,486447589735604274),(1341,7121289991998116454554),(1342,999920078253678739),(1343,3481959),(1344,120960239272092),(1345,999917327796682898),(1346,140203907571919),(1347,139104597156043),(1348,1103486374928408746),(1349,8744747603266966757530),(1350,139104396091548),(1352,131404995747998),(1353,15436030054),(1355,1630371791967707210),(1356,1121520566123536562),(1357,1085496718316355754),(1358,5152356033651359766873393126113449),(1359,1630365194897940522),(1360,563016481123303480),(1361,1085495069048692899),(1362,1769969080590188548),(1363,17114579103),(1364,195720318345252),(1365,195719647010852),(1366,3383655),(1367,11363757331797856657444),(1368,9187518998432269516950),(1369,136901345722518),(1370,8523413693780588830886),(1371,118211459940511),(1372,136904768495797),(1373,4685981958111276711986),(1374,229254751617060),(1375,16712106177),(1376,1387139475112869893),(1377,15532464787827211018276),(1378,136905574121665),(1379,3088681),(1380,195719982514212),(1381,71032767728592055201939643),(1382,623994324130717185557332091084),(1383,36574175502958527894716457),(1384,544996034964029478),(1385,3383679),(1386,4686017990754640027704),(1387,2924853),(1388,3800335559696916586537),(1389,1751954682080706564),(1390,136904701288617),(1391,4464364296557258113044),(1392,130307833176236),(1393,1044962122310475815),(1394,9335137999664952705217),(1395,140200686035094),(1396,209465488818270),(1397,1121530461123182597),(1398,3416445),(1399,107605761626473150496022564),(1400,1121530463137570985),(1401,169881123831858),(1402,3481897),(1403,1711436584052072507),(1404,1085498367919382704),(1405,4685981960860928294960),(1406,106115422945430),(1407,1139515171880214682),(1408,1143983582705295413),(1409,1720444884227965007),(1410,1603350194404778020),(1411,968389381626019986),(1412,210015244378174),(1413,134705074331798),(1414,136902688022697),(1415,210564866080828),(1416,1603343596931948585),(1417,572023680512016440),(1418,8486367063999016386617),(1419,3449209),(1420,16712007891),(1421,1040453574143320214),(1422,136905574195401),(1423,122059750940866),(1424,127558852591779),(1425,495455339551440964),(1426,3416421),(1428,572023680512278584),(1429,3416373),(1430,16711688373),(1431,160950945671164982053787009060),(1432,2039989),(1433,136905574195431),(1434,113262516822174),(1435,8781695141208057897161),(1436,140203236507855),(1437,1071984270166999209),(1438,1612358493171146790),(1439,196819494158374),(1440,196819964190790),(1441,1612358493171146822),(1442,3121461),(1443,9002839869819446395026),(1445,37782326334113491792052260),(1446,17114521790),(1447,999920077515530397),(1448,1720444883556876367),(1449,139102986444981),(1450,8080529691030267969683),(1451,208915598811228),(1452,23892639749),(1453,8892402620649734488262),(1454,11585118262331840045082),(1455,208915598811196),(1456,886441239310459122617369034876),(1457,8707854108522142318788),(1459,136904768422069),(1460,140203907703006),(1461,4686036005154961498171),(1462,4686036005156035461182),(1463,8670956106328527184019),(1464,131954818097264),(1465,118211393167510),(1466,1040455772024987687),(1467,1085497268139327663),(1468,837768494858059833),(1469,15532644931812305838116),(1470,71939646596776409353797790),(1471,1139516820946329748),(1472,17114579137),(1473,1085495067438309552),(1474,1139544861982810305),(1475,1139544860841746589),(1476,132507057873052),(1477,4169446090902021226537),(1478,8892375605649106927791),(1479,127006345027734),(1480,16980353196),(1481,140202632339649),(1482,9335151499466705035458),(1483,3023205),(1484,869299193633956009),(1485,131404995748027),(1486,8560329682882036834440),(1487,13171484235866900537385),(1488,1135006073419169829),(1489,4685981960308554997801),(1490,1711436584052072501),(1491,208915598762076),(1492,1603350194404778057),(1493,11363739320698083385380),(1494,1603350194001715241),(1495,544997684500004920),(1496,208915598762044),(1497,23891632205),(1498,1711436585058926652),(1499,1603350193397932105),(1500,1612420065151172646),(1501,17114792155),(1502,8892402629447102578844),(1503,1121530460251791524),(1504,15532721519394854182953),(1505,1035896640953155644),(1506,231454446207012),(1507,563009333626634276),(1508,1612358492768493638),(1509,114856586804406360558354524),(1510,138551887888409),(1511,4685968450061442203684),(1512,195720318378020),(1513,139104597270716),(1514,1720444882482872351),(1515,1071983720075411619),(1516,1121494175092883606),(1517,140202632503511),(1518,1720444884228071518),(1519,13577312605488510672937),(1520,1603343594918682665),(1521,855787295844245658),(1522,549711574064342531236320092331),(1523,128658297348243),(1524,11584848046354197815322),(1525,8154402239017366552752),(1526,107605761581434954997710884),(1527,563012083210747952),(1528,4340911078564403486817399691771963),(1529,8154447284909244899501),(1530,3449191),(1531,9408974516104508063868),(1532,563016481458847800),(1533,1053937981860438183),(1534,136905574195369),(1535,206716306726965),(1536,1711436584052023349),(1537,1121502422839460000),(1538,230905831194684),(1539,17114710191),(1540,1711436585461702748),(1541,9187537021077720309928),(1542,8744621485983115149468),(1543,1720444884026400827),(1545,140203907670238),(1546,210019539738734),(1547,8117553791813754970268),(1548,8855437067760981762199),(1549,1657393389933281360),(1550,196828621234246),(1551,134155586912443),(1552,13577312604387119996969),(1553,11363464597822077575204),(1554,13577312604387119996973),(1555,128656686538949),(1556,32644797429120939409686569),(1557,15705358435),(1558,70730351792736862132076698),(1559,8191322758108935610527),(1560,140202162503839),(1561,9408924972659376513193),(1562,140203907539151),(1563,140203907309743),(1564,8486502193984647651528),(1565,16712106041),(1566,9298023808193998921884),(1567,16980582632),(1568,1878133001713328188),(1569,1022435323785953426),(1570,923343489412317364),(1571,17114579131),(1572,72846562340430663319314588),(1573,792320012706673068035182886953),(1574,131957302050973),(1575,586854307718535750471763902618),(1576,136904768422067),(1577,1040435979876712617),(1578,4612194985665668546608),(1579,17114554555),(1580,1044945627757215825),(1581,1085498365570457769),(1582,136902688047273),(1583,11363757365882918445097),(1584,7010609527555859161245),(1585,1099002568590942386),(1586,8892389113699948421276),(1587,11275280424),(1588,9150449850652828827709),(1589,122060489285782),(1590,1139515171880214698),(1592,1720444883825385566),(1593,37720698501265059875187144618802995238),(1594,1071983718196175011),(1595,1139547610761666747),(1596,71335294344894647226482863),(1597,869299194305052829),(1598,136904701313193),(1599,136905372475561),(1600,1085498367650930864),(1601,136904768495785),(1602,1711436585461702716),(1603,11363613216609780801565),(1604,1067481766225600674),(1605,139104060145845),(1606,9335110951675620638893),(1607,113261375971486),(1608,1004406083547447455),(1609,869299194036461723),(1610,8191349784655307579546),(1611,1860056472676556894),(1612,8560329699926614810820),(1613,122060489285830),(1615,1062978720179642575),(1616,111225344855154132972478505),(1617,1085497268139319472),(1618,1085495068512084144),(1619,1139544862318485692),(1620,38387564223372722646269993),(1621,8781690634858913194150),(1622,9298082356639026282652),(1623,1139544861915701441),(1624,8818561578617231671459),(1625,1139544861915447452),(1626,139101912670389),(1627,1044957722989633672),(1628,4169459615445604016169),(1629,864790095776915513),(1630,76473561119662243826942147),(1631,869298094726332586),(1632,8486358059002342211734),(1633,1878054926186668085),(1634,8486502193433616531558),(1635,8855491124149307170868),(1636,136905574113481),(1637,15121510078609214046209153087049875460),(1638,136905572745240),(1639,136905372786869),(1640,206716306628649),(1641,21103076649220553042591711637287256068),(1642,71637046152936537535758494),(1643,1747441190875791432),(1644,4464621033075992297528),(1645,76171182144862937354559699),(1646,13577312605486631624745),(1647,855786745484386458),(1648,96718234826099057001693225),(1649,72543150109230114643353709),(1650,2089281327771039405301756061679620),(1651,1878054926790713394),(1652,16107118704),(1653,569483248557709473859642834972),(1654,1693459025088544889),(1655,14647124667723489001476),(1656,92362533830677),(1657,14020606465495427686492),(1658,195718640074773),(1659,8781708649257691111597),(1660,13356357002219727183975),(1661,1144006672784990245),(1662,986399931912011934),(1663,963886331083407506),(1664,1603340845535633449),(1665,1080995317913796767),(1666,72241656596165144261968018),(1667,911196413097157770067122667600),(1668,1098981675319533737),(1669,11363487114170745634845),(1670,1387141124581662749),(1671,15533275520426828382258),(1672,17114734799),(1673,8855491103255029473344),(1674,115461271246285942704291899),(1675,195720318099492),(1676,8154307660125851435165),(1677,11585406543835483824178),(1678,8781695141208057782418),(1679,136355146301539),(1680,1333096278779002897),(1681,1387141124380196893),(1683,139652339056723),(1684,102266125508775),(1685,1769960285570908164),(1686,1612349146650714147),(1687,134705141186719),(1688,9372026982009962094644),(1689,8855473082259450224692),(1690,31132533349958230368206889),(1691,126455917600820),(1692,209464213651524),(1693,544968544220520489),(1694,132505916743840),(1695,136905372786872),(1696,109963243364404),(1697,1085495067035615368),(1698,9150639029325103300719),(1699,196271215050812),(1700,1076488967493869762),(1701,93094372470733871977480228),(1702,1823999633479925784),(1703,569519521387309359252769194142),(1704,2089303612203088261587729672962052),(1705,208915598368813),(1706,122059750891679),(1707,1878059875398467634),(1708,114859537981652103437107245),(1709,1071986469458690091),(1710,900826588974825559),(1711,9187564030580252770440),(1712,195720250826797),(1713,1040432680939102358),(1714,104465954103459),(1715,1071983720075411631),(1716,193132549993065123368197554182),(1717,9039990092833245061295),(1718,1099007515788984483),(1719,134156190892195),(1720,1053954476615459010),(1721,927851486079336535),(1722,963883583378145438),(1723,1720444882952659003),(1724,1053947873505157184),(1725,14462634706242028232770),(1726,9371999941715869622344),(1727,1711436585461309493),(1728,544994935116832809),(1729,14056689230934203318292),(1730,11363464594523139940377),(1731,1117005968963780728),(1732,209463542431794),(1733,109964048670784),(1734,9371999958213174616116),(1735,106114617516182),(1736,1333096279584350225),(1737,126457259802711),(1738,9371999949412451016790),(1739,170849024859902946555495235588),(1740,6166585413865649138679527527186440),(1741,1399617497595567998504921670402052),(1742,1139531664554631277),(1743,195720653922377),(1744,1121530461124231337),(1745,16644964464),(1746,1720444884227678255),(1747,1116998264529788969),(1748,202317723713553),(1749,75264229494198190269325506),(1750,138551887888505),(1751,616566079173800140566827647142),(1752,559607235438393309120177668259),(1753,1720444884228071486),(1754,134705074331846),(1755,230905831325756),(1756,16712007859),(1757,23891640325),(1758,136905574121529),(1759,89464679908407982143356964),(1760,1062978718233223331),(1761,17114554558),(1762,140202430963899),(1763,7121298999197572677802),(1764,9334921800491271078058),(1765,17114341535),(1766,107603032057855374236033097),(1767,14021128846211247677481),(1768,117572721930475793989894150),(1769,8855247873140889280564),(1770,1630372891680661546),(1771,136905372541112),(1772,140203236270255),(1773,140202632290463),(1774,5111642646526182857584522764189850),(1775,1121530463137497257),(1776,138552828035196),(1777,29621376097959591505469481),(1778,5152326321881675633144492010569895),(1779,13208364209366475989071),(1780,8670825501388973662362),(1781,11806208975238511042597),(1782,208915598630972),(1783,1139513522209980564),(1784,11806208974138999431207),(1785,11363464596172608692259),(1786,126039519534694910909194347),(1787,62266837916149897103655058),(1788,109963645739066),(1789,14056711752231344865312),(1790,37782916652445147639250992),(1791,37783101322573157069398057),(1792,8486331034105640403094),(1793,117659489460370),(1794,999913479371735196),(1795,131955758268528),(1796,1720444883825385534),(1797,628949711139081997844359790750),(1798,1720444882751307807),(1799,32644797429122588878479401),(1800,3984960626420970070057),(1801,130869614466960133793726489),(1802,104465551376441),(1803,11363487114170745593876),(1804,106663836426386),(1805,1062978720179380399),(1806,132506051117257),(1807,1139544862318362811),(1808,139104597450939),(1809,981873240057274514),(1810,130306960498860),(1811,1878060973500547109),(1812,136901614280841),(1813,112162871140533),(1814,1630365194897940554),(1815,13087506581),(1816,1042415032511587050742912393269),(1817,70126184003807081819349128),(1818,107605761446326966176481300),(1819,990912328102273171),(1820,8191345281054673428652),(1821,208915598770267),(1822,563012082405703748),(1823,195721459228708),(1824,986391685037899923),(1825,345766766418777594156807606696867746054307),(1828,1035952722691031239),(1829,9002839869819446395031),(1830,1058467972988494019),(1831,14093884491596361637947),(1832,1657386792527847503),(1833,73751411787513494544547986),(1834,1711436585125814331),(1835,1720444883556638767),(1836,1040437629546807465),(1837,11363464596172608667673),(1838,563009331411722281),(1839,1099002568590778546),(1840,4259929638372363518329334689455885696635027460),(1841,29621376075438294430982169),(1842,128108541468853),(1843,9372026955617991974970),(1844,1099002567986733237),(1846,1139544862318485724),(1847,126457461932231),(1848,117269973957713831009583108),(1849,206716306726953),(1850,67405695067783848804106410),(1851,940942033257674580739329335403),(1852,1099002568590942395),(1853,1720444882952658975),(1854,13691838661),(1855,4686036005154961473596),(1856,1720571878760570927),(1857,1148524019798319270),(1858,139104932954332),(1859,195720317820963),(1860,13691822243),(1861,9002839869819446419619),(1863,628949711139100025438351196286),(1864,71032989121046137913385128),(1865,1711436585125765173),(1866,37782916625420250870333460),(1867,9003047037051774238884),(1868,1148524019999719590),(1869,1139544860908855483),(1870,1116984524862701608),(1871,1004407182454997151),(1872,8781690634858308944030),(1873,927847088032825408),(1874,1035941175671111782),(1875,113262516986019),(1876,140202632470738),(1877,122060220809375),(1878,131405465313438),(1880,70126220951329077441478822),(1881,17114767575),(1882,1044945627757691016),(1883,1148554810620690556),(1884,1135020367473262716),(1885,1103503968926556361),(1887,1873567271357235262),(1888,8855513644349823500479),(1889,140203504681135),(1890,140203504943311),(1891,140203504885967),(1892,17114685615),(1893,5050889501158213557731571614933146),(1894,9039976582034362949807),(1895,855785096216961193),(1896,563012082741248068),(1897,195720318345284),(1898,113261375897751),(1899,107603253418795254672236596),(1900,140202632339607),(1901,102265051635863),(1902,9187352346552010293394),(1903,1080969472074686528),(1904,67103463608383188885553298),(1905,74054897792164145543757970),(1906,837768498012176421),(1907,4612172461069388365874),(1908,1103508917198708937),(1909,1053963822665654466),(1910,9187564030580252786884),(1911,495455339551580233),(1912,1121528813266215105),(1913,109963243085876),(1914,14362771508),(1915,117659824758836),(1916,4686035996358868475963),(1917,4686036004055584088123),(1918,38387453497865138430525490),(1919,12080586804),(1920,12080193588),(1921,13423247412),(1922,495455339551465542),(1923,119858847703092),(1924,4686036005156035239995),(1925,16443146292),(1926,314474553079809162431691186217),(1927,8228243258507733205168),(1928,8892393607402762928297),(1929,11031495253841127014404),(1930,8855365003568129228912),(1931,999917328870793417),(1932,76775645036653097404719207),(1933,140203236507823),(1934,963880284776161431),(1935,9187550532427431878822),(1936,119860459299015),(1937,9372081032906099441784),(1938,9187577526533513068691),(1939,9335124487216131555484),(1940,1040456319767822376),(1941,9408767323580660957334),(1942,73753219599959565679304852),(1943,76473561020567107294044308),(1945,8781695141206715383966),(1946,1085494517682479270),(1949,1139532216457994427),(1950,37555214400546700850356873061532393618),(1951,869297544769192102),(1952,139101912670395),(1953,112163139592379),(1954,140203236245679),(1955,139104060408019),(1956,9335002860335821774996),(1957,31132865413871204544430121),(1958,1139544862318362805),(1959,1139547610090717362),(1961,1053947874042003513),(1962,16711622793),(1963,2031830),(1964,1148549312122904727),(1965,963885232645791938),(1966,604170356437490934879188328594),(1967,127008827957394),(1968,623987975572856566946932818075),(1969,104465752776873),(1970,1044949476249747624),(1971,14832279698),(1972,963883581633183830),(1973,105565801160862),(1974,9408879927314972172446),(1975,37783101322573157069447209),(1976,106115490078874),(1977,5152326321277065131352594903883922),(1978,1085498917339250839),(1979,1076489519061254295),(1982,131406606360739),(1983,34156213169748530847621156),(1984,1144027566728003710),(1985,1085497266528575663),(1986,574474002033296809599849275558),(1987,1139540462862434497),(1988,8855428060561995792544),(1989,8744612478234171687085),(1990,8781690634858913095846),(1991,968380034703474847),(1992,72241878051680066983215262),(1993,1638521),(1994,1040449724778561682),(1995,8228216240208503783590),(1996,1040442027928871081),(1997,140201558565055),(1998,940911205944674543591455359102),(1999,140203907334319),(2000,8818543584560760995990),(2001,1085498917607686295),(2002,139104395632813),(2003,13758931104),(2004,1144036915328434302),(2005,8744625990132565426349),(2006,855786744947359891),(2007,1135019818724311220),(2008,1135033564565127261),(2009,508965587268436018),(2010,842270998262964375),(2011,14094393464882962882622),(2013,97867676172345),(2017,106180727463763285321739932219165940695044),(2018,1058466873409683663),(2019,1148531167496462499),(2020,8080529691030267969695),(2021,76170960522688434302558316),(2022,74962256307203669542961260),(2024,1099005316765728931),(2025,98964167139369),(2027,8117553796212875280533),(2028,122060489228460),(2030,9002880406064584868004),(2031,131955757547603),(2032,11585118262331840045098),(2033,886437612311621326649788104756),(2036,140201558532259),(2037,9002857884217955876921),(2038,38387564223372725196677199),(2039,76775940211555689762717816),(2040,1071985367463542883),(2041,1062978719843868847),(2043,864790092890742843),(2044,12483239994),(2047,74962256307206961366515768),(2049,138554573144173),(2050,8486502193434623279290),(2051,559611164336586053228418064542),(2052,8634067138824306417818),(2053,23204014903317512612516392423234927468730744291474),(2054,115459500160689885913399348),(2055,15638077637),(2057,1616862092596879419),(2058,8523323606392395554974),(2060,1711499815500619836),(2061,963883581633183865),(2062,120410684645538),(2063,105563922088091),(2064,92367097438265),(2065,7600927854263635689622),(2066,120410684907682),(2068,72543150109230114912059504),(2069,15704465514),(2070,9298212981914779746415),(2071,64684541913867622758465691),(2072,108207716346633456886612006),(2074,8486367034861287202880),(2075,16712106153),(2076,8191340775257029599394),(2077,8228234263402032414878),(2078,9187577542477304103060),(2079,968384434159239319),(2082,940911205944674543591858061438),(2084,4685954936513042653246),(2086,777501304935034428973220593690),(2088,76776087785508279439130748),(2089,8855473085557985108026),(2090,628946084140266739667870007454),(2092,206720266608681),(2094,1616862092395864126),(2098,12886220955),(2099,999913479439114425),(2101,140202632274095),(2103,9003006503005659103389),(2104,114856808354486429422420020),(2107,42207857228854686786719678552132247725),(2108,63778437917032849219960978),(2112,8707921672961711890605),(2113,64685132263722826260005019),(2115,1103508915050897558),(2116,544759813648946585956085104786),(2119,7084387462558729584693),(2124,8781713157804248031390),(2125,94905288791508336031121434),(2126,1085488469965807775),(2128,8855301916336417726528),(2129,9298240003516906070080),(2130,851282596168188059),(2131,1098981675319500964),(2132,945862964404499410738574770270),(2133,9371810779537410564153),(2134,8117553798411898249362),(2135,8486367067297953923135),(2136,106663500800151),(2137,72544183090872744565268586),(2138,8855274923878597517424),(2139,66196474077748241364140182),(2140,117660630065216),(2141,13577366650333441122352),(2142,927845989192417438),(2146,864793395117137981),(2147,14020390289414376366172),(2148,117660227412026),(2150,4612194985662782865449),(2152,93095774477390448622878779),(2153,1040435979876712623),(2154,76776087785532469634416786),(2156,42207857228854686786719669206484738194),(2161,8634062630824485150882),(2163,990912328102273183),(2164,17046683769),(2165,68311909709055914566508702),(2167,14020088508102268690485),(2168,628946084140266739667064602770),(2169,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184414581b51345 0x21d45fa87cd160a 0x177c5308c551192 0x7c427a8ff70d02) (w 0x274402f89ba83e3 0x12ec34081f1134a 0x1b7c80141f18d4a 0x27344f98bf71c22)) (q (w 0x18f40f889e1136e 0x370c1c7877b0382 0x399428e8b8117b6 0x3a42055c0ab0006) (w 0x13640a141c1838e 0x22743cc8c210792 0x1a9446588cd19b6 0xd2478482671caa))) (q (q (w 0x302c59689eb215e 0x1a0451489d9135e 0x289c28e8a230006 0x18f46c941438156) (w 0x7045048143038f 0x27aa0a1c0ab0006 0x19d44d78f6f165a 0x289c0a18a21074a)) (q (w 0x276428e8a231452 0x1dba0e0c0030156 0x4141a884db19a6 0x2f0c71e84dd0dee) (w 0xc54205889911a6 0x70431e830d13f6 0x25cc49f89071856 0x50c51083a50cea)))) (q (q (q (w 0x14745118a29144e 0x50e00180ab13b2 0xc04d863d1989 0x28a405589d90a3a) (w 0x2ac0a189c50156 0x1a947b789ea8287 0x27644d7877b165a 0x288c34081430006)) (q (w 0x71c0558a270a3a 0x50c0558bdb1412 0x1b7c51041c18006 0x13d46ed8ea51716) (w 0x16ec6ff8a0913d6 0x7044e2828b135e 0x1474511868113b2 0x95435280ab144e))) (q (q (w 0x71e0a18dc30ef6 0x3a9418ac1330941 0x28821a8c77b04aa 0x102c1a886df1786) (w 0x1dec0e3863d13f6 0x50c001851d1b86 0x289c0e089c5069e 0x2aa2055c0ab13b2)) (q (w 0x28c43398bdf172e 0x7063398ca88287 0x2f7a0e3c267045d 0x8dc66a422f8ce6) (w 0x3a1465a849d0946 0xd46399858917a6 0x13aa25dc733195d 0x29c454384a3046e))))) (q (q (q (q (w 0x8de5e98589170e 0x8dc1c281110ba9 0x16245e98e850452 0xc05587331cca) (w 0x15cc26185d68157 0x136e0868111185a 0x26f226ec3011d2d 0x271a275c9a317be)) (q (w 0x2ac3a4451d8ce6 0x158e2a4898e8abf 0xc045b345bb93ca 0x27c08580bc8cc3) (w 0x33fc70c8b468217 0x214e14b850d0a16 0x35dc537ccc311a5 0x3c42b84a8f89ea))) (q (q (w 0x3b8c6a480630936 0x2a56393800f0026 0x2a52593ceb70e81 0x1dec54283bb077a) (w 0x26aa54acdc316d2 0x1a443784b479cc6 0x1e418e871b0e32 0x44c14e814f00f6)) (q (w 0xc7627785d90ba2 0x26325a4cbf113ed 0x2d9e4ea8b658a7e 0x2a5418e84f11691) (w 0xc1c05585df0e82 0x2a562af83011fee 0x2d26504853f132d 0x53a54acb67152a)))) (q (q (q (w 0x17642e881130262 0x14cc5b4d00509de 0x282254aca950a0a 0xc1454a4b8789e2) (w 0xe3c0f8455f8abe 0xc1c1008dc30ef6 0x157c05587491662 0xc1c180820083e3)) (q (w 0x2cc418390d08403 0x1d3c46488090e92 0x288c4f586810692 0x157c05581f1152b) (w 0x2f0c0f889d89787 0x2f0e182874883e3 0x8020f8c1f10156 0x2ac3a087491d66))) (q (q (w 0x2ac54a81f10abe 0x3b6473342018abe 0x14c4299820113b2 0x2f0c0f8855f0a0a) (w 0x2ac59341f18156 0xc743a4420183e2 0x157e5088a65063b 0x36c4e683010e8d)) (q (w 0x157c4a688d31986 0x27840558201147a 0x284427a8a270bbe 0x8060558bc303e2) (w 0x28d422690131685 0x2da42afc9f3147a 0x10642998a2713c2 0x2f0c5ed85050a62)))))) (q (q (q (q (q (w 0x7c605581f10402 0x8062eb901f0ae5 0x20124a6c8d30edd 0xe12532c2b90d76) (w 0x8a411b8c4509b6 0x16241a88bd31d0a 0x40fc29843518e66 0x127434f44db8a66)) (q (w 0x2ac61f81f0952b 0x1ac46f886108157 0x1ac40cb861083e3 0x20c04283cc832f) (w 0x2c9e1148e248d63 0x388a052c52b0149 0xcbc852412f825e 0xfa624283e8865f))) (q (q (w 0x2dfa295c5b11f51 0x12140934b6985fa 0x2dfe2fc8c48824f 0x2f5a5edc4ef1dd9) (w 0xa2c84d4bd78bea 0x208e34c882297e3 0xa6a608c60d1e31 0xa2c74a429b8e5e)) (q (w 0x312639a8f24985b 0x43aa62ac2a5200d 0x142c85b4c6f8542 0x9be1d0826e993b) (w 0x65a654c01319c5 0xaa406a41978bd6 0x17ae14c8c4e81ab 0x3cba02cc1ff00b1)))) (q (q (q (w 0x1d744884c4f80ca 0x24460098e0a8ebb 0x40e2657c7351ca5 0x1e48174cc5a04a) (w 0x336e1528db099ab 0x3dca49dc3a11275 0xbf46fb4ce38e5a 0x214e393885299ff)) (q (w 0x40f2692c7371e15 0xc145404d498e6a 0x376e87390889b63 0x3c82639c72d18e5) (w 0x9343378ff3093a 0x50459a86291d42 0x16ac2f885b50efa 0x3d32126c6d90ef6))) (q (q (w 0x37de39b8fa51722 0xde2608c6f31821 0xa9402c437989ee 0x313e39b8c4e80b3) (w 0x40ea3aec75d18ed 0xa9c6714e0b8b7a 0x214e282885299c7 0x3c32567c2f7159d)) (q (w 0x5ec5544e118d52 0x2ac7ab4e198d0a 0x8de11b8b849c47 0x26225c2c3d90e35) (w 0xd0c14583171182 0x28445478a3c9c4b 0x444374a8f93e6 0xae2722c00f0026))))) (q (q (q (q (w 0x29bc68a4e478a26 0x15d405388fa94df 0x23ee1d68ec2814f 0x2812729ce6713c1) (w 0x2dda732c9e51aee 0x28da5bbc63709de 0x39945bb8a6f0d02 0x14ec53090a90ce2)) (q (w 0x228c41788c311a6 0x13d414582a9151e 0x2a3e1738c2894df 0xaf43d281530f15) (w 0x13e42898d590642 0x1f34576881309f6 0x35dc46a88d31012 0xe4c1a185830b0a))) (q (q (w 0x24e44f38a111df2 0x29bc4b58a131202 0x2e146eb44f98516 0x104227dc4ef1a7a) (w 0x28144b388fd126a 0x15e42c1867109f6 0x30043458e930886 0x228c41788c311a6)) (q (w 0x13ee14584f50a76 0x375c3388a8f1355 0x2d1a47ecb7718fe 0x264c47e89f718fe) (w 0xd3c14584fb1ed2 0x26ac73189f689f7 0x18e431b84f11326 0x13c61a7828b09f6)))) (q (q (q (w 0x31fc27dc0451c65 0x13c427c48fd89de 0x25e42088a3689e3 0x160c3408947121e) (w 0x30043458e930886 0x228c41788c311a6 0x165c278828b050a 0xa162d685a90b56)) (q (w 0x1992208c63711f9 0xc143a4863d1c32 0x14ec5018411146a 0x284427a88a310e2) (w 0x165c15484f9050a 0x388c2d585a90b5a 0x35f43b942858516 0x234c29d89e5140a))) (q (q (w 0x2352278c4f5105e 0xe4c205877714e6 0x284c4f389f71b2a 0xa2c3468d3d09e2) (w 0x8a41c281110ce2 0x16243b182a91d0a 0x38944d344f18e66 0x21c4402874310ee)) (q (w 0x264a27cc28b1146 0x1dcc46a8809062e 0x13d47ef89e70d5a 0x19c414584f91a4e) (w 0x4442788f890e66 0xd041548c45070a 0x3a1439987630452 0x128c3ee43858b12))))))) (q (q (q (q (q (q (w 0x1d8c1c284f194e2 0xa1439985891d0a 0x388c2d585a90b2e 0xf542788bd2850b) (w 0x2d9a1c2c7330b12 0x82a142cb49050a 0x35647f087a90fe6 0x16144698aed1026)) (q (w 0x3be477d87710b06 0x27ac513822d215e 0x241c4b98ea51452 0x16a42d685970bbe) (w 0x30aa278c71f0b56 0x265a27cc7331cda 0x345446a8809062e 0x13e42ef8a2913d6))) (q (q (w 0x1ccc2c48bd30682 0x1c7c2d5859709e2 0x13e61878c5c89e3 0x364c51484110136) (w 0x16a427885df1412 0x177c4ec44118b56 0xa1671182850822 0x3e7a208c1910919)) (q (w 0x2ddc77944f18776 0x3bec11d86711392 0x39b46994665937a 0x13aa3b9c9cf1b1a) (w 0x227469e89c90e86 0x1ddc77788d7137e 0x8a403381110ee6 0x3a145e98671188a)))) (q (q (q (w 0x36c33289cd0b12 0x16a44b089c50b2e 0x16ac4e783930b5a 0x19964e089bd0156) (w 0x137a3b9cd890e9d 0x29a3eec6ff0d06 0x2ac2d6830110a6 0x1d8c65a8a87065a)) (q (w 0x2cc433240a78b12 0x1d247148e328ccb 0x399c6fc863709de 0x29c4ec89d513c2) (w 0x26ec05585ab0b52 0x2afa053c0db0cca 0x29e053866581b6 0x23f623d81ff00e5))) (q (q (w 0x1c623c807118c9 0xb92480c5f71cbd 0x25ae14f82df1d96 0x163c7a08a8d0ec1) (w 0x191a4c9ce1f0b1a 0xee47514a6f88f6 0x3cec3b04a73876e 0x2f9c33b4a8f8ebe)) (q (w 0x2d265cf8876968f 0x1dfa5c2c29f17b1 0x2e7e2e083b98772 0xb725ecc0e7067d) (w 0x337c1014be7853e 0xcee2b3833a9853 0x19dc480803b1db9 0x3ac5454c658e6a))))) (q (q (q (q (w 0xb1419e40eb8d46 0x2a2e6c18750858b 0xb8219dc33b2101 0x2a3a699c0390076) (w 0x8a4075463f8c7e 0x3566114838c81d7 0x1bba6c1c227031d 0x19a45f3847904aa)) (q (w 0x37060ff8de51b82 0x24426f2c225031d 0x27226fcc3b10766 0x304465c451d8a3a) (w 0x27d451b89b91462 0x41745e44e1f9452 0xa7c1d88ece9c47 0x16f40088e0a9c4b))) (q (q (w 0xfd475a4e0b8b72 0x5b426e43f588b6 0x304465c8143139e 0x27d451b89b91462) (w 0xc1c62e41439452 0x28d465c89b688b7 0x137651789cd13e6 0x397e2bb8eeb0ae1)) (q (w 0x382e1838e251c15 0xa946b64c6b98d6 0x398e0638ed49adb 0x382c6358e251d76) (w 0x42c1624c6b860e 0xc0474b8d490a4a 0xa02162c5050532 0x382e38d87110492)))) (q (q (q (w 0xcf26b5c3b11ad5 0x68c0ee47038e06 0x1d7474d4e6584ea 0x1cd4162475d8e66) (w 0x250c4bb87ae858b 0x184351490b9216 0x374c4e6494380c6 0x17424bbc9c5139e)) (q (w 0x2a3c7a08dd38946 0xe32547c58917a6 0x58c804848d00c6 0x38e4856807311fa) (w 0x337c4a28339053a 0xa7c1d9896b067e 0x29ba47ec0ed00f2 0x1ca537c07900f6))) (q (q (w 0x29bc076894510be 0x399e54788fc94df 0xe642f803920f1 0x220c48684c710c9) (w 0xb9c183835901fe 0x34cc47589610836 0x229c4548843113e 0x6c01788611156)) (q (w 0xec44718c6510de 0x1cbc01c838f1d4e 0x47e08f83c68073 0x21844559049113d) (w 0x41e220dc89310de 0x294c7f144c7805a 0x2bb44a48b6110c3 0x1dbc46a88d317ea)))))) (q (q (q (q (q (w 0x11e46fc4865874a 0x435407789450aee 0x21be14f89011ada 0x3564429c30110a5) (w 0x1e04073856d21b2 0x143486a872b10be 0x238e85089ea9107 0x2bb476b8b6194a6)) (q (w 0x1dbc46a88d310ea 0x284c7778a049cd7 0x214c7354e8d9452 0x19bc33886a51d1a) (w 0xe3c6fc847921b2 0x143486a81ff1106 0x3784480886f0e56 0xb7a441c29f151e))) (q (q (w 0x3a461838e6b805a 0x3a445ef80e3135d 0x232c5fa889d1292 0x15e4703874d1192) (w 0x400c1fe85770ade 0xb41724e07874a 0x5a40b38e91867e 0xa7c6f08e0721aa)) (q (w 0x220c1c18a8f1d1e 0x33f42fd4e07983e 0xd042bc89230ade 0x234c57690190e9a) (w 0xec4432876f0602 0x399c60f8e07071e 0x3a3c1d290031bc2 0x40c2491c883151e)))) (q (q (q (w 0x6445fa889d0dee 0x40643fb88c91196 0x7cc19b8341044a 0xccc26c84e100ce) (w 0xa7c2b980e7098e 0x10ec286872b074a 0x3244b544e18a16 0x381e14f833f03f2)) (q (w 0x381c2b6856509c1 0x214c43244e18a1a 0x143486a84e1071e 0x400c74789230a16) (w 0x378473388830dce 0x341421c44e1951e 0x161c20b88dd0b4a 0x43542fb847b1c9a))) (q (q (w 0xa74593908090a7 0x83a441c47b1c9a 0x21844a44923853a 0x31e41128e4290c3) (w 0x83c429801100b2 0x16653e856f1f8a 0x25264cb823b1335 0xa940e58dd314c5)) (q (w 0x298e53e8e4d21aa 0x14fc63cc81f1411 0x1a947468dd39292 0x11e486c89710ce2) (w 0x298c1d183a11222 0x29f472690d50bf2 0x298e5478de109c2 0x2dbc3c08bf310a5))))) (q (q (q (q (w 0x2db47464e07853a 0x41dc56686710d4a 0x17e44294acd871e 0xe844888acd0e56) (w 0x3d0c5b78e070746 0x37842bc8587053a 0x13862708a8f14c6 0x37841d280e3170d)) (q (w 0x2a3c27090031d1e 0x24042b4803889c3 0x16a414f8c1f0cee 0x106a01cc4e10b5a) (w 0x29464e838f1d4e 0x218220dc50b0a1a 0x23544698bf515da 0x14ec4fe4853a1e6))) (q (q (w 0x17e471b90d490c3 0x18fc6fc80391596 0xa7c27085a91202 0x21ac3c98b868073) (w 0xcac17281910f27 0x16b42d4841b0aea 0x24ac2cb8543053e 0x2cd416f432b9c6e)) (q (w 0x106e14f8307170a 0x1d7c7a0849d0655 0xcae01c84e10ec6 0x21d45768e7710c1) (w 0x214c46a88d30602 0x400c63c8de121e6 0xa7c01c85430656 0x337a01cc4e10b2e)))) (q (q (q (w 0x162414e829f1bf2 0x13842d480390ac2 0xa140534039957e 0x327201cc039014f) (w 0x2ff401c432b814a 0x7640738c3c89c3 0x93c756833f066e 0x38e2430c07900fa)) (q (w 0x89c0c64a63853a 0xa745938f8a9597 0x2db62738ca30ba2 0xa0410b8221066d) (w 0x25642a48e449947 0x279c77789e49c73 0x15244cf4e4d93d6 0x16b46ba4e679406))) (q (q (w 0x10ec5ad4d758b52 0x322452f80190022 0x39fc1ac8e4c94bf 0x307c1fc843a9cef) (w 0x174c2b3856516b6 0x356421dc14f067a 0xa7c09c86a114be 0x4e62738e2111fa)) (q (w 0x88403082170875 0x139c09c87170502 0x388414f88fd1c72 0x4e601c84e11aea) (w 0x133c100858b1c09 0x4e438488fd1c72 0xe47108d750e82 0x169403a41399662)))))))) (q (q (q (q (q (q (q (w 0x2c9c4b642018112 0xa740f782710e2e 0x114c43f443b8ba2 0x27dc6be89fd0c2a) (w 0x21d46e645a593f6 0x16943a888c90c2b 0xcdc2b783410af2 0x92c0d485fb07fa)) (q (w 0x32741728c1f0322 0x138414f8e670192 0x251409c807900fa 0x403c10080391c42) (w 0x10e401c89450876 0xec43a0813900fa 0xb419f43fd8272 0x138614f8e908877))) (q (q (w 0x105c0738fad0401 0x8022d2c68f1712 0x169417188a501de 0x150a0cdc1fd0336) (w 0x24ac17281910f26 0x1f414f832b0706 0x66c2cb813900f2 0x1f421c80390e82)) (q (w 0x4e41d883fd0272 0x95412984e08073 0x2cc409c8039049e 0x16a42d68e388073) (w 0xcc487185748273 0x1adc5c3419b83f2 0xe655f80388403 0x29a100c2010931)))) (q (q (q (w 0x2f6461e40398072 0x3154198c18705c7 0x1f44418075054a 0xa9c5aa43fd928a) (w 0xa7423f819a8933 0x13862d68a6e8337 0x307a2d2c5ad11f9 0x29ac19580110bf6)) (q (w 0x2a3c31f85a90b5a 0x59c5f98c1e8657 0x6c40b2838d0ba6 0x25ac17280e720ca) (w 0x16a427189450192 0xa7c19585a51222 0x37fc4d741658e86 0x31cc4f58a23138a))) (q (q (w 0x13a4540432b89ba 0x16243b183751e82 0x131c6b68074871b 0x7f4480833f01de) (w 0x131e03c807d053e 0x307c0c8824b0655 0x1d0c14f8c9d05ca 0x131c801807900fa)) (q (w 0xcac5a380c88657 0xe342638143074a 0xe43a1816500f2 0x108c67e833282cb) (w 0x2d244db432b89c6 0x289c51a89f3139a 0xd6427589c88847 0x2bb444e874f11c6))))) (q (q (q (q (w 0x131e3b788d311ae 0x273c2fdcb491371 0x131c5148a3713ea 0x370435286710846) (w 0x11e4395902512e2 0x131c211479390de 0x5aa452d003074a 0xb5486c81ff1b06)) (q (w 0x1e4c395850d204a 0xe3c480886f08f2 0xecc1d88911053e 0x1e4c45281428f27) (w 0x1d0c1c689110b52 0xe3c01c83b30762 0xa9403a416582ca 0x290a1c6c7031c82))) (q (q (w 0x2f2c3a69071174a 0x1e4e7db88d315da 0x27cc4db81c1145d 0x59247eca3d146a) (w 0x179c32d41659662 0xe458e81649203 0x25244cf4039957e 0x4354195891082cb)) (q (w 0x21b40338cdb0892 0x13ee27c84fa8893 0x29a436c10b0679 0x3c1451340398072) (w 0x2a3c43740a79406 0xe42d380ab0a0a 0xa541fc8d3292d7 0x27de14f8e79060e)))) (q (q (q (w 0x29e51e902d014d 0x38c2521c1b91451 0x238c3a688c90372 0x27dc0a183a50846) (w 0x39bc2bb80ef12ee 0x30e42bc896b2006 0x2a3c28285310832 0x50e01c85a70156)) (q (w 0xe3c05387931485 0x15e44b590030286 0x141429884191872 0xe42d380ab151e) (w 0x6e6282886e8287 0xcdc19f82211ec1 0x3b541d882a504ae 0x1cc40b481671f6a))) (q (q (w 0x1b9c1c1803d054a 0x50c21484250372 0x2a3c28285330a62 0x50e01c85a70156) (w 0x59e7d18b890cd5 0x41940b4c4e70bb1 0x39bc2bb8e791c92 0x169c2828531163a)) (q (w 0x32bc0c1803c8373 0xa742bb8e2b01de 0x30e473785870b16 0x2ac14c85050a62) (w 0x2c3416242578b4e 0xa6439883f904ae 0x141429881b90286 0x2afc01c85a70156)))))) (q (q (q (q (q (w 0x381c6ac866c8073 0x161c2bc8acd08f2 0x50e14e81f70b16 0x356461e88832015) (w 0x50c6fc8e07128a 0x1642c5829d03ee 0x1ca439387250b4a 0xe43998de10e6a)) (q (w 0x11bc20b83fe80b3 0x420c14a90d508ee 0x1ca43938725060e 0x27ea0a1c0390e66) (w 0xe94801861501c6 0x64430b8d9281c7 0xc1c0a18be70832 0x23240768bf501c6))) (q (q (w 0xe3c5298009128a 0x31e41d288651c9a 0x1b9c7478c2b2006 0x378439a80db00b2) (w 0xb9202cc0390e66 0x7f475684991256 0x38e1d887291d9a 0x2444071900310a5)) (q (w 0x165c2d485ad0a86 0x1ccc39a8de100b2 0x1ccc0c540598072 0x3ab41fe41438072) (w 0x24440fe8ecd066e 0x42020dcc7290e4a 0x161c14e80951ab2 0x116c0dc8fc508f2)))) (q (q (q (w 0x1c9c392800901ce 0x169402c87350e52 0x28da0dcc0390e66 0x10046e98a291da2) (w 0x27d212bc63d08aa 0x131c5148a370bf6 0x1a94548867104ae 0x161c14e88dd20ee)) (q (w 0x138c7e284790af2 0x50c0dc838f1bf2 0x36c39387250b4a 0x16401c87330e6a) (w 0x1942c3820e8287 0x30f472190d48373 0x39c04a88831ab2 0x1ca43928009128a))) (q (q (w 0x4352107c7270372 0x420c66a82950656 0x40b42114257860e 0x374a162d003147a) (w 0x387c39a82c50e66 0x17421c1c0db0e66 0xcce27183330ace 0x244a282570705)) (q (w 0x50c37380590e52 0x95e01c87330b4a 0x15dc21f84cb08a9 0xa721c1c7270ae2) (w 0x132c0cf856f02fe 0x3bc19a833321aa 0x1c9c392863d0706 0x1ccc6fc84e30e52))))) (q (q (q (q (w 0x229470f43338072 0xec46fc832b0666 0x36c2d28257071e 0x16401c87330e6a) (w 0x244202cc1430dce 0x16b439985a901c6 0x50e1838e2481c7 0x43cc4698aed16c1)) (q (w 0x50c80182c51c3e 0x16a42d6891101c6 0x36c39980590b2e 0x38e202cc0390e6a) (w 0x4c21e841517b6 0x6e43998d6b0b4a 0xe4393872500e2 0x3b5420d407180b2))) (q (q (w 0x1ca4735800881c7 0xa7413d8b8284af 0xcae39385710aee 0x105c13d8d050e31) (w 0x2e142c3829d033e 0x3bc832802d0bae 0xc7407184e70656 0x1c9c39286390286)) (q (w 0xe439985a500b2 0xe3c5bd80fe8657 0xb940bc82e90cf6 0x224c410802f1086) (w 0x323c007890d06b2 0x3b5475180111f02 0xea017c0131d72 0x159c0d4841707fe)))) (q (q (q (w 0x17642ea82e509da 0x1c9421c9065005a 0x251400480590e4e 0x1694195802f0762) (w 0x1ccc39480db00e2 0x18dc18e402f8072 0x1ca439f8b6c81ff 0x33040168008863b)) (q (w 0x1ca403e8ca3063a 0x16407f802f0656 0x1ccc6f0402d8072 0x19ec1ac89ec863b) (w 0x27ea199ce771cfe 0x40d45e543839afa 0xe0c30a88c9174a 0x139c2e843338666))) (q (q (w 0x15e4199854287fb 0xb41c7831d07fa 0x1cd406d832b005e 0xe402c80ff00e2) (w 0xbe83285d4805b 0x27ea038c14301c5 0x8043b640e3836e 0x1cd4071861511aa)) (q (w 0x35ac2a187331bc2 0x165c02c854f1aea 0xb42d485ad00e2 0x3d5471940e38072) (w 0x38c31b84ef0e92 0xb601685a900b2 0x166394824b0875 0x38e182839f04ad))))))) (q (q (q (q (q (q (w 0x38c2d485ad2179 0xc1457e8be700b2 0x6e40e54059873e 0x1122071c7290e4e) (w 0x3b407386e70d36 0x244a280e3066e 0x38e7a187290e4a 0xb601c80590059)) (q (w 0xc1c038842f1539 0x37345e089a880b3 0x21d402c8e1f11c6 0x400c05387531192) (w 0x1ca419b820f0682 0x15e420c873501b6 0x3b461c829d17ca 0x1c9c2988e6f0aee))) (q (q (w 0xb1202cc7330b4e 0x30ac801816d178e 0x331445b816b02fe 0x1646fc8a9105b6) (w 0x1cd439987290e4a 0xa745f285790a66 0x39bc2bb80ed1872 0xb42d387270a62)) (q (w 0xe0c30740598072 0x21d45fa8dcd13f6 0x399c61587511192 0x1c41d883370682) (w 0x59c2ec84e71a9e 0x1ccc394814f00b2 0x15e420c85330e6a 0x30e414e8be50b16)))) (q (q (q (w 0x14c4737857701da 0xe401685a70e4e 0x61c198833680b3 0x31ac0638ea718de) (w 0x1ca4393872509b6 0x22053c7350e66 0x14ca07fc0ed027a 0x16475d8727014e)) (q (w 0x16601680390b4e 0xa747a18be5197d 0x1ca461c8e6f0b0e 0xe8407140a78b4e) (w 0x3aec778888f1daa 0x14cc07f8059014e 0x1c9c01685a70a62 0xb601c87350e66))) (q (q (w 0xb414285a70155 0x2aa016c03901b6 0xb601685ab18ae 0xe621b803b0c49) (w 0x16631184d30c49 0x29e26784cb0c41 0x18cc21b80430071 0x189475686208073)) (q (w 0x24740fb833a8087 0x16347a08a6d0b1e 0x2e3c70186ec8157 0x58c7e440e397ae) (w 0x3cca07fc62911ce 0x188c0d581631f92 0x5fe7c888e682cf 0x22604486dd0021))))) (q (q (q (q (w 0x189431082530dd9 0x4401e817e830f 0x25145378e1b0026 0x2e3c26790ac82ff) (w 0x15244d041b797ae 0x27f2100ca050397 0x17d43dc420f9a2e 0x30f480a42578be6)) (q (w 0x1ccc578875c850b 0xb6e14c8a98858b 0x264a18ec4311499 0xfdc01e432b8e66) (w 0x15bc2b880ed0086 0xec01e86248663 0x14341538f4e8077 0x94612886288667))) (q (q (w 0xcee32c888d0edd 0xe0e35486730bc2 0x188a20dc2550dd9 0x108e0218b351522) (w 0x10e6285850d0075 0x10f6285850d21e1 0xcf2224cc951055 0x132c5eb446f83e6)) (q (w 0x1b6c4b84477899e 0x1784354833a898f 0x131e23c84c68a87 0xb5631382d50e8d) (w 0x29f22b3c0631959 0x2a3a224c0ef0892 0xecc270458d8e66 0x5fc6ac80948b1f)))) (q (q (q (w 0x18414f858f0846 0x10e40dc82db1246 0x237204ac02d0b1a 0xec23d80130dba) (w 0x2520bfc423128a 0x6e40bf84e10746 0x2562c6802d0872 0x23720bfcd5509c1)) (q (w 0x386a270c8e108f6 0x29f45b7800f164e 0x138436e8e388b1f 0x248c141817f0b1e) (w 0x254318858d0372 0x3574455417f805a 0x5fc285850d0a0a 0x25601680950c62))) (q (q (w 0x2220bfc3b30845 0xb404a8ea714de 0x6e65c589a8812b 0x13864ff86a913f9) (w 0x1e41978f1d05c9 0x6bc14e81ef12da 0x191c2bb80790846 0xf419883f7084e)) (q (w 0x10e40c384491f2a 0x3a822c7c095005a 0x169620d83b10266 0xb7486980ed191d) (w 0x1cfc25085a50012 0xb431880950e62 0xb421e858f053e 0x3b4142443d812a)))))) (q (q (q (q (q (w 0x11fc2b785770b16 0x63a142c0190ace 0xcdc14282251906 0xa9416d858d0846) (w 0x3b400881f9202a 0x83a142c0191cbe 0x232443a820f9c7e 0x15e447e874d0b1f)) (q (w 0xcdc49d85d1071e 0x63c03282250506 0xa1431986310e7e 0x4480a81f902da) (w 0x3f448018e5f01da 0x163404a802d05b6 0xa0e21e82a50032 0x32c420d81cd10c1))) (q (q (w 0x68478f86ed0492 0x1bb468e41cd854a 0x7346f2901500f2 0x640c38437002a) (w 0x376c613845e839b 0x38a42c384e9202a 0x734715836f0586 0x10dc3a380150b1a)) (q (w 0x10f400c8095030e 0xa0c393802d0a0a 0x73620d8336830f 0xa940ae815f0c46) (w 0xcf40b18622850b 0x405403c80ed0dda 0x2540168187050a 0x38a0c3c43d054a)))) (q (q (q (w 0x540ae86290836 0x61c3188437012a 0x141421e8019005a 0x1bb45eb40e38506) (w 0x254071901500f2 0xb40c38631086e 0xa0c282843d0032 0x57c0e6862881c7)) (q (w 0x3fa0c3c2a502ba 0x5403c83a30dda 0x61a0e6c2a50032 0x4480a826f1bca) (w 0x1d043188437039a 0x1c9c28280e315e2 0x25421e80190506 0x1a443344095805a))) (q (q (w 0x2c6449140e383ee 0x61e31586c701c6 0x1d0407683b30011 0x2c9c38986d30026) (w 0xcc401d8a630442 0x18ac21c81870892 0xce2004c02d012a 0x10c0768db90766)) (q (w 0x2401680950c56 0x9be6dc8336839b 0x18ac03c81ef0846 0x191c1fb81cc8507) (w 0xec53180090506 0x18ac0c384390892 0x397a004c02d012a 0x2a8c00880ed1632))))) (q (q (q (q (w 0x18ac0c380090032 0x15ba004c02d012a 0x1b6c67b9025053a 0x1f3204ac4c708f2) (w 0x61e43a86090562 0x73651b8bdf1371 0x137480185410e99 0x188420086a5034e)) (q (w 0x3bc03b843107fe 0x29c2b785770af2 0x409416d809500b2 0xa0e2c6802d0012) (w 0x7363b781cd13e9 0x83c20581791351 0x1d34464887504e6 0x15e4107d00311fa))) (q (q (w 0x36c4a28a7d071e 0xb431886330b1a 0xb0c67187308587 0x1a6c08a831d21e2) (w 0xb6c04a858d0506 0xa0e0168009204a 0xb0e22e84f90089 0xffc31084c9082e)) (q (w 0x161c07780770862 0xb4053856f0aee 0xe7c4a240a7a04a 0x45418e90f10663) (w 0x409414180a70d36 0xb400480950b1a 0x29c0d68058814f 0x83a141c02d0012)))) (q (q (q (w 0x5ac6f28337071e 0x15e414e81f3035a 0x3f4406d82db012a 0x18c42c680a7054a) (w 0x2401682830c66 0x15bc26185d0863b 0xc76004831d07ff 0xa747a181f3197d)) (q (w 0xc7405382a50b0e 0x1fda18ec00907fe 0x7cc19e8225035a 0xffe152829d0aca) (w 0x39c2b68b6300cd 0xa9419b833903e6 0x6dc2628db0882f 0x6de0d6801517ce))) (q (q (w 0x2bb42058a5313c9 0x10c680188d31282 0x21d42188e3f138d 0x26e2218c76f11aa) (w 0x28dc4fa89cf1bfe 0x10c626e90030862 0x400c689858f14a5 0x26e221ec4311a62)) (q (w 0x10f451b89f500be 0x23f42188d312006 0xcd40b5816d00bf 0x15cc07381b7071e) (w 0x2542c681ad08ee 0x18c43198505054a 0x29c18e83ff0506 0x2d8a0dbc02d0012))))))))) (q (q (q (q (q (q (q (q (w 0x60c374433588e2 0xc042b982cb059a 0x6dc19a8e2b08ee 0xa0c3ca869b07fe) (w 0xb400480950b1a 0x1c9c05382a50032 0x2fcc14e4183863a 0xcd47a18416836f)) (q (w 0x1e5434d839f036e 0x6418e81831632 0x2404a858d014e 0x88c7ec4095805a) (w 0x1b4427387190e22 0xb400480950c56 0x227480181cc8013 0x2564618ad31196))) (q (q (w 0x2e82053c20f1a61 0x17c05380950e9a 0x18cc31886191892 0x15e426784cb05aa) (w 0x251453e8577071e 0x1cac392807701de 0x17c480185f50be6 0x17e2c6802d0012)) (q (w 0x18cc44c8bdf1219 0x1bb44758f3308a6 0x6c453889f1152 0x112449e807500e6) (w 0x17d42f9872b00be 0x242f8858d2006 0xcc403b405f805a 0x3ccc3188d72812b)))) (q (q (q (w 0x1d40398f690dda 0x17c04a844904ae 0x17c42fa85f30e56 0x1c94599802d0012) (w 0x16a4004c02d0012 0x92c127862280bf 0x29e6cf8a04812b 0x60e12482450c45)) (q (w 0x126460f80c9210d 0x108c2d39055012a 0xb402f80090b5a 0x29ac007803a836f) (w 0x11ec01e41cd8b5a 0x1b740fe866f0932 0x108c0e681b7041f 0x17c00485ad0086))) (q (q (w 0x30a419f41b7805a 0x95e14f833e8493 0x95a128c41b04a1 0x127c12884991e7a) (w 0x1a6c08a805f0012 0x2f9a08ac1b7005a 0x187c60f873f0762 0x6dc02f9055022a)) (q (w 0x242d68115805a 0x1a946548dfe84a3 0x3a8475c890d0036 0x29ac0078ea312c2) (w 0x3ac1c642578b5a 0x7f4337856b08f6 0x95c075ce1b0dba 0xb6c02f800904a2))))) (q (q (q (q (w 0x6de01681b70c66 0x7e407582e30509 0xa942118011202a 0x217c376816684a3) (w 0x94403c80ed0282 0x3a9c19b4251854a 0x4480a81f91bca 0x6dc15282510c66)) (q (w 0xb4004805f05b6 0x3f44128873f1a5e 0xb416d81b7054a 0x95a0dbc05f0012) (w 0x10e4878863318ca 0x17c004802d203a 0x6dc286850b0e5e 0x95e21b8c7484a3))) (q (q (w 0xcfc21182550c62 0x36ba0fcc01103f2 0xcfc42f81630dda 0x9440fc80790282) (w 0x1cbc28585050ad2 0x17c004802d036e 0xcbc239857482c7 0x1ccc2c48bd31e82)) (q (w 0xb41998f4f21e2 0x242d687330c7e 0x18fc87841b782c6 0xccc39981b70a16) (w 0x3fa0dbc02d02c6 0x217c37681671b56 0x15a40fc80790282 0x641528fd118c6)))) (q (q (q (w 0x58c3998333036e 0x17e004802d00be 0x3fe26884d50c41 0x1a843a08d591511) (w 0x1b4c04a81830e26 0x18ac07f84230026 0x3c04a849882c7 0xcac21181630076)) (q (w 0x18ac21c82db01fe 0xb402f80090b5a 0x108c1078f3282c7 0x58c363879b0b5a) (w 0x2402f862b01fe 0x16b40084163805a 0x18ac07f81631546 0x17e004802d00be))) (q (q (w 0x40644618c9710d5 0xd0405f830b1cce 0x109c13780090b2e 0x1264021803d1f2a) (w 0x3fc2119055012a 0xe20b1c02d0012 0xc3c0ee844b0b4e 0x15ac7a1869b1bca)) (q (w 0x6ac19f83370ac2 0x58c00c82a5202a 0x60c021805f05b6 0x108c82a80950932) (w 0xe6016800901fe 0x25401c872f1ce9 0xb407f90550846 0x379449d40398012)))))) (q (q (q (q (q (w 0x16a41529055202a 0x4541528fd10e7e 0x18cc02f800905b6 0x7e201cc02d0072) (w 0x14142b490f10b52 0xe4397850b0a1a 0xb1201cc009005a 0x17c0168039073e)) (q (w 0x16a410781cc8073 0x16a421180430112 0x18c40758e388113 0xb425d85a90112) (w 0xe6004805f0072 0xe4044c727157d 0xe600485ad00be 0x114204acb0f0ed9))) (q (q (w 0x9dc5c68c810b9a 0x440e640eb8da6 0x18ac02f80ff01d6 0xe601680090072) (w 0x1e403982a70491 0x242d6803880bf 0x3ae39287408073 0x71c45441158072)) (q (w 0x24f4794801b113e 0x38da0b1c5f50be6 0x59e2c48f41150e 0x159c24c8cdf0335) (w 0x3c62481670762 0x3bc007870301de 0x242cb85a902c6 0x17c42f9872d0e4a)))) (q (q (q (w 0xe408a86190c66 0x1c9455f4163805a 0x4520b1c1630072 0x45601681630c56) (w 0x58e216804507e9 0x454076814100bd 0xe42f985f50be2 0xea004c02d0012)) (q (w 0x3f1c009800f01d6 0xb42d58b39076e 0x367a01cc0091b86 0x24347228bdf172e) (w 0x19d401c86330c62 0x4c00788930036 0x1a947e38a731d72 0x1dec59c858d076e))) (q (q (w 0xb412685ab1b86 0x371400440398012 0x1b3c79940398072 0xe43158c37150a) (w 0x245cf8009005a 0xee7ae88c68073 0x18945488c5118a5 0x18cc0d383071e3e)) (q (w 0xc1c7588c5281d7 0x16fc59c4115834e 0x66e174898882cf 0xb820d5c28b165d) (w 0xa847e841b78c32 0x7362f98730838f 0x28e20d2c1a50c4d 0x30320eeca2d0cf6))))) (q (q (q (q (w 0x89c38a41f9989a 0x75a0efc27b03be 0x11422c420f8c6a 0x2fe47e542498c82) (w 0x9be444890084a3 0x18c239807301e1 0xa0e5a08a2681e3 0x256a142cb271e59)) (q (w 0x1d7a14ec95f1b22 0x6920fcc76303f2 0x1aec45841a58c6a 0xb5613389b6858b) (w 0xe2a16dc3431a75 0x3d0c16982290222 0x29a2171c3db07c2 0x102c500430b868a))) (q (q (w 0x3fa47cd9028863b 0x19e437c432b877a 0x20cc3eb432f84ca 0x86610c82028663) (w 0xcce06f8153064d 0x3b8400780f108fd 0x32ba078c00f1cbe 0x17045534335a0de)) (q (w 0xe2e7fb89ba868b 0xe3639e8c411165 0x9a613487fd10a1 0x269a1dbd06b1699) (w 0x4444940918122 0x3a8a1fac013001e 0xffe2d58b81068a 0x16ac009801101e1)))) (q (q (q (w 0x18d46cf8a0081e3 0x232443a8bdf136a 0x308220bc8cb113a 0x3dc6b4442389b2) (w 0x4c78a40f7823a 0x1a444848712823b 0x26a443a8d9e8863 0x39547b788c91362)) (q (w 0x18940758631086f 0x211c54886750e56 0xcac1fa80f11d5a 0x370c1a28bf707fe) (w 0x304c01c824d06a2 0x1a9401681671e36 0x3ae5dd85ab0ef6 0x137c0be87d910a1))) (q (q (w 0x59e3548e2c81e3 0x9364ef8c2d1395 0x32d2195c3070e91 0x1d8474283458b22) (w 0x13dc50f43518e6e 0x90c123833687ff 0x13542ec44398502 0x31e4509443d8992)) (q (w 0x115c21f85d28893 0x13d4503444b89d2 0xe64516445189ee 0x14c21ccca33144a) (w 0x96c7e144538b62 0x45212dc3c5078e 0x11662f883c78c66 0x11c63948725078d))))))) (q (q (q (q (q (q (w 0x11ce3c183570f41 0x20bc20482bf051e 0xdcc5c8447f9656 0x1ccc24cc7610ebe) (w 0x8340da860a8977 0x6d655486f91d0e 0x398a106c3e70841 0x14ac29985310852)) (q (w 0x1d0c0a18727017e 0xa2c15f89e319f6 0x20241758317016e 0x28a40bc8b048287) (w 0x1a045bd43e78c62 0x69c55a44c782f2 0x1d8c34a8b908997 0x1506319832a89bb))) (q (q (w 0x11ba2b0c6831ce1 0x423c47b446f854a 0x68c7414565985a 0x60e0c18b8c8ad3) (w 0x382a2b5c57d13e5 0x19ec50b456d89da 0x255451e458d943a 0x349c07584508b1f)) (q (w 0x231c04e803a8b4b 0x27679086668077 0x36da185c3470615 0x291468045ab96f6) (w 0x1ae432c45bf8e9a 0x1ccc3a245c188ca 0x174e089814e8b9b 0x10422fdc5d10bb2)))) (q (q (q (w 0x4fc29a4411871e 0x1c9c30ac0ff0086 0x332430bcdb50e4a 0x10a30cc42d0c62) (w 0x165230fc52f027e 0x7dc79341198232 0xdc6a1462380c2 0x44009800f007a)) (q (w 0x191e33383f48c7f 0x361c31f85471c89 0x1adc5de83f48c7f 0x13bc22b43f58d4a) (w 0x2ca43978fba8cd7 0x2c1c76a8c8f07ea 0x3a9420a838900c6 0x18b433585970a56))) (q (q (w 0x3da47228c431506 0x3b5431f853d0a8e 0x4c007803d006e 0x361a01bcd870022) (w 0x4c583803da036 0x2ca21fac011001e 0x165c29588eb1f76 0xfd4397803d1506)) (q (w 0x323c6c380370036 0x4c008800f1daa 0x2c1c39387448037 0x4c00780110036) (w 0x19c43398646806f 0x24444868b9517be 0x235c44e87410c7a 0x323c55886ef0eda))))) (q (q (q (q (w 0x1c9c2cb8ed51886 0x14ac47585b10de6 0x6c58385051506 0x38e4009800f0022) (w 0xf41828ea2807b 0x38e201bc0370036 0x1c9c01b811d163a 0x3c008801b160e)) (q (w 0x18dc6a1400f8026 0x3da429f89588023 0xa2c7a5400f801e 0x126448a84dc8027) (w 0xe7c14f82e48037 0x1ec43618610806f 0xa34147878b19ca 0xe04645403d8e3e))) (q (q (w 0xede2d883b687eb 0x3b1c00783af1861 0x1cc00744dd91f6 0x2392039c07700ea) (w 0x19c19a811702be 0x12a414c88ef043a 0xdc464587330ec6 0x18408b88e480eb)) (q (w 0x17ac04f8c4e80ef 0x5403b8cb300ce 0x1ccc3b184a90532 0x1d203bc3711916) (w 0xb3203ac0770072 0x102c4c840778602 0x45e2a489d2813f 0x32ca19acaf31a95)))) (q (q (q (w 0x3a308c7630b26 0x1bd41e6463f877a 0x191e18389b0879b 0x19e600785b51d89) (w 0x1dc234dcdcb11f6 0x3a120c76d0482 0x38ea2e1c5c50b86 0x174c2e840f981f2)) (q (w 0x174e10b808c8b8b 0xf7207dc5f101f5 0x1b4400746a194e2 0x18bc07d46b98da6) (w 0xe8c1ef46d3834e 0x13b438846e99e86 0x197c31046ed8d1e 0x1bd63548a328cbf))) (q (q (w 0x1ca38cc141185d 0x23a3a9c50d0a16 0xe8c007408f9f26 0x1274790865e8f27) (w 0x10b4047465f8be2 0x1cbc05047959eae 0x3fc02140a18e4e 0x1ee6113818881ff)) (q (w 0x3d5c3ca80c50a69 0x152c59489a08faf 0x38ec6368a388fb3 0x19cc467841713be) (w 0x286c4da89f1145a 0xbf43ec8a331476 0x1b7420d90d305ce 0x132c6b3862d0d4a)))))) (q (q (q (q (q (w 0x3d7c14b80ff093e 0x16bc2d887d7001e 0x14c42cb813f0b4e 0x23c7ab87950a6a) (w 0x19cc2f08bce81ff 0x32c45198a2d02da 0x28ec31686a50dba 0x16c4007804311ce)) (q (w 0x1cac2cb85af0b66 0x142428380730e5e 0x3d9c1428b908087 0x4fe1bd8b530ec2) (w 0x115a142c4a30d3d 0x1e4426c8417963e 0x286c28386810afa 0x4c47b5449f8a0a))) (q (q (w 0x10fc253844b0ece 0x89c658444b882a 0x31c7bb800f0d3e 0x13a42648cb51916) (w 0x28e409f844b08ae 0x1cc39586a5093e 0x28cc0218b1b0a0e 0x14243168635008a)) (q (w 0x1cc5eb87270e5e 0x112021c5090a0e 0x4fe75a86250342 0x141c039872b0086) (w 0x3d6431440438a12 0x1cc2d88b1b035a 0x3fc39585070a12 0x112e04787951eae)))) (q (q (q (w 0x336224fc0c71ead 0x227468386258ce6 0x434a3ebc73d1172 0x1f5c007841b05ce) (w 0x11420b84d90992 0x105a20dcf770d4a 0x127c20d8cff09c6 0x18d4022872f0c52)) (q (w 0x4fc3168ce90896 0x1cac283850900e6 0x3d5c3ca808f0086 0x2662021c0ff014a) (w 0x10a09fc9a10d52 0x141c2848073035a 0xb92021cf5701fe 0x3c4738ead04aa))) (q (q (w 0x10c29b8b730b66 0x1424283872f0e56 0x3d5c3ca808f01fe 0x14d430f85308087) (w 0x10cc30a853081ff 0x2dac4ef44178be6 0x106e51c8a3b13e2 0x1f1a225c5e919cd)) (q (w 0x50c497449f83fe 0x15f46f68e3d1192 0x268451b85df06b2 0xb451489f5143e) (w 0x3eac08780668bd3 0x126c79046158672 0x2aac158851e8c3f 0x18a643a88570f9a))))) (q (q (q (q (w 0x27fc501823b13f5 0xaac0f881988f2b 0x6d20f8c1570c16 0x7c20dace190d0a) (w 0x1f7c303860b055a 0x15fc0da87a51b2e 0x7c60ab85df0af6 0x2bec54f81e7040d)) (q (w 0x1fc4422846b0ce6 0x36a404b84b70f16 0x222444e88c50aaa 0x55c46988d7105a) (w 0x2d0c3e680330eda 0x2fd427b8b3d0d5a 0x177c203840d004a 0x1f1e51f8d628c17))) (q (q (w 0xefa3ebc63d187d 0x37a23ecc07b00fa 0xd6472d47f78762 0x142428380728ffb) (w 0x149443682cc9043 0x1cd414c83010596 0x19bc24e847c8597 0x1cac28385050cd2)) (q (w 0x20ae36d8caa88fb 0x20ce33484cf0cd9 0xa6419e48438e56 0x1e1c2028a68908b) (w 0x214e4108532880b 0x15f45768b5f1431 0x21863b78e7f11a6 0x1abe35788bb0ded)))) (q (q (q (w 0x4c6099813105c9 0x124c203872108fd 0x21dc3038e170576 0x5e42ef8b251656) (w 0xd5c6cb447f85d2 0xaec01382bf051e 0x1b3400744939c2e 0x4d42e846cd8d96)) (q (w 0x2b2c38a48658bb6 0x9d4732820f089e 0x18bc3138f35001e 0x6340ed420f834e) (w 0x83c7ad804703be 0x3d7c2fa8627018a 0x358c09e8eb11eea 0x76e0d3862f18a6))) (q (q (w 0x205a0efc2a700e5 0x16dc007420f9002 0xf8c123808c854f 0xb5c7d0481787ba) (w 0x16c41de87450ef6 0x16d4153486b969a 0x18445938350854f 0x16d4007486d865a)) (q (w 0x220e1bd876490df 0x83e194820f0ab5 0x9c70b8473057d 0x2e046e5886e8653) (w 0x1e7e3cf89a288e7 0x18562548b270c29 0x3a437c4f108e5 0x44c42e488d875e)))))))) (q (q (q (q (q (q (w 0x262242ec4a100c6 0x224e4d4888f8a92 0x16c43bd861b0a6d 0x227e5e2889a8c37) (w 0x22452c5e11efd 0x5c40f448a78ed2 0x29243f788a502ee 0x222454f8e2d08ca)) (q (w 0x257c3398bdf1132 0x7041ca83971252 0x229c4e141779972 0x32e44e589bb02ee) (w 0x2f7c44d8b171ce6 0x36c5df41778ce6 0x294426a80fe914b 0x285207fc631085a))) (q (q (w 0x273a453ca090b32 0xf7a454c9e30516 0xa9c3bf43af875e 0x275a45bcf9f1157) (w 0x268a45dc9e90726 0x18fa463c9a50516 0x13c668888b709e2 0x22de03d80790de1)) (q (w 0x233e4fc85491329 0x237661f862b0059 0x26a44f2801313f5 0x28a2470c9bf13a6) (w 0x278c4fa89b90026 0x1b3438b48e3939e 0x23ae27b899491cb 0x27e2477c4f71359)))) (q (q (q (w 0x13dc50a48f789ee 0x2aac56b805a9213 0x1c8438e82ef02f2 0x18dc47b863911de) (w 0x23ae46e88eb187e 0x23744758b311e0d 0x4c710898c91bb 0x1ccc2b18f010a92)) (q (w 0x30fc31c888f11ba 0x158c2a489968ac7 0x158e6fb8c3f0c56 0x1ccc7108b3111c1) (w 0x18dc2b1862b11ba 0x378a2b1cc3f0c72 0x27ac4d789d905d2 0x1644538488f938a))) (q (q (w 0x158e1a6856291bb 0x23ae4d685991371 0x262466680131315 0x1ffe14587fe91ef) (w 0x11f20d0c1a11569 0x27ea23ec82103f6 0xb5c3a2488f911e 0x3fa4269890d8a6e)) (q (w 0x1c9c5a685b10ef6 0x1ec2fd49119042 0x190a209c413098a 0x24562ec84c589ce) (w 0x53c48a49238226 0x245639387411246 0x1d0448a84c50ba1 0x21740a744c58e4e))))) (q (q (q (q (w 0x13b42ca44a18942 0x53e0a785d50bb2 0x13cc39388f71319 0x30ac44788e10a92) (w 0x32c4637885d88fa 0x1cac0a78061031e 0x3c28288210e5e 0x14dc06384c50942)) (q (w 0x1d1418385070826 0x12842b184f30e4e 0x104c29b80c7098a 0x141c3938745060e) (w 0x26f417a89a2829f 0xbbc17589a6831f 0x66c4c5418f831e 0x26fa0cdc18f131e))) (q (q (w 0x5944d044138a92 0x13162a4879482cb 0x2f344bb81650bd2 0x1cac1e345e982ca) (w 0x43344d143c78e5e 0x12821c5c9c90716 0x954007488f862a 0x18ac3ec888e91c3)) (q (w 0x10f426485c491ef 0x31c5eb84a10b8b 0x18ac4108b8f0a5a 0x26f40e089c88943) (w 0x10d4486452d938e 0x2c6425088f71d4e 0x24444108727029e 0x10d62a489a8829f)))) (q (q (q (w 0x2e3a250c9110bd1 0x208439588e71efa 0x29429485090a0e 0x190c0a785af0b66) (w 0x3a9c12a885c8a53 0x13cc294862b20f2 0x29428485071042 0x53c2d785b3001e)) (q (w 0x7b45c881f8814b 0x73c0b582c703f6 0x18e40ce84a10e8a 0x1c9c39580a50c66) (w 0x16cc00788210e5e 0x1c9c3a0814f0b5e 0x2632052c727157e 0x1a042df4117822e))) (q (q (w 0xd6426388c8829f 0x53a0b5c2e914aa 0x28c079414f8816 0x93c533833f06ea) (w 0x135468186eb1e56 0xa7c1da8c470efa 0x73e2198926833b 0x127434f82290ec5)) (q (w 0x7b674285630e66 0x19c1a884a31501 0x2460b8fd11e92 0x1ccc01681ed01d6) (w 0x142c0e640bd817a 0x1ccc60b80bd00e6 0x7b401680eb0012 0x18c62687be817b)))))) (q (q (q (q (q (w 0x1ca05ec563017a 0x7e20e6c5f30bea 0x3ac0048733017a 0x32c412b40bd8ac6) (w 0x318c11b81390b52 0x30fc31887310a16 0x3794398850b00e6 0x31343b18b53182e)) (q (w 0x73405e83d515e2 0x3ac004873303da 0x2b1205ec563005a 0x3b6c3988305036e) (w 0x29c45438575182e 0x1ccc1ea8c4d0ec6 0x158c01680eb0012 0x352209cc0bd0a1a))) (q (q (w 0x1d8c1148a951fae 0x7e456e850d0ebe 0x2f409c87330012 0x262b1802d01d6) (w 0x2205ec3071bbd 0x150401640098b12 0x2e7410f818c8273 0x3fc59b418d8fea)) (q (w 0x6de271845c81ff 0x63631983070319 0x28dc4bb83e71371 0x208407f41cd8c7a) (w 0x18c421681631642 0x58e759874081ff 0xafa0f6cdd908e5 0x3643d741fb9b36)))) (q (q (q (w 0x8de0528ea8843f 0xf6c089822300cd 0x180a12bc4a907ba 0xb1e38e874d0a22) (w 0xd4616e824508e5 0xdac74d82570ec1 0x1a4c055812087ab 0x28c0398203025e)) (q (w 0xf543928afd052a 0x324c2e9821700ce 0xdac49d83db07ba 0x28e1cf8dc9115a) (w 0x1ca055c2a503bd 0xa5403940e581ca 0x35bc0394121923e 0x1b84153412f8cee))) (q (q (w 0x19e20efc77f0efa 0x2232101cec9077a 0x23ec3bd877f0dbe 0x170c1dc800e854b) (w 0xf5627b89e88773 0x4260888109093d 0x4463b68d1520a5 0xf9e271842908a9)) (q (w 0x1f641df825508f9 0x12762e2877a88fb 0x267a250c56b13d1 0x322251c9951bda) (w 0x5407940c9802a 0x5e00b80f2802b 0x1ca079c2a300e5 0x31403940ef81de))))) (q (q (q (q (w 0x1ce0748072818b 0x3e64074c2a101e5 0xa8e15488a481e7 0x136a254c29f0fed) (w 0x141c20b44db9042 0x17e039805e882f 0x1ff2039c5e70b81 0x177c357450785d6)) (q (w 0x676075819c8a13 0x96a0dac0550369 0x202418b425b85ea 0x180c0b984048a17) (w 0x77a202caa50c0a 0x1c8422242038406 0x2c415d44458e3a 0x23cc3b6450d851e))) (q (q (w 0x211a288c5970a5e 0x10ac2e88183026a 0x45c00884ef1a7a 0x15e43158725008a) (w 0x15f44eb802d08e2 0xb72294c73313c2 0x11cc1d58c0704a6 0x1dba239c729060a)) (q (w 0x16fe35a8575872a 0x2bba2e0c39717a9 0xd56342835502f6 0xf7a2f4c05d1cc1) (w 0x19de26a877511c2 0x2b8433ccb4f029a 0x1c6c3468699151a 0x9fc277863b18b6)))) (q (q (w 0x130411a87ac8d27 0x1a7e39b837e8983 0x2d9a357c53f13a9 0xeec15346eb90d6) (w 0x277a398c77d0ef6 0x1bae37587639ff2 0x27523bac3b72191 0xef45b28a911b6a)) (q (w 0x1bac153877f0ef6 0x1bac39989df0eea 0x5cc22284088dd7 0x21d45d489d2888b) (w 0x27844ee8a551192 0x5ac4d2845b13b2 0x3bac9dd13c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136355080093915),(3,14942159955973048942596),(4,139104932937947),(5,17114521793),(6,968378385838784671),(7,13825851550),(8,1121528811856904328),(9,3800398610091699773481),(10,981874339568910491),(11,981891931754954907),(13,139104597401787),(14,869299193029902486),(15,145140366901257),(19,1387139475112747028),(20,127006546550953),(21,1720444882751512638),(22,16711991515),(23,122060556206235),(24,1333096279584350215),(25,196819494387719),(26,1441187619047669777),(27,106115422797974),(28,16711901371),(29,73751264213560905136619671),(30,3992006271094770016178314993566865554625576964),(32,68726657818669),(33,16644890805),(34,1376393),(35,1638537),(43,15089778950057228369924),(44,1044962122311262374),(45,11363446580124630417433),(46,229256563843149),(47,8633950029289935356063),(51,13691617436),(56,1121509569463656606),(57,13355929156956256428111),(58,139104932552885),(59,9187577530382676279444),(63,188186834760201105790816354310),(68,16711835841),(69,136352864600151),(70,1080961229026328744),(71,2031816),(72,864783495552565305),(74,4686036005155095937084),(77,1080956278068961333),(78,71939794188743398680789191),(79,13422338072),(80,116010826244260),(81,9335133471323024982194),(82,1121514518876848308),(83,13135225804746172276843),(84,1139544862318100641),(85,13020651699),(87,69953158760140547006117112957791944708),(89,93091900048575592447320089),(93,10182836931263069331474),(94,136905574113449),(95,17047404670),(98,118210520432791),(100,117658684211351),(106,1080933733517140009),(109,16712114228),(110,10404224894390134603803),(113,8892402629447102455981),(114,986394981894955163),(116,1589427),(117,2089179),(119,986394983572717723),(120,1643068319514160961698552676130850),(121,127007083356329),(123,23575750731573682906464262),(124,37782916783066031587999818),(125,1085496718383702182),(126,11806208975238511067165),(127,1121523315238314152),(131,130869614444426742494085140),(132,1058448727709327517),(133,1269909),(136,115461271246285946663985246),(138,9187523510829667729577),(139,13423296570),(140,1135028616763637949),(142,1080977171944816752),(143,945882908765365463143800045599),(144,968380585264742569),(147,1486240109874995269),(148,8154307658476785270941),(150,1072084487135500449676905406486),(151,9003069578142205755586),(152,97867676262559),(156,16711901353),(159,1144042955796766744),(161,8539523391940358651279030115278873),(164,1297054836638056472),(167,4612194975767715029033),(170,1342104577746755623),(172,11363505128569255116836),(173,13208440770560141221967),(177,140204444549335),(178,1144052859925217304),(179,1630372891680661578),(180,132506051010720),(181,563012080190791721),(183,1720444883556851791),(186,8892393622246505341086),(187,445696801706969278885585698857),(190,10773132750418941878306),(191,8560329705973794463931),(193,8892375605650315149487),(195,127243427452557489923858453),(196,94569275629730),(197,16913186940),(198,9187518979188668514440),(199,864790095776391193),(202,1612358492499599401),(203,1612350795918204963),(204,1324083581899038754),(205,105565197238329),(206,9408979020254696751291),(208,8523413693780588830883),(210,8781690621113876734121),(213,160950945671178494502137888804),(216,1035923583082487970),(218,61151708623732728287013357033615392772),(219,1044948926493933704),(220,495226794768022015288283668530),(224,4685981960308353646633),(227,134155922456739),(229,17046683721),(230,484604298596066329854741598623135349850237),(231,1071984270166909123),(232,12416589961),(237,72846303901342956449579177),(238,1135043461243666541),(239,17114685630),(243,470968576149796767899684002923542193684484),(245,6369414459848786694579663816376346),(246,17114652865),(248,151404399075434216276332814779799308424236672253120013204962983940),(250,3615931169354604257321),(252,626471413208890030131168886964),(253,3434408688477332057372033722286568489447636996),(256,17047289982),(257,2089195),(259,1342104578082299938),(260,1342130966160039973),(261,1342132618984276011),(262,12027664488512367419461),(263,1866207013408813317691601699815450),(268,1053937981793280162),(271,123875743073789724336862161478786553528324),(279,13577312605488443564073),(280,1914091971288031279),(281,6491123774564741343056225133461536),(283,9408960995959307305140),(285,69827377897575),(286,195721459155021),(288,210015244501039),(292,614090803521164627243542544552),(294,614074481177551579073395228692),(296,5111746630466467038468123952644152),(299,8744752092571600650424),(301,29230902579137441837465223412486113585256068071428),(304,117659019452456),(305,15532464787827211018281),(308,12433393762997511749672),(309,136905573802153),(310,11216124835161333678124),(311,15385080012813586194474),(313,13135135721761327120452),(320,864788446912544936),(321,13209003790334295916614),(322,1080994218401996972),(323,1085497267535339696),(330,104465954054307),(333,999917328266600627),(334,1333164457022914577),(337,136901815607460),(338,140203504943297),(339,17114587310),(352,1116985074618114085),(353,9187523498183606452417),(354,1697910941091848245),(355,1711563579860025427),(356,96718529974004236287385648),(357,1121499673859104936),(361,112163139592373),(362,9297915686064317014065),(365,544971292999589929),(369,76171071311253015941808304),(389,118779765975004035110010884),(394,8855437067760982024351),(395,11363487116369768890393),(396,1139540462862434491),(398,136352864600133),(404,3434418217380709389604490785230611569684037636),(405,16712007849),(406,139103993299125),(407,13577312605488443564077),(408,2679077),(409,427441509965115563361383630296997228150802),(410,475423380363399852678772572196),(413,38387453542908282603651134),(418,139103053521077),(421,132505916776608),(422,16980582593),(424,9408708776785907957937),(426,107605761648993897411944493),(429,563006582632587305),(433,1541621604640814286542195166150660),(444,1558314196654440474),(446,4464382312605236477972),(447,139104597401793),(449,572019282264277054),(450,139104932815041),(451,1135012671898730676),(452,1663173),(453,4868253730073178684393157892251700),(454,8855491066420986871864),(460,108208011521562439939194918),(462,10940022933),(466,1080992568865448047),(471,9408708775685859311775),(475,17114521775),(476,1148536116305420462),(483,136904701534377),(486,792315781392715601670683688992),(490,119859653009472),(499,1044953324943122628),(500,1486237360290619461),(502,13909408017268712341533),(503,128451984265228652957433923),(505,104466155413658),(506,139104060088493),(510,132506051117263),(511,139652607492179),(513,195717969240100),(514,65305546098163960627262069445190795268),(516,229253677752355),(520,136901344878631),(521,109963242799129),(522,13691822274),(523,127558852731075),(525,628949711434058755237789679708),(526,1032473126219815922666714988611),(527,517250301749753892078388006708163721084932),(528,12027664488512367419458),(529,13577744952702005682217),(536,8892402629447505428653),(538,109962437394457),(539,4746579074049701650113707456864315),(540,58035376159544913910137000),(541,7896062250293172453527),(542,16040714400),(543,14832672962),(545,208915598319661),(546,229251932921891),(548,9372081028507381710934),(549,1878057675569782834),(550,9372081028500267327591),(552,14631485523),(553,140202162667718),(556,1121525515335123113),(557,16711753897),(567,846779545894019226),(568,136905641222313),(569,140204444655809),(571,127007486206115),(574,628944572281925855895187046558),(575,8458019840017839463390751219564548),(582,136901949825190),(584,195719647174733),(585,51176677484931045096146877122451914756),(588,139104597409979),(590,1148539964663267486),(591,1058449279075770522),(592,1135026965750456384),(593,1711506411496112152),(596,129205167055002),(597,7010609527555859275949),(602,210015244394575),(604,4683329375904596346736868658192375191793876996),(605,139104932954299),(608,117572131562575955409108998),(610,9298240003517442940953),(611,127244054709397895025958953),(613,1040455773166575785),(621,122060220735650),(622,140203504885953),(623,1513254010252525640),(624,8855491107653075984456),(629,911181903994965917928767979572),(632,2089201),(636,136902688121001),(637,616564265748123183981583212737),(643,11363757335096190074905),(644,13578415989046484197455),(645,15532451277028127555609),(646,1387139475112755219),(648,945856013819046017100032434303),(650,11364045562174008369188),(654,1080992565509857332),(658,11476992165),(659,66524279021585),(660,9187582063119696633914),(661,122609976328318),(662,594281948101790429818843988009),(672,16711999657),(673,4685981960860928131134),(678,8892199941622730186912),(681,1720444884026613839),(687,628949711138910815972435214395),(688,14315182367881767813124),(689,16980582641),(690,475425194748370543794914213908),(691,1135019818925662388),(692,1148524019798368425),(693,1135012665455501376),(694,72846488539932025062523048),(698,1720444884026400815),(710,1135035763588440154),(711,1144052859521712237),(722,14362329171),(725,4612172440176251281444),(733,13423345728),(735,1720444884227727407),(736,1720444882482896927),(737,140202699579566),(738,1076482370625339550),(742,16980582584),(745,1080961229026320552),(756,38094646352575030115476774174121510233378448785412),(757,71637488735172821102379162),(758,231454378844210),(765,122059750899870),(773,1042383900642491039044558610501),(776,139104597401788),(778,8744752092571600642226),(779,1103509467558502598),(780,136904701567177),(781,1148546013588021398),(783,121510666264775),(785,9335124487216131694765),(786,4464621033075925188664),(788,127243058490654418304270389),(799,140201558532270),(803,1121524962491711528),(810,10994736877532027912235),(811,6369414459848860486064506487029797),(814,16912449657),(815,8744815164409612288203),(816,16712007861),(817,8892389112048935887009),(818,16711688244),(821,1085478024404041864),(827,8818548076065559281824),(828,72241435226221363374456989),(837,208915598319645),(841,9335137979321101549737),(845,17114685633),(846,71939757254703061325463722),(847,139103993077941),(848,9334971341736640970912),(855,117660226895897),(856,1441187618913452049),(860,132507192058014),(861,1860040527677186101),(866,63473212942080005790860637184259653638),(870,132507192090782),(873,132506923622569),(883,1144046262788374758),(884,7527140879617729233055),(885,140204712607802),(886,1085498367852478669),(890,9150665994297548857451),(897,846779546229661850),(908,968389381894693023),(913,237501088940082),(920,2089198),(929,136905573867689),(937,14698569890),(942,9335174003719872667816),(945,16644522042),(953,4612172461068717097010),(954,623997044287575754769107992629),(960,1058450378654703779),(961,14351864145614343290884),(962,1139540462862344379),(963,14499438098204019703812),(964,132505916858575),(965,14647012050793696116740),(966,14794631044877875544068),(967,15089787958356128956422),(968,4612194985665668808784),(969,927847638929727662),(970,9298240003517442941000),(971,3514709),(972,3547457),(973,1085496718383702214),(975,810740300024061992),(976,14315015698961427202052),(977,1657393389933035568),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,126940605530679197676290068),(982,14351918195407746891782),(984,14610172612439680614406),(985,129660762420795607546544150),(986,14646976031894496624658),(987,235235811468354868127023104006),(988,130303403532450),(989,3252501),(990,3449113),(992,3186971),(993,202318529044497),(995,8560329690579155099798),(996,126034132625999394608021571),(997,1117005970104868984),(998,231453774987314),(1002,3252517),(1003,139104932667561),(1005,1751925546499235874),(1006,911225422852347127722418962480),(1007,3252519),(1009,3350823),(1011,3449129),(1012,19932323896),(1013,3547433),(1014,3186987),(1015,3219755),(1021,12212032834112997130280),(1022,93091900089109639502004249),(1023,1927594522087743541),(1024,3514715),(1025,3547451),(1027,1855551773201891388),(1028,3449141),(1031,3547445),(1032,3383611),(1033,3416379),(1035,72542670466868098928804000),(1036,3383643),(1037,1022656044101540738214270124036),(1038,193137991266184144307630505990),(1039,9298239994716450775126),(1040,14430134434),(1041,9335137999663073337517),(1045,8671010170416655884454),(1046,3416411),(1047,229254751731762),(1048,3219787),(1049,1062978719843999914),(1050,3187015),(1052,3252551),(1053,2545889393294543290374),(1055,3514697),(1056,3187019),(1057,1062978718837366954),(1058,846779546430947482),(1065,122060220416150),(1066,3416405),(1067,3449173),(1069,99517145071766),(1071,1058450378587398298),(1072,72543592529319767382147132),(1074,14765654175),(1076,20855925909872747059740678),(1078,1139547611298881717),(1079,17114734785),(1081,544994935116857380),(1082,3449189),(1083,1603340847884443689),(1086,14093884489945752018975),(1088,197370860912702),(1089,1139540462862344373),(1091,3383659),(1092,3416427),(1095,8855437067760982032575),(1096,12885893184),(1097,13423149096),(1098,196271215050844),(1102,3481969),(1103,202867143884836),(1105,227055728476210),(1107,8486484176281428344927),(1108,1144016572014116915),(1109,17114316974),(1110,139101174456474),(1111,7933005284634569121950),(1114,207266331328604),(1115,1144045712696983711),(1117,8043645209528924586047),(1119,72846451605904883659006127),(1120,1387144423317872681),(1122,1558297154291458074),(1123,837768498012119080),(1127,14631370842),(1128,11363757331797856657449),(1134,139103053553853),(1135,17114652887),(1137,628943060275988513628781264978),(1138,8892393622246639665310),(1141,9371927866528571777064),(1143,119858042396712),(1144,864788446912536744),(1149,140203504705711),(1150,628949711139100004544542638142),(1151,31132348864501445294366740),(1152,13355938164705535516714),(1153,1720444884026613847),(1156,126458467762259),(1157,579387977797812130688010534940),(1164,1896077572711030825),(1166,139104127639708),(1177,131957099831405),(1179,195720318378052),(1185,138554573168797),(1188,1080990362929963032),(1190,228706942304318),(1192,13355951675504417628234),(1198,231452701007907),(1204,4612194985665668710460),(1208,1071985917487964323),(1210,1612358492768493606),(1211,9372081028507381432372),(1213,563016481458626613),(1215,18776927656597554358921924727409786884),(1217,1134975279643926569),(1219,563016480049299512),(1312,8560329705973257412771),(1315,1040435979473985686),(1316,14462598659850004201478),(1317,1582191371073917402547305542893572),(1319,810714457742712856),(1320,1040453574143393993),(1321,1711436585125814325),(1322,1711436585461358645),(1323,8781708649255677542556),(1324,34156213174254881468973126),(1325,200569863221943473470368251910),(1326,486442641329258546),(1328,14020390286112150356027),(1330,242661032893111665791353634836),(1332,14499483139698522718212),(1334,139103053766828),(1336,139101912703165),(1338,1099007517198532786),(1339,3481957),(1340,486447589735604274),(1341,7121289991998116454554),(1343,3481959),(1344,120960239272092),(1349,37782326334113491792052244),(1350,139104396091548),(1352,131404995747998),(1353,15436030054),(1354,1080994218401947820),(1355,1630371791967707210),(1357,1085496718316355754),(1359,1630365194897940522),(1360,563016481123303480),(1362,1769969080590188548),(1364,195720318345252),(1365,195719647010852),(1366,3383655),(1367,11363757331797856657444),(1369,136901345722518),(1371,118211459940511),(1372,136904768495797),(1373,4685981958111276711986),(1374,229254751617060),(1375,16712106177),(1376,1387139475112869893),(1377,15532464787827211018276),(1379,3088681),(1380,195719982514212),(1381,130304208838818),(1383,4464621033075992174633),(1384,544996034964029478),(1385,3383679),(1386,4686017990754640027704),(1388,3800335559696916586537),(1389,1751954682080706564),(1391,4464364296557258113044),(1392,130307833176236),(1393,1044962122310475815),(1394,9335137999664952705217),(1395,140200686035094),(1396,209465488818270),(1397,1121530461123182597),(1398,3416445),(1402,3481897),(1403,1711436584052072507),(1404,1085498367919382704),(1406,106115422945430),(1407,1139515171880214682),(1408,1143983582705295413),(1409,1720444884227965007),(1410,1603350194404778020),(1412,210015244378174),(1413,134705074331798),(1414,136902688022697),(1416,1603343596931948585),(1417,572023680512016440),(1418,8486367063999016386617),(1419,3449209),(1421,1040453574143320214),(1422,136905574195401),(1423,122059750940866),(1424,127558852591779),(1425,495455339551440964),(1426,3416421),(1427,15906611389),(1428,572023680512278584),(1429,3416373),(1430,16711688373),(1432,2039989),(1433,136905574195431),(1437,1071984270166999209),(1438,1612358493171146790),(1439,196819494158374),(1440,196819964190790),(1441,1612358493171146822),(1442,3121461),(1444,34156213174254879254159401),(1445,37782326334113491792052260),(1446,17114521790),(1447,999920077515530397),(1448,1720444883556876367),(1451,208915598811228),(1452,23892639749),(1454,11585118262331840045082),(1459,14362820666),(1460,139101174407316),(1461,4686036005154961498171),(1464,131954818097264),(1465,118211393167510),(1466,1040455772024987687),(1467,1121528814205739183),(1468,837768494858059833),(1469,15532644931812305838116),(1470,71939646596776409353797790),(1471,8892402629444485013660),(1472,17114579137),(1476,132507057873052),(1477,4169446090902021226537),(1480,16980353196),(1481,140202632339649),(1484,869299193633956009),(1485,131404995748027),(1488,1135006073419169829),(1489,4685981960308554997801),(1490,1711436584052072501),(1491,208915598762076),(1492,1603350194404778057),(1493,11363739320698083385380),(1494,1603350194001715241),(1495,544997684500004920),(1496,208915598762044),(1497,23891632205),(1498,1711436585058926652),(1499,1603350193397932105),(1500,1612420065151172646),(1503,1121530460251791524),(1504,15532721519394854182953),(1505,16712007873),(1508,1612358492768493638),(1512,195720318378020),(1515,130857387475107),(1518,1720444884228071518),(1519,13577312605488510672937),(1520,1603343594918682665),(1521,855787295844245658),(1523,104466155503782),(1524,11584848046354197815322),(1525,8154402239017366552752),(1526,107605761581434954997710884),(1527,563012083210747952),(1528,11585118260682169860122),(1530,3449191),(1532,563016481458847800),(1533,1053937981860438183),(1534,136905574195369),(1535,206716306726965),(1536,1711436584052023349),(1537,1121502422839460000),(1538,230905831194684),(1540,1711436585461702748),(1541,9187537021077720309928),(1543,1720444884026400827),(1544,1144042955796766823),(1546,210019539738734),(1548,8855437067760981762199),(1549,1657393389933281360),(1550,196828621234246),(1552,13577312604387119996969),(1553,11363464597822077575204),(1554,13577312604387119996973),(1557,15705358435),(1558,4612172439626495467540),(1561,9408924972659376513193),(1562,140203907539151),(1563,140203907309743),(1565,16712106041),(1567,16980582632),(1570,923343489412317364),(1571,17114579131),(1573,792320012706673068035182886953),(1574,131957302050973),(1577,1040435979876712617),(1580,1044945627757215825),(1581,1085498365570457769),(1582,136902688047273),(1583,11363757365882918445097),(1584,7010609527555859161245),(1587,11275280424),(1588,9150449850652828827709),(1590,1139515171880214698),(1592,1720444883825385566),(1595,1139547610761666747),(1597,869299194305052829),(1598,136904701313193),(1599,136905372475561),(1602,1711436585461702716),(1603,11363613216609780801565),(1604,1067481766225600674),(1605,139104060145845),(1606,9335110951675620638893),(1608,1004406083547447455),(1609,869299194036461723),(1612,8560329699926614810820),(1613,122060489285830),(1615,1062978720179642575),(1616,111225344855154132972478505),(1618,1085495068512084144),(1619,1139544862318485692),(1625,1139544861915447452),(1626,139101912670389),(1627,1044957722989633672),(1628,4169459615445604016169),(1629,864790095776915513),(1630,76473561119662243826942147),(1633,1878054926186668085),(1635,8855491124149307170868),(1636,136905574113481),(1637,15121510078609214046209153087049875460),(1638,136905572745240),(1639,136905372786869),(1640,206716306628649),(1641,21103076649220553042591711637287256068),(1643,1747441190875791432),(1644,4464621033075992297528),(1646,13577312605486631624745),(1647,855786745484386458),(1648,96718234826099057001693225),(1652,16107118704),(1653,569483248557709473859642834972),(1654,1693459025088544889),(1655,14647124667723489001476),(1656,92362533830677),(1657,14020606465495427686492),(1658,195718640074773),(1660,13356357002219727183975),(1664,1603340845535633449),(1665,1080995317913796767),(1668,1098981675319533737),(1669,11363487114170745634845),(1670,1387141124581662749),(1671,15533275520426828382258),(1673,8855491103255029473344),(1674,115461271246285942704291899),(1675,195720318099492),(1676,8154307660125851435165),(1677,11585406543835483824178),(1679,136355146301539),(1680,1333096278779002897),(1681,1387141124380196893),(1682,16980549684),(1684,102266125508775),(1685,1769960285570908164),(1686,1612349146650714147),(1687,134705141186719),(1688,9372026982009962094644),(1690,31132533349958230368206889),(1691,126455917600820),(1692,209464213651524),(1694,132505916743840),(1695,136905372786872),(1696,109963243364404),(1698,9150639029325103300719),(1699,196271215050812),(1702,1823999633479925784),(1704,2089303612203088261587729672962052),(1705,208915598368813),(1706,122059750891679),(1707,1878059875398467634),(1708,9298226471827102138524),(1709,1071986469458690091),(1711,9187564030580252770440),(1712,195720250826797),(1713,1040432680939102358),(1714,104465954103459),(1715,1071983720075411631),(1720,1053954476615459010),(1723,1720444882952659003),(1724,1053947873505157184),(1725,14462634706242028232770),(1727,1711436585461309493),(1728,544994935116832809),(1730,11363464594523139940377),(1732,209463542431794),(1733,109964048670784),(1734,9371999958213174616116),(1735,106114617516182),(1736,1333096279584350225),(1738,9371999949412451016790),(1739,170849024859902946555495235588),(1740,6166585413865649138679527527186440),(1742,1139531664554631277),(1743,195720653922377),(1744,1121530461124231337),(1745,16644964464),(1746,1720444884227678255),(1747,1116998264529788969),(1748,202317723713553),(1750,138551887888505),(1753,1720444884228071486),(1754,134705074331846),(1755,230905831325756),(1757,23891640325),(1758,136905574121529),(1759,89464679908407982143356964),(1763,7121298999197572677802),(1764,9334921800491271078058),(1765,17114341535),(1767,14021128846211247677481),(1768,117572721930475793989894150),(1770,1630372891680661546),(1771,136905372541112),(1774,5111642646526182857584522764189850),(1779,13208364209366475989071),(1781,11806208975238511042597),(1782,208915598630972),(1783,1139513522209980564),(1784,11806208974138999431207),(1785,11363464596172608692259),(1786,126039519534694910909194347),(1787,16980517045),(1789,14056711752231344865312),(1790,37782916652445147639250992),(1791,37783101322573157069398057),(1792,8486331034105640403094),(1796,1720444883825385534),(1797,72846488539933674329964712),(1798,1720444882751307807),(1799,32644797429122588878479401),(1800,38388006967748489812336681),(1801,130869614466960133793726489),(1802,104465551376441),(1803,11363487114170745593876),(1804,1603343596663513133),(1805,1062978720179380399),(1806,132506051117257),(1808,139104597450939),(1809,572015983460925502),(1810,102816686661801),(1811,1878060973500547109),(1813,112162871140533),(1814,1630365194897940554),(1815,13087506581),(1818,107605761446326966176481300),(1821,208915598770267),(1822,563012082405703748),(1823,195721459228708),(1827,93090719578555914608091186),(1829,9002839869819446395031),(1831,14093884491596361637947),(1832,1657386792527847503),(1833,9372081028504428011578),(1834,1711436585125814331),(1835,1720444883556638767),(1836,1040437629546807465),(1838,563009331411722281),(1841,118211325837463),(1842,8892375579808369025160),(1843,16913072252),(1844,1099002567986733237),(1846,1139544862318485724),(1847,126457461932231),(1849,206716306726953),(1853,1720444882952658975),(1854,13691838661),(1855,4686036005154961473596),(1856,1720571878760570927),(1858,139104932954332),(1859,195720317820963),(1860,13691822243),(1861,9002839869819446419619),(1865,1711436585125765173),(1867,9003047037051774238884),(1868,1148524019999719590),(1869,1139544860908855483),(1870,1116984524862701608),(1871,1004407182454997151),(1875,113262516986019),(1877,122060220809375),(1878,131405465313438),(1880,70126220951329077441478822),(1881,17114767575),(1883,1148554810620690556),(1885,1103503968926556361),(1887,1873567271357235262),(1888,8855513644349823500479),(1897,195720318345284),(1901,102265051635863),(1903,1080969472074686528),(1906,837768498012176421),(1907,4612172461069388365874),(1908,1103508917198708937),(1911,495455339551580233),(1912,1121528813266215105),(1914,14362771508),(1915,117659824758836),(1916,4686035996358868475963),(1917,4686036004055584088123),(1918,38387453497865138430525490),(1919,12080586804),(1920,12080193588),(1921,13423247412),(1924,4686036005156035239995),(1927,8228243258507733205168),(1928,8892393607402762928297),(1929,11031495253841127014404),(1931,999917328870793417),(1933,140203236507823),(1937,9372081032906099441784),(1941,9408767323580660957334),(1946,1085494517682479270),(1951,869297544769192102),(1952,139101912670395),(1953,112163139592379),(1954,140203236245679),(1955,139104060408019),(1961,1053947874042003513),(1962,16711622793),(1963,2031830),(1969,104465752776873),(1970,1044949476249747624),(1973,105565801160862),(1974,9408879927314972172446),(1976,106115490078874),(1979,1076489519061254295),(1985,1085497266528575663),(1986,574474002033296809599849275558),(1987,1139540462862434497),(1990,8781690634858913095846),(1991,968380034703474847),(1993,1638521),(1995,8228216240208503783590),(1998,940911205944674543591455359102),(2003,13758931104),(2007,1135019818724311220),(2008,1135033564565127261),(2009,508965587268436018),(2011,14094393464882962882622),(2022,74962256307203669542961260),(2025,98964167139369),(2030,9002880406064584868004),(2032,11585118262331840045098),(2036,140201558532259),(2037,9002857884217955876921),(2038,38387564223372725196677199),(2039,76775940211555689762717816),(2040,1071985367463542883),(2044,12483239994),(2047,74962256307206961366515768),(2049,138554573144173),(2054,115459500160689885913399348),(2060,1711499815500619836),(2064,92367097438265),(2065,7600927854263635689622),(2069,15704465514),(2072,108207716346633456886612006),(2075,16712106153),(2082,940911205944674543591858061438),(2086,777501304935034428973220593690),(2088,76776087785508279439130748),(2092,206720266608681),(2098,12886220955),(2099,999913479439114425),(2124,8781713157804248031390),(2126,1085488469965807775),(2129,9298240003516906070080),(2131,1098981675319500964),(2133,9371810779537410564153),(2135,8486367067297953923135),(2136,106663500800151),(2137,72544183090872744565268586),(2138,8855274923878597517424),(2140,117660630065216),(2141,13577366650333441122352),(2146,864793395117137981),(2147,14020390289414376366172),(2153,1040435979876712623),(2164,17046683769),(2167,14020088508102268690485),(2169,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c743ba83011375 0x1d144e886eb022e 0x3acc5b34117957e 0x2d148634117822e) (w 0x2c7429489e10ffa 0xbac2a489d30ac6 0x296a294c9bb13a2 0x2f7c2cf86ff0d06)) (q (w 0x277408886ad04ce 0x234c0ca816f0a52 0x3b9423f887f1132 0x24b44e8845b134a) (w 0x27644eb88f512c6 0x274c016811713c6 0x26344dd80b70a92 0x1ccc6eb8e528223))) (q (q (w 0x442294cabf060a 0x15244e985291662 0x4464c6811713b2 0x10b428285a70a61) (w 0x14a62d08b02822f 0x4ba22cc0f308b1 0x1864357412f8be2 0x4444c6854913a6)) (q (w 0xa5c023818c8223 0x18cc08a84590542 0x60c35c8b7c822b 0x185a0c1c72509de) (w 0xd646f642a1885a 0x185e088876288b3 0x34a2357c59f1cf5 0x1b1c39280fb0862)))) (q (q (q (w 0x1d8e75882dc8dd7 0x1dd65a886c11bcd 0xeba3d7c27b1e21 0x4dc00b43af8296) (w 0x4dc00a47bfa162 0x139438847bf8f7e 0x9f403347d98c5a 0xb4c1ee83db029a)) (q (w 0x1fde33d89988feb 0x3a3fec2972045 0x27f2423c3a70752 0x19ec505485d8cf6) (w 0x2236410853490d7 0x22963958a411041 0x73c06248e18a6a 0x113c38a41cf8d72))) (q (q (w 0x1ae41238e65034a 0x314c6b1813d001e 0x69c79a80f30c5a 0x9d42778714889f) (w 0x3cd4316800f0d72 0x15144354715834e 0x7742a287f691cf 0x1d2c338844f060e)) (q (w 0x1cac38c444f9266 0x31c265842d05ca 0x3cc38a844f10d6 0x113e4998671034e) (w 0x18b42168b211119 0x31c0e747159266 0x18b42168b210e2a 0x2c7c6af41cf9266))))) (q (q (q (q (w 0x73c473471589de 0x1c542a281dc8e33 0x1fdc0e7886b0e96 0x1516499844f008a) (w 0x357c09a8fa70829 0x1c640ee8b77001e 0x19c43a584ef0a8a 0x113c02287f71266)) (q (w 0x14f4435454590ba 0x73e3a581dd039e 0x109c0e780450021 0x217422789330a8a) (w 0x113c3168f64839f 0x73c42e84e50856 0x15243fb41cf9266 0x189a0e7c1cf0857))) (q (q (w 0x3a227c62f034e 0x1dea272c5af0b66 0x180428f4545854e 0x1c562778f108c4f) (w 0x1c5238cc54b0fed 0x1294540477b84fe 0x239e03184ed111b 0xee661b8c350771)) (q (w 0x47a479cdfb0ea1 0x8fc307411f872e 0x16cc755423f8c26 0x23d612c87168c27) (w 0x3d5437884d30021 0x13bc5bb87490e22 0x77431b81cf0ce2 0x2174499874b0e32)))) (q (q (q (w 0x21aa0e7c7690856 0x73c2c7853f02c6 0x1d2c38c81dd0c6e 0x1fdc215885d1266) (w 0x279472e89be839f 0x1044704442b9352 0x37d443f88d312ea 0x17cc0624411852e)) (q (w 0x1c6604d89bc8b1f 0xc940a480510ca9 0x38443e787ef0646 0x1eb4524818f01ee) (w 0x170435983c50792 0x43141c5839304ce 0x1e646d286650e32 0x230c4668ad31022))) (q (q (w 0x27044d1895f1252 0x3de08890b50136 0x36c07b8abf14c1 0x1da482886810136) (w 0x312a07bd0b50222 0x2afc86289bd0336 0x1e6418989c91346 0x272a0c7c0db119a)) (q (w 0x2c5c4d1818f20b2 0x45c6a0418f9192 0x25dc71d838b9386 0x272c4e486810ed2) (w 0x3324781418f831e 0x1da44bb818f01b6 0xf267a288aa831f 0x2322e0c0b71329)))))) (q (q (q (q (q (w 0x52c1ee83e106ee 0xa7c21d8f2a811b 0x16dc15385b5049e 0xed4623877d169a) (w 0x26cc0098a2286ef 0x1cd4436443b93de 0x16de0998b4c8b6b 0x1b54384800f0bb2)) (q (w 0x8da32ac5b10dae 0x1d142d88643061a 0x1cc40b186551d66 0x186c60c800e846f) (w 0x16c411b86e50dc6 0x8de39881630caa 0x77e681813d03bd 0x19540ef83b7001d))) (q (q (w 0x8dc0b186310e62 0x214c7f4877e82c7 0x17ea0b1c5b102c6 0x10a427185310112) (w 0x16c411b816300f6 0x3b04681849c8113 0x1dfc58e8cc90406 0x13bc08e41638e62)) (q (w 0x174452a813309c6 0x1d542bc84a10baa 0x73c86288a31186 0x9540758eb71856) (w 0x1ccc39a87310efe 0xa2c3b480890b4a 0x80c0b180db0222 0x474371863e823b)))) (q (q (q (w 0xed4398877f04aa 0x129422b411d8efe 0x17440a680450b2a 0x95400784e3087a) (w 0x1ccc3bf8dcb1726 0x3b020b1c4f901d6 0x33243bf906709c6 0xa940b18745163a)) (q (w 0x44208ec731023a 0x58e1a0834f066e 0x4420efc473157d 0x1f34145823786ee) (w 0x58c3a788c9054b 0x36c75b85a52006 0x2243b487290e66 0x30ac12786d70ef2))) (q (q (w 0x47415386e10dca 0x1aec11b443d8e62 0xa9c37086e51856 0x8de4618731023a) (w 0x12643b085150221 0x21d430286712006 0x13f411b44739012 0x11cc0bc89ab135a)) (q (w 0x1b5c04480eb1192 0xa9c37086e51856 0xb9c3a18731023a 0x231a11bc43d0e8a) (w 0x26b427e87cd06ee 0x3ac23981791356 0x1b9461586d70112 0x1cc408e82a70dc2))))) (q (q (q (q (w 0x10f43a282e70e86 0x15e40f344738552 0x26dc1bb811103f2 0x26cc27e90ef153e) (w 0x256c49289ad1362 0x3ac4d389ab11da 0x1b5c2cb80890d4a 0x1cc408e82a70dc2)) (q (w 0xaa421e874303be 0x11cc4458863046e 0x201402d899883cf 0x5e461588a31716) (w 0x444145843b03f3 0x1b8437286d706ee 0x77c398811d054e 0x10f43a282e70e86))) (q (q (w 0x224075845103ce 0x4745988ef4823b 0xc1c321411d8112 0x47439882a70dae) (w 0x17120efc7450e82 0x190c187888f00f6 0x1d143a0811d0e62 0x1c246aa800e83cf)) (q (w 0x1dfc12a81e70daa 0x77e398874103be 0x1cc412a86d50c7d 0x8de03d831483cf) (w 0x3b9c14583b50221 0x30ac0e785d10af2 0x8dc00786df0992 0x1cc43bf825503ce)))) (q (q (q (w 0x169475b80db023a 0x79e3b4808903be 0x1da404485a50549 0x30ac0e781631b6e) (w 0xa9c3bc86e1049e 0x1ca406d8eb703ce 0x3a044c73103be 0x1b8c1e482a7046e)) (q (w 0x1cc404486cf0dca 0x5ac4dc4089823a 0x58e2be8e3c823b 0x28f44fa811d146d) (w 0x8ec0b589ae823b 0x1de14b807683bf 0x79e359859d1651 0x154a11bc6351675))) (q (q (w 0xa9635787ad1ba2 0x19a218ac4070c0d 0x32e451043b58d8e 0x6aa1e4ca23074a) (w 0x6c1a08111215e 0x66c0bc83c90c22 0x26bc1338b31138a 0x6ae4f58a230e86)) (q (w 0x289a00dc7330035 0xc0420843c9889a 0x28a431882008823 0x28a221eca371822) (w 0xe94353844d8112 0x22451844518c62 0x114631883a508a2 0x1144239c089146d))))))) (q (q (q (q (q (q (w 0x11ca228c631074a 0x2246084473874a 0x12741d2844c893b 0x3044514444d88e6) (w 0x26642a489fc88e7 0x15244cd449d88a2 0x1274354845113fe 0x4b6061812c88a3)) (q (w 0x10f622880890879 0x1aa43234451987e 0x2f0a24ec43d0e92 0x5ac68944c9887a) (w 0x1144517849d0992 0x19843b48d310d52 0x15242704451887a 0xe9429f8a0d0c32))) (q (q (w 0x36a228c4511336 0x28f224ec741023a 0x28f2004c0eb0012 0x1144044843d187e) (w 0x2242a0811c8993 0x19844e744e18e96 0x1324226843d09c2 0x10f45e1808908a2)) (q (w 0x41145968f9c887b 0x1d342be8a1f0072 0x28c451b86750e96 0x50427185c6889b) (w 0x16542ea85db0a56 0x205c123806500c2 0xca21eec3e307ba 0x38b4286846708c6)))) (q (q (q (w 0x2684443880f016e 0xba40bc887110f6 0x18f451489b910ee 0x261448d89530c62) (w 0x273c518867313ea 0x10f451b834d1662 0x28f450f8c3f0402 0x29a004c44d0012)) (q (w 0x21d45188a371b42 0xc3439a80091192 0x28dc5ef89f4814f 0x29c4dc8673165a) (w 0x22745188a37087a 0x472053c0091196 0x281405389cf08b6 0x113658889b8861b))) (q (q (w 0x28dc502830d09f2 0x2446488751462 0xc360e580a7139e 0x72c50287d70899) (w 0x21d405389cf061a 0x28dc51880091192 0xfc447384148013 0x18dc022801108be)) (q (w 0x18c446401189de 0x18c7aa845e80c7 0x39f422e40638e92 0x1d247aa80a788be) (w 0x3dc24e406380c6 0x72c0bf83368397 0x138c00880890542 0x1cd4394872500c6))))) (q (q (q (q (w 0xec4007417f8e66 0x1592186c3370766 0xc3408890510516 0x8a40bf8165016e) (w 0x1ccc06d86a3043a 0x4404487290e6a 0x138c274874905ce 0x5fe3a0867100c6)) (q (w 0x5e46f68b450a0d 0xd640ef89b31432 0x1bfc23f8898843b 0x26dc1e48a2704ce) (w 0x28d448b894f1302 0x2dc08e90a3043a 0x1ccc06d802d02ca 0x114404e8620843b))) (q (q (w 0xd645f7409d8d4a 0x27a2114ca1113ce 0x16644758a1d02d6 0x225c569876d0452) (w 0x1a046ff42298dfe 0xfc650e89e9135a 0x25a43c883590ad5 0xb544f944158d02)) (q (w 0x8a611483f1082a 0x36a16ac5990129 0xb52114c7330452 0x286450683590afa) (w 0x36c1148a3513de 0xe424e809d0e66 0x1ccc10e82a10396 0x4404487250e6a)))) (q (q (q (w 0x5fc03184e909b2 0xffc47140638e82 0x26f414581f8813b 0x14b44d1417f934e) (w 0x5fa0e5c3930686 0xd0430881cb07aa 0x5e4145833482ff 0x72e4d389bd0bbe)) (q (w 0x236c4d1879919c1 0x7e61c98c0f0136 0x7e20e5c3d50395 0x5fe0e586ad02fe) (w 0x28644e484f70875 0xb9c0bf81aa8397 0x18c408881cb0e7e 0x42720bfc01100c6))) (q (q (w 0x60c213845f087e 0x13bc59982c3008a 0x2fa0c1c6310022 0x2f0c03140bf8c32) (w 0x6ae399837e80c7 0x53457e87bf1ee1 0xd041a783dd0222 0xb450f857d0eaa)) (q (w 0x1a0453b83051196 0x2fc0d58a3d039a 0x18c31b8009146e 0xaa404e41cb8552) (w 0x474004801b005a 0x2fc03186370396 0x18e59889ce8013 0x52c37440098012)))))) (q (q (q (q (q (w 0x260048200813b 0xa3440481fb1585 0x2d2c4648689051e 0xba41ac8ba51cba) (w 0x24c55240bf82f2 0x11aa08ece3d0a3e 0x20c408e8485080e 0x90435981231492)) (q (w 0x232442b876d0ee2 0x1a043a688c315a6 0x3e446188190aae 0x1a047d8874c81f3) (w 0x8ec50e41cb8476 0x73622488a70b32 0x31c745847d0919 0x23f420c85310a6e))) (q (q (w 0x2418983930abe 0x38aa0fcc3010e6a 0xb2c22b8843094e 0x23f427184291cd2) (w 0x584246838f1d4e 0x11474b8e8b0a4a 0xc0426d81f90222 0x2cb48518735144e)) (q (w 0xb2a0b0c29b0012 0xe3c43081f98682 0xc0426d8e8b091a 0x2dac088802d0e6a) (w 0x8ec00441fba146 0xde4484811c843b 0x212c26f840d0906 0x308435a87ad1492)))) (q (q (q (w 0x215c44e881917be 0x72c46488cb1186 0x24fc2cf859d0d02 0x26bc50a890712e6) (w 0x7340b0821d1f62 0x2cb4851802d0882 0x23ca08ec5970012 0x8f20b0c14706ba)) (q (w 0x220210ec687112a 0x8a60ca86c3072a 0x1e840b0876b03f5 0xa6c10e82290f5a) (w 0x167c2ce857d103e 0xd6c2ef82f50b32 0x266c50c8a351446 0x251c48789791366))) (q (q (w 0x428c0168597023a 0x25208ec009165a 0x2477c811103f2 0x1cac52b4095946a) (w 0xc0474b8c0b0a4a 0x1a9422882cb06de 0x15f477c8111012a 0xb439a8a19146a)) (q (w 0x72a04ac0092146 0x25cc49f868101f2 0x24247d88a15120e 0x3e635483c90d5a) (w 0x29a42bf80d31189 0x137c425884d0f5a 0x1bfc34186850962 0xa0c1338bdf0452))))) (q (q (q (q (w 0x26044db8a1d144e 0x22740e58917129e 0x235c5fa8aed105a 0x3e43b688d511a6) (w 0xb4851811d012a 0x25659684410012 0x25604a87351991 0x26b44e180d513ad)) (q (w 0x3e614888a281ab 0x18bc001411d8bca 0x7e61a489868397 0x7ee07581390011) (w 0x90603280610b29 0x255a14dc581130d 0x17c408a42cb8a96 0x5e409c895a822b))) (q (q (w 0xb561a7828b057a 0x25f416a80b712ad 0x2cac2be896f0596 0x261216acaed1802) (w 0x2bb46bf43358476 0xde6044898486df 0xd3c52a83171335 0xf76576828b1656)) (q (w 0x2bb41a7874b0945 0xed62f883b487e3 0xa2c18b83f1005a 0xf740e78b2b069e) (w 0xe4c3388fe103c2 0xf764098aed14a6 0x2c940bc8cf50579 0x31fc47743f19656)))) (q (q (q (w 0xf5427b8a1907e2 0xa2c11d85df105e 0x3c4a1eac3dd069e 0x17fc66581eb1a46) (w 0xa2c66184090bc6 0xb544098b2b069e 0xfc633d86870d12 0xd3c1ea8ded1429)) (q (w 0xb9c63e43d595da 0x17046c282b9135a 0x2cac1a7828b132a 0x15f41f8875487ff) (w 0xd3c27b890f128e 0xffc6bf8d3f15da 0x33c21eacaed07aa 0xd3c14582b911a2))) (q (q (w 0xf54187c2e7061e 0x128460043d59656 0xf74576874b07aa 0xfc605b898e87ab) (w 0x18ac3a482e70572 0xd3c1458d7f13de 0xb41ee8b2b15da 0x36144d943dd87aa)) (q (w 0x1d2431586331336 0xd3c145830f1afe 0xf540168b2b15da 0x1bc06f430f87ba) (w 0x7ee18781fa87ab 0x287a195c6390655 0x2bb41a780891bda 0x2fc20fdc1fb061e)))))))) (q (q (q (q (q (q (q (w 0xc3e2a88cef02a6 0x2d740f280d7043d 0x252c16a88131fc2 0x151210fc1fb1226) (w 0x292a1d6c77d075a 0xb8a1eec94b1226 0x1cc2171c3db1f5e 0x3a4c0e783ff8d92)) (q (w 0x23ec80c441595da 0x109e1a78aed082a 0xd3c57684152031 0x372c36f800e8877) (w 0x109e213843b075a 0x28ca1d6c6d90759 0x10540fd8e930d02 0xbb476f443b95da))) (q (q (w 0x8e4104444d9d26 0xd3c145832317e2 0x12766f68a18890b 0xe44104c2091fc1) (w 0x1544713439180de 0x1214049839101be 0x1fcc250849d190a 0x84c3c687a90f8a)) (q (w 0x2b0455782b9190e 0x1d4424a843b089a 0x3ac20a84271d26 0x2bb41a7874b0516) (w 0x24e16a88131656 0x204c145830f1c4d 0x2bb41a787511d26 0x2d741ea820a861f)))) (q (q (q (w 0x20bc06f81231fc2 0x204c14585130162 0x1a2c1a787511d26 0x1fcc0f5857d15da) (w 0x10243c687a90f8a 0xb54409828b0886 0x40c74984950042 0xaf4576834f0ea2)) (q (w 0x73c3248b2b069e 0x40e1458aed1d26 0x40a105c6cd0cd1 0xaf457687510a26) (w 0x40e595828b069e 0x1dec00780471cc9 0x211c1f082e30296 0x1b2c0e742e384fe))) (q (q (w 0x2bb474986710e22 0x327c0e7439189ce 0x128a001c6710006 0x2bb41a7874b0a96) (w 0x160418787a487ab 0x3a4c00183d4861f 0x26d21eac1fb15da 0x1b340bc871704fe)) (q (w 0x1604669821f145a 0x125410980031436 0xd3c74987510ce2 0x40c01182d515da) (w 0x7ec4a584ad00f6 0xe273839107aa 0x40a10fc1cb0581 0x16045da42c182f2))))) (q (q (q (q (w 0x332c3f887a503d6 0x177c4178bb719de 0x28940bd81730896 0x26d431d862f1402) (w 0x252c10f8a1b0582 0x2bb4592834f0516 0x8c0fd82d51026 0xb54187421f8206)) (q (w 0xd3c3a884950046 0x40c5768e930426 0xb040e589948583 0x7ec2a589211312) (w 0x72e595821f18be 0x391a10fcb2b18bd 0x3a4c2ff882f1656 0x40c576834f0ea2))) (q (q (w 0xb8c3cf430f8516 0x87c18782a905ce 0x72c001874b0626 0x26d418182e2843f) (w 0xc3a582a90626 0x5e40fd821f0396 0xdbc0fd8da30206 0x1bc09182088007)) (q (w 0x2ec40f5809901be 0x1e343e288130516 0xb5401187a90fe6 0x84c1a78751092a) (w 0x1be0818aed1d26 0x3f845ae81530aa2 0xd3c3a881031026 0x4199409995da)))) (q (q (q (w 0xe4c49882c100de 0x1f1441780990736 0x204c145878d0bfe 0x40c109802305aa) (w 0x3a4c1a78751092a 0x2bb43458aed0006 0x28ec580830e8003 0x6049800103f6)) (q (w 0x37b446481431341 0x18c1ac8139143e 0x13e44fa87d7147a 0x19a001c2010012) (w 0x7dc19e400984f2 0x52c2e788e48047 0x2cfc25f842080c7 0x2592037cd2d0326))) (q (q (w 0x20c1a0837b079a 0x26639d80428127 0x3dda06fc1b3053a 0x2bd406f4103818e) (w 0x2e4206fc73d1172 0x19a474281238436 0x36a438086a50ce2 0x26043088085010e)) (q (w 0xa743f3889b0f86 0x25f431589790be2 0x2efa0a1c1b301be 0x34843a7816d0682) (w 0x226c44c87e715da 0x16d44c086810e02 0x25f431589790286 0x37e042808701be)))))) (q (q (q (q (q (w 0x149c4be41439876 0x2dd206fc0df0286 0x111c0df86fb0832 0x2c9441f87eb1132) (w 0x102c680887910f6 0x25e44b389810d02 0x18ac318873302f2 0x214040808701b6)) (q (w 0xbc43f48d908287 0x37c0a1819392fa 0x10c4af41cb8be2 0x17c406f81430396) (w 0x1ca453d86ea81bf 0x19c6538765021e 0x125c140800f14e2 0x1c4421882430986))) (q (q (w 0x1a3433486670e26 0x3ea087c5f10d8e 0x2bd40e181438322 0x6cc08741cb9172) (w 0x2b8c0e141eb81be 0x24c64542019b52 0x1c046d4829d0ce2 0x22f444e8af50f32)) (q (w 0x21c293873d1172 0x7ac4bc81b3010a 0x199c536861e8127 0x1a9431187670c42) (w 0x36a44b183410ce2 0x226c46086b10e02 0x2bd43f38b2b1052 0x21c4af829d0fca)))) (q (q (q (w 0x25e42f881b3010a 0x6ac4b2873303d6 0x6ae06f809312fa 0x20a43f3889d0401) (w 0x17c40428081104e 0x16d40d541eb81be 0x1ccc6de809312fa 0x24e06f809312fa)) (q (w 0xbc439e8ac71a41 0x80606f80fa8357 0x5e40428081037d 0x2e24073865e8413) (w 0x258c19e8a9b0cd2 0x64410487e505aa 0x24c4c085f10402 0x80606f86c712be))) (q (q (w 0x8244b180010fc9 0x2a6c1fb81910156 0x24c4c0879b01f6 0xba41e1421381be) (w 0x295c1c7836912ca 0xb5441489630d3a 0x21404187e515ea 0x50c104421f8682)) (q (w 0x17c41098201043e 0x257c049898101be 0x37b44b741438d8e 0x2bb4668897d0072) (w 0x82457a88b90fca 0x26041a080fb0322 0x3ec69480df0126 0x50c4af821b01be))))) (q (q (q (q (w 0x20a417486b08287 0x324c3df420195ea 0xe41828afd0427 0xe7c7b88cd112fa) (w 0xb544b18af51172 0x3ec0c882090fca 0x86e049898101be 0x86c4b283590401)) (q (w 0x37c07d81910412 0x50c4af80931302 0x1644238be681f7 0x25944b182e70322) (w 0x2f0416a8d91037e 0x20444d88990fce 0x1a0406f85f1010a 0x257c07d897902f2))) (q (q (w 0x1a0438080931302 0x21404380fb12f2 0x2f8a02cc0931302 0xe3c4b180770216) (w 0x1ac401a83410692 0x2594049898103d6 0x16466789790e6a 0x16439a80df1b7a)) (q (w 0x37c0e58e7280ef 0x1dc4be82f70102 0x25e207dc08512ca 0x22e444e80fb0f46) (w 0x260404280871ce6 0x1dc4be89650126 0x1dc55c804280ef 0x1bf202cc0df00b2)))) (q (q (q (w 0x21404380778ce6 0x1a448586f3087a 0x1b4026806b0092 0xd0415140938096) (w 0x1e644b282f50d62 0x333c4bc80931142 0x25f44ab8b2d00b2 0x15244b340df8132)) (q (w 0x255a07dc18312ae 0x246444d414385de 0x25e421e86fd037f 0x6cc042808701f6) (w 0x1a402c890b0cf6 0x1b4026806b0092 0x3ee06f895f0096 0x1a448581bf0125))) (q (q (w 0x1b4026806b0092 0x16406f895f0096 0x3ec4c0856312f2 0x24e06f895f0326) (w 0x10f4339889f0df5 0x21c6de862b12f2 0x1784049816d010a 0x12403480591216)) (q (w 0x12c036804d00d6 0x25e421e807681bf 0x226c71f89810ac6 0x34843f287e7164a) (w 0x1a44858085010e 0x1b4026806b0092 0x5b406f80778096 0x1da043c0590126))))))) (q (q (q (q (q (q (w 0x16404380db0286 0x25f202cc09302da 0x257a03bc0590132 0x24c0b680770356) (w 0xa7202cc05912fa 0xd6435888270fce 0x1de0d982a905d2 0x30405680cf12ad)) (q (w 0xa5c1808ab3059e 0x34840e1816d0322 0x257c04280810106 0x209c3f387bd01b6) (w 0x92c186408180ee 0x12340ae81b100fa 0xe3c4b18299177e 0x1ac401a83410692))) (q (q (w 0x257c02c81b30102 0x255a01ac07701b6 0x255a01ac03505ea 0xc146eb40778a92) (w 0xd44b2807712ce 0x33ac0448334806b 0x1b4024804d00b2 0x25e4034806b0096)) (q (w 0x30542464035806a 0x19c463b896480ef 0x26c43b82e912c6 0x64403b895f053a) (w 0x1f9c43a81b3167a 0x225c569889b17ea 0x158c4bc86ad1b52 0x16467580351302)))) (q (q (q (w 0x12c0368049009a 0xd61bc806900d6 0x25f202cc2971d31 0xdec7ee40778a96) (w 0x3cfa040c2970e6e 0xd403b4083853e 0x604410403592ae 0x29c203bce4b0a62)) (q (w 0x2163bd86930d2e 0x52c1d78b270bad 0x1dec13f86d5001e 0x13bc61982a718b6) (w 0x32942e840878c76 0x15044be409389ce 0x26601a895b0596 0x1ccc4bc823b1301))) (q (q (w 0x26143a487450c72 0x33ac01a895b0112 0x1b4024804d0132 0x25f4034806b0096) (w 0xd44ad83070596 0x286a01ac2cb12fa 0xc32024ca190ac6 0xfac19d404b80f6)) (q (w 0x11aa026c6b71c46 0xbbc4904069974e 0x2482018c9250062 0x3a035c94b0a96) (w 0x2cc4494406d8c26 0x1d14035409980d6 0x2ea431c8946815b 0x2b4399894f0e92))))) (q (q (q (q (w 0x1ac1838c5d126a 0xc4019887f164a 0xcc44287eb0132 0x152449a40318bbe) (w 0x2484018893f0c32 0x24e429f89208063 0x229452840318062 0x3db2019c42d0c6a)) (q (w 0x2c6c78d8821018e 0x163a04cc5b114a2 0xc0c26587c71642 0x1aa056c42d0c6a) (w 0x88c40b40318062 0x90c2e9406b87c6 0x205c03583f48183 0x3a240c4406b86f6))) (q (q (w 0x37e31d8454819f 0x3ee4d7823b1365 0x29a20a1c0350f41 0xd43d24193806a) (w 0x15e01a80568357 0x6fe01880350f4d 0x70e01880350f1d 0x72e01a80310f59)) (q (w 0x7ae01880350f61 0x80601880351491 0x1e2a104c0310f05 0xc43c3421b8062) (w 0x1e0188006843f 0x88e01a803119a5 0x3542121c0311a55 0xd40574279806a)))) (q (q (q (w 0xd443440af8062 0xd403f429d8062 0xd46e8407f8062 0xc456d42a38062) (w 0xc401a8cca854f 0xd401886c48583 0xc401a841e8597 0xd401887b6859f)) (q (w 0xc401a84b885ab 0xc3e01a836285c7 0xcce01a80311075 0x25fa19ac0311035) (w 0x96a19dc031006a 0x365a12dc031006a 0xf21b1c031006a 0x124a01ec0350062))) (q (q (w 0x11fa1b7c0350062 0xca21bcc031006a 0x1582194c0350062 0xd40f84391806a) (w 0xd418541f18062 0x6d601a81b48617 0xebe01a80310bd1 0xf0e01880351039)) (q (w 0xf3601a80310981 0xf5601a80310809 0x2fe01a8031017d 0xc601880350549) (w 0x286201ac03507b9 0x7362248599039a 0x50a152c1cb0285 0x1bd451643dd8412)))))) (q (q (q (q (q (w 0x28ec5688a28880b 0x107e0e7874c882b 0x2542202c43d0809 0x2fd4444860f096e) (w 0x3fb43b688d511a6 0x335a213c5e70d5a 0xeec31f44318396 0x17c436d866e8877)) (q (w 0x112e1c78e22888f 0x5141cb80c30f65 0x72c0c9842101a6 0x137c425884d106a) (w 0x8c437b82650906 0x12dc44e86ad0df2 0x23645fa8b4307d6 0x166448188d511ae))) (q (q (w 0x31470040c38d5a 0xf340a140d381d2 0x7ac3ef8198879b 0xcb41a28cb2889b) (w 0x115614c8dc6868b 0x287411d832b1431 0x2852235c0890006 0x40da235c46b0a82)) (q (w 0x632235c46b0e66 0x10f40bb418d838e 0x1bcc23589ad142e 0x11fe3598200838f) (w 0x71c4f4839f0eb9 0x1cec02480750036 0x71e189800308d6 0x21040f4800508d1)))) (q (q (q (w 0x97425781430fda 0x42ec60d848706c2 0x2a7c0b38c09190a 0x2c9444388cb1132) (w 0x2c44020887114ee 0x11ac4d689050d52 0x71c50e83130006 0x11ac0c188ce8083)) (q (w 0x644182808284bb 0xc12e8a1512ea 0x28645d68871155a 0x287423589ad0082) (w 0x294c4f44041838e 0x2eb453b88cb0082 0x285c50e846b135a 0x37d2020c1c70b1a))) (q (q (w 0x10f45ef88990602 0x104450a8ccf1432 0x2874001846b135a 0x36c50b81c70b1a) (w 0xc0602089c30532 0x270c1808b2d13d1 0x99c6fe40418082 0x84c7b843018d02)) (q (w 0x84e1828afd073e 0x26b450c816b13d2 0x270c0e38a1d08d6 0x1b1c38944119662) (w 0x2be400744698c56 0xb9409b86cd0907 0x7f421c84690362 0x1e0419b833903ee))))) (q (q (q (q (w 0x2bc4ca4439853e 0x1c5c12c83c5104e 0xec4366800f09ce 0x19c421c838f0766) (w 0xba41ac89f91cba 0x241410989e90022 0x5e402081c7143a 0x11ac4d68b311386)) (q (w 0x27400740af8822 0x1b3438b84e709da 0x1a3c1d183a1079e 0x52c601409d9e86) (w 0x1a3c27687170d9a 0xba6385874884b3 0x18ac13b81b10105 0xf4c17486ed16fe))) (q (q (w 0x104235809d04b2 0x10605783691e86 0x16ac04ec2ef1329 0x28740208a190d02) (w 0x2cc44e18179038e 0x2bc1a0846b135a 0x286400888ce8083 0x26b459889c302d6)) (q (w 0x287402089e908d6 0x2cc41c34041838e 0x285c264822e815f 0x227446089c30b6a) (w 0xf1441388291012 0x158c133899505ea 0x26b439d874b0092 0x22ec4f4811108d6)))) (q (q (q (w 0x10405780410006 0xb9c2e640af8682 0x2c4443d880f1846 0xdfc4e18a1702f2) (w 0x1cec024873306f6 0x104088846b135a 0x26a0e3c0af0682 0x444001846b0de6)) (q (w 0x13bc05342598082 0x1142a489f90c6e 0x3ebc12c8a19132a 0x71c020846b1386) (w 0x27e2053c0af165a 0x70450b40af8a92 0x2544f488bb0c22 0xc23589ad165a))) (q (q (w 0x1cd437980a70082 0xc37980d5015e 0x29e4ca804108d6 0x375c4fc809d1a69) (w 0x11ac4d68a19060a 0x12450e834f0516 0x104088873b014e 0x10412e8a148083)) (q (w 0x270a020c0a71432 0x2ba020c041165a 0x265423580410022 0x224020c0a71432) (w 0x2760bc8ade8093 0x272053c5231681 0x2ebc51b409d85e2 0x69c7c240af9462))))))))) (q (q (q (q (q (q (q (q (w 0xf7206ac30301e6 0x8020e3c0b10172 0x5740d842598fde 0x97610f8d7a82bb) (w 0x214208bc1170059 0x1f4202bc4df00ae 0xa9c30341bf837e 0x5260df814885d3)) (q (w 0xafc4f083410425 0x10427b8b2b1986 0x212c3ee41bf8112 0xf0c0e58bdf04ce) (w 0x6543b6876f0b3e 0x21fc44c88d30eea 0x260c0df43878bbe 0x101c0e3837913e6))) (q (q (w 0x10245648e1917c2 0x26c2ef8387164a 0x28f448b8a270792 0x45c02084f70882) (w 0x2e8451a89b70316 0x399c0448095139a 0x3fe0c58e6701fe 0x16fc35780270899)) (q (w 0x234c4028775167a 0x177c41788a310fe 0xf3e2d78eba837f 0x6fc14589e100e2) (w 0x184c4cf80b705d6 0x15043a18a270e4e 0x13e458689f3139a 0x10427b80ff0366)))) (q (q (q (w 0x28d40448a3d022e 0x4207fce670316 0x399c31b8749060e 0x3fc31b8bc301fe) (w 0x13e40c140ff9cce 0x34b4039825c8307 0x140c55688871682 0x2e2c43884fd0a02)) (q (w 0x10422086731622 0xb9c5758cc9005a 0xc35487330e8a 0x32e44f5425d8112) (w 0xd343998cc904ba 0x97604480030d52 0x14b44de839302ed 0x1bea183c6a90c92))) (q (q (w 0x21343f884df040e 0x119c231821f0436 0x22640b38a9f08ca 0x2c444388b25110e) (w 0x44425d86710d52 0x974146828f0516 0x11040018563060e 0x224664802d0082)) (q (w 0xb9c575834d1662 0x5fa103c7330e8a 0xb404480030036 0x18f439987451992) (w 0x9761a68b31187e 0x42cc5a486710975 0x81c51089ed138e 0x1ccc66480890006))))) (q (q (q (q (w 0xd345988c3f0c7a 0x81e2b1825d087a 0x119c183c21b0fe1 0x196c1478e1702aa) (w 0x203c8188d2d0cb2 0x21ec55688871146 0x21dc27b80b710e2 0xc18984bb0ce2)) (q (w 0xb9c575802d0082 0x28ac21e8c2b0e8a 0x288c044899b04ba 0xd344f787331992) (w 0x158c59882071392 0xb4044800302fe 0x18f439987451992 0x3fc1a68b31187e))) (q (q (w 0x108426f8a5882ff 0x30c10f8837109a 0x19cc213846708c6 0x2fd422689748187) (w 0x150c4458395072e 0xa3414780c302ce 0x109c47780b7037e 0x26c44d789890ce6)) (q (w 0x5fc4d989a71346 0x2bac12e8c2b087a 0xc2b18b31069a 0x332401680410882) (w 0xb9c61f863d0112 0x30e07f87330e8a 0x119c23181e307b9 0x1ddc2cf820082ff)))) (q (q (q (w 0x81e149831b043e 0x27f4145826b0371 0xdfc2a489ff137e 0x10427b85630e66) (w 0x3eca0dcc089070a 0x26644cd809f0516 0x158c27b81b91316 0xe14020873306fe)) (q (w 0x16ec59681110112 0x84a020c0ff0186 0x1042dd803906d6 0x2622020c0ff0186) (w 0x26644cd8ba3206e 0x1ccc2b1840b0a92 0x104044801b0006 0x40dc4d441b981fe))) (q (q (w 0x1ccc4ff89fd02ee 0xc0dc8563087a 0x1d418980410186 0x6e04480ff0036) (w 0x1ccc2b190370135 0x10608880890006 0x303c46a84f70f99 0x10407f40758516)) (q (w 0x2cc4780401b8036 0x10459889be8083 0x63200dc0c30036 0xcd44254041878e) (w 0x3fe0bc85068187 0x63621e8ae9083d 0x6e64df80b71321 0x127a12ec4c71311)))))) (q (q (q (q (q (w 0x8428f426b8216 0x2c7404a431b804a 0xd360448735161a 0x77c4cd80ff1365) (w 0x428c5d288c91012 0xc4bb8abf01ff 0xe4024857d0112 0xd36664874b069a)) (q (w 0x1efc19f824b17f5 0xb7c16e836706d2 0x1ca4182839f0426 0x6c219fc0390497) (w 0xda43df885f0952 0xe7c10982df05ba 0xe419f8367860a 0xc07f834d0e52))) (q (q (w 0x1242be874b0112 0x3fe1a680db0072 0xd3407f86310541 0xf3c309807081ff) (w 0x1c607f87430e4e 0x1d2422d83050021 0x1c603880118c6e 0x3bc416184d109f5)) (q (w 0x3fe31b84ef0306 0x17ec65281d1196d 0x34f20c1c4ef00f6 0x324409a85670232) (w 0x1ca401c80890b8e 0x1d240c18b1d0e6a 0x4cc6ee41198c6e 0x17ec12090650226)))) (q (q (q (w 0x3fc08c85d10bb2 0x13bc58e87290e6a 0x9744cd40ff8072 0x141c0bc89aa8227) (w 0x232440481130a7e 0x252089cba506b2 0x5ac4f34095961a 0x356208cc9c11356)) (q (w 0x34433383391286 0xe3c35285f108c2 0x240c0c685550aae 0x206408c85990056) (w 0x1d2c5ab88c315a6 0xe4024857d09ee 0x27ba08cc0890006 0x44e0cd89c90226))) (q (q (w 0x15f4089829f0231 0x3fc04a80390092 0x466044874b00e2 0x25dc85181df0225) (w 0xe4024857d0232 0x1d2c03880ff012a 0x2522089c0890006 0x166429f818d022a)) (q (w 0x4562be80890006 0x1d2c08a85410891 0x2f44bb41158112 0x44c08a8048817b) (w 0x1d2c03880ff0072 0x36c664897680e3 0x18c41b340ff8112 0x2afc14f8bc30496))))) (q (q (q (q (w 0x1c601c807109f2 0x44e088809b0005 0x25403884f901fe 0x345208ac74b0112) (w 0x234c2a0802d039a 0xc08881fb0226 0x1d2c0448071022a 0x12409c89a28227)) (q (w 0x3bec17385990602 0x18c434083930e8e 0x25dc4e489bd1382 0x454862811301b6) (w 0x25403881110006 0x63a089c74b0112 0xc08880db017a 0x1d2c044809500e2))) (q (q (w 0xc5c4a440bd8226 0x232440485412146 0x25486280031bda 0x45c024874b0112) (w 0x44405e828b0226 0xc05e809b00e2 0x2f604480710222 0x2f427c809b01fd)) (q (w 0x1d2c0448003012a 0x4600880710222 0x104a038cb330059 0x252204ac98b0022) (w 0x1d2c02080bd898a 0x4402380890006 0x3fe46484588083 0x224001874b0179)))) (q (q (q (w 0x53c4cd40bd8022 0x1042a4898b1312 0x10aa089c0490afa 0x44c4ff8681157e) (w 0xfc2089c0110082 0x73c2288c2d086e 0x326c0cd8433025e 0x29455f85a7031e)) (q (w 0xe408880f7216a 0x1d2c02080bd0226 0x10600880890006 0x84c2dd407180e2) (w 0x2e946f681110682 0x1242be80111802 0x152405f8ccc814b 0x2afc2dd40bd8636))) (q (q (w 0x5e405e89910a0e 0x232442b88091126 0x1045fe8011014a 0x1c4024857d09ee) (w 0x1bac1da4041812a 0x42d433881cf0c56 0x2240018d7f1d26 0x444016804101b6)) (q (w 0x361421a402d8072 0x4441a7828b0022 0x202402080db0072 0x71a038c02d1192) (w 0x25634486870bca 0x34045558403057a 0x26444c4809f02f2 0x21d4404807111d2))))))) (q (q (q (q (q (q (w 0xa2c1a7802d1192 0x36c00880390222 0x100c04a402d8082 0x27c680851f1556) (w 0xe60bc831b1322 0x1434059835f06c5 0xbbc28f8027057e 0x224c0bc8039016e)) (q (w 0x21d442b88090636 0x1e5c2fe851e804f 0xaec402880d1146 0x9c46480a48073) (w 0xb402484f70afa 0x9e02080db0022 0xa9c4c7862901fd 0x1a1c4cd814318fe))) (q (q (w 0x15f427b86810d12 0x8401381390092 0x36c05880b70172 0x440dc840b0082) (w 0x177c2388996805b 0xb471d88c9030e 0x440dc80b70816 0x4e402484f701b6)) (q (w 0x266a016c041004e 0x38ec4c7868118fe 0x147c42b88c908b2 0x13dc06d8011013e) (w 0x9c09c80490afa 0x1e52016c02d0082 0xb42a4832b0a82 0x443a580890006)))) (q (q (q (w 0x23c438b4011804e 0x2cc400840278cd2 0x3c2d785fa8023 0x106032856c805b) (w 0x1c64e380b71331 0x226357816f0395 0x34f404ac8231721 0x15ec2aa409f89de)) (q (w 0x31429a40a588c6 0x18b459084171042 0x160c0c940bd885a 0x2468108090817f) (w 0x39a206dc4f71aad 0x4400d40f78be2 0xde470c81c68023 0x6e2068407164a))) (q (q (w 0x177c59f823f0899 0x44e0fe800e81ff 0x1d3a08ac54b1329 0xeba08bc6050566) (w 0x286a08cc5df0eea 0xcd2024c049022a 0x1a1c0c941158522 0x4ce1d08792825f)) (q (w 0x1a841ed814d0011 0xccc439400994e2 0x2d3c546413586fa 0x2faa09cc0950eca) (w 0x13b45728f870e1e 0x2a343868c7a829f 0x1c5a0a7c139029e 0x13b434b85d707ae))))) (q (q (q (q (w 0x53e0a78a710b22 0x19e20c1c77505a9 0x1a5c5468a710b26 0xfa20c3c7050e0e) (w 0x1be428482310ff6 0x2c443398baf0cb2 0x22e453f889d1112 0x1cf44598b251c32)) (q (w 0x63e27f882e831b 0x36720cdc4ef0bf5 0x5b40c286051722 0x7fc415830c8373) (w 0x17c407b8821035a 0x3ddc7c640f7852e 0x396400e80e9018e 0x17c40d3882b108e))) (q (q (w 0x736147821a803b 0x63e13c828f031d 0xa5c1708e8b1c01 0xadc080839083a3) (w 0x2760bc8d81013a 0x19b433484cf0619 0xe0018a3a8203 0x29d2088c11113bd)) (q (w 0x2c444f641df853e 0x9640f441fb934e 0x57e0af82188427 0xc920d4c1a909c9) (w 0x1abc0a4421981b2 0x235407e83cb1612 0x3ac02440fd904e 0x52685189f481d7)))) (q (q (q (w 0xe6210dc2f91341 0x445fa8b170e7a 0x440458a0e847f 0x90606b81428117) (w 0x15542ad812501b9 0x496008864481bb 0x2892125c0110c81 0x444ce42598022)) (q (w 0xa8600889ca84bb 0x2802153c011141d 0x4451c42b38022 0xaf60088738856f) (w 0x28b2161c0111465 0x444f843018022 0xc6e0088912860b 0xc42195c0111369))) (q (q (w 0x446d343118022 0xd360088e9c867f 0x3d5a1acc0111fdd 0x447ff43678022) (w 0xdf6008904c86f3 0x31a21c2c0111e45 0x4468743b58022 0xf2e00887ca878f)) (q (w 0x3f320eec01103b9 0x4412443d38022 0xc76008831c8493 0xe62126c0110499) (w 0x4404743998022 0x10e0088042811f 0x347a1eec0110835 0x4401a43e98022)))))) (q (q (q (q (q (w 0xfc60088414806b 0xb92008c0111a89 0x17d40d785f3018a 0xbb44f944038e5a) (w 0x76a205c9cd056e 0x113c59d83f90e5a 0x15dc02441db8c5e 0x10462b9804887f3)) (q (w 0x104e4de82f3131d 0xc0220ac79f0655 0x42ac001441b9ea6 0x10ce5bc81108857) (w 0xc1221acb1504b1 0x33a41614437a172 0x6862fa81a08873 0x1f6212bcb2704ad))) (q (q (w 0xbf43fe443d8da2 0xc3614f830c8893 0x352227c5f31f19 0x1cdc1a240d58c6a) (w 0x11461d38b98868b 0x28a1b1c02506c5 0x840e340a3853e 0x29627b80a48043)) (q (w 0x4b20e3c2ed06a9 0x1aa40bb412d8b36 0xd56012836e82ef 0x2321b7cdbb07a9) (w 0xa5c1a8408d80f2 0x1be002806e86a3 0x122027c04f0369 0x1d4c02441b58a0a)))) (q (q (q (w 0x116e23a804887ab 0x122231c47b0091 0x11e402444658b72 0x11ae2c3804888d3) (w 0x122238c5890091 0x169c02444758b16 0x11ee2d4804888f3 0x122242c5ad0091)) (q (w 0x3b402444878b7a 0x39e073804881db 0x122072c0e50091 0x15c402440ef81de) (w 0x1262b78048891b 0x5a240c54f0901 0x153c00a40178a9e 0x124e2a78594802b))) (q (q (w 0x372096c1450259 0xbf41a840dd8e42 0x13e028804e86a3 0x1da00dc0250035) (w 0x13940078429079e 0x1be424786fe804b 0x1de1458a6480a3 0x123e27b8d891bd9)) (q (w 0xbcc2198001133d 0x10bc00744338552 0x170c06380c50a62 0x2e042d88ef4885f) (w 0x12762be88b4892b 0x12544de82f91315 0x1f6c3e944a18542 0x8c40278bdf02fa))))) (q (q (q (q (w 0x22e40a88b25113a 0x1cf456888731166 0x34dc4e48cc70a3a 0x26f427882a1138a) (w 0x128610184a1092a 0x20f410f81970385 0x35020cbc421106e 0x128477a85b10066)) (q (w 0x147456744a38542 0x12844de86a50db2 0x125415084f11392 0x125639884a31346) (w 0x128618086750585 0x128e18086730585 0x7e2258cd7913dd 0x266c4f782f90afa))) (q (q (w 0x231414882c08973 0x155225dc82d105e 0x119e41684bb08ce 0x86632682190545) (w 0x156406c80d70549 0xa9635e86bf0c96 0xcaa25dc3410649 0xa84173833f03b6)) (q (w 0xc9c329855c83b7 0xc8406b8222867f 0x1ca43af4327864e 0x121c232800e897f) (w 0x121e18882dc88cb 0xb3416882ff0a49 0xdc46368aff0216 0x57c02542d18e6e)))) (q (q (q (w 0x1c0c0af407980f2 0x1184024415f908a 0x130e1bb81108983 0x1232109c2390425) (w 0x34424642399a36 0x1ddc2ce81ca898b 0x35c32681e50286 0xc8e191832101b2)) (q (w 0xa9c1be84790989 0x1dc40284f51022 0xae615081110572 0xc8e40a88d50645) (w 0x194432782c1041d 0x13dc2f687cd0bde 0x43476d8b0a841f 0x35c2086c479091a))) (q (q (w 0x14ec15942c187ee 0x9dc127871686fb 0x9dc129871687ef 0x1ca470a8076898b) (w 0x13b42c884c50ebe 0xd041b58a710222 0xa841d3825d016e 0x3c3c3b244c59bee)) (q (w 0x13dc1d38277098a 0x19da13bc47909ca 0x172c2e4809504fa 0xcfa264c7651722) (w 0x11ec1938323063e 0x1da18fc597095a 0x34bc12e82e7016e 0x200c262831f001e)))))))) (q (q (q (q (q (q (w 0x1d7c39187cd1002 0x4442c8828b0ffe 0x13241a0836b14e2 0xa8413b82a709ea) (w 0x19f433f80031bee 0x19c40ee83e909e2 0x174203bc3010636 0x77453884ed0b22)) (q (w 0x11d4033427780ee 0x5a4423431f88d6 0x9dc03b83df02d3 0xc9e0ee8b9104fa) (w 0x16641538db50151 0x2a627b828b1dfa 0xe740ae803b05c1 0xa5c5b48081030a))) (q (q (w 0x44405482a11a4a 0xe7c1d383d11522 0x13c43528003071e 0x52c35c82590bce) (w 0x6c485880368153 0x372400a801703de 0xa241458111115a 0xa8405b81790072)) (q (w 0xb9c18182fd0656 0x4e435c80a907b6 0xc9c0a585cf04ba 0x2e442c984f704fa) (w 0xc042bc81dd08e2 0x77201bc27700ee 0x9dc33880370eca 0xe605e808e806f)))) (q (q (q (w 0x1de309819b011d 0xe4c145820f0645 0x1d8408882a10682 0x1dc3938e211bee) (w 0x11c433e867f0006 0xc6c33881dd09e2 0x15e401b83050602 0xe4c1f9811080ef)) (q (w 0x3443258efd071e 0x1f3443185570aaa 0xb9c31383288153 0x20241f282df0042) (w 0x218c02f813710ae 0xa3c14688c5001e 0xa8406881f303de 0xdcc39b8cdf066e))) (q (q (w 0xc1418d8e210796 0xc0433f867d006e 0x4b405d405f8512 0xd8c10087bb0a3e) (w 0x13d41a3830b0356 0xc9410c82408177 0x219c42b88030176 0x1afc35e82a510c6)) (q (w 0xa4446987770c9a 0xe4c233828b0526 0x1664054805f0222 0x2e4433e867f0006) (w 0x7741f484f108e2 0xdc18283010636 0x2ee15384f50af2 0x184249407780ee))))) (q (q (q (q (w 0x4543e6406180ca 0xcd2032c8c91186 0x119c75f40f981f2 0x19f402f81110726) (w 0x1ae412c85e70152 0x81413887170d4a 0x13dc00181dd1722 0x11e42d884e50b66)) (q (w 0xc0418d86710176 0x165c2bc8037060a 0x66a02fc0770b92 0x34419e407780f6) (w 0x20b423388c50222 0x44203dc4f70636 0x1ddc1c78393066e 0xa2433e807b11a6))) (q (q (w 0xa1c05482170442 0xdc18286710b2e 0x2e44102805f0af2 0x440ee847109ee) (w 0x9642f384f10006 0x294233407b8602 0xe4c3bb88d3105a 0x1dc04740a589ee)) (q (w 0x1de02f807b006e 0xa9a03dc54904b9 0x1ec15940a98a76 0x17c03b843d00f7) (w 0x18bc140405f8ce2 0x1b4438b87110442 0x3e5a03bc07d09ce 0x100c2278d6701d2)))) (q (q (q (w 0x6bc15985d10152 0xa04316870b1f06 0x19c401b805f1c16 0x9d4432800e8177) (w 0x17c3b280770176 0x3a7a03bc671006e 0x187409885d70282 0x1dc38b871b0d72)) (q (w 0x1de338805f097e 0x1de03b84ef011d 0x76205dc1f50609 0xd3438a862f008e) (w 0xa841f480bb0656 0x8941c082210222 0x183401b807706e6 0x1de02f86710eca))) (q (q (w 0x175c2768f410219 0x1d7c23c848d20ca 0x13cc27b84f5054e 0x19c43b2803700ee) (w 0x77203bc1dd00be 0x2ee02f86711e8e 0x3a625f8df7090d 0x13bc7c18275048a)) (q (w 0x1c5c12980e8821b 0x13bc7c1810d0e2a 0x44456c82a081d3 0x4940208f41196a) (w 0x10612c83050656 0xbac40483230571 0xe4c18d8317016e 0x97415081110516)))))) (q (q (q (q (w 0x13b4540410d8bce 0x43408acf4106ea 0xd0433f867d060a 0x19c427880030eca) (w 0x13b47c182dc824b 0x4940d18cb505fe 0xc04074831d0082 0x1d9405d8259006e)) (q (w 0x774338805f097e 0x3d04086412580ee 0xc1438b84ed021b 0xd0433f867d0176) (w 0x49437880030602 0x17c3b2825909e2 0x19c401b807703ba 0x4361a0810c8263))) (q (q (w 0xecc0e981c905b9 0x4342768c450e22 0xc1418e80410262 0x1d9405d8259006e) (w 0x12fc180867f0cfa 0x3c001867100be 0x77427881250de2 0x18ec140404180ee)) (q (w 0x13bc38b87110442 0x13c437880410177 0x77402f8765024a 0x10603b8671006e) (w 0x72442d813d05b9 0x1c5c388828103a6 0x10465a838109da 0xdc092800f0de2)))) (q (q (w 0x12fc3b284f100ee 0x106338805f03ba 0x13542d780bb0115 0x1d94020807d07fa) (w 0x17c01b867103ba 0x184c7b585d4806f 0x17e21d8b4c8083 0x208203bce6305bd)) (q (w 0x14d417285370352 0x1de869807680fb 0xbbc18288830541 0x166405240bb85ea) (w 0xde01b84a2821b 0x49615b840b1651 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,17046683768),(3,1823994135250616324),(4,9334971341736640970921),(5,17114521793),(6,968378385838784671),(7,13825851550),(8,1053968765165699183),(9,3800398610091699773481),(10,734173611150237787),(11,878288799226093659),(13,1032476148718751325836196257826),(14,1058472920455061673),(15,145140366901257),(16,2804202365919269502997),(17,8670816494189718904986),(18,4361215772298168089383195894857879),(19,4888650045274046758087782221332648),(20,127006546550953),(21,1720444882751512638),(22,968388281980272798),(23,122060556206235),(24,117582129842010983993188398),(25,1040453574143320233),(26,36270652577777240387076114),(27,15704457325),(28,16175128791),(29,73751264213560905136619671),(30,59485528932433873656068965696794771460),(32,8191345278856656847037),(33,1892533),(34,1376393),(35,1638537),(36,999920077649821786),(37,846779546229620895),(38,38387379751426189114761278),(39,111234309995293603218694183),(40,1657386792661917744),(43,24483625881584896529629188),(44,140200686035110),(45,11363446580124630417433),(46,229256563843149),(47,17114521806),(48,138553297576027),(49,72846488553451620104798369),(50,117582092817904701807222788),(51,13691617436),(52,940934170849107608309408030786),(53,76473413397076571185283232),(54,118211594535086),(55,108210888596563415215185955),(56,128654940913685),(57,13355929156956256428111),(58,38387453497863488022208565),(59,8523364149236147355826),(60,8633923006042299736223),(61,1638520),(62,968382784287948950),(63,2804202359321729925138),(64,139101174407332),(65,106115422945446),(66,1139543210366345385),(67,1148550409621086377),(68,117582129842008784969932846),(69,14362935416),(70,72542670475875298787524767),(71,200),(72,105564391546937),(73,1085495068310757552),(74,9335137999663945875649),(76,140203236450505),(77,1080956278068961333),(78,64473805077341989827605427143385096196),(79,9335137999662603575456),(80,116010826244260),(81,1139542660073611448),(82,172881721451239274284226769535305563602948),(83,1612349146651156567),(84,14362280009),(85,13020651699),(86,1040449724913033385),(87,76775645036595923336593464),(89,93091900048575592447320089),(93,76473265944685978753245209),(94,132506655056073),(95,14499703843019372593156),(96,131953275003048),(97,124834024422105193851928580),(98,118210520432791),(100,117658684211351),(103,918842637423018149),(105,8486470654491255701666),(106,1040455772226986153),(109,1878059875398541362),(110,856739739850376759401481920540),(111,8892267502764704694441),(113,8892402629447102455981),(114,873787398689087578),(115,102814874558554),(116,76473450484239295132991663),(117,2089050),(118,102815008776282),(119,873801142919979098),(120,1643068319514160961698552676130850),(121,127007083356329),(123,73753146006656747186905269),(124,124835942883497656208285700),(125,8855473075662380572712),(126,8518926497809140816864032328106008),(127,108202661236107751830339614),(128,71335294344894647226482858),(129,1076489519061721239),(131,130869614444426742494085140),(132,1058448727709327517),(133,1269909),(134,172881721451239273679726948225445047664644),(135,9335137998015416819880),(136,12483231802),(137,1058459174680486046),(138,9335137989766394912955),(139,114861087508179586424184885),(140,69293758047160790948467845551450456068),(142,227054654545955),(143,115464222261397151128420383),(144,968380585264742569),(145,139103053521067),(146,76169410996163702711763038),(147,1486240109874995269),(148,8154307658476785270941),(150,130869577672553928969150489),(151,14499703851815465615364),(153,113262651236539),(154,299614134120064241323773173810),(159,1144042955796766744),(161,1747438439814627332),(164,9372081028507381530688),(167,9335137999664012861630),(170,1342104577746755623),(172,11363505128569255116836),(173,13208440770560141221967),(175,70729097265500169579045018),(176,37782326356634788664942617),(177,563012082405695556),(178,1144052859925217304),(179,1630372891680661578),(180,1085489568940548256),(181,563012080190791721),(183,1720444883556851791),(186,8892393622246505341086),(187,54406347864618621215391785),(190,10773132750418941878306),(191,2170443155347414701820859834843140),(193,63477898215835743663499956665440387102),(195,1139543212916842689),(196,94569275629730),(197,16913186940),(198,20106865620911216425357021064334868533),(199,69288098611140460453352136186829979652),(201,1769956437951479812),(202,1612358492499599401),(203,487303126865525480055846476614610593136644),(204,1324083581899038754),(205,1085489569477427358),(206,9408979020254696751291),(208,1040449724912836771),(210,8781690621113876734121),(213,1783467236833591300),(218,14430134362),(219,1044948926493933704),(220,107603732840475941045313634),(223,172882219830590720424748690786863104196628),(224,4685981960308353646633),(225,224855362748446),(227,107605761685049083313954861),(229,213860246470686),(230,14647012061241271402500),(231,15704498285),(232,9003047037051774238870),(237,72846562322397572642046009),(239,1099007517198532795),(243,4686017992405652463672),(245,217708537167902),(246,17114652865),(248,2256101356080684308355045538839687532547662738757133680644),(252,4612231004564197171256),(253,107603031886711987634700341),(256,215509513912350),(257,2089195),(259,4259615214640475691227882720300812500637859844),(260,1751936541212688388),(261,8892393622247847575710),(262,12027664488512367419461),(265,23576378033471526839533598),(269,1143983582705360953),(270,68726054158413),(271,1769950939722170372),(273,314460346836157933512206548996),(276,572013781887344681),(279,13577312605488443564073),(280,1914091971288031279),(281,6491123774564741343056225133461536),(283,1071983720075436201),(284,6369226327422735784506866492989490),(285,69827377897575),(286,195721459155021),(287,15533239502632307327014),(289,216059605172228),(292,72544035616010893576929448),(293,131957033582760),(294,56221692002962723429613588),(296,5111746630466467038468123952644152),(299,1067474620675244216),(300,15436021862),(301,435574391173384216986078372783751988191236),(302,983064),(304,117659019452456),(305,15532464787827211018281),(308,12433393762997511749672),(309,1058449279075770517),(310,11216124835161333678124),(311,15385080012813586194474),(313,13135135721761327120452),(316,255041944849009797557095907332),(321,13209003790334295916614),(322,1080994218401996972),(323,1085497267535339696),(330,104465954054307),(333,4612231004014105788445),(334,310777513829957650),(336,12080578612),(337,1751970081485447198),(339,14362280022),(345,13422755912),(347,16912449656),(350,16913440948),(352,128656552321223),(353,16107110512),(354,1697910941091848245),(355,1711563579860025427),(356,96718529974004236287385648),(357,945824577541351404649922805790),(359,7707630123939423145031750302138372),(360,1139515171880214706),(361,112163139592373),(362,3505286745255513014302),(365,544971292999589929),(369,69787045954236333768619129928832876548),(372,14353170208199186464772),(384,15704457322),(386,12885884992),(387,1346612574749343748),(390,113262315659434),(391,188186231035255650212670308356),(392,105565532881064),(394,195719646961700),(395,11363487116369768890393),(396,1139540462862434491),(397,983045),(398,13422755909),(399,14832468058),(405,11275272232),(406,139103993299125),(407,13577312605488443564077),(408,2679077),(409,37936708231189),(413,279798025736176287515788148740),(418,139103992979612),(421,132505916776608),(424,1148524020603723953),(426,93089834053773384032223252),(428,9372026955621683495032),(429,563006582632587305),(433,310772565826306066),(435,214),(439,118790096345335697382801426),(443,2089147),(444,8855491099952534732856),(446,13422755927),(447,139104597401793),(449,572019282264277054),(450,1144052859925217400),(451,8437796866045286534682165429878825),(452,1663173),(453,8523364134937864912948),(454,8855491066420986871864),(456,1747458785141817348),(460,13208949749344904347686),(462,10940022933),(466,1080992568865448047),(470,140203505017025),(471,567654465922341199449848743887566182514692),(474,864790092891226173),(475,17114521775),(476,140203907539131),(481,2877980340513350729758),(483,1896133098921017394),(484,9372081028507380973679),(485,113262516985976),(486,274851403513696068247367155716),(487,134704604504265),(489,8855491096660711178348),(490,14161297498),(494,76776087569335493298339932),(499,1044953324943122628),(500,15704457315),(502,13909408017268712341533),(503,128451984265228652957433923),(504,9371981886635362418726),(506,139104060088493),(507,8892393607402226049195),(508,999914579554418778),(511,17114734827),(514,1080992561953177711),(516,229253677752355),(520,999920077112557658),(521,864790092622331961),(522,98967321255976),(523,127558852731075),(525,128655746220089),(526,1032473126219815922666714988611),(527,208922913775708),(528,12027664488512367419458),(529,13577744952702005682217),(531,4685981960860928368719),(533,1144019870549000249),(535,9408807866972155166871),(536,2988723862498156331038),(537,15385719566842565435445),(538,1035933479491911737),(539,14362869824),(540,1966192),(542,1085497268072210633),(543,14832672962),(545,208915598319661),(546,229251932921891),(547,1058472919918264490),(548,113262651154582),(549,860257354997620806),(550,2877899263074399174686),(552,106114818891945),(553,140202162667718),(554,869299194237984938),(556,1711436583984963637),(557,129206375243866),(561,129206240960602),(562,122609976328282),(564,129206509461594),(565,14832738394),(567,846779545894019226),(568,16980353114),(569,9371999958209550753903),(570,14832345178),(571,127007486206115),(572,14967038042),(573,14966972506),(574,628944572281925855895187046558),(575,14462819373070820950046),(576,1053954476615417947),(577,8892402629993502720158),(578,14966579290),(582,999920077649428570),(583,563003835598471218),(584,195719647174733),(585,1135028615823720539),(586,17114234932),(588,139104597409979),(590,207266331328603),(591,1058449279075770522),(592,1080992561818959981),(596,129205167055002),(597,7010609527555859275949),(600,1080992566315163712),(602,210015244394575),(604,72542633289618536341921851),(605,11585406492707991666714),(608,999920077648904267),(609,17113743418),(611,127244054709397895025958953),(612,9335137998564568342716),(622,140203504885953),(623,1513254010252525640),(626,14967038126),(629,911181903994965917928767979572),(632,2089201),(644,13578415989046484197455),(645,15532451277028127555609),(646,1387139475112755219),(648,945856013819046017100032434303),(654,1080992565509857332),(660,1720444884227907663),(678,8892199941622730186912),(692,1148524019798368425),(693,1135012665455501376),(698,1720444884026400815),(722,14362329171),(725,4612172440176251281444),(731,140202162266271),(735,1720444884227727407),(757,71637488735172821102379162),(773,1042383900642491039044558610501),(776,139104597401788),(777,14430126239),(778,8744752092571600642226),(779,1523770),(786,4464621033075925188664),(811,6369414459848860486064506487029797),(814,16912449657),(817,8892389112048935887009),(821,1085478024404041864),(837,208915598319645),(845,17114685633),(847,139103993077941),(855,1720444882751332383),(861,1860040527677186101),(870,132507192090782),(873,132506923622569),(883,1144046262788374758),(885,74055598840513036239192235),(886,1085498367852478669),(897,846779546229661850),(913,237501088940082),(945,8560329705972317962406),(953,4612172461068717097010),(954,14094924830806597451855),(957,1085497266058829993),(960,1058450378654703779),(962,1139540462862344379),(964,132505916858575),(971,3514709),(972,3547457),(981,126940605530679197676290068),(983,8892393607402762903721),(986,14646976031894496624658),(988,130303403532450),(992,3186971),(996,126034132625999394608021571),(998,231453774987314),(1002,3252517),(1007,3252519),(1009,3350823),(1015,3219755),(1018,8892249483967611732149),(1027,1855551773201891388),(1028,3449141),(1031,3547445),(1033,3416379),(1040,14430134434),(1046,3416411),(1047,229254751731762),(1048,3219787),(1049,1062978719843999914),(1052,3252551),(1056,3187019),(1058,846779546430947482),(1059,13826007231),(1066,3416405),(1067,3449173),(1079,17114734785),(1081,544994935116857380),(1082,3449189),(1083,1603340847884443689),(1086,14093884489945752018975),(1089,1139540462862344373),(1091,3383659),(1092,3416427),(1096,12885893184),(1102,3481969),(1105,227055728476210),(1108,1144016572014116915),(1110,139101174456474),(1111,7933005284634569121950),(1115,1144045712696983711),(1119,72846451605904883659006127),(1122,1558297154291458074),(1134,139103053553853),(1135,17114652887),(1136,8560329699925943459990),(1138,8892393622246639665310),(1145,37782326356634788933599264),(1146,1085498367919390769),(1151,31132348864501445294366740),(1152,13355938164705535516714),(1153,1720444884026613847),(1166,139104127639708),(1179,195720318378052),(1188,1080990362929963032),(1190,228706942304318),(1192,13355951675504417628234),(1198,231452701007907),(1208,1071985917487964323),(1210,1612358492768493606),(1211,9372081028507381432372),(1213,563016481458626613),(1219,563016480049299512),(1315,1040435979473985686),(1319,810714457742712856),(1320,1040453574143393993),(1322,1711436585461358645),(1326,486442641329258546),(1338,1099007517198532786),(1339,3481957),(1340,486447589735604274),(1343,3481959),(1349,37782326334113491792052244),(1350,139104396091548),(1353,15436030054),(1354,1080994218401947820),(1355,1630371791967707210),(1359,1630365194897940522),(1360,563016481123303480),(1364,195720318345252),(1366,3383655),(1371,118211459940511),(1373,4685981958111276711986),(1374,229254751617060),(1377,15532464787827211018276),(1380,195719982514212),(1381,130304208838818),(1384,544996034964029478),(1385,3383679),(1386,4686017990754640027704),(1392,130307833176236),(1395,140200686035094),(1398,3416445),(1402,3481897),(1403,1711436584052072507),(1410,1603350194404778020),(1416,1603343596931948585),(1417,572023680512016440),(1419,3449209),(1421,1040453574143320214),(1425,495455339551440964),(1426,3416421),(1428,572023680512278584),(1429,3416373),(1438,1612358493171146790),(1441,1612358493171146822),(1446,17114521790),(1452,23892639749),(1460,139101174407316),(1464,131954818097264),(1465,118211393167510),(1469,15532644931812305838116),(1471,8892402629444485013660),(1476,132507057873052),(1477,4169446090902021226537),(1480,16980353196),(1485,131404995748027),(1488,1135006073419169829),(1490,1711436584052072501),(1493,11363739320698083385380),(1494,1603350194001715241),(1495,544997684500004920),(1497,23891632205),(1500,1612420065151172646),(1508,1612358492768493638),(1512,195720318378020),(1515,130857387475107),(1518,1720444884228071518),(1520,1603343594918682665),(1524,11584848046354197815322),(1526,107605761581434954997710884),(1530,3449191),(1532,563016481458847800),(1535,206716306726965),(1538,230905831194684),(1543,1720444884026400827),(1546,210019539738734),(1549,1657393389933281360),(1550,196828621234246),(1552,13577312604387119996969),(1554,13577312604387119996973),(1557,15705358435),(1574,131957302050973),(1580,1044945627757215825),(1581,1085498365570457769),(1584,7010609527555859161245),(1587,11275280424),(1592,1720444883825385566),(1597,869299194305052829),(1604,1067481766225600674),(1606,9335110951675620638893),(1612,8560329699926614810820),(1616,111225344855154132972478505),(1629,864790095776915513),(1630,76473561119662243826942147),(1633,1878054926186668085),(1640,206716306628649),(1644,4464621033075992297528),(1646,13577312605486631624745),(1652,16107118704),(1654,1693459025088544889),(1657,14020606465495427686492),(1660,13356357002219727183975),(1664,1603340845535633449),(1668,1098981675319533737),(1669,11363487114170745634845),(1670,1387141124581662749),(1673,8855491103255029473344),(1675,195720318099492),(1676,8154307660125851435165),(1686,1612349146650714147),(1692,209464213651524),(1699,196271215050812),(1702,1823999633479925784),(1705,208915598368813),(1707,1878059875398467634),(1709,1071986469458690091),(1712,195720250826797),(1714,104465954103459),(1715,1071983720075411631),(1723,1720444882952659003),(1727,1711436585461309493),(1728,544994935116832809),(1733,109964048670784),(1734,9371999958213174616116),(1735,106114617516182),(1738,9371999949412451016790),(1740,6166585413865649138679527527186440),(1743,195720653922377),(1746,1720444884227678255),(1750,138551887888505),(1753,1720444884228071486),(1759,89464679908407982143356964),(1764,9334921800491271078058),(1767,14021128846211247677481),(1770,1630372891680661546),(1781,11806208975238511042597),(1782,208915598630972),(1783,1139513522209980564),(1784,11806208974138999431207),(1785,11363464596172608692259),(1787,16980517045),(1796,1720444883825385534),(1798,1720444882751307807),(1799,32644797429122588878479401),(1801,130869614466960133793726489),(1804,1603343596663513133),(1805,1062978720179380399),(1806,132506051117257),(1808,139104597450939),(1809,572015983460925502),(1810,102816686661801),(1813,112162871140533),(1815,13087506581),(1818,107605761446326966176481300),(1821,208915598770267),(1822,563012082405703748),(1831,14093884491596361637947),(1832,1657386792527847503),(1834,1711436585125814331),(1835,1720444883556638767),(1836,1040437629546807465),(1841,118211325837463),(1846,1139544862318485724),(1847,126457461932231),(1849,206716306726953),(1855,4686036005154961473596),(1856,1720571878760570927),(1859,195720317820963),(1869,1139544860908855483),(1875,113262516986019),(1878,131405465313438),(1897,195720318345284),(1908,1103508917198708937),(1911,495455339551580233),(1915,117659824758836),(1916,4686035996358868475963),(1917,4686036004055584088123),(1918,38387453497865138430525490),(1919,12080586804),(1924,4686036005156035239995),(1931,999917328870793417),(1952,139101912670395),(1955,139104060408019),(1969,104465752776873),(1973,105565801160862),(1987,1139540462862434497),(1991,968380034703474847),(1993,1638521),(2011,14094393464882962882622),(2025,98964167139369),(2037,9002857884217955876921),(2040,1071985367463542883),(2044,12483239994),(2049,138554573144173),(2054,115459500160689885913399348),(2069,15704465514),(2072,108207716346633456886612006),(2124,8781713157804248031390),(2131,1098981675319500964),(2135,8486367067297953923135),(2137,72544183090872744565268586),(2164,17046683769),(2169,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c615482f10829 0x12209bc45b0091 0x123209cc46908f6 0x45a0a0c06701ce) (w 0x1d9208bcb2515da 0x1ad423f415d88e2 0x118c2fb86668353 0x6bc5bf80ee835f)) (q (w 0x116c33641b181ce 0x75c31d80468393 0x18c1f141d383aa 0xc7c169827d0d22) (w 0x34642eb41d788d6 0x7fc0848369099a 0x640558b7f12e2 0x126c240410989ce))) (q (q (w 0x6b406482e483b3 0x6600c80ab073e 0x442064c4690091 0x34b44808207115a) (w 0x2b4c5568887032a 0x29741f2801710e2 0x115c200843f126e 0x179c18d84ad09a6)) (q (w 0x13dc35b8649006e 0x81c6e48110802f 0x2404039828907d6 0x228c5e48d2d0cb2) (w 0x21c45698aad110e 0x93c115816d1552 0x5c378822d04aa 0x9f434c88b709ee)))) (q (q (q (w 0x2e4446e80950b26 0xdc2f3831b08e2 0x13bc35b87690c92 0x96404280450656) (w 0xd047078110802f 0x1d943c280bb0542 0x1ce042832b1106 0x2a340c3814d013d)) (q (w 0x192401b801700e6 0x5e03d825904ba 0x44414583f50541 0x37dc43b82a080e7) (w 0x192401b88a310e2 0xcac2f3847109ee 0x2e4434c84ef0f5e 0xfac1834095811e))) (q (q (w 0x2f2432c890103d2 0x21c45568887032a 0xa84146828f10ee 0xdc18d83131bee) (w 0x1cc35b85e70c92 0x13bc3d7832b012a 0x2e4434c8205011e 0x1c6c10b830c80e7)) (q (w 0x23c31684ef087a 0x1a642c88f4104b2 0xa9a04ac0731722 0x27e277837d0072) (w 0xe418d810d054d 0x1c4413e86a5060a 0x81423885790e36 0x1cc12c8b910d32))))) (q (q (q (q (w 0x19241f480950222 0x2560398259013e 0x96404a862d011d 0x78c137407380e6) (w 0xe4c3bb80a511a6 0x19640bf865a812b 0x27e32480370636 0xefa003c0070fc1)) (q (w 0xb840ea813d048e 0x26e2052c19f052a 0x29205dc9f505ee 0x1db2052c2970302) (w 0x156a086cd771a26 0x12c00a413d8e42 0x111a025c1f308de 0x40c451b417f88ee))) (q (q (w 0x7a61098a9e83bb 0x293a0f9c2ed0825 0x1b320fac41305f2 0xe420d8c1b101da) (w 0x106460e420586ae 0x73614681cc840f 0x42e1ce810b0bd5 0x1aa4728812b03d1)) (q (w 0x33720f4cbdd1b66 0x6d4024420f89be 0x85e23c84710427 0x36c4a8821988c2) (w 0xcec38040db9112 0x1bfa110c39109be 0x12a4007405780ae 0x8ae14f82d0844b)))) (q (q (q (w 0x3c18880c7148d 0x1de36e86db00ee 0x123422d80e700cd 0x2e4423c81b5042e) (w 0x1cdc1b880f68483 0xcdc12a909881ef 0x3b400780ef0156 0x324231837303ee)) (q (w 0x85c1208479091a 0x882055c471036a 0x42c6f740c99096 0x2b4c6b081e881df) (w 0x2c944448409113a 0x42e45988b91162 0x20bc49b84070399 0x1cdc24c4221964a))) (q (q (w 0x91e3388498848b 0x326400a86350311 0x2a5427484a7042e 0x57c113807900ce) (w 0x91462683710532 0xdc41228c4d01de 0x19e1c7822a802b 0x181439e816d1fd5)) (q (w 0x36cc46a8875162e 0xdc414c873700ce 0x137c41c884e80f3 0x1e481540ef841a) (w 0x1fbc0aa40799856 0x20dc1cc865b065e 0x10845fa8889113a 0x13446a88d311ae)))))) (q (q (q (q (q (w 0x109c0338db31c46 0x1e4182830104b2 0x10e429083130882 0xd9c00a83a51856) (w 0x13639b8247011e 0x18d420b80c511c1 0x7a2033c42d0342 0x7ec1328079888a)) (q (w 0x2c9435484eb0df2 0x8415d41559112 0x2f84203871f0bca 0x9cc0e38d8102f2) (w 0x5544f689c71362 0x2c94595889d15a6 0x32ec45988b91162 0x5dc195415599da))) (q (q (w 0xf4c0aa83050602 0xd8c05c835482ab 0x5e4222850d0c0e 0x28ac4d9867f0bc2) (w 0xd520afcb2b164a 0x1c67f8860700e2 0x38d42f285e30041 0x136422b84010c0e)) (q (w 0xfc03886a519ba 0x5e46df81c50322 0x26c4342868304ce 0x227457a815f0ce6) (w 0x22cc45c8b251656 0x12c428e8ced1976 0x10b40338155006e 0x103421840718626)))) (q (q (q (w 0x5de66c8baf096a 0x1dbc2df839703ea 0x7d439e4189874a 0x71646a8b170343) (w 0x13dc08541898312 0x104c4de818d0e7a 0x30ac1d2818913d6 0x6643f1883c8313)) (q (w 0x2d0c28484070842 0x227453f82310c06 0x22cc45c8173164a 0x7cc5ff887315a2) (w 0x6244f68a21138e 0x6cc1d28c2b0a42 0xa34226418982aa 0x2dc43f81bf0732))) (q (q (w 0x7ac27b825d0442 0x2f742df839705aa 0x6cc1d285210ede 0x96421383050636) (w 0x101c003418d8602 0x8c4301828f0332 0x21d411f80db088a 0x63446a88d311ae)) (q (w 0xc0412c831b0366 0x36e175825c800f 0x62418282a1000e 0xc4c22081550872) (w 0xd9c02680711856 0xe5c2264007811e 0x111472b81b30eea 0x288c0af81dd0ede))))) (q (q (q (q (w 0x29fc45983a51856 0x1cf44588ad31172 0x19cc8154155806e 0x12c428e81f302aa) (w 0x1340388007006e 0x832003c08f06ce 0x183c284817d0662 0x227453f804f045e)) (q (w 0x22cc45c8151164a 0x1cf443980af07e2 0x28c42f086730006 0x1365148a3708e6) (w 0x110415480150436 0xc1b38521011e 0x3ba00ac00713ea 0x28a437b860f0a12))) (q (q (w 0x19c44e8a7f08e6 0x2bc4dc88b9081a 0x273c2158d810e7a 0x28dc33985e1002a) (w 0x148400380031462 0x1e047844106ce 0x564f782f91335 0x165c5288bd71041)) (q (w 0x10b435289dd021a 0x5439e4067874a 0x5603388d5162e 0xe5c0bb82f91319) (w 0x1aa42df8c0f1b66 0x54c07840678ce6 0x2a7c37b832f095e 0x2f44739816700e3)))) (q (q (q (w 0x2c5c444889d1766 0x235446988d710ea 0xaa4354867300ce 0x19e2208ce92056) (w 0xb7c7b180c70049 0xe6c0bb82e70122 0x36cc6d28297071e 0x6ec13440ef8882)) (q (w 0x12bc0f281e309be 0x59c54f86f70df2 0x22745d98bd10e7a 0x235c43a8b171112) (w 0x274407788d511a6 0x344c4f689ef0962 0x2b52033c44100ce 0x277400a80ef83e6))) (q (q (w 0x139401940159392 0x10b48598033834a 0x3c635283a50d52 0x36cc0f9839702ed) (w 0x71433985bf201a 0x43600a80f10882 0x4344e380ef13b5 0x137a00ac01501e2)) (q (w 0x122c20380c38186 0x2ebc0b984b31162 0x21cc66c873d1652 0x104c4de89d10bc2) (w 0x344c4f689ef0962 0x19c220801511f2 0xce2168032802b 0x22740b880c31841))))))) (q (q (q (q (q (q (w 0x101c20688b91162 0x246c057873d10e6 0x28dc51885e10ce6 0x1aac01989b90176) (w 0x27d422086a508e6 0x26e2019ca371462 0x227464c822f0c6a 0x189420088b909b2)) (q (w 0x1104057804d0e7a 0x86c51b8a310a42 0x2ba026c9f50552 0x273c2158343026a) (w 0x1784019804d1152 0x28c451b89e30ce6 0x181200ac01513ea 0x222444e8bb300e2))) (q (q (w 0x235446988d710ea 0xe4c60783830382 0x1360da8a508067 0xdc22082a90065) (w 0xfa420282c30602 0x5400183050222 0xce047800706ce 0xe4c1c180750431)) (q (w 0xfa408880330542 0xc0400182c3080a 0x1c1b38015060a 0x11ec0074007811e) (w 0x3a1c1028df2802b 0x2c940e5809d089a 0xce39e88b31656 0x11b2033c1570331)))) (q (q (q (w 0x101c3e486030912 0x1024417818f039a 0x7ac2ef84f5164a 0x29a038c2011062) (w 0x16fc294807110fe 0x1c643e89030eda 0x64c1c8840d1da5 0x15a03ac2010396)) (q (w 0x36c182405180a2 0x83a04ec2a100af 0x972029c06700a6 0x3cc3b1406785ea) (w 0x29e2f88635034e 0x1cdc1b881b9214d 0x37c41ab8050815f 0x15406440bb84be))) (q (q (w 0x2aa02ac1cb00ea 0x2942055c2410d2a 0x2f5c6b3882109ca 0x305403b40c3885a) (w 0x3dc14f80c30d4a 0x1cf44588ad30be2 0x1de0038367011e 0x14e02a8053105d)) (q (w 0x135c01283890491 0x2dcc271842905ae 0x8ac1d983b1001e 0x101c28f40c9853e) (w 0x3be3568a9281b7 0x2a4c2ef80531679 0x227422080ef09ee 0x7ac3ef88b914fe))))) (q (q (q (q (w 0x79c35781cb1096 0x2d644588ad30b7e 0x1dc39e88b3164a 0xd9c055808f0872) (w 0x1392029d0e9000e 0x1de11580c90762 0x92c02281b70ddd 0x8ac05780770762)) (q (w 0x30e2f880c2815f 0x32635286ad1526 0x3be06181031635 0x2b4c0648c0f1ff1) (w 0xd9c21c873d1162 0x14e029808f000e 0x30c07786dd09c9 0x11e4017848c8187))) (q (q (w 0x43a2017c471036a 0x11e4298405380a6 0x14c44840c9836a 0x14406b813c80a7) (w 0x11340cb825f07d6 0x1552028c2930522 0x2312077c59d096e 0x3bc028859f01b2)) (q (w 0xa4c0f8804f00a3 0x2ba06ccb43167a 0x2e6c3b788d510ea 0x30c1158077071e) (w 0x1e645ac80d8815f 0x2fd43e6882d113a 0x234c46b88db10ea 0x2bc4c68c0f11aa)))) (q (q (q (w 0x177c29084410d5a 0x268427b80c3132e 0xbdc17c81f5005e 0x10e40478367000e) (w 0xb32029c89100a6 0x14c416b882104d6 0xf2c5cd85af16e6 0x1cdc1b8822b00ee)) (q (w 0x113203bc29f0186 0x2be357816f0b7e 0x2ec226859f0c15 0x2d0c0f880ef0a3e) (w 0x20b444e87991c32 0x236c43a885717ea 0x2bc46a88d311ae 0xa3c14684f70d5a))) (q (q (w 0xd42bf80da8177 0x1abc0b785bf00aa 0x2c9442a88d71136 0x2cf443f8a7f17ea) (w 0xc6c12e80b70176 0x2ee147828d09ee 0xe1c00d81791579 0x177c356828d0176)) (q (w 0x16fc68580548037 0x16742cf8871100a 0x2aec451889b11aa 0x1dc150801b0f9a) (w 0x110418980ab09ee 0x9642ef82c30636 0x7c4028401b8186 0x2274469882d10ea)))))) (q (q (q (q (q (w 0x2d0c46d879911ae 0x303c46a8bf5167a 0x14614984f70d5a 0x92c0228c590dfd) (w 0x1f3402881b304ce 0x106402780c909ee 0x2fd444e8b43167a 0x303c46a88d710ea)) (q (w 0x1ab42ef801b0222 0x148422080c304b2 0xc6c047800706ce 0x14c1618003060a) (w 0x13c03380508037 0x2fd43e6889d167a 0x303c46a88d710ea 0xbc03b84f70222))) (q (q (w 0x1ab42ef80570542 0xb0c00d80c304b2 0x14c18d83050006 0x110400383670a42) (w 0x395c2264007811e 0x29fc569828d12ea 0x22c42ce859f1aae 0x1cf459488b31172)) (q (w 0xbe1d28b128037 0x1232027cdf7000d 0x11c4028c0ed090a 0x1bb4317802680a7) (w 0x2e443b28f4109da 0x1b1c3468e1b01c6 0x8e430b40278be2 0x1a342388f470eca)))) (q (q (q (w 0x39b4091861080ab 0x1de53c82b280cf 0x205418e82630655 0xd0c190862d0c5e) (w 0x4440f080670dd6 0x1b1c2f880270cd2 0x37dc150868d060a 0x13bc31d871080cf)) (q (w 0x14ec3bb82b30d4a 0x5424640ab8b32 0x2a343ac80e70e06 0x3884393805308e2) (w 0xd9c05e8f92802b 0x101c01083548177 0x2c9459584450c0e 0x3604459867f0cfa))) (q (q (w 0x178413081790e7a 0x2ee05d80068043 0x174423d80e9001d 0x13b4710872700a6) (w 0xa7c00a87651e82 0x5418c40d988e2 0x387404740db88e2 0x11c41b3847901c7)) (q (w 0x363448140ed800e 0x6cc00d40f19382 0x282c50480211b2a 0x22c456980f10a7a) (w 0x1c6fb84f70e7a 0x3bda00dc0ed0176 0x1c6fb801b03e6 0x2e443ad84aa8037))))) (q (q (q (q (w 0x2a343ac8c608043 0xec401085db01d2 0xa7c27783cf001e 0x8671087270c26) (w 0x1c00d80e9811e 0x151c01089e48037 0x6e003801b086e 0x10d44ec82c50e79)) (q (w 0x303c4c64021938a 0x3c635b88b115a6 0x3c44e38cc313b5 0x152c01081a11166) (w 0x2ec02784f71856 0x43a4448801b01da 0x8608a87648037 0x12343b280d10975))) (q (q (w 0x165c3528d5b08e2 0x185c1c98d77181e 0x11c47368f470e4a 0x8d4164404f8d1a) (w 0x27644e282cb0ede 0x195c5d540bba15e 0x26a2076c28b0686 0x185c4df89e505b6)) (q (w 0x9c369810f0c5a 0x3c6003801b1bee 0x402010c68d0041 0x845c8875b03ee) (w 0x1a34710829f0e4a 0x13a010c0070036 0x22cc458881315a6 0x3f2027cdf70342)))) (q (q (q (w 0x7d427786a511ea 0x26ec4df900d0726 0xf618a803c81ef 0x3dc7fc839301d9) (w 0x395c0b782010fde 0x2b4c3cc86af0176 0x22f458b8b2b1026 0x192437988b31162)) (q (w 0x13c2a58df70d1a 0x6c2a380f10042 0x1c6fb81a1000e 0x11e402087648037) (w 0x2fb2010c471036a 0x263a020c871100a 0x6e874854b0036 0x175a027c0bd00f5))) (q (q (w 0x3bbc15384791ed6 0x14c159876509da 0xa7c06c801501b6 0x14e12c8e210e4e) (w 0x165c06884610821 0x222c77e8be90cb2 0xa9c1e384f5102a 0xa2c12c85e70726)) (q (w 0x974285888a8177 0x2ec10b84610cb2 0x37dc150828b0686 0x179c0088073006e) (w 0x27a05dc30104b2 0xa4414988d31112 0x25477e87770afe 0x179c1c980370636)))))))) (q (q (q (q (q (q (q (w 0xd9a04ac4f70602 0x2f600380398072 0xc1405d80530221 0x441808073006e) (w 0x1c074836680a7 0x2542cb80e28177 0x4402980bb0222 0xc0403980bd04b2)) (q (w 0x6c0018305000e 0xe4c145806680a7 0x1b1c01381db0222 0x9e6fb82a1060a) (w 0x39b424287250415 0x784055847100aa 0x235400983210656 0xa9c1e384f5102a))) (q (q (w 0xe4c12c85df0d1a 0xa8408883430516 0xc5c12e40139bee 0x8427b8723101e) (w 0x44414583430026 0x9c12c85df0176 0x14c3468df70542 0x1c00d83050006)) (q (w 0x22cc4448078800f 0x22c456988b9113a 0xd142c9832c8027 0x23c271802c8037) (w 0x2d3402f83b7077a 0x2472003c367000e 0xe8c3b2833901c2 0x42a010c00706d6)))) (q (q (q (w 0x31ec48e40278ce6 0x860108112805b 0x1d9418180c10059 0xdac1cf80a31b92) (w 0xb6003837f0e52 0x3242e884970581 0x14e238821708f2 0xde439e850f004d)) (q (w 0x82013c9bb13b6 0x4cc6468dc91722 0x86003837f0e52 0x22020c8a30081) (w 0x3f4c20a4055908e 0x220c14285d080bf 0x34242288b9109ca 0x1c39b837b052e))) (q (q (w 0x138c274805480cf 0x32f202ac0070606 0x1cb4394872f0a5e 0x11446c781210012) (w 0x1c18184e5074e 0x14c41fd81d880f3 0x24423842909ae 0x1b9c02a85d10b22)) (q (w 0x14c0038303015a 0xd9c047800980f2 0x152c04d898a80ab 0x17c21c802700f3) (w 0x1c942888ee8804f 0x28c74d807d05b2 0x2b4c013839f053e 0x10b402f873d1162))))) (q (q (q (q (w 0x1541b380070086 0x5341ce407d811e 0xbf403588830f72 0x2060038b690102) (w 0x1c9c1e7822d00d9 0xc4c74d812b0786 0x9c01781e71652 0x1f41d2808100be)) (q (w 0xd9c02980070782 0xbe21c808f00aa 0x10c717839d01a5 0x1b60038b6905fa) (w 0x1f630983cf001d 0x3724410876103de 0xe7c14f804b0c2a 0x164c5c8806d004e))) (q (q (w 0x1c047802f11ba 0x9e02a836700a6 0x1c9c1b3807d011d 0xdfc3948451005f) (w 0x185a02ac0070097 0x23c1e7802100f2 0x1a7c1bf805506ce 0x9e8748007004e)) (q (w 0x2c943398d610025 0xe7c6e440139166 0x1a6c0034055800e 0x1c005836680db) (w 0x2c0034027804e 0x85c4438cf880f3 0x1f66cf8a7910e2 0xa2c03e80090565)))) (q (q (q (w 0x96418180a30222 0xdc00382a10586 0x2601380790602 0x9c00380ad00f5) (w 0x26003804b0012 0x26004801b00cd 0x6e0038085011d 0x12e0a583a907c1)) (q (w 0x5e00380170601 0x22033c0790005 0x572004c3670036 0x1ca4003836b002a) (w 0x178402040159c42 0x2a3200dc4f702f2 0xbc2a683f7029a 0xdac02a8f9309de))) (q (q (w 0xbe7108729000e 0x262c4c6828b0035 0xbc004805f0a96 0x6e0048c672056) (w 0x6e00d805306cd 0x1aec402805b04b9 0x3222017c1790516 0x13c0a7813b0032)) (q (w 0x1ca41cf88ad00aa 0x5342a681871c42 0x1e14003836b151a 0x5c039802f0222) (w 0x13dc004832b000e 0xbbc12e40178602 0x13c400180170033 0x5e15080090656)))))) (q (q (q (q (q (w 0xbc27a8053054d 0x5408880090656 0xa841f480170032 0x56004801b0656) (w 0x198c1eb8287001d 0x13b41a585d10296 0x1a3400387651f0e 0x1c2648168802f)) (q (w 0x2e4413e806307be 0x1c346801711ba 0x1540884015802a 0x21c45c586bb0512) (w 0x5e004832b1622 0x13d427b8217054d 0x2a7c23081e1002e 0x21c4443840502ce))) (q (q (w 0x2419583011622 0x44200bc0270586 0x7b42d286bb033a 0x21c400b800300ce) (w 0x1c18083e91622 0xa84004832b0586 0x26a00bc015004e 0x1b400182a10012)) (q (w 0x6e00a8027002e 0x2e443ab81f71065 0x6c0888021005a 0xdfc3928015004e) (w 0x37dc00ac007002e 0xec02181d0802f 0xbf4035814d073a 0x2439b829716d2)))) (q (q (q (w 0x1e00a8017000e 0x1972004c4790099 0x6d42994015800e 0xd8c174401788f2) (w 0x1a2c6e7850d0286 0x2bb459584450886 0x5e466888b3164a 0xd3c35d88068037)) (q (w 0x20140ac86088043 0x120a013c8a310e2 0x12c0e986cd0346 0x1392016c27f0606) (w 0x13bc70e85db0cc6 0x6645dc8c5a805f 0x353417187e1131e 0x177c3ba805d1d02))) (q (q (w 0x6c2a589971312 0x2b4c5ac84430d16 0x2c94576844514fe 0x22cc45c88b1162e) (w 0x95c2e8401b8e7a 0x1dbc3b6838f0b2e 0x1a942ef811711a6 0x1dec62d89970ce2)) (q (w 0xb9c0fa805f05e6 0x43a400a84ef0036 0xf200dceff0072 0x177c48b89b71742) (w 0x1c0c5403d800e 0x6e00d808e8083 0x6c2026c4791c39 0x2632027c0e71712))))) (q (q (q (q (w 0xd9c1dc80218042 0x30ac27b84950a96 0x73c075857d0072 0x6e00d83ff002a) (w 0x14e2bc857d0099 0xd842c280b91515 0x16e2c1821c80ab 0xcaa02fc28b0985)) (q (w 0x19c40b68179005a 0x2b0c602402d806e 0xadc28c82b1055e 0xb41824063800e) (w 0x29dc4648607174a 0x14c28f885910ae 0x1c39082b706ce 0xa8412c85df00c6))) (q (q (w 0x147c0298366805b 0xb430188790f2e 0x9642ef82b700c6 0xb600382a10e42) (w 0x3e3c21480d10449 0x3340c883670f56 0xfc00f81bd08ae 0xcac0ca8d9904da)) (q (w 0x23245d283050ef6 0x202c4048af514fe 0x18041b18361057e 0x1bcc33880370d12) (w 0xa242778441056e 0x146c200828b0222 0x1e740e687f90a2e 0xa3c18d84070412)))) (q (q (q (w 0x1bc200fc007051a 0x316c22883e71712 0xcac07a863b0ef6 0xa3c1448179053a) (w 0xd7c1b1403f8802 0x21ec40782bf0166 0x18e147828d1552 0x23340a387990465)) (q (w 0xa7401f8755060a 0x18c0bc817b055a 0xadc379836704ba 0x1fe428b851b051e) (w 0x7c18d8407039a 0xb400382590006 0x7e01c801b0542 0x2c8c27b84190191))) (q (q (w 0x316c33886a514ba 0x2a2a016c5df0ef6 0xcac01683b500a6 0xd9c12e80b711fe) (w 0xe412c82a1056e 0xb6003801f0036 0xcac62d820701bd 0x2e9415d830502f2)) (q (w 0x228c43f88c3100a 0x143c28d8517105e 0xa8415b802d0802 0x6c01c82590bbe) (w 0x7e003801f09de 0x3ab427288211e2d 0x12c0e981a3033e 0xb613f8c5b0606))))))) (q (q (q (q (q (q (w 0x9a00fc01f011d 0x3ac27b85df02f2 0x9e1ff805f006e 0x177c04383b50ee5) (w 0xadc07584f704b2 0xa841ff805f006e 0x9c1958077000e 0xffc01b830100be)) (q (w 0x964150801f01d6 0xcaa00fc0390036 0x351c30440198032 0x211a013c007056e) (w 0x1b3414a8ae10126 0xb40258acb044e 0x1dec62d827f06ce 0x6400f82e70c76))) (q (q (w 0x15c00f801b0542 0x23c00f801b0542 0x9cc28b82508037 0xf4c39e88b3164a) (w 0x1c06180ad2006 0x253200fc01b06ce 0x2684219899b027e 0x3cc0538e59071e)) (q (w 0xb9c09882f30052 0x3bfc00d801f000e 0x34341e1401f811e 0x3a0409584bd00ea) (w 0x1dbc141876d1c32 0xf2451a8a3d144e 0x2b4c45c8a7f1656 0x22cc5928b591162)))) (q (q (q (w 0x592016c0070e7a 0x7c01cc0070a96 0xfe0f6801f8036 0x3ac2be8bf919d1) (w 0x14e00d801f002a 0x7c24a82f3133d 0x82031c00700a6 0x30ac80180630afa)) (q (w 0x14c179820306ee 0x13dc24a801b007e 0x7e003801f01d6 0x1e040ff817f1d4d) (w 0x2702010c1df07aa 0x2fe42be853d0716 0x1c4e6801b1392 0x4a01fc01f03ea))) (q (q (w 0x14e4588ad31c9e 0x28bc02080c31b59 0x28d44f9873d00a6 0x1c00d801f03e6) (w 0x106003803f147a 0x28345b884590011 0x22029c53d13de 0x2fe44f284370ad6)) (q (w 0x22cc576805312f6 0x1c0f9873d0a8e 0x7c01f80410013 0x264501403f8036) (w 0x2400385470316 0x7c00d803f092a 0x2bc0d9803c8013 0xe5c03882d50066))))) (q (q (q (q (w 0x4c2ef8e570eea 0x303c0928ad10ede 0x28d451e8a27005a 0x22e453f84450792) (w 0x2c945ac88b115a6 0x25dc0f9873d1166 0x1dd41714013800e 0x28dc511805d0bbe)) (q (w 0xb6576844313de 0x4c016897b0291 0x2c9453f8ad316b2 0x22cc45c88b1162e) (w 0x1c4bb81f30e7a 0x11645fc89ee8027 0x22cc57680150afa 0x3ac24a81f30e7a))) (q (q (w 0x6c00f80090026 0xcac5d683008013 0x1c15b80290042 0x44418283410027) (w 0x452a874f1c76 0xa8415e8b2515da 0xadc00d82c30d02 0x3752000c0070012)) (q (w 0x21c418081e1110e 0xa7c0098021066e 0x1d3c0888341073e 0x1c15b86811afe) (w 0xcac1a084c6803f 0x21d415b80290026 0x12d460d4013800e 0x2dea010c2010352)))) (q (q (q (w 0x7a016c35f02f6 0x7e15b86811c76 0xd8a019c0070006 0xf60bc8d010a1a) (w 0xfe12680b704b9 0xa8401e832b0052 0xf600382b70d02 0x131c12680290655)) (q (w 0x1a0415083610172 0xf2020c007056e 0xb4404887512ba 0x10415b82a10d02) (w 0xc72016c00709ee 0x4c01f403d815a 0x232415b8681005a 0xa8400d82c30066))) (q (q (w 0x4e00382bd0012 0xdbc20680b10a3d 0x87a016c0bf0326 0x15428f828f080e) (w 0x90c01685850172 0x16fc08f8020805b 0x5ec43a8857005a 0x29542d588c902e6)) (q (w 0x234c0098305076a 0xc6c00088251132 0x6c16186810542 0x1c0048003056e) (w 0x4442ee86ba8003 0x228a009c02901aa 0x22a016c3e900be 0x5ac195823711be)))))) (q (q (q (q (q (w 0xeb42f886d9060a 0x1d3446184f7005a 0x1a0400080eb0afa 0xadc150801b0586) (w 0x7a000c0070012 0x64150401f800e 0x345c15a851e8033 0x6400982b3063a)) (q (w 0xadc34084f70afa 0x232442b88751186 0x6c1618003003e 0x1c15e80090542) (w 0x29d40d683d48033 0x2eb4041829f0602 0xa8415b832b06b2 0x2a2016c00705ce))) (q (q (w 0x228c15983e9003a 0xa4088828b0026 0x180c01e82a68027 0xb4009871d09ea) (w 0x232446188750032 0x1a0415082bd003e 0xc15b801b0586 0x272009c0070012)) (q (w 0x7b400980198012 0x932000c0010032 0x21d4582833306ee 0xa8471e874d1192) (w 0x15f412c85df0d02 0xb0c00382b701d6 0x208421284528027 0x15c1d582950242)))) (q (q (q (w 0x21dc155832b078e 0xc744648875160a 0x177c3408e3d0e9a 0xadc075857d04b2) (w 0xe14009800705ce 0x2415082c30002 0xc2000c0070036 0x1392004c2a30aea)) (q (w 0x1abc0044013917e 0xebc1118e0c8013 0x354c2ef877500ba 0xd4c14d401995da) (w 0x22e453f88b30032 0x6639e88b115a6 0x1a243a782110c09 0x119423483f88037))) (q (q (w 0x13c19c87030266 0x7e344812e803b 0x267a014c007136d 0x1c4f9402d800e) (w 0xce00382b68063 0xf7201ec0070709 0x1c249403f800e 0x1e00380608083)) (q (w 0x14402781390449 0x31c0ba80c480a3 0x12473784630a72 0x1260da84790272) (w 0x15e426040538af2 0x2bb4444874d0cb2 0x52c2778ab680ab 0x17e1d9800c80af))))) (q (q (q (q (w 0x13bc0cd85b7156d 0x5040da813680c3 0x18e0da8479063e 0x122033c2a90001) (w 0xbf433881cf03ae 0xb1c07c406b8002 0x3b4c1a984070286 0x2bb400d88b10e9e)) (q (w 0x1cf44598b250bbe 0x1ac0eb802e80db 0xbe00081cf05fa 0x6d430988af0191) (w 0xbc21c406b8002 0x17430b801900da 0x22cc5928b590476 0x23940e7402f8e7a))) (q (q (w 0x8f403640718ce2 0x177c39e88b3164a 0x2a4c01790e880e7 0x109484c80c4805f) (w 0x32400b86cd0852 0x362a03ac1b50c26 0x1d4024857903f2 0x22cc02e806d0ce2)) (q (w 0x73c21c80190e7a 0x1745ac8ff900da 0x8ec39e88b3164a 0xf341e24019805e) (w 0x354c6bb8c0f023e 0x160c5768ad30f32 0x22cc45888bd07da 0x42bc1a4873d03f2)))) (q (q (q (w 0x6448389d913d6 0x1340244019805e 0x1a042bc857d146e 0x1cc0fc8671039e) (w 0x28a448d89e313ea 0x2e2200cc02f0032 0xbe03a804d08ea 0x661b380190029)) (q (w 0x18202ec3530ea9 0x1861b3808f0b62 0x107a036c4f10031 0x2bb407584dd0afa) (w 0x641b3873d1166 0x2bb42be8cf280e7 0x3ac039873d1166 0x277200cc06d0032))) (q (q (w 0xd1c709406d8972 0x52039c0d70afe 0x10c00040198032 0x28200cc01900eb) (w 0x1de00083d50302 0x112202ec58100b9 0x2dca03cc0011cc6 0x23c03dc001004a)) (q (w 0x12c228807900fb 0x6417382970097 0x23a03cc00104fe 0xbec4d0408180d6) (w 0x103c06940839372 0x13944238d650fea 0x1143358e1d0f12 0x2160008057115e))))))))) (q (q (q (q (q (q (w 0xb4c02080cf0251 0x19ac0428007094a 0x40228057115e 0xb9c0408007811e) (w 0x1061b380790032 0x1e64cb82f913d5 0x3d8a042c21b13e9 0x9420c841b0896)) (q (w 0x184c00b80c9005e 0x6d414b82e7011e 0x5e00c80790002 0xf94063847d0241) (w 0x106410f85370a62 0x106c5fa80ff0402 0xa4c14885970b3e 0x1b0c36086b71192))) (q (q (w 0x39fc3a8848f1df2 0xe4c1a485df0afa 0x224417c88e9131a 0x6404281b305ce) (w 0x1040428079002e 0xb200bc3670032 0x5c012c03105f2 0x6404880410032)) (q (w 0xbec01640178082 0x10c00b40298052 0x402180390002 0x252417d80fa802f) (w 0x208421740298052 0xeac14a856915ce 0x5c14b801905ce 0x1172016c3670002)))) (q (q (q (w 0xb4c2748367115e 0x2341a8824b07b6 0x114173886f03da 0x5c01680190756) (w 0x3092016c08f0002 0x1f4c425817d09be 0x5c01680608063 0xb401280188083)) (q (w 0x4740328030804b 0x3b4c28484f7080e 0x26342ef823d160a 0x21d45fa889d11d2) (w 0x230c22082f900f2 0x224402188c91196 0x1b43408e3b011e 0x6cc00b80eb0082))) (q (q (w 0x9400c802d0122 0x7200bc00100ce 0x40da83650532 0x38ac34781c88033) (w 0x13c0ff849f0bf2 0x11e4109401d8002 0x741ea8050804b 0xb63578118803b)) (q (w 0x200ec31f0039 0xc24000403185fe 0x10e0c280008083 0x2028c3650001) (w 0xa64000406186da 0x1b6033817c80cb 0x203cc2970001 0x19c3da408585fa))))) (q (q (q (q (w 0x22e7b18000810f 0x2033c067061d 0x2114000403b8076 0x16602c8000811b) (w 0x2049c4550001 0x7f40494001814a 0x1f400740938742 0xc4712806500be)) (q (w 0x1f61b3801700bf 0x25600b857d0031 0xf3c5b983d90075 0x3c03885d90212) (w 0x23c02b84ef0d9a 0x1944598aed0e9a 0x1f400980950126 0x1a009c01700a2))) (q (q (w 0x4c01dc73d05ce 0x4e00b801900fa 0x18c03081f70119 0x43a200cc017009e) (w 0x22441ae8a93005a 0x22c456988b914fe 0x1cf44598b2516b2 0x15f44c38aa1042a)) (q (w 0x64028c07d0122 0x4e01c83670026 0x15e4550806b0121 0x1f40478367009a) (w 0x288200cc013039e 0xea004c02d0012 0x1f41b38051093a 0x6600c8013039e)))) (q (q (q (w 0x28c2014c0290105 0x26e45148a371942 0x2a5c0108a2a805b 0x240938397072a) (w 0xb41d290f31f6e 0x64c03381431082 0x2d6400d86030922 0x222444e8a7f15a6)) (q (w 0x22e44588b2515da 0x2a8439e81051166 0x30ac00c8029071a 0x5c1898013039e) (w 0xddc00b400980fa 0x72004c0750012 0x184032804f0046 0x2400a4013803a))) (q (q (w 0x3e03d800e8013 0xc6a00ac0090065 0x2041b340178012 0x10403c804a8033) (w 0x1a00dc36704fe 0xd9c00d8019010a 0xdc0088f08800f 0x6600480150006)) (q (w 0x147c03680cb1bd5 0x1f5400f8407004e 0x1cc0f58201006a 0x1b0c2cf88570f32) (w 0x3be446488cd0d82 0x37b41498291007e 0x177c247857d09ee 0xc1408883930692)))))) (q (q (q (q (q (w 0x5400b80090006 0x3be433880528037 0x6401780031df6 0x97400d83050222) (w 0x5412c80070366 0x3945c4401d8012 0x94024848d08c6 0xefa00fc02f08f2)) (q (w 0xb540d181210236 0x1b0436181d5035e 0x1a44021827b0d4a 0x7c2bc831f007e) (w 0xbc0238001003a 0x44400c80030a42 0x97400d8077060a 0xc412c80070366))) (q (q (w 0xb52000c3670012 0x6e47986c1028a 0xa4c03f846d0839 0x2fd41e38ac902b6) (w 0x2354469851710ea 0x13d400c86491aee 0x16140a18841054e 0x177c001805b06b6)) (q (w 0x5c00a800904b2 0x168c2d08200803b 0xd6c2c28193003a 0xc02d82a70452) (w 0x5400b82590bbe 0x101c1f7401d8012 0xa4c13c803508da 0x70c1e3811d1092)))) (q (q (q (w 0x168c46488cb1186 0xfc77c8af70d82 0x44400c8649003a 0xc02d83050452) (w 0xa9c27a82590bbe 0x7600a80170012 0x7e00a8d391ca9 0x15e401f801b1df1)) (q (w 0xc7400f86710092 0xe4c1a485df005e 0x97417a80030452 0x64000832b0a42) (w 0x96400383050222 0x96a00cc009002a 0x2334360859f0f32 0x15f46f6803f1df2))) (q (q (w 0xd242ef805b0032 0xcac1ad81110726 0x96400383050002 0x5400b825d0006) (w 0x1c00e40198012 0x2400c80010656 0x64c0ad82008037 0x1a1c2c08bf5025a)) (q (w 0x3bec77c88d511b6 0xa9c00d85990056 0xd6c114825d0032 0x4441c980010656) (w 0xc1412c85df0006 0x2400a8017000e 0x382402a88d28003 0x4c18080370022))))) (q (q (q (q (w 0x5412c8479036a 0x60c63840198012 0xe5402a887f11a6 0xc0401b8011072e) (w 0x11e40da80130032 0xc1412c85df0006 0x242908001000e 0x58400a4011802a)) (q (w 0x6602f80008027 0x2fd441680ef0c1d 0x5bc36088d511a6 0x25c03780868037) (w 0x51c05a81070a92 0x20e45fa87cd06ba 0x7ac46488cd0326 0x177c1cb82cf0402))) (q (q (w 0x7600b801506b6 0x25c043800500d1 0x2bb441688c501ba 0x167c46a88d30f9a) (w 0x8043e088410112 0x4c0c981430356 0xbd4114835b003a 0x13dc2be801b00b6)) (q (w 0xcac00b80150bbe 0x148412e80110032 0x1c18282590006 0xd9c00480010626) (w 0x10e4000c07509e2 0x4004803c8007 0x12003c69b000b 0xa4404f400b8016)))) (q (q (q (w 0x22246ab805d0526 0x6441cc887f15da 0x12841bb80590222 0x1c18086a70bce) (w 0x2c15384fd04b2 0x54004800501d6 0x22a002c0030002 0xef400640078776)) (q (w 0x1c0188079001e 0x4004803d06ce 0x2274211845e800f 0x1d3471e88cb0802) (w 0x1418280450afa 0x3ac12c85df0d02 0x1c195824b007a 0x400480150006))) (q (w 0xc18e8162800b 0x3ac0028009002a 0x2412c803d0bbe 0x750002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h76 h91 h106 h112 h114 h123 h125 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466980 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3555,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R u50 Z2560 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3787,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1210,(R Z1903 u69 69),(R u50 Z2764 50)⟩,⟨⟨(R u6 Z650 6),Z3919,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1405 91),(R u57 Z2081 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z873,Z4011,Z873,Z873⟩,Z1525,Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1097 70),Z4153,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3832,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1946 70),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z695 7),(R Z3943 u76 76),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2170,(R u57 Z2928 57)⟩,⟨⟨Z928,(R Z4031 u76 76),Z928,Z928⟩,Z1562,Z2399,Z3372⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,(R u7 Z1130 7),Z1799,(R Z2695 u114 114)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,Z1296,(R u7 Z1978 7),Z2823⟩,⟨⟨(R u71 Z732 71),Z3968,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R u44 Z2231 44),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z975 u52 52),Z4053,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1587,Z2424,Z3441⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1174,Z1852,Z2732⟩,⟨⟨Z609,Z3898,Z609,Z609⟩,(R (R u91 Z1372 91) u123 123),(R u112 Z2039 112),Z2847⟩,⟨⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,Z2306,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z1004,Z4088,Z1004,Z1004⟩,(R Z1638 u128 128),(R u57 (R u50 Z2493 50) 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1705 50),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3803,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1216,(R u6 Z1915 6),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z661 70),Z3928,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u121 Z2106 121),Z2891⟩,⟨⟨(R Z894 u114 114),(R Z4015 u76 76),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1530,(R u112 Z2358 112),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1103 70),Z4157,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3839,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1269,(R u70 Z1951 70),Z2808⟩,⟨⟨(R u7 Z704 7),Z3947,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2207,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z935 91),Z4036,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1566 91),(R u112 Z2410 112),Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3670,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),Z1828,Z2700⟩,⟨⟨(R Z522 u76 76),Z3876,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1316,(R u71 Z1994 71),Z2834⟩,⟨⟨(R Z761 u48 48),Z3972,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1485,(R u44 (R u42 Z2238 42) 44),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z984,Z4059,Z984,Z984⟩,(R Z1611 u64 64),(R u112 Z2463 112),Z3458⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3754,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1184,(R Z1874 u5 5),(R Z2748 u125 125)⟩,⟨⟨Z618,(R Z3903 u76 76),Z618,Z618⟩,Z1386,(R u112 Z2048 112),Z2854⟩,⟨⟨(R u65 Z837 65),Z3992,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,Z2315,Z3211⟩,⟨⟨(R Z1025 u5 5),Z4093,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),(R u57 Z2502 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1742 u114 114),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z368,Z3816,Z368,Z368⟩,(R u57 Z1234 57),(R u6 Z1923 6),Z2783⟩,⟨⟨(R u70 Z673 70),Z3932,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1427 u76 76),(R u42 Z2122 42),(R Z2906 u128 128)⟩,⟨⟨Z898,(R Z4020 u76 76),Z898,Z898⟩,Z1537,(R u112 Z2369 112),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3625,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1116 7),Z4161,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2681⟩,⟨⟨(R u42 Z431 42),Z3858,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1277,(R u7 Z1965 7),Z2813⟩,⟨⟨(R u71 Z717 71),Z3953,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R (R Z2217 u108 108) u123 123),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z947,Z4043,Z947,Z947⟩,(R u91 Z1571 91),(R u112 Z2414 112),Z3385⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3696,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1153 71),Z1837,Z2707⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,Z1320,(R u71 Z2002 71),Z2838⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2283,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z994,Z4077,Z994,Z994⟩,Z1619,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3472⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3775,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1193,Z1880,Z2753⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,Z2060,Z2858⟩,⟨⟨(R u50 Z849 50),Z3998,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1514,(R Z2325 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1034,Z4099,Z1034,Z1034⟩,(R u65 Z1670 65),(R u121 Z2525 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2624⟩,⟨⟨(R u1 Z386 1),Z3827,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1249 121),(R u70 Z1938 70),Z2794⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,(R u44 (R u42 Z2130 42) 44),(R Z2910 u128 128)⟩,⟨⟨(R Z919 u27 27),(R Z4027 u76 76),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1549,Z2394,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,Z2691⟩,⟨⟨(R u42 Z440 42),Z3862,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1292 u58 58),(R u7 Z1973 7),Z2818⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R Z2222 u123 123),(R (R Z2998 u106 106) u114 114)⟩,⟨⟨Z957,Z4047,Z957,Z957⟩,Z1576,Z2419,Z3408⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3712,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z1848,(R Z2721 u61 61)⟩,⟨⟨Z596,Z3885,Z596,Z596⟩,(R u91 Z1356 91),Z2011,Z2843⟩,⟨⟨(R u1 Z809 1),(R Z3980 u76 76),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,(R Z2300 u61 61),Z3202⟩,⟨⟨Z1000,Z4084,Z1000,Z1000⟩,Z1630,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3496⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3782,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,Z1892,Z2757⟩,⟨⟨(R u6 Z638 6),Z3913,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R u57 (R u42 Z2072 42) 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u50 Z860 50),Z4007,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1519,Z2329,Z3257⟩,⟨⟨Z1041,Z4104,Z1041,Z1041⟩,(R u65 Z1682 65),(R u121 Z2532 121),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3557,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u50 Z1696 50),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3789,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1212,(R u6 Z1909 6),(R u50 Z2765 50)⟩,⟨⟨(R u6 Z651 6),Z3920,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1406 91),(R u57 Z2083 57),Z2886⟩,⟨⟨Z876,Z4012,Z876,Z876⟩,Z1526,(R u42 Z2346 42),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1099 70),Z4154,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3833,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1947 70),(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),(R Z3944 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R u44 Z2175 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u91 Z929 91),Z4032,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1563,Z2401,Z3373⟩⟩,⟨⟨⟨Z163,Z3663,Z163,Z163⟩,(R u71 Z1139 71),Z1800,(R Z2696 u114 114)⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1306,(R u71 Z1988 71),Z2824⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1482,(R u44 Z2232 44),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R Z976 u52 52),Z4054,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1608,Z2425,Z3443⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,Z1860,Z2736⟩,⟨⟨Z610,Z3900,Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2042 112),Z2849⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,Z2307,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z1013,Z4089,Z1013,Z1013⟩,(R Z1639 u128 128),(R u57 (R u50 Z2496 50) 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 (R u42 Z1707 42) 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3805,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2777⟩,⟨⟨(R u70 Z664 70),Z3929,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,(R u121 Z2107 121),Z2892⟩,⟨⟨(R Z895 u114 114),(R Z4016 u76 76),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1532,(R u112 Z2359 112),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3619,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1105,Z4158,Z1105,Z1105⟩,Z1778,Z2678⟩,⟨⟨Z417,Z3840,Z417,Z417⟩,Z1271,Z1952,Z2809⟩,⟨⟨(R u7 Z706 7),Z3948,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2209,(R u121 Z2942 121)⟩,⟨⟨Z937,Z4038,Z937,Z937⟩,(R u91 Z1567 91),(R u112 Z2411 112),Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3689,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),Z1829,Z2703⟩,⟨⟨(R u44 Z543 44),Z3877,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1317,(R u71 Z1997 71),Z2835⟩,⟨⟨(R u112 Z775 112),Z3973,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1486,(R u44 (R u42 Z2239 42) 44),Z3158⟩,⟨⟨Z990,Z4060,Z990,Z990⟩,(R Z1612 u64 64),(R u112 Z2465 112),Z3465⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1186,(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z619,(R Z3904 u76 76),Z619,Z619⟩,Z1387,Z2049,Z2855⟩,⟨⟨Z840,Z3995,Z840,Z840⟩,Z1511,Z2317,Z3231⟩,⟨⟨(R Z1027 u5 5),Z4096,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),(R u57 Z2503 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1743 u106 106) u114 114),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),(R u6 Z1924 6),Z2787⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u42 Z2124 42),(R Z2907 u128 128)⟩,⟨⟨Z902,(R Z4022 u76 76),Z902,Z902⟩,Z1538,(R u112 Z2371 112),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1118 7),Z4162,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2682⟩,⟨⟨Z433,Z3859,Z433,Z433⟩,Z1280,(R u7 Z1967 7),Z2814⟩,⟨⟨(R u71 Z720 71),Z3954,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R (R Z2219 u108 108) u123 123),(R u121 Z2973 121)⟩,⟨⟨Z951,Z4044,Z951,Z951⟩,(R u91 Z1572 91),(R u112 Z2415 112),Z3386⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3707,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),Z1841,Z2710⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,Z1321,(R u71 Z2003 71),Z2839⟩,⟨⟨(R u1 Z798 1),Z3977,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2289,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z995,Z4078,Z995,Z995⟩,Z1624,(R u112 (R Z2483 u108 108) 112),Z3488⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3776,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1194,Z1883,(R u50 Z2754 50)⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,Z2064,Z2859⟩,⟨⟨(R u50 Z854 50),Z4003,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1516,(R Z2326 u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1035,Z4100,Z1035,Z1035⟩,(R u65 Z1673 65),(R u121 Z2528 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3602,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2626⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,(R u121 Z1251 121),(R u70 Z1940 70),(R Z2800 u114 114)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1439,(R u44 (R u42 Z2132 42) 44),(R Z2911 u128 128)⟩,⟨⟨(R Z924 u27 27),(R Z4028 u76 76),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1550,Z2395,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1796,Z2692⟩,⟨⟨Z442,Z3863,Z442,Z442⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2819⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R u44 (R u42 Z2225 42) 44),Z3052⟩,⟨⟨Z962,Z4049,Z962,Z962⟩,(R u91 Z1578 91),Z2420,Z3415⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3713,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1168,(R Z1849 u108 108),(R Z2722 u61 61)⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,(R u91 Z1365 91),Z2017,Z2844⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,(R Z2301 u61 61),Z3203⟩,⟨⟨Z1001,Z4085,Z1001,Z1001⟩,(R Z1635 u128 128),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3498⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3783,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,Z1895,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z642 6),Z3914,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R u57 (R u42 Z2074 42) 57),(R Z2882 u52 52)⟩,⟨⟨(R u50 Z863 50),Z4008,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1520,(R u42 Z2334 42),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z1043,Z4107,Z1043,Z1043⟩,(R u65 Z1684 65),(R Z2537 u114 114),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,(R u50 Z1699 50),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3792,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1214,(R u6 Z1912 6),(R u50 Z2766 50)⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1408 91),(R u121 Z2102 121),Z2888⟩,⟨⟨Z882,Z4013,Z882,Z882⟩,Z1528,(R u42 Z2348 42),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1100 70),Z4155,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3835,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),(R u70 Z1949 70),Z2806⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2181,(R u121 Z2932 121)⟩,⟨⟨Z931,Z4034,Z931,Z931⟩,Z1564,(R Z2404 u48 48),Z3375⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3665,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1142 71),(R u44 Z1804 44),(R Z2697 u114 114)⟩,⟨⟨(R u91 Z516 91),Z3874,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1312,(R u71 Z1991 71),Z2829⟩,⟨⟨Z745,Z3970,Z745,Z745⟩,Z1483,(R u44 Z2233 44),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z977 u52 52),Z4057,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1609 u64 64),Z2427,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1178,Z1866,Z2745⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,(R (R u91 Z1374 91) u123 123),Z2043,Z2850⟩,⟨⟨(R u65 Z832 65),Z3989,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,Z2309,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z1019,Z4090,Z1019,Z1019⟩,Z1640,(R u57 (R u50 Z2497 50) 57),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u50 (R u42 Z1710 42) 50),Z2594⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3806,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),(R u6 Z1920 6),Z2781⟩,⟨⟨(R u70 Z667 70),Z3930,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u121 Z2109 121),Z2901⟩,⟨⟨(R Z896 u114 114),(R Z4018 u76 76),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1533,Z2363,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3620,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1110,Z4159,Z1110,Z1110⟩,Z1780,Z2679⟩,⟨⟨Z421,Z3841,Z421,Z421⟩,Z1274,Z1958,Z2811⟩,⟨⟨Z709,Z3951,Z709,Z709⟩,Z1459,Z2211,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z939 91),Z4039,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1569,(R u112 Z2412 112),Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3690,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),Z1831,Z2704⟩,⟨⟨(R u44 Z545 44),Z3879,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1318,(R u71 Z1999 71),Z2836⟩,⟨⟨(R u112 Z781 112),Z3974,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1487,(R u44 Z2243 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z991,Z4061,Z991,Z991⟩,(R Z1613 u64 64),(R u112 Z2470 112),Z3467⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1187,(R Z1876 u5 5),(R Z2751 u125 125)⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,Z1388,(R u112 Z2051 112),Z2856⟩,⟨⟨Z845,Z3996,Z845,Z845⟩,Z1512,Z2320,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z1031,Z4097,Z1031,Z1031⟩,(R u1 Z1655 1),(R u57 Z2505 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1744 u106 106) u114 114),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1237 u27 27),(R u6 Z1925 6),Z2788⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,(R u42 Z2126 42),Z2908⟩,⟨⟨Z905,(R Z4023 u76 76),Z905,Z905⟩,Z1543,(R Z2380 u106 106),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2683⟩,⟨⟨(R u42 Z434 42),Z3860,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1283,(R u7 Z1968 7),Z2815⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R (R Z2220 u108 108) u123 123),(R u121 Z2976 121)⟩,⟨⟨Z952,Z4045,Z952,Z952⟩,(R u91 Z1573 91),(R u112 Z2416 112),Z3388⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3708,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1156 71),(R Z1846 u108 108),Z2712⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,(R u91 Z1353 91),(R u71 Z2004 71),Z2840⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z998,Z4080,Z998,Z998⟩,Z1625,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3491⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3778,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,Z1886,Z2755⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1392,(R u57 (R u42 Z2067 42) 57),Z2863⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,Z1517,(R Z2327 u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1037,Z4101,Z1037,Z1037⟩,(R u65 Z1676 65),(R u121 Z2529 121),Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2627⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u70 Z1941 70),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,(R u42 Z2135 42),(R u57 Z2926 57)⟩,⟨⟨Z925,(R Z4029 u76 76),Z925,Z925⟩,(R Z1555 u27 27),Z2396,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,Z2693⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z3864,(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,(R Z1294 u58 58),(R u7 Z1976 7),Z2820⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R u44 (R u42 Z2226 42) 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4050,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u91 Z1579 91),Z2421,Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1170,(R Z1850 u108 108),(R Z2726 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3896,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1370 91) u123 123),Z2023,Z2845⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R Z2302 u61 61),Z3204⟩,⟨⟨Z1002,Z4086,Z1002,Z1002⟩,(R Z1636 u128 128),Z2488,Z3500⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3784,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,(R Z1900 u69 69),(R u50 Z2759 50)⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1402 91),(R u57 Z2076 57),(R Z2883 u64 64)⟩,⟨⟨Z866,Z4009,Z866,Z866⟩,Z1522,(R u42 Z2335 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z1045,Z4108,Z1045,Z1045⟩,(R u65 Z1685 65),(R u50 Z2547 50),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u50 (R u42 Z1701 42) 50),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3801,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1215,(R u6 Z1914 6),(R u50 Z2770 50)⟩,⟨⟨Z656,Z3927,Z656,Z656⟩,(R u91 Z1410 91),(R u121 Z2104 121),Z2889⟩,⟨⟨Z892,Z4014,Z892,Z892⟩,Z1529,(R u112 Z2357 112),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1102 70),Z4156,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3837,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u70 Z1950 70),Z2807⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z933 91),Z4035,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1565 91),(R u112 Z2409 112),Z3376⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3668,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1144 71),(R Z1822 u52 52),(R Z2699 u114 114)⟩,⟨⟨(R u91 Z519 91),Z3875,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1313,(R u71 Z1993 71),Z2833⟩,⟨⟨Z751,Z3971,Z751,Z751⟩,Z1484,(R u44 (R u42 Z2237 42) 44),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z981,Z4058,Z981,Z981⟩,(R Z1610 u64 64),Z2434,Z3454⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3741,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1181,Z1869,(R Z2747 u125 125)⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1375,(R u112 Z2045 112),Z2853⟩,⟨⟨(R u65 Z834 65),Z3991,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,Z2311,(R Z3209 u125 125)⟩,⟨⟨Z1022,Z4092,Z1022,Z1022⟩,(R u1 Z1644 1),(R u57 Z2499 57),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3810,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2782⟩,⟨⟨(R u70 Z668 70),Z3931,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,(R u44 (R u42 Z2119 42) 44),Z2904⟩,⟨⟨(R Z897 u114 114),(R Z4019 u76 76),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1534,Z2365,Z3328⟩⟩,⟨⟨⟨Z88,Z3623,Z88,Z88⟩,⟨(R u7 Z1113 7),Z4160,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2680⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,Z1275,(R u7 Z1962 7),Z2812⟩,⟨⟨(R u71 Z714 71),Z3952,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,Z2214,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z942 91),Z4042,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1570,(R u112 Z2413 112),Z3384⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3691,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1152 71),Z1832,Z2706⟩,⟨⟨Z548,Z3880,Z548,Z548⟩,Z1319,(R u71 Z2000 71),Z2837⟩,⟨⟨(R Z786 u76 76),Z3975,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1488,Z2276,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z992,Z4062,Z992,Z992⟩,Z1615,(R u112 Z2476 112),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1191,Z1879,(R Z2752 u125 125)⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1389,(R u112 Z2054 112),Z2857⟩,⟨⟨Z847,Z3997,Z847,Z847⟩,Z1513,(R Z2323 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1032,Z4098,Z1032,Z1032⟩,Z1661,(R u57 Z2506 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1745 u106 106) u114 114),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3826,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1935 70),Z2793⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,(R u44 (R u42 Z2128 42) 44),(R Z2909 u128 128)⟩,⟨⟨Z911,(R Z4026 u76 76),Z911,Z911⟩,Z1544,Z2382,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,Z2690⟩,⟨⟨(R u42 Z437 42),Z3861,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1291 u58 58),(R u7 Z1971 7),Z2817⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R (R Z2221 u108 108) u123 123),(R u121 Z2979 121)⟩,⟨⟨Z953,Z4046,Z953,Z953⟩,Z1575,(R u112 Z2418 112),Z3390⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3710,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,(R Z1847 u108 108),Z2713⟩,⟨⟨Z590,Z3884,Z590,Z590⟩,(R u91 Z1354 91),Z2005,Z2841⟩,⟨⟨(R u1 Z806 1),(R Z3979 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,(R Z2299 u61 61),Z3201⟩,⟨⟨Z999,Z4081,Z999,Z999⟩,Z1627,(R (R u112 Z2485 112) u128 128),Z3495⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3780,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,Z1889,Z2756⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,(R u57 (R u42 Z2070 42) 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u50 Z858 50),Z4005,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1518,(R Z2328 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1039,Z4103,Z1039,Z1039⟩,(R u65 Z1679 65),(R u121 Z2531 121),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3611,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2630⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1944 70),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1442,(R (R u42 Z2142 42) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u91 Z926 91),(R Z4030 u76 76),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1561 91),Z2398,Z3352⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,(R u7 Z1129 7),Z1798,(R Z2694 u114 114)⟩,⟨⟨(R (R Z473 u76 76) u106 106),Z3866,(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2821⟩,⟨⟨(R u71 Z730 71),Z3967,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R u44 (R u42 Z2227 42) 44),Z3093⟩,⟨⟨(R Z974 u52 52),Z4051,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1584,Z2422,Z3437⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3733,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1172,(R Z1851 u108 108),Z2729⟩,⟨⟨(R Z602 u5 5),Z3897,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R Z2033 u48 48),Z2846⟩,⟨⟨(R u65 Z824 65),Z3983,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2304,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z1003,Z4087,Z1003,Z1003⟩,(R Z1637 u128 128),(R u57 (R u50 Z2490 50) 57),Z3501⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3786,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1207,(R Z1901 u69 69),(R u50 Z2760 50)⟩,⟨⟨(R u6 Z648 6),Z3916,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1403 91),(R u57 Z2080 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z872,Z4010,Z872,Z872⟩,Z1523,(R u42 Z2336 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z1048,Z4109,Z1048,Z1048⟩,Z1687,(R u50 Z2548 50),Z3553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
