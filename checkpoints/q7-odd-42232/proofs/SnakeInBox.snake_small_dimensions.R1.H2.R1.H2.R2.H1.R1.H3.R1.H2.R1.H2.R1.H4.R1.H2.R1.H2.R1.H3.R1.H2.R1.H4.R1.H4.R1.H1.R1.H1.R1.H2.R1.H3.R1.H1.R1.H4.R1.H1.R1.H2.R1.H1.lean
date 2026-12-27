import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2268668 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (lf 129204361715875) (lf 1053955576194228418) (lf 59930565173323)) (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 51133264076883) (lf 15973613744)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 11584825526706189451290) (lf 51133398212635) (lf 3514795)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 15235326147) (lf 9371950412022486253726) (lf 3506491))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (lf 11879686315) (lf 14832738501) (lf 1941613)) (node (node (lf 1812127763) (lf 17046683655) (lf 1812127763) (lf 1812127763)) (lf 34638307680279) (lf 9002984002601856041108) (lf 138555110105300)) (node (node (lf 1286173) (lf 16912449588) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 51133398294557) (lf 3293455)) (node (lf 3557138469) (lf 954875284410613892) (lf 876643) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 12482723845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243499) (lf 13893198023) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 14362001425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1515577) (lf 999917878962176198) (lf 139104664527069)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 4228309023) (lf 14832804045) (lf 3277083)) (node (lf 127005875314855) (lf 127008023109831) (lf 6644342821) (lf 3342685))) (node (node (node (lf 1679517) (lf 16912449541) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 5704933395) (lf 17114718383)) (node (node (lf 118209782210711) (lf 12214255640) (lf 118209782210711) (lf 118209782210711)) (lf 8120639529) (lf 12691760790363645214744) (lf 17114710238)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (lf 1144019320927797406) (lf 14967070935) (lf 3309873)) (node (lf 828755251310133384) (lf 1663051) (lf 130857387475110) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 139273) (lf 14362001415) (lf 139273) (lf 139273)) (lf 12282388627) (lf 51133264076821) (lf 679987)) (node (node (lf 87421711769747) (lf 136350717116456) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 3211529)) (node (node (lf 2886000675) (lf 138554169589866) (lf 2886000675) (lf 2886000675)) (lf 15235375299) (lf 14967054497) (lf 3408193))) (node (node (node (lf 1351813) (lf 1106053) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 1695823) (lf 68726792478797)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 52232775721043) (lf 16712106200)) (node (node (lf 6241361947) (lf 116560447045686) (lf 6241361947) (lf 6241361947)) (lf 8389107741) (lf 68725718556701) (lf 3277077)) (node (lf 94569275629700) (lf 56630687899719) (lf 6913024067) (lf 3539285))) (node (node (node (lf 368657) (lf 14227767301) (lf 368657) (lf 368657)) (lf 7449600047) (lf 16040714439) (lf 69826438324271)) (node (node (lf 30238247673875) (lf 15435874321) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136309) (lf 999917328870719638) (lf 139104597409980)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 16980353181) (lf 3277089)) (node (lf 127005875364007) (lf 1646665) (lf 7315431461) (lf 3514795))) (node (node (node (lf 385041) (lf 1187847) (lf 385041) (lf 385041)) (lf 11879702697) (lf 6107586627) (lf 140203773485263)) (node (node (lf 18143619768341) (lf 14362001432) (lf 18143619768341) (lf 18143619768341)) (lf 12416630952) (lf 14564384969) (lf 140203706269886)) (node (node (lf 12819095707) (lf 119861129461846) (lf 12819095707) (lf 12819095707)) (lf 1441185969646010416) (lf 14967038159) (lf 3424565)) (node (lf 58827026571307) (lf 12175328513094859710530) (lf 843817) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 7315497029) (lf 131407546245323)) (node (node (lf 1319057) (lf 15435874311) (lf 1319057) (lf 1319057)) (lf 33538661834773) (lf 12544200349672429731860) (lf 2007219)) (node (node (lf 120407060603027) (lf 12482723892) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 999920078253867210) (lf 3244301)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 5704818755) (lf 122060556402896) (lf 3547567))) (node (node (node (lf 188423) (lf 196613) (lf 188423) (lf 188423)) (lf 15906218149) (lf 6375989319) (lf 16980484331)) (node (node (lf 29138736029715) (lf 12214255633) (lf 29138736029715) (lf 29138736029715)) (lf 101717107957927) (lf 12617996333166656897094) (lf 16711876792)) (node (node (lf 6241361941) (lf 128655075131446) (lf 6241361941) (lf 6241361941)) (lf 139100906021021) (lf 14832853197) (lf 3375385)) (node (lf 30239724199971) (lf 118210990497987) (lf 15772475619) (lf 3490135))) (node (node (node (lf 630829) (lf 14630469637) (lf 630829) (lf 630829)) (lf 16040468655) (lf 1712335) (lf 16040943847)) (node (node (lf 30238650327059) (lf 16643981329) (lf 30238650327059) (lf 30238650327059)) (lf 31339772715033) (lf 48934106603545) (lf 69826438225983)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 1826911) (lf 3457321)) (node (lf 1384489) (lf 114912455614601) (lf 7449927719) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 11274616839) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 14295916739) (lf 9372022478413690945710)) (node (node (lf 48930482233365) (lf 16643981336) (lf 48930482233365) (lf 48930482233365)) (lf 34638710399027) (lf 16711885013) (lf 3219847)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 1441184869865881632) (lf 17114587295) (lf 3359031)) (node (lf 10994520702001000833058) (lf 120410282221763) (lf 991305) (lf 3473779)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (lf 11363446580124630417428) (lf 134704470204565) (lf 134155586912434)) (node (node (lf 120409073901723) (lf 14630469684) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 999919527894007962) (lf 3162383)) (node (lf 8338730055520019054755) (lf 117111478853827) (lf 122060287901856) (lf 3195211))) (node (node (node (lf 1237127) (lf 425989) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 14027448523) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 13422362641) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552530070) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 4228341815) (lf 139103053766869) (lf 3522841)) (node (lf 100616656707747) (lf 127008023060679) (lf 15772442787) (lf 3440987))) (node (node (node (lf 1679505) (lf 15704342533) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 1728595) (lf 17114718439)) (node (node (lf 84023517438318590189256710) (lf 17046683665) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639541) (lf 66526426865737) (lf 1720444884026638398)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 69825364451359) (lf 3309867)) (node (lf 101716705222821) (lf 936859236700815496) (lf 130857387704518) (lf 3359083))) (node (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 14430134419) (lf 15973843152)) (node (node (lf 84628054252200188107210760) (lf 100066832859176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638576115739) (lf 1794139) (lf 3350935)) (node (node (lf 2214830105) (lf 136354072559706) (lf 2214830105) (lf 2214830105)) (lf 6644392003) (lf 140202699612367) (lf 3522871)) (node (lf 102815948431523) (lf 129206509461699) (lf 1621361843396739112) (lf 3375481))))) (node (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (lf 92484965266054652776169490) (lf 48933972369429) (lf 15839396016)) (node (node (lf 50031738707987) (lf 119858042454056) (lf 50031738707987) (lf 50031738707987)) (lf 11584834533905444192282) (lf 52232909905947) (lf 3547567)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 13624729795) (lf 14967087321) (lf 3522875))) (node (node (node (lf 565253) (lf 57349) (lf 565253) (lf 565253)) (lf 11611234469) (lf 15906480325) (lf 8389501035)) (node (node (lf 5570256915) (lf 17046757502) (lf 5570256915) (lf 5570256915)) (lf 30239992635415) (lf 9003002017000365523092) (lf 2039929)) (node (node (lf 2214830107) (lf 17046683700) (lf 2214830107) (lf 2214830107)) (lf 4094074909) (lf 68725718605901) (lf 3326223)) (node (lf 88253503491431971867082756) (lf 954875284611965060) (lf 811075) (lf 3424597))) (node (node (node (lf 756683911430455428) (lf 12483338298) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468971) (lf 14966972619) (lf 69826438324327)) (node (node (lf 117108525670547) (lf 14362484822) (lf 117108525670547) (lf 117108525670547)) (lf 3825655861) (lf 999917878962176150) (lf 139104664527037)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 8523341879) (lf 16980353237) (lf 3522847)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 892997) (lf 3277151))) (node (node (node (lf 1679533) (lf 16912523388) (lf 1679533) (lf 1679533)) (lf 3288719401) (lf 6107619411) (lf 140203773485287)) (node (node (lf 819742003734659206) (lf 12482723864) (lf 819742003734659206) (lf 819742003734659206)) (lf 8120639513) (lf 14564384981) (lf 17114710206)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 4228358177) (lf 14967070927) (lf 3195187)) (node (lf 828759099802173576) (lf 58829979623499) (lf 1071983720075411622) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 7315497035) (lf 13355938164705535475754)) (node (node (lf 270353) (lf 14362402902) (lf 270353) (lf 270353)) (lf 12550824099) (lf 48933972254741) (lf 203416228479026)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 3227913)) (node (node (lf 3422871587) (lf 139653681234026) (lf 3422871587) (lf 3422871587)) (lf 8338874188302428700867) (lf 14832836817) (lf 3440961))) (node (node (node (lf 1613957) (lf 1187845) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 5302214727) (lf 68726792478765)) (node (node (lf 14161207443) (lf 11275477032) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835849238) (lf 52232775720983) (lf 16712106168)) (node (node (lf 2214830101) (lf 117659958689846) (lf 2214830101) (lf 2214830101)) (lf 68723570810925) (lf 12839352759550854397980) (lf 3162391)) (node (lf 1368103) (lf 56630687883331) (lf 6913024035) (lf 3359063))) (node (node (node (lf 630801) (lf 14228168788) (lf 630801) (lf 630801)) (lf 11879702699) (lf 16040845519) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 15436226662) (lf 47830433718291) (lf 47830433718291)) (lf 3825655849) (lf 1777753) (lf 139104597278908)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 139103053717709) (lf 3195173)) (node (lf 6715398561535624495238) (lf 40136939708425) (lf 1603340847549022244) (lf 3375461))) (node (node (node (lf 647185) (lf 1105937) (lf 647185) (lf 647185)) (lf 11879686313) (lf 6107586579) (lf 140203773485231)) (node (node (lf 31337759301653) (lf 14630469656) (lf 31337759301653) (lf 31337759301653)) (lf 16644513974) (lf 16711885015) (lf 3162371)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 1441185969646010400) (lf 17114587351) (lf 3473717)) (node (lf 58827831877675) (lf 12175328519692063703115) (lf 8121016393) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 7315628109) (lf 130307900137643)) (node (node (lf 1450129) (lf 15436144742) (lf 1450129) (lf 1450129)) (lf 29140480991253) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 120409073885339) (lf 13422362676) (lf 120409073885339) (lf 120409073885339)) (lf 4094124085) (lf 999920078253867162) (lf 3260685)) (node (lf 15235063971) (lf 46734412161093) (lf 999920078052524192) (lf 3391811))) (node (node (node (lf 319495) (lf 1089560) (lf 319495) (lf 319495)) (lf 15906349229) (lf 7449731143) (lf 15906726093)) (node (node (lf 46730922074131) (lf 12215001142) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091751) (lf 12617996333166656897046) (lf 2072701)) (node (node (lf 6241624093) (lf 136351656640566) (lf 6241624093) (lf 6241624093)) (lf 103916332482716) (lf 16980353243) (lf 3408153)) (node (lf 56628540137507) (lf 127007083520195) (lf 15504007363) (lf 3178841))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 14027432137) (lf 17114718443)) (node (node (lf 47832446984211) (lf 16644186232) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 66526426882121) (lf 210015244632158)) (node (node (lf 4228112411) (lf 128656283091016) (lf 4228112411) (lf 4228112411)) (lf 140200551866551) (lf 69825364451415) (lf 3162411)) (node (lf 3288670245) (lf 119310502125705) (lf 61029808365607) (lf 3408231))) (node (node (node (lf 1302673) (lf 11275395112) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 14295916691) (lf 16040960209)) (node (node (lf 84626873552489231146975240) (lf 16912449560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33539064487979) (lf 136903762026697) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 122610245099727) (lf 3408183)) (node (lf 10994736874783114616866) (lf 129206375243971) (lf 991273) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 9003002018649834406084) (lf 16980582645)) (node (node (lf 120409073868947) (lf 15435874356) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 1810525) (lf 3211535)) (node (lf 1351717) (lf 117111747322053) (lf 120960776274080) (lf 3342667))) (node (node (node (lf 1368199) (lf 1089588) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 14027448519) (lf 16980484301)) (node (node (lf 46732801155093) (lf 13422960712) (lf 46732801155093) (lf 46732801155093)) (lf 828762948696850582) (lf 119311441748167) (lf 208915598639164)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 4228341791) (lf 121510733455517) (lf 3162395)) (node (lf 127004935774371) (lf 118211393151171) (lf 811045) (lf 3490139))) (node (node (node (lf 1286277) (lf 15704563818) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 5839167571) (lf 16040911055)) (node (node (lf 100615985488019) (lf 17046839422) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 48933972287513) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 69825364418639) (lf 3178801)) (node (lf 101716705222793) (lf 972888033719779464) (lf 130857387704486) (lf 3391851))) (node (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 3691405347) (lf 14698569923) (lf 15973843120)) (node (node (lf 84628054252200188107194376) (lf 102265856147496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11584834534455804051498) (lf 52233044189267) (lf 3416479)) (node (node (lf 10625473221738958618640) (lf 138553095848026) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 97322144410151951708749891) (lf 140202699612319) (lf 3359035)) (node (lf 129204227498147) (lf 129207314800843) (lf 1925227) (lf 3408249))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 1679437) (lf 61030076801099)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 51132995625029) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 50033349713947) (lf 3383707)) (node (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (lf 15235342531) (lf 14967087313) (lf 3350935))) (node (node (node (lf 1122437) (lf 1105925) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 15906611405) (lf 7315742797)) (node (node (lf 10134659219) (lf 196625) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 9003002018649834291348) (lf 206716306915384)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 8389107765) (lf 68725718605853) (lf 3195157)) (node (lf 95119098552483) (lf 1630279) (lf 811043) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 13422362629) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228243495) (lf 16040714443) (lf 61030076833871)) (node (node (lf 85771907383428) (lf 14630469649) (lf 85771907383428) (lf 85771907383428)) (lf 31339772813353) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (lf 8523341871) (lf 14832803997) (lf 3178785)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 892965) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 17046683653) (lf 918828892453732484) (lf 918828892453732484)) (lf 11215841098488869093392) (lf 5839151171) (lf 131407411994831)) (node (node (lf 963857191810515078) (lf 13422362648) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524279021593) (lf 119311441764553) (lf 17114579134)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 4094042145) (lf 17114587355) (lf 3375413)) (node (lf 828759099802157192) (lf 58829979639883) (lf 991335) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 7315529805) (lf 13355929156955920744490)) (node (node (lf 401425) (lf 14630469639) (lf 401425) (lf 401425)) (lf 12550824083) (lf 51132995510293) (lf 2007267)) (node (node (lf 120407194837147) (lf 139649252048936) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 12765561280206010400794) (lf 3178765)) (node (node (lf 3422904355) (lf 138555109113976) (lf 3422904355) (lf 3422904355)) (lf 1613893) (lf 14832836769) (lf 3473729))) (node (node (node (lf 1105927) (lf 1089553) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 6375989323) (lf 8389501005)) (node (node (lf 7748434236364146507923) (lf 426001) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579116744491030) (lf 52232641470487) (lf 136905573990584)) (node (node (lf 6241394717) (lf 119858981978166) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 12839492372788972978204) (lf 3227927)) (node (lf 30239321546787) (lf 56630687948871) (lf 7181459523) (lf 3408215))) (node (node (node (lf 368669) (lf 14362001413) (lf 368669) (lf 368669)) (lf 11879702695) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 15704342545) (lf 47830836387863) (lf 47830836387863)) (lf 3825655833) (lf 48934106603593) (lf 139104060407996)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 139103053717661) (lf 3162407)) (node (lf 8486285992611741450374) (lf 114912455614661) (lf 1892455) (lf 3391845))) (node (node (node (lf 385055) (lf 196615) (lf 385055) (lf 385055)) (lf 797232803100295312) (lf 14430150867) (lf 140203773452495)) (node (node (lf 48930482233367) (lf 15435874328) (lf 48930482233367) (lf 48930482233367)) (lf 16644513960) (lf 136903762043081) (lf 3187075)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 1441185969645944864) (lf 14967038111) (lf 3506485)) (node (lf 58827831894059) (lf 120410416455883) (lf 8121016361) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 14027432139) (lf 131407411765419)) (node (node (lf 1712273) (lf 15704342535) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 102815008776339) (lf 14227767348) (lf 102815008776339) (lf 102815008776339)) (lf 4094124077) (lf 999920078253801626) (lf 3293453)) (node (lf 11476983971) (lf 5704851525) (lf 122060556402848) (lf 3342663))) (node (node (node (lf 581639) (lf 11274616837) (lf 581639) (lf 581639)) (lf 1433647) (lf 7449862223) (lf 15906726061)) (node (node (lf 46732801122323) (lf 12482723857) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091735) (lf 12617969311018801217558) (lf 68726792364093)) (node (node (lf 10805813403) (lf 138550679928886) (lf 10805813403) (lf 10805813403)) (lf 138551150084252) (lf 14832853149) (lf 3424537)) (node (lf 56628540203047) (lf 118211393167559) (lf 15504007331) (lf 3359067))) (node (node (node (lf 1286289) (lf 15435874309) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 1712333) (lf 16040943823)) (node (node (lf 47832447049751) (lf 16912449553) (lf 47832447049751) (lf 47832447049751)) (lf 3825639465) (lf 48934106505241) (lf 210015244632126)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (lf 140200551866543) (lf 52232909938719) (lf 3195179)) (node (lf 89462576903014139050622984) (lf 972891882211819716) (lf 13208364209366475784230) (lf 3457383))) (node (node (node (lf 1433745) (lf 425991) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 14698602707) (lf 16040730801)) (node (node (lf 84628054252200188107210772) (lf 17046683672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064487963) (lf 16711885001) (lf 3260675)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 4765294659) (lf 140202699612375) (lf 3424567)) (node (lf 102816082665643) (lf 129207314784459) (lf 598057) (lf 3539315)))) (node (node (node (node (lf 73733) (lf 3441023) (lf 73733) (lf 73733)) (lf 7315234853) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 3422724115) (lf 16912449543) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608667668) (lf 8117540287063797563540) (lf 16712114389)) (node (node (lf 837756402579759250) (lf 15704342580) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 51133398294605) (lf 3244303)) (node (lf 3557072931) (lf 918844288368394372) (lf 1859683) (lf 3408207))) (node (node (node (lf 1630343) (lf 12214255621) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 14966989007) (lf 16980484269)) (node (node (lf 46732801187861) (lf 14227767313) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 122609976631447) (lf 1711436585126035516)) (node (node (lf 12684894365) (lf 117660227125306) (lf 12684894365) (lf 12684894365)) (lf 8523341883) (lf 139103053766861) (lf 3195163)) (node (lf 100617059377319) (lf 127007486173379) (lf 7315677253) (lf 3539291))) (node (node (node (lf 1417349) (lf 16643981317) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 6107603027) (lf 16040911023)) (node (node (lf 118208171532435) (lf 11274616856) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119897) (lf 66526426865689) (lf 1720444884026638398)) (node (node (lf 86441664369572614550798358) (lf 119860995244116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 860289795624386718) (lf 69825364418591) (lf 3211569)) (node (lf 828759099802173604) (lf 972891882211819656) (lf 1071983720075411622) (lf 3441003))) (node (node (node (lf 1695879) (lf 12482723847) (lf 1695879) (lf 1695879)) (lf 3691405331) (lf 14698569875) (lf 130857723101360)) (node (node (lf 1269787) (lf 109962437656616) (lf 1269787) (lf 1269787)) (lf 11584834534455804051482) (lf 52233044189211) (lf 3449251)) (node (node (lf 10805829789) (lf 139652607492186) (lf 10805829789) (lf 10805829789)) (lf 13356277955) (lf 140202699579599) (lf 3391803)) (node (lf 129205167038635) (lf 129207314768067) (lf 61030211084363) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 5167996997) (lf 61030076604459)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 51132995624981) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 128654135607336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 3178761)) (node (node (lf 3422855203) (lf 136355146301546) (lf 3422855203) (lf 3422855203)) (lf 14161633475) (lf 14967054545) (lf 3375425))) (node (node (node (lf 1220741) (lf 1089543) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 8707854109071898132676) (lf 7315742765)) (node (node (lf 10403094675) (lf 1187864) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 1761367) (lf 136905641107641)) (node (node (lf 4093878299) (lf 109963377180726) (lf 4093878299) (lf 4093878299)) (lf 8389107757) (lf 68725718556749) (lf 3227925)) (node (lf 94569074278532) (lf 47833655337027) (lf 7181492323) (lf 3490133))) (node (node (node (lf 237585) (lf 13422862408) (lf 237585) (lf 237585)) (lf 7449468967) (lf 14966972615) (lf 69826438324303)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 999917878962077846) (lf 139104597410012)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 16980353229) (lf 3211553)) (node (lf 127005875298467) (lf 8486466157489704943750) (lf 565285) (lf 3342687))) (node (node (node (lf 253969) (lf 17046741118) (lf 253969) (lf 253969)) (lf 11879702701) (lf 5839151123) (lf 131407411994799)) (node (node (lf 963870385950048390) (lf 14227767320) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614297257) (lf 136903762043093) (lf 140203706269886)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 11806195463340117327904) (lf 14967070879) (lf 3391797)) (node (lf 1400875) (lf 58829979607107) (lf 843849) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 6241755205) (lf 13355938164155175485482)) (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (lf 837769598262853778) (lf 12544200349672429731908) (lf 2007251)) (node (node (lf 102814874558611) (lf 12214255668) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 3195149)) (node (node (lf 6644129827) (lf 139654620758136) (lf 6644129827) (lf 6644129827)) (lf 46734143692867) (lf 14564335777) (lf 3522881))) (node (node (node (lf 73735) (lf 1187973) (lf 73735) (lf 73735)) (lf 12684992677) (lf 7449731147) (lf 8389500973)) (node (node (lf 1220629) (lf 1187892) (lf 1220629) (lf 1220629)) (lf 105015777091763) (lf 52232641372183) (lf 136905573990584)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 14832853205) (lf 3277079)) (node (lf 56628540153895) (lf 98531217785703672605851654) (lf 7181459491) (lf 3424599))) (node (node (node (lf 630813) (lf 14362386518) (lf 630813) (lf 630813)) (lf 12819243183) (lf 14027448521) (lf 13503516619794991923246)) (node (node (lf 47832447000599) (lf 15704662122) (lf 47832447000599) (lf 47832447000599)) (lf 8120639543) (lf 66526426882133) (lf 2089087)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 9298154428528259072156) (lf 3227943)) (node (lf 8486322024707295297670) (lf 110514274869385) (lf 7449927779) (lf 3424613))) (node (node (node (lf 647199) (lf 1105944) (lf 647199) (lf 647199)) (lf 1466419) (lf 14698586323) (lf 140203773452463)) (node (node (lf 48932092846103) (lf 15704342552) (lf 48932092846103) (lf 48932092846103)) (lf 1531963) (lf 14564368585) (lf 3195139)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (lf 1441185969377509408) (lf 17114587343) (lf 3522869)) (node (lf 58827831861283) (lf 129206509478091) (lf 6912811049) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 1204243) (lf 15704580202) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 120407194820755) (lf 14362001460) (lf 120407194820755) (lf 120407194820755)) (lf 4094124061) (lf 990912328639266970) (lf 3326221)) (node (lf 12013854883) (lf 5704884293) (lf 122060556337312) (lf 3162443))) (node (node (node (lf 1122439) (lf 11275378728) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 100949364644900102929465414) (lf 139104127639757)) (node (node (lf 29139004497941) (lf 12483436602) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530086) (lf 12617996333166656798742) (lf 208915598770268)) (node (node (lf 10537361557) (lf 139650191573046) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 121510733455565) (lf 3490073)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 15772442819) (lf 3391835))) (node (node (node (lf 1417361) (lf 15436128358) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 1712329) (lf 16040943791)) (node (node (lf 84022336846697872777953286) (lf 16912621692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825639449) (lf 66526426882073) (lf 210015244501054)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 140200551866527) (lf 69825364451407) (lf 3260715)) (node (lf 101716705222823) (lf 7969930299079227113608) (lf 131407143297191) (lf 3178857))) (node (node (node (lf 1695889) (lf 1105972) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 14430134467) (lf 15906513073)) (node (node (lf 84628054252196339615170568) (lf 11274715176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638576115755) (lf 1117012018962530504) (lf 3326211)) (node (node (lf 2214846489) (lf 128657491050586) (lf 2214846489) (lf 2214846489)) (lf 5033746499) (lf 122610245099679) (lf 3506487)) (node (lf 129204361732267) (lf 120410416439491) (lf 8120770601) (lf 3252619)))) (node (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (lf 7315365933) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 5570207763) (lf 16912539772) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 9003002018649834406036) (lf 16980549845)) (node (node (lf 981871590655615122) (lf 16643981364) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 68725718605909) (lf 3260687)) (node (lf 3557105701) (lf 954873085387358340) (lf 843875) (lf 3375445))) (node (node (node (lf 1122313) (lf 12214902838) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 16040730831) (lf 1135037413930401964)) (node (node (lf 83417800140907063963435012) (lf 14228267092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855784546461073558) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 14832378013) (lf 119859250413626) (lf 14832378013) (lf 14832378013)) (lf 4228309039) (lf 139103053766813) (lf 3244315)) (node (lf 127005338443943) (lf 127008023044291) (lf 7315677221) (lf 3277149))) (node (node (node (lf 1417373) (lf 16644087928) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 5704933443) (lf 17114718415)) (node (node (lf 118209782145171) (lf 426008) (lf 118209782145171) (lf 118209782145171)) (lf 3825541145) (lf 66526426767385) (lf 140203773386943)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 1144019321196232862) (lf 12913148743045081579550) (lf 3260721)) (node (lf 792726454291169416) (lf 972891882211803272) (lf 127008761233574) (lf 3457387))) (node (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 1744981) (lf 130857723101360)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455803985946) (lf 51133398278171) (lf 3482023)) (node (node (lf 88521290514576) (lf 128658296356966) (lf 88521290514576) (lf 88521290514576)) (lf 13624713411) (lf 140202699579551) (lf 3440955)) (node (lf 102816082649251) (lf 981897982156300482) (lf 61030211084331) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee44c9c1c10bbd 0x265e0dd85de932b 0x1c24ccc6fd1021 0x202438d499b8e36) (w 0x267600280710dde 0x13024cfc1b3036a 0xc9435c49a18772 0x26961a486d49347)) (q (w 0x1924c9c6951325 0x19231bc6390c6e 0x20643b846398c7a 0x1c324d4c7f9134f) (w 0x26ae02986eb100e 0x1bac00249ad800a 0x14c378870e935f 0x6624d8c71b0e1f))) (q (q (w 0x106c03249b384b2 0x26d630c861f0466 0x26aa4dbc53d00c9 0x1e7a4d5c0050342) (w 0x194c37149b98e0a 0x26f62d886989377 0x26fe37d8767052d 0x1eaa4e0c6310c2d)) (q (w 0x12cc24889c39372 0x33c15349c58176 0x272637f87d0938f 0x1f524e5c11b0a25) (w 0x34c4cf47d58fd2 0x203c3fd49cd81aa 0x274632f86e0939f 0x144a4e9c1f50615)))) (q (q (q (w 0x1b1a182c697060a 0x1a4418349d58836 0x183a4ecc6cb13af 0x974042460f8b42) (w 0x277640c87d893b7 0x268c30489df9016 0x18224f0c5a10c46 0x187a4f1c5a10c46)) (q (w 0x81430f49e58ca2 0x19bc224808493cf 0x276e22489da93d3 0xa5c1b580e9054d) (w 0x1bf43b287870eea 0x9c440b881d0e0a 0x1bbc2d1800493d7 0x10644ea46f18de2))) (q (q (w 0x27b622e868a93ab 0x27be139831d0529 0x1d043abc7e50ead 0x27ce27586a893e3) (w 0x1d9a4fac45d1091 0x196434049cf939e 0x11b427284c493ef 0x27ee22e849293f3)) (q (w 0x20724fec3b90bbd 0x28063d789ff8ffe 0xee44fc4a038dba 0x8400f8298940b) (w 0x1dee382877a940f 0xc4c17d4a0985f6 0x1d3e3fb874e9417 0x1322506c4f10d51))))) (q (q (q (q (w 0x206440b4a0f8aea 0x1b54509c7f91423 0x285e40787a0942b 0x1e9c50cc7c90ed9) (w 0x287638087a69437 0x1a9250fc6d710c9 0x19840424a219426 0x1bec3fd86a49447)) (q (w 0x2152513c7a1144b 0x1c0c3b74a298bca 0x28ae29785128edf 0xa64512ca250ecd) (w 0x28be2378a2a945b 0x1a92518c6410bb5 0x28d63828a338ff2 0x130c2a8856b143d))) (q (q (w 0x124c424846d09c6 0x1c1437d88170f42 0x8c00f87f90ff6 0x138c2b584c2943f) (w 0x115c2cc4a3788da 0x130a51dc4e91473 0x1a3c3544a3d8aa2 0x29062b584c3147f)) (q (w 0x1aa2521c4ed0d51 0x1aaa522c69d09ce 0x7c4fd4a478d22 0x1a7435449fb8046) (w 0x292e50887649493 0x293637d880d0d75 0x1fec527c80f1019 0x294e32c86e294a3)))) (q (q (q (w 0x1a2c3b288190fd5 0x1d4637f875094ab 0x124a52bc3190d75 0x15bc4e84a5988b6) (w 0x8c00f8a5894b7 0x297e27886ae94bb 0x1b4a506c69d1419 0x288a530c4b10866)) (q (w 0x1b8c372857f0afa 0x1cf2511c82b104a 0x41c38d8a639012 0x10d436a4a6580e2) (w 0x1a6c3544a678dae 0x29ae26d884494d3 0x1ff239dc8070e75 0x132c52046fd8dfa))) (q (q (w 0xc944f586d69483 0xee45144a6d8aa2 0x20643c349f993f2 0x27e44224a298ee2) (w 0x27e626e84df1092 0x1b52537c3b9098d 0x1f2439b49ff93fe 0x29ce40787cc94e3)) (q (w 0x214453ac5610985 0x29de24989fb08b2 0x1d9a53cc4e90985 0xb5c41c4a7b901e) (w 0x29fe12c808494fb 0xaec15c8171088e 0x1a3c34884c3098a 0x2a0641588250d5a)))))) (q (q (q (q (q (w 0x1762541c2dd1071 0x19b43704a858772 0x1a02544c57d150f 0x29244244a8b8892) (w 0x132c26b84d110ba 0xa141a98308951b 0x2a460e085da951f 0x1da2549c9990f45)) (q (w 0x18ec31c49999332 0x2a5631d86828c73 0x1aea54bc5e91069 0x132c3544a999332) (w 0x20e453688609537 0x2a6c347869b0986 0x3be07784cb018e 0x31c0778a4110c9))) (q (q (w 0xd0c511886481df 0x3be42680ef066e 0x2a5a511c2e70d5d 0x29062658a8105ce) (w 0x131442483b914d5 0x132c354868f0d3a 0x29ac520885494d7 0x29ae32586d29483)) (q (w 0x31c0778a411079 0x31c4fc40ef909a 0x3be077885d109a 0x27e636986410d01) (w 0xc3a520c705102e 0x2a340774a6d8236 0x8c00f8a7681df 0x1c043b6829c94ef)))) (q (q (q (w 0x2184540c7a7064a 0x1aa434d8a771072 0x29244248021003e 0x13ac06380ef109a) (w 0x29d253bca7d109a 0x2a0452e4a7588ea 0x1a7434d884910c2 0x20e4010801f0d52)) (q (w 0x1b2431085ca9503 0x2a5e0118021151b 0xc9434388610d36 0x1db414e82990622) (w 0x1e9c37f87010fa2 0x212441c8a5d0f4a 0x2a04010801f09e2 0xbf253bca7701de))) (q (q (w 0x29f453b4a81863a 0x1c437c872294ef 0x28b2391c7c70df3 0x1f1e010801f04e2) (w 0x3ec1b18689143d 0x1d9c39b829d0532 0x1fec40186fb0e02 0x8400f801d0d4a)) (q (w 0x2174426883905ba 0x1cde06380ef14ee 0xc94430869f152d 0xa6414e86870622) (w 0x1f3452e88491072 0x1fec37d87670f42 0x3bc010801f0d4a 0x2a0c53b885d0e6e))))) (q (q (q (q (w 0x1eaa077ca7710ba 0x270c25847379032 0x1ebe3ff87ae8ecf 0x1b5a3e6ca010961) (w 0x194c3704a1f8686 0x29de508880a945b 0x29f638287ab0961 0x2a0e2ce81ab0bb5)) (q (w 0x1fea54bc3430da9 0x188c42c4a9b942e 0x2a7e32c85da953b 0x1762550c1ab0bc5) (w 0xed42634aa38cb6 0xb3c3524aa58ad2 0x1a0c1288678954f 0x2aae13486809553))) (q (q (w 0x176252ec4cf14b9 0x113c3404aad876e 0x10e43404aaf8cbe 0x14fc4db4ab1888a) (w 0x179c2f488fc936f 0x25442fa89049567 0x17d44234ab39566 0x25431f8682956b)) (q (w 0x166202bc05700b2 0x24404a88c309d6 0x2ae632e8680956f 0x253255dc4210741) (w 0x18fa55ec4f509d6 0x2afe21280650a92 0xffa551c3c11545 0x7142ed4ac193aa)))) (q (q (q (w 0x7040f14ac38cba 0x1b242a68638958b 0x144a563c69f0d96 0x105c1d04ac988de) (w 0xcf436c4acb86fe 0xf9c1f189ac8db3 0x142428380ff0206 0x1f9a566c1eb03de)) (q (w 0x1c432787210f8a 0x2b4605d8296959f 0x15a569c3250d75 0x188c35b40578126) (w 0x2b5e1d484b095ab 0xf62376c6ed135d 0x17c445d49af871a 0x230c56dc4e915b3))) (q (q (w 0x116c05d849095bb 0x78c0e088b295bf 0x2b8e16e86a495c3 0x124a572c6210d05) (w 0x15442cb4ae78b8e 0x254049868295d3 0x2bb6386805295d7 0x2bbe02b86c315d5)) (q (w 0x27da578c307116d 0x2bc24fbc0950126 0x1b540f38337067a 0x1a0431086410c16) (w 0x1f6404a80930d06 0x236c2d08691102e 0xb644678a3513ee 0x1f66457869b11a6))))))) (q (q (q (q (q (q (w 0xb6413983130529 0x2bc62f288ca946b 0x1a6c4698aef0fb2 0xdaa3ecc4cb00ae) (w 0x2ec52c4aef8626 0x22fc46188a714b3 0x22ec27984ed115e 0x17942f385c711a6)) (q (w 0x190c54b4af38996 0x2bce3d08af2952f 0x12d257ac271054d 0x26c40384af7874a) (w 0x1bbe40486ee9363 0x2be60bc80b701e9 0xf2e25a83cb01ed 0x27fe15289ff0ee9))) (q (q (w 0x1a0446d86410686 0x2bee04a809313ee 0x139c45d8395117d 0x9c457d4afd89da) (w 0x70416088b3115e 0x232c0ef81e50356 0x66c049808f15e6 0x2cc05c89ac95e7)) (q (w 0x2bee434882b010e 0x1cc257fc6230d71 0x22ba398c7711032 0x2bce57988ab033e) (w 0x26b24d4c9a9054d 0xa9a580c45f08c2 0x2c160678b038672 0x794583c2c10d49)))) (q (q (q (w 0x24c04785f31156 0x2bcc37d87fb0336 0x9e41534b098996 0x124c4dc87ea9617) (w 0x231c4dcc45d13da 0x22fc37280bb0aea 0x230c46d84e715fa 0xa9406783370686)) (q (w 0x229c0d582710552 0x22ac17381df1166 0x132c049808f033e 0x22bc160819b0b42) (w 0x2bcc37d8773119e 0x230a4f6cb0911a6 0x27b43554af389d6 0x27b63ec8b0911a6))) (q (q (w 0x2b92381c7030f1d 0xa723c7c0950126 0x100428c4a25944a 0x2c2617186a495fb) (w 0x234a586c5330d95 0x71c2ef4b0f95b2 0x2c4e32086d29623 0x23c16082d315c1)) (q (w 0x116c2484ae18126 0x1f443c785ca962b 0xe5424987a50dfe 0xaea37fc5a108b6) (w 0xcdc36b478f85ce 0x13c445f47d18572 0x233c26588bb0dfe 0x1d9237fc4f513da))))) (q (q (q (q (w 0xb9c5624b178e6e 0x2c6e22d848e9633 0x24c32986310cfd 0x2c5c14b4b1d812a) (w 0x2c7e06784b2962f 0x22ea590c7370ff1 0x13444e24b23872a 0x31c461845b114e)) (q (w 0x22fc28d8551115e 0x2c960cf829c938b 0x1aa434d88d7064a 0x2c7c45982e71156) (w 0x1c1438087ab0eda 0x2ec58a879f0f4e 0x22bc160845b09a2 0x1d9e3b38b148e03))) (q (q (w 0x154428d8701114d 0x22ca380c8c3117e 0x1eac40b8b1f0fa2 0x2c5446d879f0e0a) (w 0x22bc2a780bb0aca 0x15435686910d36 0x116c2a8851b00b2 0x271438088a709a2)) (q (w 0x2bc2356c8c3117e 0xb9617288ab15c2 0x2c8a380c2e3114d 0x123c1d2838d07ae) (w 0x1bec3d587a10962 0x1a943fc87fb0e0a 0x1ab446984cf0e02 0x146c04a808f0b06)))) (q (q (q (w 0x22fc461845b0aa2 0x229c05d88ae87af 0x123a356cb1d0dfe 0xea41ca84b11386) (w 0x203c3f646ff88b6 0x1f243bb47d18f5a 0x15842a748ab8f62 0x270e1eb805900aa)) (q (w 0x229c4e2c4dd1611 0x1c1440b8a1e95c3 0x2c2616e88a68e0b 0x2ec513ca270921) (w 0x146c58488a709ba 0x1584463845d115e 0x1dd21ebc8bf07ae 0x29a446947758ffe))) (q (q (w 0xf5e4e1858307ae 0x1aba4e1c0bb0531 0x24c3404b0989da 0x27dc5784b1d812a) (w 0x2c9e13882949647 0xf5a594c19f0529 0x29dc36943d78a86 0x188432086b71657)) (q (w 0x25404986830d02 0x236c2a8851b165b 0x1aea597c3d711ae 0x203435b4b3194ee) (w 0x194c02b46fb8df6 0xf5c04a80930d02 0x31c25943d7965e 0x2cce18e86ba965f)))))) (q (q (q (q (q (w 0x2bf259ac9df0c15 0x268259bc0150236 0x179c4654b3988da 0xfa42d7868a9677) (w 0x1bac3cb82f5000a 0x1c345478807116e 0x28458f80531166 0x87c215837701fa)) (q (w 0x229c2058311024e 0x1adc35d85070a12 0x21c415851b11ae 0x1fb43db880d10d2) (w 0x12cc25887fb101e 0x132c3fc88190f56 0x13da093c8c708c6 0x129c04a808f07b2))) (q (q (w 0x1eac25883a50d46 0xe3426587f91032 0x49c2a188bf091e 0x1a943fd880f0f42) (w 0x231c23184cb0a36 0x181434541278e02 0x101c08283e905f2 0xbd658a848f024a)) (q (w 0x22fc2a18b2d11ad 0x202439e879905ea 0xddc05080710e36 0x12cc124843302ae) (w 0x142436986d70962 0x1fb440e87ab0a0e 0x1ffc40c87a10f6e 0x1fec3fe87f9101e)))) (q (q (q (w 0x49c46d87010d4a 0x132c43480870a36 0x1c2093c8c708c6 0x273415242f58e3a) (w 0x2c8c46d43e9854e 0x49e46381270aa6 0xd0c203c8ab054d 0x1bae06782cd163e)) (q (w 0x236c2a98b131639 0x1e7c40c88170d5a 0x153c45d8395091e 0x234c27884f5117e) (w 0x16428d8463024e 0x15626588c700aa 0xa5a02cc33d0da9 0x2c3a093c7a71432))) (q (q (w 0x1544618ab709d2 0x11b4260405587ae 0x1c3654d848e8d5b 0x233a38dc1bb0bb5) (w 0x1884311867d0ca2 0x166238ec0950126 0x25402a873d8122 0xa3c34c405587ae)) (q (w 0x1e6632c86e08f2f 0x13223d0c395092d 0x1e9e00a83bf01c6 0x205e00a80a915f9) (w 0x26a23bcc7910ef1 0x1524d4c2710592 0x1dd415349cd8a66 0x1c7435b4a199022))))) (q (q (q (q (w 0x146c3fd880f101a 0x22fa38ec8d715e2 0x15445384dd0a5e 0x15438e86a480ab) (w 0x1c762728b3880ab 0x1564e6870100a9 0x9c456982c31431 0x1cf604a873c9537)) (q (w 0x2bcc4694ab787ae 0x1cd202acab700aa 0x179c45d47358ffe 0x1f2440f86d2956f) (w 0x1ffc3e7481f8f62 0x15e4e680568f9f 0x1b82578c2850d31 0x1ffc3d14af38cc6))) (q (q (w 0x24c32886808f47 0x176202bc057012a 0x13d455b4afd8ca2 0xf5c04a80910b32) (w 0x1af202bc0571196 0xd4c15f4ab79022 0x2c7613982949627 0x128a3f1c8070fc5)) (q (w 0x12c2591c0270056 0x18e23e8c68b0fa2 0x1002596c0270282 0x201c38c4b3986fe) (w 0x167c2d0897e8e33 0x14541c38400967b 0x5c3cb4b3f8a26 0x179c4a54797802a)))) (q (q (q (w 0x2d0e0b684c89683 0x2af25a2c5e71299 0x139c24f4abd8bce 0x9c44924b4788da) (w 0x15ac3704b4984e6 0x2d3634d89f29697 0x12825a7c35b0dc9 0x1a025a8c0270056)) (q (w 0x257a5a9c2690cc2 0x1b8a5aac94b0bce 0x29fa5abc66106aa 0x1fb43454a7f8076) (w 0x2d663308b4a8fdb 0x2d6e13c83390549 0xc644a14b5d8596 0x184031833296bf))) (q (q (w 0x151c2a4806496c3 0x15342a5806496c7 0x2d9612b82088a9b 0x19f25b3c35113b5) (w 0x2da61e1843b0892 0x2dae06784d50969 0x1b5a588c5b51621 0x71c15f4b6d8aba)) (q (w 0x2dc60e082b696df 0xc3c18381391369 0x2dd62f2895e96e7 0x1ff43ff881d0da5) (w 0x2dde231895c8ffb 0x239a5bcc1350611 0x1ba25bdc95b09ae 0x190c3694b7d8aea)))))))) (q (q (q (q (q (q (q (w 0x2e0627686b096ff 0x2e0e2ef81ab0551 0x2036407880d0d71 0x239a5c2c3b30bb1) (w 0xe942ec4b87819e 0x6440d34b898c82 0x2e3605782969717 0xc1a5c7c311060d)) (q (w 0x1bbc0024b918406 0x19ec20f86808ddf 0x2e5634b83089727 0x2e5e2a984630961) (w 0x1c5602987c50e29 0xa5a5ccc131052d 0xa925cdc0b7065a 0x1aea5cec249048e))) (q (q (w 0x15ac3724b9f865a 0x2e8e11382089743 0x1c25d2c3ef0c2d 0x7f418347198e32) (w 0x18cc31a8064974f 0x2eae0b583089753 0x252a406c80d0ff5 0x203c3ed4bad8be2)) (q (w 0x1da63ff87688fb7 0x20343524baf852a 0xee427483d4901b 0x1f7e3f487de9763) (w 0x178a3f4c2c7138d 0x10fc3414bb38b62 0x10f43404bb58cf6 0x18c19a4bb78896)))) (q (q (q (w 0x1a2457b85e09773 0x1eac15582a70356 0x1a943fc88190ee2 0x2b2a3b8c4d7019e) (w 0x105c59c47ab8056 0x69e01481a69597 0xe721d1c02b0745 0xac1d0439d8056)) (q (w 0x73601d81cc8743 0x6a20e7c03b039d 0xec0e541a98052 0x39e01c80e68397) (w 0x38a072c03901c9 0xf44ed40e38072 0x11601b804493b7 0x5fa021c0370085))) (q (q (w 0x24c136417f8122 0x31601380c484db 0xf121cfc02b073d 0xf41e143c5807a) (w 0xf1e01e83c68787 0x2d1a55dc02b1575 0x88c5c54af78d3a 0x2fe00f80be8447)) (q (w 0x265a020c01d0081 0xd41d74b398b6a 0x6de01981b6875f 0x68a06bc03101ad) (w 0x7c06041a38042 0x5ee045817a8183 0x2792132c08d04c9 0xc406c49e58b62))))) (q (q (q (q (w 0x27a601e89e881b3 0x2b0a3e3c2c90f8d 0xa1c5b74ac38b6a 0x2d9e01e8b66968f) (w 0x2cda57cc2d715f1 0x443d34b3788fa 0x205e23e88168f4f 0x267a5b4c03d16d1)) (q (w 0xb1c4f5499f8066 0x1dc6169877093d7 0x124f3c5b913cd 0x1bd400246f38de6) (w 0x1637b80048deb 0x14a37bc71300a5 0x1c5c02947118e22 0x1c4e38f807080a7))) (q (q (w 0x572038c72100e1 0x1d8c141415d8e86 0xdee3c9837a8507 0x1a2a21bc79d086d) (w 0x1fac34547178fe2 0x1c863f7868a8e3f 0x1a2a3a1c7f30d15 0x1f243d8468b8fea)) (q (w 0x1e4e3e487ba8ec7 0x1e0a39cc7910e71 0x1e440ae47838f22 0x1e4640c87b482bb) (w 0x1df238fc8190e3d 0x203c3db477d901e 0xdee407837a8f3b 0x1c823d8c80f0fd9)))) (q (q (q (w 0x201c39547218ffe 0x1d36403874c8e57 0x1c923a9c8070ea5 0x20243a547259012) (w 0x1d5640487548e97 0x1c2a141c8090505 0x1fdc393470b8fee 0x1cb63fb872c8e4f)) (q (w 0x1d7a379c7f70de5 0x1f9437a475f8fca 0x1bde3f286f68deb 0x1c2389c7e50e25) (w 0x1e1400240718f8a 0x14e3c28052800b 0x6201cc0390031 0x209400c407d80fa))) (q (q (w 0xb601680188f0b 0x6201bc0370031 0xf400c403b8076 0x1e603c8018807b) (w 0x6203dc07b0031 0x223c00c47b590d6 0x1eee43f80188f6f 0x623e2c8730031)) (q (w 0x21bc00c47c99126 0x1fae43b80188fcb 0x623f6c8830031 0x228c00c47ef912e) (w 0x1fce44d80188fe3 0x623fac89f0031 0x221c00c47f790f6 0x6644580188fff)))))) (q (q (q (q (q (w 0x212006c00d0109 0x44042400f801e 0x21641480848023 0x106044802f0081) (w 0x10a022c0250089 0xa41114043804a 0x1e1600d87848447 0xda016c8270059)) (q (w 0x20b43da4037804a 0x21641780848f6b 0x1eea3dbc8530f6d 0x20dc3e247bb9086) (w 0x1f2642b87c88f8b 0x1faa3f2c8330fc9 0x211c3f647eb9076 0x1fbe42d87ee8fdb))) (q (q (w 0x1fca3f8c8670fe1 0x218c3fa47f390be 0x1fde41f87f68feb 0x623ffc84b0ffd) (w 0x133437f4019909e 0x1e9e23b87a68dff 0x201e30b82270c3d 0x202613982d51651)) (q (w 0x178a407c19f13dd 0x186240cc03d0076 0x50c24d48258442 0x33c49648298942) (w 0x16cc2ec482f91d6 0x214e0b780e49087 0x218e23885b70d31 0x2492435c3490dad)))) (q (q (q (w 0xc6457f486f943e 0x21de311898a90e7 0x21bc43dc33d0dad 0xf401c84c490df) (w 0x8145d4861890ff 0x7160e285e29107 0x221e12b825b0331 0x47a445c5f31219)) (q (w 0x188c498488f82d6 0x225e06784b69127 0x2dca44dc5e512d5 0xc641b4489f840a) (w 0xe1426248a38672 0x111c1ee438590fe 0x7dc30d4b6f887a 0x2eee13c82a49717))) (q (q (w 0x23da404c3131011 0x266a5dec2e105b2 0x17cc47d4bbf94c6 0x2f0e445898e9783) (w 0x2f163d8859f12d5 0x23da5e3c5f31201 0xe5c2474bc98be6 0xebc00287949797)) (q (w 0x2022002c0350856 0xebe139868b0ede 0xbd2215c7b11035 0x2efc082472d8e5a) (w 0x2774566860a8f2b 0x17cc4bc49dd8f22 0x2f3613987b0977f 0x24125e7c0bb11b9))))) (q (q (q (q (w 0x17cc48f4bd18be6 0x3c3db4bd391ee 0x231e4638011001a 0x1b1a5eac4f30d51) (w 0x40c4d64bd78c62 0x2f6e404890c97b3 0x1ca25eec2790855 0xf0a5efc0c10dea)) (q (w 0xd241534be18892 0x2f96381882097c7 0x1dfc3dc8acd05f5 0x29f653e87f897cf) (w 0x11ac23481011339 0x2fae23487b097d3 0x22444d84bed8b5a 0x11ac3794bef9192))) (q (q (w 0x117c23086ec88d7 0xe543d1848e97e3 0x2fd61ca891297e7 0x110c5654bf7891e) (w 0x2fee31b86c897f3 0x23fa532c24314c9 0x17cc4c64bfd8be6 0x1f9c3274bff9216)) (q (w 0x44006803a9803 0x301605e82969807 0x1c82603c2730636 0x1d7c1324c0988b6) (w 0x1d7e04d81070e82 0x1c82605c45b0965 0x25b2606c45f0b5a 0x27c40f94c0f8b42)))) (q (q (q (w 0x1cb406c49f1820e 0xbf2396c2a7173a 0x144a608c31101fa 0x16844c34c1381fa) (w 0x305e1ca8492982b 0x30660e383c11805 0x1fc260dc5f111f9 0x24da60ec2870512)) (q (w 0x116c4b94c1f8672 0x1b5c0638a3c9843 0x28f63b9881b054e 0x1bc2611c195040d) (w 0x168448e46f18b4a 0x156c3e68a6a984b 0x30a621984b0984f 0x1d92530c55b14c1))) (q (q (w 0x1cec5764a099412 0x30b62f988989857 0x3da617c5f311a1 0x3be00f801d01de) (w 0x2602618c60303e5 0x1f1c41e4c338c86 0x30d600787f28f8f 0x1efa61bc00f0f89)) (q (w 0x1dfa295c52b0dee 0x298c08347bf8ed2 0x54405081069873 0x30ee53b86d68143) (w 0x1faa61ec46d0941 0x22bc0068011001e 0x206c5278a56987f 0x310e31786b89883))))))) (q (q (q (q (q (q (w 0xbec17f8281020d 0x2f8e13c8be2988b 0xc7c35c821505f5 0x311e0f38618863f) (w 0x2e62624c4130e1d 0x554532431b8636 0xa5c17e82fb016a 0x9cc18d4a6584e6)) (q (w 0x2e662e882a48637 0x312625c31305f9 0x178a626c137014e 0x1c4c3a44c4f8392) (w 0x314e0e485da98a3 0x1a6262ac3bf1085 0xa2434c4c578b72 0x1c9c0604c5988fa))) (q (q (w 0x3176220840098b7 0x28f262fc4ed1341 0x11942584c61949e 0x31964cc829698c7) (w 0xa5a633c9991665 0x63c6184c698ed2 0x3146628817a9863 0x123a631c3a718c5)) (q (w 0x1c2c3884c6b88ba 0xdfc20b839c8e17 0x23da20bc49b06ff 0x31be4898c6d8bea) (w 0x2682638c5f51225 0x2ec2494c7389d2 0x31de28e848e98eb 0x40c07f851d1359)))) (q (q (q (w 0x1ec263cc50f0a0e 0xc425a4c7b8b4e 0x1a3c2604c7d806a 0x3206236849e98ff) (w 0x166a641c69f0a86 0xf5e048809507ae 0xac42585430949 0xf5c39e4c85804e)) (q (w 0x15b42b48c0287af 0x321e27a86a88e7b 0x32261c184410785 0x127a391c7230abd) (w 0x2b42645c46f0a5e 0x28743a14ad185ae 0x323e3c18814991b 0x207417d85ff0da9))) (q (q (w 0x2ec07b4c918efe 0x3256094852a9927 0x7ca64bcb210d49 0x302a108c1850422) (w 0x273c14b4c0b899e 0x273e26e80bb15c6 0x142264cc21105f5 0x155c3694c9b88ba)) (q (w 0x327e2fa88e4993b 0x305e3b68a1d182d 0x328626f84d512dd 0x328e013802b0949) (w 0x29aa652c6510bb5 0x4401c4a6b8aae 0x9dc14b4ca7801e 0xb9c0f04ca98162))))) (q (q (q (q (w 0xe9c25a4cab8382 0x91415443a788ca 0x56c4cd4cad854e 0x16d43f74caf8862) (w 0x59c0714cb18b66 0xa5c50d84909967 0x1ec265ac31d0a3e 0x310a65bc5a504ea)) (q (w 0x16c457e4c438656 0x26ae0ce89aa95fb 0x32e62d282750e41 0x14640a2841900c9) (w 0x5fa65dc68f0a26 0x1a1c14a4cbd82ca 0x32b41a08718997f 0x28644d14cc1854e))) (q (q (w 0x7c250cc34304e2 0x1292661c23f0312 0x8941874cc58d3a 0x67c4864cc78612) (w 0x26fe4df87729993 0x134456f4ccb854e 0x333e06788f4999b 0x166a668c7b10ee5)) (q (w 0xdf41e34cd388ae 0x335e22b83dc99ab 0x2ec66cc1270925 0x31d266dc45b09a2) (w 0xa9a66ec45b09a2 0xd8c07a4cdf99a2 0x1ea44d38739054e 0xeb44ce4ce18f3e)))) (q (q (q (w 0x17c31f4ce38756 0x138c6404ce580c2 0x18bc19386be9903 0x16240b186e499cf) (w 0xa14199458982fe 0x33ae221851699d3 0x26b2676c71f1015 0x212677c3970722)) (q (w 0x1b8412e83570cbe 0x9642ed4cf18dca 0x1a5415885de99e7 0x12c43fb8857074a) (w 0x240038b1f15ae 0x336a158c4cb0016 0x271c41f4cf58626 0x219c3728337055e))) (q (q (w 0x160c3f282b10aa6 0x1e7c4d387370d52 0x1a442668395091e 0xb0422d851b04de) (w 0x2429987b7148e 0x212c42780070016 0x321c3f642b18a86 0x2c00480070562)) (q (w 0x154c37542b18d22 0x33c426888670b07 0xb9c41f828f0fca 0x9bc0058009000e) (w 0x154c50f46eb88b6 0x20fc1478cf110ce 0x67c14a87651422 0x212c42786eb0f8a)))))) (q (q (q (q (q (w 0x9bc18886971646 0x1a4415886cb0fd6 0xb0400480070016 0x17402d8ce88dd7) (w 0x1bac18287b6948f 0x1b2c523828f0016 0x1c00486910562 0x2ec58b8b1e851f)) (q (w 0x20cc375c45b09a2 0x291c41f828f0aa2 0x2400382c10fd6 0x212c427826f0016) (w 0x1b2c18886971646 0x336a147c6910562 0xa3c35542b1872a 0xb5c419428f8d22))) (q (q (w 0x1d8c5b54a479076 0x13c45a84b178e86 0x336a678c6970d22 0x211c1ca8cf7864a) (w 0x1fac3f286a909ea 0x1fd45238cf11096 0x24003884f051e 0xa3e13786910016)) (q (w 0x15842898cb314e9 0x1f12678c51f0f6e 0x1a444f94cf98bd2 0x1bb2147c28f19f7) (w 0x1aa267ec5a30b4a 0x150c2514cff8d22 0x1a5c348802b004e 0x9bc4e787e49a03)))) (q (q (q (w 0x1fac14787f305b2 0x340e00480070016 0x1b94682c16b0615 0x82452d808506ae) (w 0x18c402e800916ae 0x215a683c6910d92 0x1fb400c8641150a 0x17c422d86d5152e)) (q (w 0x1fec3fc87b11422 0x1fcc2d0826f0d2a 0x2c0048007051e 0xee442b4a978686) (w 0x17943f6801907b6 0x1a9426584d9099e 0x216c6838867152e 0x1b241428631107e))) (q (q (w 0xc9418987f50f76 0x9416c8d030622 0x1fcc3f586910056 0x2c0048007051e) (w 0x2a5e22b83de90b7 0x293c5698d010fe9 0x132c16c86a50ff6 0x1a5c251851b16a2)) (q (w 0x1fcc348802b004e 0x2c0048007051e 0x1c3f5885b0ffe 0x211a147c00b0012) (w 0x1a943f9485b8be2 0x1ec42de848e96a3 0x19445424d01942e 0x123624682989a07))))) (q (q (q (q (w 0x34065278d010d6d 0x2b4a683c3430549 0x1b52684c6a514a2 0x1b921a5c34b173a) (w 0x4bc58a4d0b8aca 0x4ac58a412f8266 0x4be097836b025a 0x1edc686c45d0921)) (q (w 0x24003851b0a66 0xb744e74d0f8016 0x344e38f87f89a23 0x3da65ac0bb1969) (w 0x117465a4d158082 0x101e2038b1e996b 0x2ada68bc6231019 0x2ec6654ab78e42))) (q (q (w 0x13c46424d19819e 0x2c00480070ffe 0xac44234d1b8d36 0x13ac27a884f0fca) (w 0x34760058009000e 0x2ad268fc4cf0d49 0x34860158025152e 0x128a691c1ab03c1)) (q (w 0x9c29c8d2588de 0xa62693c69f0056 0x28743b784930b8e 0xf7a694c7430d16) (w 0xac012845709d2 0x1a9459084b49a57 0x34be04d81049a5b 0xd3415381590dad)))) (q (q (q (w 0x34c63238718869b 0x1ae2699c2530bb5 0x1cc41544d3598ca 0x136c419473181ee) (w 0x34ae69587ec9a6f 0x2c00380091a6e 0x213c26888329a6f 0x136c3d04d379a6e)) (q (w 0x240038d2b0f43 0xa5c3b68a1d0016 0x20fc13882c30176 0x2c5a687f5064a) (w 0x30f2695c0070012 0x30f601580270d3a 0xc4419286cb0fe9 0x34e60058009000e))) (q (q (w 0x1a3c34d8cf10fe9 0x212c695851b13e6 0x2400384eb187a 0x5d42ca4cf18016) (w 0x2b7c07a851b1a57 0x15443b68a1d14e2 0x134468e86eb052e 0x1fd442583250176)) (q (w 0x24003869b0d3a 0x33c13882c30016 0x34ee41f8cf1109e 0x29c4695cd2b01e9) (w 0x1bac14b85510eda 0x331442580bb09a2 0x9c4161802b004e 0x20fc678884f019e))))))))) (q (q (q (q (q (q (q (q (w 0x49c56f4cc5864a 0x1b92093c0bb09a2 0x1eec4338309111e 0x2a6c19b83390686) (w 0x146c09387ff1916 0xb0c1478027198a 0x33c442780cf04e2 0x16c19a8d3b107e)) (q (w 0x2c3fa832500ba 0xf2a662c0070012 0x1d943b6873714e2 0x116c1e5ccdb052e) (w 0x13d442588470176 0xc9466284cb09e2 0x2c00480070fea 0x213c06782710586))) (q (q (w 0xf2a662c83f19e2 0xf2e22d84d10176 0xb0c69c8ce11a1d 0x34ec41f80cf04e2) (w 0x331468d84d10176 0x34aa670ccf1109e 0x1db43f68a7109ea 0xa5c1e585510a36)) (q (w 0x134467086eb024e 0x33c6628d1b0176 0x240038cf1109e 0x20fc13882c30016) (w 0x30f62738c3c8dd7 0x1da4662c81115a5 0x10fc0424ce1852e 0x1b942cb835506ae)))) (q (q (q (w 0x1b2c37083330b12 0x16c34f8543190a 0x6221fc47f00ba 0x2a6c06380cf146e) (w 0x24003843f0fea 0x2b4a2c4c83f0016 0x11b464187f518c2 0x219c2a9801909c6)) (q (w 0xb0c01385510b12 0x2c004800704e2 0x1a7c6424a9b907e 0xc9435287f50996) (w 0x287c40e89eb0dfa 0x1bac3f9883f0586 0x11fc0058009000e 0x33c2318406990b))) (q (q (w 0x16242b5884f09ae 0xb0c54d8c8510ce 0x1c37587f304e2 0x101e41f800b0012) (w 0x21418782570dc5 0x16c2b78571111e 0x21627c8007051e 0x1fd45698a51154d)) (q (w 0x1bac3f98085087e 0x2419c87bb066e 0xd0c43380070016 0xc22042c83f080e) (w 0x320c659843f866a 0x132c26b8019146e 0xa3c02e805b004e 0x2419c87bb066e))))) (q (q (q (q (w 0xd0c43380070016 0x1fcc2038085107e 0x2c00480070dd6 0x18b40c189ac80b7) (w 0x32a45cd82a9074e 0x1cdc35f8ce7052a 0x33c5278a7b134e 0x211c42787fb0ff2)) (q (w 0x132c27784e315c6 0x14bc3fa849d064a 0x16c3db8d2708de 0x209c01580270036) (w 0x20fc13882c3105a 0x2400386eb0fe6 0xc944e7405b8016 0x1fb42748a74810b))) (q (q (w 0x15842898cb30f42 0x116422d8a170032 0x2ec4e28a270ff6 0x2143fa853309ba) (w 0x1bac3f9805b1096 0x2c41f82c304e2 0x289a203c0070012 0x137420387b708ba)) (q (w 0xb0c02d884b0176 0x1c37587f3107e 0x32ba02dc00b0012 0xe9c58f81830dde) (w 0xa9c65682a9096a 0x269c39b8ca9052a 0x33c3fd87f914f6 0x11644278ae3108e)))) (q (q (q (w 0x2c8c64084cb09de 0x273c3ff869f1946 0x2c004801b000e 0x9c44168827004e) (w 0x1b5c5338722880f 0x101c18886ca8b13 0x1bac3f9805b0a36 0x2c004883f0586)) (q (w 0x348c1524723800e 0x269c17580250052 0xa640cf88370ff2 0x1fcc4e287fb14f6) (w 0x2c00480070dd6 0x1a7c42580bb0586 0x1e86391883f04e2 0x3d40678ba10031))) (q (q (w 0xcdc1a1836310ce 0x27144018a710f42 0x1a7c42580bb09ba 0x16c28d84070e46) (w 0x2400386eb0fe6 0x3d641f82c30016 0x9c271846d0939 0x13bc42d43638056)) (q (w 0x146c0158027093a 0x211c1d386ee880f 0x12d458f84ef195e 0x101c34784591946) (w 0xa9c65682a90306 0x269c39b8ca9052a 0x2b8c3fd87f914f6 0xc9441688270036)))))) (q (q (q (q (q (w 0x1ffc1b1884f019e 0x1fcc07a87f5010a 0x2416182710dd6 0x16c28d80070016) (w 0xd8c42784d7107e 0x3d43fa80850ffe 0x1bac3f9805b0a36 0xb0c0058009000e)) (q (w 0x2a5a02dc83f04e2 0x1fb4042c02b004a 0xb0c19c8aee81eb 0xe9e1918c0486c7) (w 0xda202dc05b1065 0x30ec5694407864a 0xd82375c51f0aa6 0x1d3c0db472384ba))) (q (q (w 0x1ede2f287f28f43 0xc3a41fc4d90d49 0xce466f484f8406 0x219e13882c310b7) (w 0xa52447c1bf0bc1 0x85c1b449cf833a 0x124210bc321052a 0x1aea54dc45d0a3e)) (q (w 0x34843e24aef8a3e 0x16e02d883a9647 0x1b82574c17515d1 0x2644d64b9b8ade) (w 0x9f423087b08133 0x301645584b4935b 0x62e0c581830529 0x1ae461dca4f0f11)))) (q (q (q (w 0x5340a786d6990b 0x53e22d84b4829b 0x17cc41b81c103c1 0x9401485e510ae) (w 0xa46554ca380b6 0x1b92657c05b004a 0x195430b4cdf8aa2 0x2b4c3fa4ce787f6)) (q (w 0x328e65187f299e3 0x343e00580070012 0x26c268dc5530dad 0x1a7452f4d23868e) (w 0x268a687cd0f14bf 0x1dbc408829d0b8a 0x2ec24987a90f46 0x347434487e51a4f))) (q (q (w 0x1fac19283950d62 0x212c00480070016 0x1ac2425ca471a1e 0x1c42587ed09ea) (w 0x1aaa425c00b0012 0x212c3fa8d0f8d36 0x212e0058009000e 0x12ca68ec6410c31)) (q (w 0x212c6514d2b8aa6 0x212e00480070016 0x1bb2651c26106d1 0x209c00d827704ea) (w 0x34ee32186d49a73 0xa72695c4631a55 0xafa69ec32d016e 0x34e45764d3f81c2))))) (q (q (q (q (w 0xcec0ae4d418722 0x1c67c415d8202 0x33c267cc00b0012 0x24003851b0a86) (w 0xb9c3db4cf18016 0x1c02d884b19f2 0xa723dbc00b0012 0x345267cc3210342)) (q (w 0x1c3c37687090196 0x20b4413801b15da 0x1040bc80fa904f 0xe4469c870715da) (w 0x1a242498397072a 0x1c1e05d882d0036 0x77c1ec86750bc1 0x17c400c87ed0772))) (q (q (w 0x1c014849308b6 0xac012800b0012 0x19d650b805b0382 0x641dc84e907b5) (w 0xe541c887ed104e 0xe9c0ce8675072e 0x285c53d87070532 0x940058009000e)) (q (w 0x19d641b80bb0056 0xb9c3f98a470d49 0x24003805b1096 0x29c433a47078016) (w 0x1fcc38387fb1006 0x24003883705ce 0x212c523805b0016 0x350233ac7b710ae)))) (q (q (q (w 0x13d45344827872e 0xee427683da906f 0x3d21edc02b004a 0x2c0038009072a) (w 0x1c1ca87ed09ea 0x744176800b0012 0x2ad207ac6751096 0x1c22d801907b6)) (q (w 0x124a1edc00b0012 0x74417683db01ea 0x215c05d86751096 0x1a6c54640f58f6e) (w 0xc8c19287f5104e 0xa6414e86870622 0x1e943d489c90ede 0x7440cf82ed01ea))) (q (q (w 0x2400d80070cea 0x212c523882d0016 0x13d454b401b8176 0xbb42fa87ed01eb) (w 0x29ec3fd87070f8a 0x24003801b19f2 0x291c01580250016 0x2da200dc0bb1096)) (q (w 0x724136867d08ae 0xbb461e8afd0bb6 0x194402d805d0016 0x19442d88a910b62) (w 0x1c31086230fde 0x17602d800b0012 0x1f1455a84f31a41 0x2c0048007195e))))))) (q (q (q (q (q (q (w 0x2400386fd16a2 0x1edc42b8a470016 0xf6c40889a287b7 0x1edc42b884b00ba) (w 0xf6e339859680bb 0x1a4c42985db0d8e 0xafc67884a31902 0xdc41b48175066e)) (q (w 0xbb40e081df04c2 0xac01380250052 0x215c4258a47051e 0x1fd434f805b0f6e) (w 0x2400d87ff00ba 0x20443c580070016 0x9e2798ab4804b 0x9465786a90f8a))) (q (q (w 0x1fd434f87b710ae 0x2400d87ff00ba 0x1b2a012c0070016 0x47a014c69f19e2) (w 0x2044014402b82ce 0x6c3ff805d0fea 0xc4400380090016 0x59c0724025804a)) (q (w 0x1a7c01386a88053 0x240038caf0f8a 0x2c00487ff0016 0x9437e8b51000e) (w 0x215c523805d0fea 0x2400d87ff0f6e 0x1b8a00dc0070016 0x6c41d40258cc6)))) (q (q (q (w 0x319c4f7401b9066 0x211c26f8832804f 0x17600d84cb010a 0x217c52f82e71645) (w 0x2400387ff00ba 0x6c265805b0016 0x1c69b801a800f 0x2617386b0800f)) (q (w 0x2e0ce82750531 0x9cc3fb8b130f75 0xec01c826f04e2 0x5d42cb401b800e) (w 0x12d421884b280b7 0x21622b83d880bb 0xa3e2d886510bb9 0x10c61cb83911355))) (q (q (w 0x47a2eec3250d7d 0x150c36346758276 0x1c1e2a986d28d7f 0x1fb23d2c4230739) (w 0x1c31b47b78bce 0x1f1600389b48c6f 0x26da032c00700c9 0x1c31c4827800e)) (q (w 0x20b60038abe8c73 0x2ea2419c007158d 0x1c5b9483b800e 0x212e0038b62908f) (w 0xe122a6c0070a99 0x1c40c4385800e 0xf6003803c9033 0xea42bc00710fd))))) (q (q (q (q (w 0x1c03e403b800e 0xe6003803880fb 0x1ea03cc00700f1 0x1c44f407b800e) (w 0x21fe003888290bf 0x3062441c0071805 0x1c5fd489f800e 0x26d60038ca69357)) (q (w 0x32ea39ec0070e79 0x5b40724007800e 0x26de34b82b70576 0x291e13882c30549) (w 0x3c008800d0fc9 0x2ac42947e5914e 0x11bc6758ac88157 0xa943208aa090a7))) (q (q (w 0x32fa52fc349134a 0x9ec3794a8d8b7e 0x71c01e49ad935a 0x2a5e2ed85d90766) (w 0x299c0a6823d1335 0x443fb4aa18daa 0x2ad6459800f001a 0x141c17c86050e41)) (q (w 0x202c3c888110a12 0x2afe0df85da8c0b 0x2b1e22b84ef0b21 0x1b2c36383310c71) (w 0x54c09487949647 0x1b223cac50f0a0e 0x15244258639065e 0x9fc3d84b519646)))) (q (q (q (w 0x1d0437986f1020a 0x92438982f51336 0x10bc0a9809b024a 0x1e742838c9b0dae) (w 0x177c32e873c96c7 0x11dc1c088430982 0x99c55c4b69802e 0x1940b78569156a)) (q (w 0x2aec2a28a050e3a 0x115c5d88b690842 0x2dce45983b909d2 0x1fdc34680a5093d) (w 0x2ad432e8ac3150a 0x281438e816f0ad2 0x2ec45b48b7308da 0x22cc1dc84e908ae))) (q (q (w 0x1784126867c9753 0x1132601c65d17f7 0x131a226c65b0ad2 0x2ad42b6859302c2) (w 0x1eac2118c03089a 0x2dcc5b48ba90742 0x22cc1dc84e91762 0x4d408f442388ae)) (q (w 0x11ae234846a889b 0x1096212814500c9 0x1fda263c5bf0f61 0x211a5b4c28b051a) (w 0x16e430882311366 0x26ce102861c8c23 0xf7a5b9c2e70d55 0x346a5d4c3dd19aa)))))) (q (q (q (q (q (w 0x271a601c4630856 0xf5a60cc7b10ee6 0xe041ce4c3d89d6 0x329e34686a898cf) (w 0x231a1c0c3810741 0x1cc03b851f0aca 0x295c45b4caf80ea 0x32ee08d830c916f)) (q (w 0x1b1a66ac21b06d1 0x29043e54ceb8d36 0x233c4f685a10b96 0x236c31080950126) (w 0xb6c66d48cf872a 0x154431888ce93db 0x25404889cd0b2e 0x22fc27a88bb15d6))) (q (q (w 0x2cea520c3d709e2 0x13d445d8a4113ee 0x18c43ec49f787ae 0x3ea3eccaeb07ae) (w 0x1bbc09687090082 0x2c1c88431033e 0x2ec56f8493053a 0x21c41588a70196)) (q (w 0x285c22d84cb10d2 0x200c53887fb14f6 0x1f6436583110be2 0xf5c26587370966) (w 0x2444e685970aa2 0x27dc469845b012a 0x234c1eb84cb0d4a 0x132c51940fb93ee)))) (q (q (q (w 0x22fc2778ad88e13 0x234c1eb870901f6 0xf5c56e88af13ee 0x234c38089f711a6) (w 0xff428840fb93ee 0x1c261a189c68e03 0x164a3ecc3190d71 0x230c04a809115b6)) (q (w 0xe445b1405580aa 0x285c508848f0da6 0x1a9451387fb0ff2 0x236c463851f08ba) (w 0x1542a8856b0ac2 0x1d4039882b00ee 0x3ec46b8869010e 0x229c17284dd1186))) (q (q (w 0x15461e88d280ab 0x193436a40559186 0x11f44e54087868a 0x1cdc5088a6085cb) (w 0x21a621a8c289057 0x230e066855d0965 0x1c224e5c0bb0539 0x2ec1928271137e)) (q (w 0x2b9435b49cd859a 0x25404987fb149e 0x2b8446949f78a36 0x15c07d88d713ee) (w 0x3ac4d7849293ef 0x23c46984f70d4a 0x1344253847f012a 0x233a047c45b114e))))) (q (q (q (q (w 0x2b5c465868315fa 0xe9404784f51176 0x1ebc37e84b30962 0x1344049881d0f46) (w 0x15441eb845b114e 0x25404889f70b2e 0x15444fc80550d9e 0x24c04889f70b2e)) (q (w 0x2a3c45b408f812a 0x326c57780fd0622 0x1dc2b28caf118e 0x3ec46b807500e6) (w 0x1e74527808f11b6 0x1b941a988b680e7 0x1cc2cb851b00eb 0x2540488b1f1166))) (q (q (w 0x229c26880fb11ae 0x23c46d805508b6 0x1fe439b87fb149e 0x33c03a88b280e7) (w 0x2bec13d8d0080ef 0x1aec35b8411043e 0x1dc25a83750922 0x134424787f90e6e)) (q (w 0x15422d8a17114e 0x165c28d80751166 0x1cc2a880950122 0x23c46d87fb149e) (w 0x22ba039c0fb11ae 0x2fcc408407595a6 0x165c45d8caf00ea 0x254048805709ea)))) (q (q (q (w 0x229c26880fb11ae 0x236c1eb805508b6 0x27144694055811e 0x156453807300aa) (w 0x123a02bc2cf0555 0x1aea039c5270726 0x1de19480758a52 0x23e36b81570965)) (q (w 0xf5c27884ef161d 0xa5a02ac055117e 0xdaa048c32504e2 0xe0c1e24093825a) (w 0x3ae3d18a9a812b 0x1b5207dc21904c9 0x9c43f442199662 0xe4e3b2829486eb))) (q (q (w 0x992154c2710551 0x8ee1b583710476 0x283a1e2c3391615 0x81430c43d788ea) (w 0x65e0cb81ce8fd3 0x291a0e7c1ab1461 0xc7435c48a78686 0x22ce4f58a1e915f)) (q (w 0x22de05d82c7052d 0xffa45dc31d1a69 0x12ec3544387870e 0x22fe1618b268977) (w 0xd245dd48cb864a 0x1ce639c87a8919f 0x29fa441c00f1105 0x7044c048d380aa)))))))) (q (q (q (q (q (q (q (w 0x1a6c49948d79212 0x5bc15f48db926a 0x440078818935f 0xa24fbc055001a) (w 0x2ab44fb40298152 0x3400887c893f3 0x32c2507c055001e 0x2a46594a318b62)) (q (w 0x25622080949467 0x30c2520c2531845 0x138c6414a61842a 0x2a3e3318bb294ff) (w 0x7124d9c5b91365 0x197455f41c58b6a 0xe16349838495b3 0x2fba002c3770009))) (q (q (w 0xb0c50c437790aa 0x2b6e1398cb49433 0x10c256ec03519c5 0x1a1c4d644318042) (w 0x2b7e22e8c78935b 0x297a384c2cd0e11 0x194c4b64a5f84f2 0x1544414ae18c46)) (q (w 0x2b9607084c29107 0x276a12dc25b1105 0x1b8463f8aeb82da 0x1a3c275856b0986) (w 0x1fd257dcba100aa 0x1540078011001a 0x15bc2b886611617 0x2c3e34d86e30dca)))) (q (q (q (w 0x251c43380cf11e5 0x2c2c1ac835511b6 0x2484351856f02e2 0x2bec4b8845b0b3e) (w 0x219e34e869b12ca 0x271a593c5e712ad 0x346447949bf937e 0x251c5a482c30626)) (q (w 0x1a8c1ad835711b6 0x25c4490869d12ca 0x2cee19b869b15f6 0x2c2a5d9c4f507a9) (w 0x1b8412e8b3b0cbe 0x1a6c4c18b0f10ce 0x2c3e1da8c7e90cf 0x1b8a59dc37511e5))) (q (q (w 0x19a4370466b8cd6 0xd5c18989468cd3 0x19ae1ac866a97df 0xb9c18781950399) (w 0x5060a08334839b 0x1a443468203108d 0x6f415b4bf380aa 0x15400689b49847)) (q (w 0x1b9457586e09853 0x2a408e4c3180aa 0x144409d811c987b 0x320e3478c798a32) (w 0x1ada657c19f11f5 0xb0c5814cb199da 0x32ce1dc8c7e9607 0x243a65ac4190801))))) (q (q (q (q (w 0x2462671c91104f2 0xbf41f085010a32 0x202c3bf89e30d7a 0x1c5c38f87210fbe) (w 0x244448782790632 0x188c1ab816906b6 0x197c59e891d187e 0x24843478a2d0cb2)) (q (w 0x97432083370d36 0x33c62f3891299db 0x196c68ac5e71235 0x3486328891c9a33) (w 0x34de1fd83fd0785 0x112c2b88661187d 0x34e450f89229a73 0x243c58f87af103a))) (q (q (w 0x1ac446f82e709a2 0x17a448988f709ea 0x246c2a8845b0bce 0x30fa69cc69d122a) (w 0x350622585710cde 0x2442690cad51a41 0x30fa6a1c30705e6 0x147c48c85670cba)) (q (w 0x1b4c40d8a4f1a42 0x112c69c8d411246 0x245434d89210c82 0x2fa690c5510d3a) (w 0x10bc5674d3989a2 0x1b5c36985070492 0x29026a0ca110f22 0x19ec30c83090442)))) (q (q (q (w 0x1adc57786210622 0x1a342fd8d411016 0x237a6a0c51f0d22 0x1ebc2588d4589a2) (w 0x350448e8ad51022 0x147c0a3817102d6 0x22b443a89190b02 0x1a7448a845b094e)) (q (w 0x1a6c49086cf0aa2 0x1a0422b8c709a83 0x30fc56c824d11ee 0xe942238d410ace) (w 0x1a342e685db0bb2 0x115c6784c719a42 0x244452787d89a83 0xcd436983071036))) (q (q (w 0x1a4448e8ce50c86 0x351e310869b1242 0x1f646a4ca7710f5 0x351c5f989111a97) (w 0x92c13386790c42 0x351e34d8921049e 0x109417c83091221 0x1e442cd86d70a12)) (q (w 0x244c40584f51422 0x147c37f86b71962 0x5942b3816b1232 0x18842cf845b0d22) (w 0x24846a08681045a 0x3484638891b0d36 0x15434e89150aa2 0x353e2f488f69a9b)))))) (q (q (q (q (q (w 0x13d41ee86b103b6 0x246428f86ff1226 0x15446a084470ac6 0x30fc0b88d4c87bb) (w 0x1a046a3867907ba 0x248434e89151a82 0x3484638891b0d36 0xf8430f43dd8aa2)) (q (w 0x1e442d08507123a 0x9e4408880b0e42 0x147c488890f14ae 0x24641aa825506b2) (w 0x15c42b286e3187e 0x34841ee89230ade 0x1a6c490868d0aa2 0xf7634e891508b6))) (q (q (w 0x2b5431086191239 0x1b5c40d8a4f0d6e 0x2484346833704aa 0x92c33d4c718d36) (w 0x2b54310891d0c32 0x248428f868d0d6e 0x348634e89150d36 0xbe408186f11961)) (q (w 0x2fcc30b89110c42 0x147c41c88750d1a 0x1a7448a869b1242 0x2444699830e85f3) (w 0x247432186051236 0x3f40a9899b05f2 0x141c284842f07c2 0x28443c886d70da6)))) (q (q (q (w 0x147c6388d211016 0x245443a86910d1a 0x1a6c49088ad0d3a 0xa8425c42f9846a) (w 0x17640e483a5121e 0x1b4c321891b0bb6 0x202c3d78a110dae 0x188c56a8cb11022)) (q (w 0x245422d868d0b42 0xa8634d89210d3a 0x2fcc302c87b1221 0x2fcc4888c410de3) (w 0x248463882a1123a 0x311c17f42a18d36 0x1f6419e83190c42 0x24843468bf31222))) (q (q (w 0x146c28980fd0d36 0x248c17c89190542 0x245422d83dd0dc2 0x1df4527868f0d3a) (w 0x184403d4c719036 0xfd4089811b00ca 0x2442308c05507fa 0x186431086110fb2)) (q (w 0x206c5278c7104aa 0x1a6c49086910d1a 0xa8428d85130a22 0x1b8449182f91232) (w 0x1a7448a845b07ba 0xcdc3784c718d1e 0x1b844918c710dae 0x176c48d4c7187ba))))) (q (q (q (q (w 0x206c3ed89e30c86 0x1a3419b88d30dae 0x350a699c69b1242 0x2bfc306831103ce) (w 0x206c3908a4f0fb6 0x188c2d08691103a 0x10026a0c69b1242 0x176c1c1824d1726)) (q (w 0x1b4c321891b0bb2 0x31c448e8d331a82 0xa8428d851107c2 0x1a3c34682f91232) (w 0x248c34e891508b6 0xa8604183dd0dc2 0x244c1c185d91a29 0x1a045c984570802))) (q (q (w 0x34ce041868d049a 0x149c29483270e1d 0x1f7c40986b715fe 0x176c48d864313c6) (w 0x245441c868d1a66 0x22b42ae899b0d3a 0x248c150855b10ea 0x188c11a83dd0dc2)) (q (w 0xf8434d8921123a 0x63417b81f09a67 0x338a17bc60b0daa 0x94c0e48233060e) (w 0x190c48d85db0cf6 0x1f7c508826705ee 0x194409880b041a 0x14d42988ad51962)))) (q (q (q (w 0x266c28887550a36 0x156c2a9855d1232 0x1a3c34682350542 0x116c45688750d22) (w 0x188c2d0869d122a 0x1b8c491869b1242 0x123a150c05507ba 0x9fc37783911a8a)) (q (w 0x116c41c88750502 0x2c5426689129a83 0x1a3404b809d152e 0xf7a04ec69d122a) (w 0x244c27a84570086 0x61c2e585f5071a 0x2a4447b809d0506 0x35043e7868d121e))) (q (q (w 0x32c456a88110f46 0x24842d0862308b6 0x248c321891b0d36 0x1a7448a83dd0dc2) (w 0x464007409d80aa 0x244c28c81cb076e 0x68c266891903a2 0x172c24783e107ce)) (q (w 0x1bbc0f883910c1a 0x27414f827d04f6 0x1d2c3aa8d411222 0x192441c88750d1e) (w 0x190c48d85db0bb2 0x1a341ee86e11246 0x1a7448a845b1962 0x1e8c3e785a10c46))))))) (q (q (q (q (q (q (w 0x2b5440987df1022 0x61e02a869b1242 0x157436b81570971 0x123c69c84948347) (w 0x9ec02686ef0722 0x1c9404e818704fa 0x1e8c3d781a31336 0x21d456a8cb11022)) (q (w 0x245422d88ad1072 0x248431185a10d3a 0xe9432386490d36 0x190c48d868d0bb2) (w 0x2761ee86e11246 0xf0c22984f50b21 0x144422083830802 0x27428d851f1232))) (q (q (w 0x1a34321891b0bb2 0x248434e89150d1e 0x248c48e84a70d36 0x1920c3c3dd0dc2) (w 0xfdc1f6807d03f2 0x46c1838d33187e 0xbc448881190226 0x1c844098aff0622)) (q (w 0x278c19b87dd0fbe 0x248c22d86910daa 0x144c2d085fb0dc2 0x147c48c851107c2) (w 0x1a7448a869b1242 0x15428d868f07ba 0x61c03f8d328347 0x147c48c85110346)))) (q (q (q (w 0x1a7448a868f0a36 0x17ec1ee869b1242 0x96469982a0830f 0x27448d807f0bb6) (w 0x1b84491868d0c86 0x2760c385fb07ba 0x14c417b820d00c9 0x266c28887550a6a)) (q (w 0x15741f082411232 0x278c305855b0aa6 0x1f7c04e86d30daa 0x61c56a8cb11026) (w 0x116c45688750d1e 0x1b84491869d122a 0x248431185a107ba 0x7c204ec0550d36))) (q (q (w 0xbcc1098aed0ea6 0x18344f18243031a 0x14a448c851107c2 0x2bfc28d85270a3e) (w 0x1c8452787db0d6e 0x188c04e881d1036 0x22b441c868f0b42 0xf7434e891508b6)) (q (w 0xc1a04ec69b1242 0x186412e8887045e 0x1943f582010c22 0xfec1fa83fd187e) (w 0x44c08c86910d1a 0x246a0c3c0550236 0x144448c418d9a9e 0x2454347851b0a3e))))) (q (q (q (q (w 0x68e34d89210d3a 0x176c2ec844711a5 0x245a109c1710d1a 0x147c1ee89190ac2) (w 0x2bec1ee89168507 0xbce1f089e28543 0xbde1ee856d122d 0x2452308cb2b15a9)) (q (w 0x1a6c490869d0506 0x1c9640d86dc8507 0x1d4e1a4874b8f62 0x1a6c49086410c21) (w 0x30fa54bc2830aa2 0xf7417b89170ad2 0x246422e82f885ef 0xbdc1ee89170ac2))) (q (q (w 0x1a7448a8551152e 0x2a1463742f99246 0x20b254bc68d15b2 0x154340867904ce) (w 0x179c48984570b22 0x245c2758a971236 0x2a5e17c85fb013a 0x2444595ca1100b1)) (q (w 0x8cc56a83071016 0x1644341851b105a 0x2484348845709ea 0xbe449185fb0d36) (w 0x13ac2604d3380aa 0x246c6998cf09a73 0x94412b825d0cba 0x31aa54bca970c82)))) (q (q (q (w 0x146440889190f46 0x146c26d840115aa 0x16642ca88df08aa 0x31fc0b38161077e) (w 0x2a8c2758c3f0986 0x1a6c490868f0d1a 0xe5454b82f90bf6 0x1842635c69d122a)) (q (w 0x2b52308c51f0aa6 0xf8428d89e313be 0x277e34785190a26 0x244402c8a770fb1) (w 0x184448c89df0232 0x27468c8641187e 0x24843118c6b122e 0x2a5c17c89230d36))) (q (q (w 0x3454489869d122a 0x58451c4c6b9226 0x130c63f83b5187e 0x2a5c17c868f09da) (w 0x57c0bf4a3998d6 0x4fc308891913be 0x2742c885990c82 0x1a7448a845709ea)) (q (w 0x31ac17c869b1242 0x2764918a39122e 0x132428c84ed0129 0x117448b89190986) (w 0x33b40b6816908b6 0x196432f8661187e 0x245434786e10dca 0x274150809d0d3a)))))) (q (q (q (q (w 0xbe635381e2813b 0x18642218255187d 0x27448e868d0c2e 0x1bc417b461182e2) (w 0x202c50886d7066e 0x154404e891d0d6e 0x248415089230506 0x293c69049df8d36)) (q (w 0x1bc42b0881b1232 0x27448e83dd122e 0x184415089230aa2 0x202a1eec9df0c42) (w 0xc2418886bb0e0a 0x248c14185510d22 0x184434d89210542 0x110c1ee8c3f02d6))) (q (q (w 0x24744ef86210c2e 0x21aa378c68d013a 0x154437889111882 0x248415089230506) (w 0x88413642838d36 0xae4173867b0543 0x30fc0b78283121e 0x1864308844307ba)) (q (w 0x1a344ef86210c2e 0xa0e04e891d0d22 0x27448e865705ed 0x2d1c03c42838506) (w 0x144c1fe8167022e 0x146c28f81a31232 0x248434e89150d1e 0xa0c04e891d0d36)))) (q (q (w 0xf7622e891885ef 0x28f2308ccf11235 0x2fc41a482790f62 0x215c18481811222) (w 0x5b45768007121e 0x48408680e101ba 0x8841ff8065187e 0x19e433d84530496)) (q (w 0x245443a86910582 0x167c45688390d3a 0x1a3c2618a2d1246 0x13b463f83b1076a) (w 0x2484317862d0506 0x1a3431086190d36 0x1bc602a809d123a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,74054897792156997778620560),(4,136903694672041),(5,1387139475112747028),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,963876983758012502),(13,9408713264989821378611),(18,140203505017022),(19,4612100382032457539620),(20,14362566807),(21,981870491076845714),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,145140367032329),(33,11275468937),(34,13422952585),(41,15089778950057228369924),(42,145),(43,11437526295343385591830),(44,210015244632123),(45,122060556337185),(46,12617969311018801291286),(50,112161730035856),(56,14942214005766452543494),(57,102763306749625409194270793),(58,1711436583582269469),(59,208915598581789),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,110514207752328),(67,210015244574767),(71,945889557857503962288917987359),(72,11363757330148522106900),(73,11806335076028345942045),(74,126457461932231),(76,12629004707939542162535598595466379268),(78,136905640206388),(80,1270064574820999191),(85,122609909522583),(95,10182836931263069331474),(96,10182981046451145187346),(98,10470203538),(107,10256632915856673923090),(108,10256777031044749778962),(113,100066162565266),(114,117658348609682),(115,117659959222418),(117,15532721510050549112852),(119,1261056277933662213),(122,136902688145544),(125,1369127825113989160),(147,227807264501303328064137478169),(151,841895944026646574139248672797),(160,138551150084245),(166,210015244001311),(167,12617969311019002544150),(174,130869688371029469389119510),(189,1297054836638056472),(191,10805821596),(195,74055377407510611814998068),(197,11363464596172608692259),(198,15436415028),(203,1035927981867253927),(209,9187582052675409911860),(211,11544076450),(212,11544101029),(219,10847144907794660253730),(226,1071983718196175011),(229,819750800968704162),(230,41376886793488085464959554867162308762),(231,127008760520743),(264,1342130966160039973),(265,1103512766093451455),(267,96725429042773705840017453),(268,4686036005154961473596),(273,1400997),(285,96725281459813916304801824),(301,131405465313438),(306,1369121227842879528),(310,97318457409704),(321,136905641156660),(327,129208120033446),(336,97318457401512),(340,11437233557519181594646),(344,215427259202817860231529644057),(370,999920078253678739),(377,1630414673927848043),(378,14610172612439680614406),(379,616568194793822319535712870452),(380,75264672152984671311151240),(386,8191345281054270775475),(397,11363613216609780801565),(399,114859537981652103437107245),(421,115463853326510728799469615),(422,115463853326510728799469599),(433,1441184320042999840),(442,11437373172956055117849),(443,569483248557709473859642834972),(445,126034132625999394608021571),(447,13624737989),(448,124808798503109),(450,8375794705192021311634),(451,981900731069595851),(457,15200387363504195518500),(462,112163609419970),(463,116561655931074),(464,116561924366530),(465,116561924391109),(467,11363577186163293044765),(471,441397847418904617),(481,963883583378350274),(482,1396148323836420118),(483,1035945575865442498),(485,1764780107389483911016690844114966),(491,1148538315932745878),(493,1076490617969410208),(494,119852472361012),(500,3456755716564354659121853792878012350811127812),(515,11806479191216153337904),(523,73752592536779443454697672),(529,1040449724912943158),(530,1067474620406661264),(533,210563054059570),(536,210470662604424519479910858758),(539,125732343947000001010942022),(543,76169337240740646033260698),(550,981873240057274514),(565,14647124667723489001476),(582,762599174861357561160967536676),(605,1121530462063976647),(611,1878060973500547109),(661,230284051237417362433687814148),(678,1139532216055201936),(705,314464276287901637862232571929),(708,7748194932568920649095976520384518),(750,1711436585126035509),(770,1720477320760508468),(775,1630363545428901930),(776,15436677172),(795,1139541013624488080),(796,139104126992528),(820,140203504943311),(821,140203504623791),(826,995415375020777618),(837,237501088940082),(854,999917878962200774),(863,139104597410005),(876,1720444884026638395),(885,38388006868658304236109877),(886,14351864145614343290884),(887,14499438098204019703812),(888,41377191148482847156313578161235091508),(889,14647012050793696116740),(890,14794586003383372529668),(891,14794631044877875544068),(892,15089787958356128956422),(893,229256563884124),(894,3449209),(895,3800452668132514504777),(896,8670969634721743126723),(897,3547457),(898,227057674731575),(899,1720444884026613847),(900,11437553330685045260313),(901,9777116656828877504516),(902,13909259411126936551492),(903,14499483139698522718212),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,233103042428978),(908,14351918195407746891782),(909,1071983720075174051),(910,1040453574143418569),(911,227055728476210),(912,231453774987314),(913,1144045709810909342),(914,1873567271357235262),(915,3252501),(917,3186967),(918,28317832031714857941190544562782150670487830790150),(920,1784990711030321825157200134438920),(922,3449113),(923,3383639),(924,2793753),(925,3186971),(926,8228216226463064801424),(929,235302065684530),(933,38387453497865138430525490),(934,3186983),(935,3252519),(936,3481897),(937,314470019054511214022663528498),(938,3219755),(939,3285291),(943,1825538196356770724629394328084501),(945,3514711),(947,232760535926521445027263594516),(948,3449141),(951,3547445),(952,71939609207815877536702489),(954,3449143),(956,3547447),(957,3383611),(958,3416379),(961,3547451),(962,106663500726277),(967,9187302805307043135638),(968,3383643),(969,3514715),(970,3858156880637391879129872562009310750438457350),(971,9003029036947855589558),(972,17114652894),(974,3416411),(976,14647174186978827886626),(977,3449173),(978,130305551278274),(979,8523395679381676802206),(981,14228742341),(983,3449175),(984,229254751731762),(986,106663500726289),(987,900826588974825575),(989,873800593164091450),(991,2580789),(994,71939757254702510428618896),(995,819721658540924933),(996,1035934577795940454),(998,14130629347210840129606),(999,3449189),(1000,29622150964808873643917362),(1002,3481959),(1004,208915598770235),(1005,3416427),(1007,3481963),(1009,3187055),(1010,113261375897624),(1012,8781713157805590405283),(1013,106663500726324),(1014,900826588974825544),(1015,1053948976305422442),(1016,1144020968852832382),(1017,1116999371088609400),(1018,1135013769598091388),(1019,873798394140835894),(1022,207266465562718),(1023,954869784503271508),(1027,1071985919098699949),(1028,169328750534697),(1030,4612231013361833705528),(1031,11363757331797856657449),(1035,70730351788226115544473747),(1036,8781690634857503539346),(1039,188574767890526),(1042,8781713157805590323373),(1043,1139532216457855120),(1044,9002984002601856041117),(1045,15237582610421116452943),(1046,1067481769379725456),(1047,981884780365406231),(1049,139102516641936),(1051,16980582601),(1053,130307899752592),(1055,1693419986049638456),(1057,130857387475139),(1059,589330491430527478378198810768),(1061,139103053381776),(1063,8670825501388973662362),(1065,990912328840634522),(1067,7969961829224152318098),(1069,29621708112329671178600470),(1071,589330491430527478378198753424),(1073,1099007515990450354),(1075,1148554810620690556),(1076,12618072894360322195535),(1077,1720444882952609847),(1079,1720477324451766366),(1081,208915598762043),(1083,1144042956669296749),(1085,210015244501051),(1087,71939757254701410447229072),(1089,113261375971486),(1091,8818561578617231671459),(1093,139649252049017),(1095,1071983718196175017),(1097,1053942376752324662),(1099,103366625961301252495564825),(1101,126458199482454),(1103,571993285255278369058466283664),(1105,11806479189566885912624),(1107,1396185707164639270),(1109,2810167),(1111,1711436585125765173),(1113,38386863039906499629850649),(1115,93090424327065194845323289),(1117,37782916625420250870333460),(1119,1387141674270367780),(1121,103367843446410118131081241),(1123,981897980142665818),(1125,1387177408398270500),(1127,11437553315291949621286),(1129,113262516822174),(1131,9150409311109021220904),(1133,1103481972586381366),(1225,1040440377856123049),(1226,8523413693780588945577),(1227,1040455772025462947),(1228,3121461),(1229,14462598659850004201478),(1230,1582191371073917402547305542893572),(1231,2089281327771555914135819929124868),(1232,8523395679932775022793),(1233,208915598770229),(1234,1720444884026351671),(1235,3383607),(1236,13909390001220465631254),(1237,9335151508811345526928),(1238,1032561981787847661557481783300),(1239,8228103641420921094303),(1240,1582216129875072045039775274549252),(1241,1062978718233223331),(1242,7600842271575050961040),(1243,7896156824236415303826),(1244,29622040284343330935291924),(1245,17114685630),(1246,1099007517198532786),(1247,1764723158218520291320311362822164),(1248,1139541563380875466),(1249,93090424309049696622772249),(1250,206716306890777),(1251,93694961032856553415655449),(1252,3481957),(1253,93090424327065744601022489),(1254,38388006850642804201660441),(1255,11363464596172608782371),(1256,17114579151),(1257,7010609527555657932954),(1258,139104597156043),(1259,1103486374928408746),(1260,9335043397681277264042),(1261,1076469725167599760),(1262,37726237701609613682603340368872850858710633857028),(1264,563010433742094389),(1265,1630371791967707210),(1266,129208120066218),(1267,1071985917487964323),(1268,9408915964909761839248),(1269,14130485216627453763609),(1270,215427259018350417844965285913),(1271,11363757331797856657444),(1272,17614096474918247351157474233877225490),(1273,16712106199),(1274,116554340130821),(1275,8781690634858308944030),(1276,8781690634857973399710),(1277,1531273906991308805),(1278,1040455773166575782),(1279,38387453335714659312222246),(1280,3137879),(1281,1544804498559189054),(1282,1040449725718405270),(1283,1387139475112869893),(1284,11400367093718708535338),(1285,11584834533905645584426),(1286,2040021),(1287,1035941175671111782),(1288,3383679),(1289,3137913),(1290,207266465562686),(1291,3416405),(1292,4686036004052966744086),(1293,2793781),(1294,3514709),(1295,210015244501047),(1296,210564597612600),(1297,1121530462130856105),(1298,36573252940546272940818452),(1299,36573400640615597048528916),(1300,2629943),(1301,999919528095400090),(1302,17114685662),(1303,122060489269402),(1304,127008827916394),(1305,12215083159),(1306,1387175209643450404),(1307,140202162692246),(1309,122060220735648),(1310,8438017250203577189429330403844146),(1311,16711876819),(1312,102266125508775),(1313,136905573982409),(1314,16711868629),(1315,1396149973036736550),(1316,16711876821),(1317,3137845),(1318,229256563753020),(1319,3416445),(1320,3121529),(1321,17114652862),(1322,169881123831858),(1323,208915598639163),(1324,102761941686060354120359961),(1325,2089167),(1326,1531290399598616581),(1327,7748648061243099940566988172492855),(1328,1342132618984276011),(1329,3219739),(1330,1925044882429983957060518835195988198909772343714011807750),(1331,210015244378174),(1332,16980582616),(1333,1720444883556851791),(1334,8080529691030267969683),(1335,8523395679932774949014),(1336,3514649),(1337,3416421),(1338,120411020517526),(1339,3137917),(1340,999917328870744214),(1341,3416373),(1342,13909268418326325510214),(1343,139102651064468),(1344,94905288805022433649508378),(1345,130857386663975),(1346,1071983720075550921),(1347,140203236507855),(1348,140203236450511),(1349,114363102453936),(1350,11363685296194319745077),(1351,1148547113099509926),(1352,1071983720075288745),(1353,3121493),(1354,139102181236912),(1356,169882935853116),(1357,12544348970109601751060),(1358,128651249950725),(1359,140203236540582),(1360,970660447901263577446470516742),(1361,127008761372879),(1362,972895730905194646),(1363,206716306915383),(1364,15839396015),(1365,130855843782825),(1366,1071983720075485385),(1367,140201625723056),(1368,13893198000),(1369,15436677288),(1370,927841590474686518),(1371,37782916801080429493321778),(1372,127007553093807),(1373,121510263562434),(1374,136903761125462),(1375,1071983720075223209),(1376,9335151499466705035458),(1377,15503581347),(1378,8523224525002375504008),(1379,122060556378313),(1380,999920078253891738),(1381,128656686538949),(1382,470968576149796767899684002923542193684484),(1383,274854729019061305799199555590),(1384,11363577188362316300313),(1385,208915598639157),(1386,208915598762076),(1387,103366958029716727928602697),(1388,127008761045161),(1389,309512516130751096919064748057),(1390,2089303612203088261587729672962052),(1391,3858156880637452716452745203461301552986243076),(1392,9408915955558946545750),(1393,1693419986250801177),(1394,8191327264458147291295),(1395,12544182333624451112980),(1396,120960238477345),(1397,1076469725167542416),(1398,14315015698961427202052),(1399,1711436583985127484),(1400,1099002567986733239),(1401,140203505017054),(1402,11437260579666835972118),(1403,1121517267924459668),(1404,10330573027183562006550),(1405,140204444655831),(1406,15772475590),(1407,208915598762044),(1408,1724210337328127398455371941068804),(1409,11437247068318063804438),(1410,93694961019345754533543961),(1411,206720602153048),(1412,1121530462063894712),(1413,1135020367473262716),(1414,139104597270716),(1415,9039904513996642443465),(1416,127006882062499),(1417,9408681751339450286230),(1418,12544200349672563974164),(1419,242662544862105981412541087769),(1420,9187518980838405775496),(1421,12544200349672563974212),(1422,11363464597822077575204),(1423,103366625961301253300871193),(1424,3088727),(1425,1139544860908806288),(1426,11363464596172608708628),(1427,138551887888487),(1428,11363464596172608782377),(1429,227057674862651),(1430,1139541010537422992),(1431,12618253041644019048530),(1432,210564866080828),(1433,1711436584052023349),(1434,14056914439506498437162),(1435,70730351788226115544768659),(1436,127006881947811),(1437,93701048737641097364693045),(1438,15705358435),(1439,70730351792736862132076698),(1440,116561655160916),(1441,8191322758108935610527),(1442,117661166788694),(1443,1040435979809480854),(1444,102266795630643),(1445,17114710231),(1446,16980582615),(1447,140202632208543),(1448,139104597008528),(1449,140201692618921),(1450,126458065911892),(1451,17114292399),(1452,17114521775),(1453,1396148323836420134),(1454,1396148323769196582),(1455,1053944575775555645),(1456,13758865594),(1457,312071340344536793053234263152011549192619384494931972),(1458,1076488965346123938),(1459,8818439988574923710608),(1460,873801144262352950),(1461,103366367679854926216224793),(1462,1720444882482872351),(1463,1004421478052601992),(1464,8523251547150365376681),(1465,136905573720233),(1466,126458065264724),(1467,981901272838471763),(1468,7010609527555859161245),(1469,963886876610732116),(1470,1148548761561784510),(1471,1720444883825385566),(1472,136903627710648),(1473,767592648161838580105249964054),(1474,1071983720075436227),(1475,954810955395948567),(1476,127008760520775),(1477,8781713157803979694253),(1478,11363865418738669363250),(1479,855786745484361789),(1480,8670825501939333480623),(1481,15973589168),(1482,950363987597811866),(1483,12618144953603694714950),(1484,93695846661222974798356530),(1485,17114710223),(1486,11437481256048577101871),(1487,1711436584051974173),(1488,17114521790),(1489,1067481766225600674),(1490,8781713157805590569165),(1491,8670825501939333480621),(1492,69521204585165703364550792),(1493,8228103644170304241823),(1494,116561655308372),(1495,15532428756830967447588),(1496,1040449725382860996),(1497,1121510669915046084),(1498,15839387824),(1499,14966972592),(1500,138552223965340),(1501,11437260581316170539046),(1502,11275280441),(1503,136354072313897),(1504,102265856663610),(1505,139654621102206),(1506,15385620503041577467954),(1507,117659019452502),(1508,11275280436),(1509,12544200349672429731917),(1510,1878054926186668085),(1511,756651470199521301),(1512,126455112474726),(1513,16644374580),(1514,136905573966025),(1515,139104597401820),(1516,123875410563966681466545386598760192196612),(1517,11364338356077868834869),(1518,1724932538856071223),(1519,1703885825068828578298268649308164),(1520,1076477972109123778),(1521,11437553315291949621270),(1522,3137857),(1523,38365611197765780921311502653806152128594427559940),(1524,15121652085187000624538223610226065412),(1525,1878054926790713394),(1526,1878059874593038386),(1527,77078319019720707825705013),(1528,14351949740946371952644),(1529,9039976582034362949807),(1530,109956867596340),(1531,102766073779252513605304372),(1532,128657827389637),(1533,8781713155605359280303),(1534,116559507824724),(1535,138555109474428),(1536,14905469169396917846062),(1537,4685914397519326462002),(1538,11474271178448809017366),(1539,11363577187812761837597),(1540,1896069325031907378),(1541,12618117933655130808342),(1542,1896074272699867186),(1543,128657222557782),(1544,11585406543835483824178),(1545,999920078253867035),(1546,136355146301539),(1547,11400484201054459207700),(1548,242662544862056434120058617881),(1549,109962438058024),(1550,1144020970262388862),(1551,1144014369366466619),(1552,1144031961552691283),(1553,7010591510958326538409),(1554,15704285236),(1555,38387195198408261932539974),(1556,113261375897751),(1557,10441199443482421362692),(1558,16643334151),(1559,16643334161),(1560,140202632339607),(1561,9150620958301275152491),(1562,614080526323379183558149144696),(1563,510089935508051612032952303656),(1564,14499546182396724600850),(1565,3121473),(1566,837756402579759255),(1567,113261375897652),(1569,208915598319661),(1570,6369374840931900075437192479227932),(1571,1071986469458690091),(1572,118780983586204341577580548),(1573,11584834533905645584410),(1574,1269909),(1575,8781690634857772146863),(1576,193132549993065123368197554182),(1577,1071983720075288751),(1578,130857387614403),(1579,1099007515788984483),(1580,1099002568590680211),(1581,14647093112288856678418),(1582,1053954476615459010),(1583,9187519002281500098761),(1584,7728132914075768724591176608833586),(1585,12617996333166656823363),(1586,14056689230934203318292),(1587,124808261599429),(1588,15532428756830967447572),(1590,11274887220),(1591,13423149108),(1592,616568195052279394148469628980),(1593,1040453574143393993),(1594,102761941677051505598177305),(1595,102762052371028396944760900),(1596,67103463608383188885553298),(1597,1878059875398467634),(1598,1540279456911474695),(1599,1103503968993730758),(1600,1098999269787607188),(1601,74054897792164145543757970),(1602,176480005750844),(1603,16712106185),(1604,117661368910023),(1605,1098998720098902164),(1606,187473309876274),(1607,3121467),(1608,1039908020416364322709259640882),(1609,693273021504043199033845661704),(1610,230284051237417362433620705284),(1611,188574365057080),(1612,6369414459848860486064506487029797),(1613,12765570287955625025562),(1614,1720444884026613839),(1615,13422108696),(1616,1117010361305341977),(1617,1441249191698858040),(1618,129208120262822),(1619,16711966936),(1620,11363464596172608577555),(1621,9187518980837935972488),(1622,11437233557518980341782),(1623,837761893560393765),(1624,4612172461069388365874),(1625,9039945049691890835657),(1626,1053963822665654466),(1627,229253677752355),(1628,231452701007907),(1629,8080520683831013228691),(1630,14966595740),(1631,11363640238757300838436),(1632,7890624882220976496232911356428294),(1633,1342104577746755623),(1634,230905831194677),(1635,855786745484386458),(1636,1144006672784990245),(1637,153522700824964436900500914196),(1638,12544200349122673680409),(1639,1143983580423577623),(1640,170980635459634),(1641,120960776216736),(1642,11806407133622383869997),(1643,118760746303624),(1644,1785062519713513841494781069770772),(1645,215427259018350419494434127897),(1646,12544177830023884349465),(1647,17114316895),(1648,37782326334113491792052244),(1649,102266795622451),(1650,138554371817629),(1651,1062978719844098255),(1652,851280946900861084),(1653,139104932954332),(1655,1724175665335251888982071854546948),(1657,1071983720075354287),(1658,215427259018345915894806757401),(1659,309511307094174455004498640921),(1660,1387139475112828948),(1661,16711868595),(1662,1751954682080706564),(1663,16711876787),(1664,126035128795223068785655858),(1665,1058472921193439433),(1666,8228103644170304176287),(1667,11437553313642615029798),(1668,4612231004565740650549),(1669,17114554558),(1670,12544200351321898524692),(1671,16980582584),(1672,4464494904794943995929),(1673,207264519176242),(1674,15435636788),(1675,4612231012812077891640),(1677,1720444882751512638),(1678,1062978719843696751),(1679,1693419986183954488),(1681,21103076649220552562976365720838914052),(1682,9003002020299101733012),(1683,2535519103596072269038510754144281),(1684,242662847204281874212022796308),(1685,12618144953603694714902),(1686,36573253062157757671997462),(1687,10404224882845128286229),(1688,963155738054457713162245505030),(1690,37782916629923850497703956),(1691,8670956120623252308167),(1692,1121518367436062918),(1693,1720444883825385534),(1694,93091900048575592447320089),(1695,7932955736241568268447),(1698,48934106603572),(1700,209465488687163),(1701,572025879401316411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268668,get4 s2268668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20743ba82cd054d 0x24441a48279134a 0x5b446f890f061e 0x185461f80e102ce) (w 0x248c34886410cae 0x31c04e891d145a 0x31fc1da868f0986 0x1ac24efc28309da)) (q (w 0x1bc627689df0de2 0x11744888bdd1349 0x146442b8919040a 0x3840b380dd121e) (w 0x18743208657187e 0x1a3431086f10c2e 0x248c2cf869d122a 0x130c04e891d145a))) (q (q (w 0x31fc1d883b50d1e 0x2442378c28309da 0x202c1028a11134a 0x37435b890f10ae) (w 0x185461f81a301c2 0x1a6c49086410cae 0x27448e8a2d1246 0x269634782830986)) (q (w 0x68c28c83dd1961 0x248434e89150d1e 0xf76141859f0d36 0x1b54533824705e9) (w 0x1dd450886f3055a 0x2044405846108be 0x2462156c6b71962 0xab428d851f0a26)))) (q (q (q (w 0x2444156c34904f2 0x243c42b8181040a 0x51c070816701ba 0x20e434e891510ea) (w 0x167c34d8921115a 0x27448e8a2d1246 0x1a3c14184c3018e 0xf74309867a93bf)) (q (w 0x37c054890f04f2 0x80412589110fd6 0x26944ef8c3f0406 0xa0c261809d123a) (w 0x240d442018d1e 0x28cc42b81c30332 0x1a3c26186910152 0x186463f83b10c6a))) (q (q (w 0x2474276868d0cae 0x144a0d4c283013a 0x1a3c0d483dd8a6a 0x186431983ff1076) (w 0x80434686570c3e 0x31fc1da83b10de2 0x27448e84ed0506 0x60415641a980aa)) (q (w 0x243c18788571222 0x3840b380dd02da 0x8040d48c3f028e 0x31c1da83b10de2) (w 0x184427684c318fe 0x245443a86910d1e 0x248445688390d3a 0x248c48d859f0d36))))) (q (q (q (q (w 0x27448e8283145a 0x68c1fd89188353 0x248434e89150a3e 0xa0c04e891d0d36) (w 0x1540ed80428403 0x1954378cba9055b 0x4fc41d86790d06 0x115c35885910b32)) (q (w 0x247468a891309ea 0x1540d48283013a 0x24440c383088353 0xc4417889190c2e) (w 0x1aec1c88b630c42 0xbc658d8b150d6e 0x34024d2ca930d6d 0x21d4348868d05e2))) (q (q (w 0x285c32888ad1072 0xcdc36987ad149e 0x12c43d7881d0dae 0xe9434e891508b6) (w 0x1a6c49081a915fa 0x24741418a2d1246 0xbdc43742f1813a 0x31c42898c3f030e)) (q (w 0x147c0d182011232 0x1b5c19b82f10a36 0x1a3c25887af103a 0xe94328869b1242) (w 0x245422d81a915fa 0xa0c51689230d3a 0x24546a2809d123a 0x136c46f42f18d3a)))) (q (q (q (w 0x2a14489869d122a 0x24740d486510d1a 0xb045dd42f7813a 0x207427587750d62) (w 0x2444487886b0692 0x234c61f8bf30392 0x6ac1418a2d1246 0x27448e86510bb6)) (q (w 0x1a3417889171546 0x6ec63644b18352 0x1a3c26180dd10ae 0x2bf41df85db0506) (w 0x19443468a851226 0x245c04e891d0352 0x245c27584b105e2 0x5b405642f185e2))) (q (q (w 0x144c00381430612 0x30fc03c8065030e 0x6541108a4107fe 0x19ec1c1841504a6) (w 0x1a4434786170c32 0x1a3432885db0506 0x27448e8afd0876 0x20ea0a1c0550352)) (q (w 0x15404e891d0a6a 0x30fc56187ea830f 0x61c289810d0222 0xa0c347838307fe) (w 0x20ec0d48afd0876 0x15404e891d0c66 0x2a1417b8bf68223 0x24642a9845d122e)))))) (q (q (q (q (q (w 0x30fc08587a30a32 0x1adc1298a411022 0x20ec08881a313ca 0x10ec0a186210c6a) (w 0x248434e89150d1e 0xa0c51689230d36 0x247432885db15fa 0xbc434681a9013a)) (q (w 0x5f42cc411180aa 0x50e2a9891709d6 0x24640c3c10d07b9 0x28b4491868f0286) (w 0x19e441d82f10506 0x24740d486510222 0x2c6a0a1c055013a 0x13340d1c8110f46))) (q (q (w 0x245c48986b7072a 0x30fc55183b70402 0x1a04310824d0286 0x1a7448a81110cf2) (w 0x176c57e869b1242 0x6a404e891d0ca2 0x37403c409d8d1a 0x4462f8891281bb)) (q (w 0x34ba0a1c5e51235 0x6a6286850702aa 0x5c4100c1690a25 0xbc617188de8507) (w 0x130217bc6431239 0x44c18643dd876a 0x190436a44b18d22 0x21ae3478a2a8fd7)))) (q (q (q (w 0x17624efc51f0d6d 0x59c61e4a2b8882 0x2a5e33786e89473 0x20c1e1801501c9) (w 0x61c0324b1580fe 0x8220c3c05507ea 0xffa1fcc01707f2 0x81a5b1c4410706)) (q (w 0x185c30d85b904aa 0x3400887ba840f 0x1925eec055001e 0x151602a85410a8a) (w 0x38a5d5c1711755 0x4ec51c4bf7814a 0x177c57585da8277 0x30da575c0550576))) (q (q (w 0x186261bc0550022 0x1f6231bc0550c6e 0x135c5104c3b9876 0x96c15f4a219a36) (w 0x4461a4c3d8dc6 0xb5c6544c3580aa 0x31ae11781a69883 0x15429d853700c9)) (q (w 0x3c01e85e08a6f 0x154441800d0022 0x196c1db85e08a77 0x116c6898d1e98db) (w 0xc1c0b4867498e3 0x1543e24675861a 0x19602a80648f8b 0x1124edc05513b5))))) (q (q (q (q (w 0x154021404580aa 0x27a602a89e88087 0x18e2413c055104d 0x154416463980aa) (w 0x20ce02a8832905b 0x20ea596c0551659 0x154423483b80aa 0x212e02a884a908f)) (q (w 0x15325b3c05516cd 0x154008454d80aa 0x3602a800c8023 0x217a007c055001d) (w 0x15443f485f80aa 0x227e02a889e90ff 0x26d24d5c0551355 0x15439e49b580aa))) (q (q (w 0x1e02a80068e7b 0x2d42591c0551645 0x1542124b5180aa 0x10962f28bd080ab) (w 0x341a5e8c69318e5 0x6b6165827b035a 0x2b3a10fc21f19a9 0xe72567c6d514ce)) (q (w 0x127c2cd847108ae 0x32a62a1869f094a 0x2402169c2d311d1 0x644db81b905c2) (w 0xb04236847308e2 0xb84169892a85c3 0x15142c942d388da 0x5bc0b0845705c3)))) (q (q (q (w 0x66444381f91852 0x26de26586970d26 0xc1c18781390055 0x2d1c35289b70322) (w 0xf0c169846f0d2e 0x1a4c0e385db0892 0x642f2896b1622 0x2d9c236847308e2)) (q (w 0x1a4c0e38b110bb6 0x25ac23984710032 0x245a015c46d0bca 0x6441868311117e) (w 0x9c448b49b78336 0x11b422c85a10e42 0x26dc0cc820512da 0x25cc36a881d0ed2))) (q (q (w 0x19044ed835702d2 0x1a5c34985db0bbe 0x25ac23984710032 0x11b4015892b0bca) (w 0x6ec5e349b7866e 0x25ac23984710032 0xe4a5a3c46d0bca 0x245c18882710e3e)) (q (w 0x6460cd8191060e 0x168457f86231669 0x18e42a686c68727 0xc441c989710662) (w 0x2cd623686410d1e 0x57c032845305c1 0x2cd41848bab0216 0x6440cc81e703f2))))))) (q (q (q (q (q (q (w 0x1944007896d0b42 0xf0c2f9890115b2 0x176c2ef89b70892 0x24ac35284cb168e) (w 0x1a4c2f2896b0056 0x11c400c869708b2 0xae169846d08e6 0x182c3118b5112e1)) (q (w 0x25b42d081e70d1e 0x11cc2388019040a 0x176c4b5419188da 0x1a4c0c886410c86) (w 0x65401587fb0fb6 0x11c400c820512da 0x2c8a0c8c46d08e6 0x640fc868f0a9a))) (q (q (w 0xb4e236847308e2 0x1b841ab856f001d 0x188c30586410dc6 0x6444b982d312e2) (w 0x7fc102896d0b42 0x11cc238801903ce 0xac3fd87db08da 0xd545cd800e8323)) (q (w 0xc44186830702d2 0x110c37042d395fe 0x186431989e707fe 0x1a5c34982d312da) (w 0x1ae41ab8b8e85a7 0x197c3308ae1001e 0x64237869705a6 0x293c236847308e2)))) (q (q (q (w 0xb4e0c8802b0ff6 0x2c8c419832f0a99 0x11b434782d312e2 0xb863478b5085a7) (w 0x188430c86511135 0x26de57f86b912da 0x13bc570c5f11299 0x1b5c2a8846d0b2a)) (q (w 0xc1c0b48337089a 0x26dc1888675061a 0x1a5c34982e112e2 0x28443fd8a4f08e6) (w 0x11bc0c8802b0ff2 0xae23682d312e6 0x1920c8c3e31361 0x1b8a169c331065e))) (q (q (w 0x28d448b42e18cde 0x16ec390444d8336 0x19d63b48273146a 0x150c4dbc68f0d8d) (w 0x19d43bf82fa966b 0x9543718973067a 0x6640f3820b110e 0x9cc34b84590d26)) (q (w 0x113233ac93d0626 0x9cc5a3867514aa 0x11cc238801908b2 0x168431e802b127a) (w 0x11b459a863112da 0x25aa226c46d122e 0x1a4c2f28b47153e 0x21cc49e467588da))))) (q (q (q (q (w 0x176c328896d0056 0x17944b58693168e 0x1136236844d12e2 0x19042268b2b1015) (w 0x17945a3896b0bb6 0x25cc015893d0d26 0x177a015c46d0cea 0x2952226c5db17c2)) (q (w 0x26233ac8090b3e 0xa5c0c581310826 0xa9c56989a3042e 0x1dd45278703054a) (w 0x207440d88210ed2 0xc9416182710daa 0x166c65e85908133 0xb8c16788e090e7))) (q (q (w 0x1a742798a22910f 0x2cd61978ba69657 0x31225a3c2e70085 0x2b4c10d8aa1025a) (w 0x2074203836b1346 0x86e192878b1022 0xd0c2e985a90131 0x44c1fa80648133)) (q (w 0x2b8a2e9c5130a22 0x70415d4b8f89ba 0x1b8c32f8c289737 0x19246984ba796ae) (w 0x312622d87d097c3 0x90c0c485d1036d 0x195c134867c997b 0x61e2b3818699ab)))) (q (q (q (w 0x30a2676c3530dd1 0xf0a678c66d0cde 0x16cc01c443b8876 0x2bfc4a94d018b6a) (w 0x146c6094d1392ae 0x1322609ca5705fa 0x6244fc1c9113e 0x66008800d001e)) (q (w 0xf268ac13d02fd 0x34661df83c1001a 0x1a0433c822d04d9 0x196c32e8c289a43) (w 0x5c412e800e9a5f 0x443f84d318896 0x112c12e8d33801a 0x93c33f4d4182e2))) (q (q (w 0x351612d85de9a87 0xdaa698cd311a81 0xe3c56f4d41864a 0x137426c88e495bf) (w 0x33c60708cf09a8f 0x264a6a6c3bf0079 0x20a406249938766 0x13941ee40c58942)) (q (w 0x20a633086e287bb 0xc744578c8f05f9 0x306e2f98c1a991f 0x353e1ad85710dd1) (w 0x17826a8c56b0f31 0x3fc5ec4d538772 0x123c22e896897b3 0x2b2c28b4d559636)))))) (q (q (q (q (q (w 0x166a429c46f10a6 0x34ca20ec41d0842 0x15b42b48d33801e 0x1c0623d87009aaf) (w 0x35664c1851f12e9 0xa926adc25906c1 0x16d434c499f933e 0x30ce61989869abb)) (q (w 0x357e49e845b1275 0x472540c2731501 0x5a428a4137826e 0x95430c4d6182e2) (w 0x34444714d6384ba 0x3a6b2c9451276 0x25826b3c35506ae 0x26126b4c95309b2))) (q (q (w 0x4da6b5c9590bce 0x4e451c40a7814e 0x11ec23e807c826f 0x260a6b6c5790a22) (w 0x3926b7c9890c86 0xeec01e4d718152 0x130c3568c2901be 0xbde17b891a8777)) (q (w 0x1b72657ccaf1221 0x20c1ae4d738c86 0x312e1398c4a9aeb 0xbf2077c0ef1061) (w 0x35de4a2891f04e6 0x35e626984cf1295 0x323a6bdca330991 0x2e2c1034c8f84e6)))) (q (q (q (w 0x11f4289420784ba 0x350a5c5c16900f2 0xa240564d4384ba 0x35f60b6816900f2) (w 0x35fe26e84cf11d1 0x25844b38d3b12bd 0x259422d89709b03 0x361629a80649b07)) (q (w 0x25c44908b3b1269 0x1aec56a8b5e9677 0x361e0cf892096bf 0x251a6c4c33d1285) (w 0x138c53a4d8b867a 0x25542fa89089b1b 0x251c1a489349b1f 0x26d444182be9b23))) (q (q (w 0x134c47249b5801a 0x5ac0534d9391d2 0x338e5a48ce282d7 0x365626280a510ad) (w 0x24926cbc31d0601 0x15843564d998686 0x6f46b882be9b37 0x17944c149b5936a)) (q (w 0x367608b80789ae3 0x23ca6cfc1a50331 0x25c44b2892114b2 0x368e2f28a0e9b43) (w 0x20626d2c0a50071 0x24ca0e2c9f7038a 0xce4494481984f2 0x35966b289109b4f))))) (q (q (q (q (w 0x70e34b81c3057d 0x36a64938ad7125d 0x1926d5ca071071 0x18540fd8515021a) (w 0xbf412081f283f7 0x35fc5bd41f38602 0x258c26888f08603 0xea30ac30112de)) (q (w 0x1a5c15f88830386 0x25ac58f88ec8387 0x2f7443d8d3296f7 0x36b616c89229aff) (w 0x159c28a815f0b2d 0x308661089669b5f 0x6626d8c1670a29 0x5bc6d84db3844a))) (q (q (w 0x36d619e89409b63 0xe260fcc1f1291 0x11f40e14db78152 0x36e63218db48387) (w 0xaf64418c290579 0x36e636b8db91b11 0x25326ddc33d1271 0x32866c98ca109ae)) (q (w 0x364e18c83251221 0x1aec18c8ad31221 0x6be0d78b5c9b7b 0x29a5aecd4914ad) (w 0x72415b4d498102 0x3966d880e49b7f 0x370647d85e91281 0x370e4a884d312d5)))) (q (q (q (w 0x371608c85670a29 0x261c6e3c5f3120d 0x372e102830e9b93 0x242a6e6c343125d) (w 0xd0c4984d879b0e 0x372e1458dca9b9f 0x19fa6e8ca1f1261 0x260221ec43d0896)) (q (w 0x2b5a6e9c9550bce 0x25b46b48dd588b6 0x97a6b4c96112fe 0xd0c4994dd7837a) (w 0x35a66b489529bb3 0x376e48a819f11fd 0x250a6dccdb90da5 0x16844c44ddd8c46))) (q (q (w 0x1b4c3218dd09bbf 0x133426888e49ba3 0x254c2fa89069bc3 0x37962fa890a9bc7) (w 0x10841d14de792ae 0x37ae19e8c1e9bd3 0x14626f6c325123d 0x37be23d80110232)) (q (w 0x1f26f8c22f0669 0x195c5f943f787ee 0x36126f9cd6317e7 0x358c5c84d858a62) (w 0x2da61428b689723 0x1fda6fac697061d 0x134c3f64df7857e 0x3c008800d0032)))))))) (q (q (q (q (q (q (q (w 0x30d60068c349bf3 0x331c34880070611 0x331c6c240078d22 0x1926fdc11b05ca) (w 0x144c288811307e2 0xa3465d4dfd88f6 0x209e19788269977 0x35b26ffc57913a1)) (q (w 0x14dc56443f787ee 0x37666ec898e9adb 0x145434b86130619 0x5e44d846138ba6) (w 0xc7413982fa9c03 0x1b540f38d1c9c07 0x18843bf881d05f6 0x2042b38b3e9a3b))) (q (q (w 0x381e02c893a9c0b 0x38264a086431285 0x351c47384df1295 0x146c17985109a8f) (w 0xbce3ed8a4f15aa 0x1ec256ac52f158d 0x13a42c84e0b84e2 0x4d40bf4e0d88ae)) (q (w 0x1dc691413582be 0x1d6196807482bf 0x293c19480930d75 0x24e40287030ff6) (w 0x18cc1fa8531084d 0x18bc19386b89a47 0x38460068c369c1f 0x384e045808d06dd)))) (q (q (q (w 0x38561a8834f1869 0x57a70bc7690435 0xa346fd415f868a 0x16e4145885e9bf7) (w 0x4646638d6c90bf 0x348e22a8d229adb 0x250270cc1130a31 0x310c5764e1b94ae)) (q (w 0x123c05e8b009c3b 0xa4c2494b01892e 0x24f413989169c3f 0xc4c16c83689c43) (w 0x389616986cc9c47 0x3492713c45b1251 0x18e4596813910a6 0x1a7c4198bd70d8e))) (q (q (w 0x7d418345398a72 0x38a63cf8ccc90a7 0xc22715c2730e3d 0xa2c1864e2d84aa) (w 0x37ce3468df29c5f 0x2bd2718cb2d0d8d 0x1f042964e338592 0xb6448d405380a6)) (q (w 0xb3c1a083e88a5b 0x52e0a5817a87d3 0x359c008800d0ffd 0x15d437047c186ae) (w 0x342f98c369c6b 0x38de1ac86e2986f 0x38aa71cc27905f9 0x252c4a6891308b6))))) (q (q (q (q (w 0xd4c5d38c3c9c77 0x9e43d84ba7850a 0x339e41d8ce69c7b 0x2b246928169014d) (w 0x2b2620c8518814f 0x250449783191c71 0x25c466689209a4b 0x146c1004e3992ca)) (q (w 0x146420c85128403 0x144240bc0a9102e 0x24e271fcd85030e 0x1f2720c9410bd6) (w 0x390e22484450716 0x27c2722c3391569 0xda41b582370292 0x30ae61580a093e3))) (q (q (w 0x35d2723c13900c9 0xb3c4984d758102 0x25b44e388ee9c93 0x393622284009c97) (w 0x25ba727ca351239 0x1dfc17e4c099812 0x34c05a8cca9ca3 0x144409d85189997)) (q (w 0x3400887b68277 0x259a3dbca0f001e 0x2562729c9610c86 0x248a72ac9530c86) (w 0x190c4b642f785ee 0x25409d4e5792e6 0x13ac23a8a750982 0x133426a88e69cb3)))) (q (q (q (w 0x2c5e13c8b169cb7 0x202416a833d1c2d 0x22f444288ff122a 0x2a4c70d4e179092) (w 0xe544ac4e1b9636 0x13c424d4e5d92ce 0x23ca72fc46f0a5e 0x2546bd4e399c72)) (q (w 0x398e2f389389cc3 0xb1616282db11c1 0x123a732c5e911f5 0x17d44864e67991a) (w 0x10e42cb490d92b2 0x4e409e8b3f0a2a 0x39a62f388e4967f 0x116c43d8bcd1035))) (q (q (w 0x39b61618a3c9cd7 0x9e43d887730e11 0x31a6634821a9cdf 0x86a738c2d70176) (w 0x4742894e738e42 0x320c72680610832 0x1066347800d0022 0x25b2641c9e312c1)) (q (w 0x1f7c641845b13c6 0x320e40888130e42 0x5a41f084590a31 0x338c1ae8c830e42) (w 0x33440d74c839022 0x398c4a041af84f2 0xc7c64a82fc9c9b 0xd741008b32992b)))))) (q (q (q (q (q (w 0x1984347809d1906 0x28b437086ab0c82 0x80635884eb1a16 0xa5c3b285e71c75) (w 0x167c641ce690176 0xcf47384e3b8632 0x238441e88b110f2 0xc6471d82c3126e)) (q (w 0x39d622d8e6e9c77 0x248c48788df122e 0x13d467182011c76 0x8062cf86b109d6) (w 0xbec2d280b313e1 0x124c57f8d25063e 0x1df43d8878b0a52 0x1dd470d8a17149e))) (q (q (w 0x116c4e383950ee6 0xc6419c82cd04f2 0x23b4497896b12a2 0x13ac5aa84cb0402) (w 0x2ce27c86b109ea 0x37fc1ac835b0831 0x8066858a2d0dc2 0xc642cf82731905)) (q (w 0x27c416b8e6893e3 0x36d47384c839682 0x23244af88ed130a 0x80464188551122) (w 0x1aac04e831904e6 0x320e35884eb09ea 0x23d449b83a9162d 0x2c5e610895912e6)))) (q (q (q (w 0x13d47268c830165 0x13d45aa40b38d62 0x271c52687729907 0x115c2c8851b11ce) (w 0x24a46d3827916aa 0x24ec64183190582 0x8044b34a4d92b6 0x293417386a91c2e)) (q (w 0x24a2526c93b1906 0x86c17387751606 0x9cc4b3833d1c2e 0x1aa4063809d15f6) (w 0x320c52684750986 0x22f4424893b0582 0x179c4934a4d910a 0x1ec43b989c716ab))) (q (q (w 0x338c641c45b0b3e 0xb0468583371a4b 0x2c5c19e8d249c37 0x167c1608e1b162f) (w 0x293455e84f51cd2 0x49c7344abd8166 0x16542cc851b08ae 0xd7418c8ce302c6)) (q (w 0x1b843548661013a 0x18d43384d259a16 0x1fc37886830d02 0x4fc6c2817f0102) (w 0x1bc622b85990b22 0x34943788b171cd1 0x2c5e526859f0582 0x37fc0b186610031))))) (q (q (q (q (w 0x1bc42cc8d0b0dc2 0x2af458b8b4508ae 0x347435c4abd8166 0x167459e8a2d130a) (w 0x1dcc3ba8a4f0f62 0x271c4764b178632 0xce413c845b162e 0xb0455e892f12d6)) (q (w 0x244255ec0b3149a 0x2dac3d68a1714b2 0x296626883950752 0x37fc0b1866117b9) (w 0x1bc42cc8d0b0dc2 0x296449c84f508ae 0x296649e894111c6 0x2c5e47d85f51271))) (q (q (w 0x2af46af8a591249 0x2aca52cc0b3149a 0x2cc52c82e709ea 0x80437889f0957b) (w 0xb0455e86a9013a 0x27c60598a59149a 0x27b44a8838d01e9 0x241447682730bea)) (q (w 0xc644f8896b1236 0x29645a382e7149a 0x80437840f58166 0x17d449c84f50d52) (w 0x296417380f511f6 0x5840bf40b38166 0x115c2cc8591027e 0x13ac2618e5901eb)))) (q (q (q (w 0x2ce059820188ea 0x241613c82cd1609 0x27b618c82731ce1 0x9e418e82c719b5) (w 0x130c6188d3893e3 0x2c9a526c47509d6 0x260c43386a909ea 0x1bc43584a598166)) (q (w 0x260c59386f189ea 0x2ce10080b314b2 0x80616182cd11bd 0x26fa4f6c33d13d9) (w 0x14a4dfc0bb058e 0x2e1c4ad4a59881e 0x2c167158764957b 0x2cfc31c4b6b852e))) (q (q (w 0x14cc5868ceb16c2 0x2e1e0598b3f8d36 0x1a6c5c3853317ad 0x241449440b38166) (w 0x24ba5c3c95b11ce 0x2cf43d84b7b96f6 0x292e5258ad09a3b 0x2f72692c09b03e5)) (q (w 0x17944a24e1b86b6 0x39362f289849c77 0x3966045808d06e1 0x2aa02ac23300a9) (w 0x1b7c69840ab897a 0xfe604183f8897b 0x355a36fc69d17a9 0x1a8c6504bd58ad6))))))) (q (q (q (q (q (q (w 0x34c634e8e5e9943 0x37aa526c5611499 0x16e443f4d5785de 0x2ece22b8bb290ff) (w 0x366a1eec46d07b9 0x9cc6cb4d9b89c6 0x37562668dd49b2f 0x22ea581c2711605)) (q (w 0x11ec0e148bb84e6 0x2e2e0b88b8a8387 0x309a1ddc46d0775 0x13c453443ad875a) (w 0x2a860468aa0984f 0x299204cc0330131 0x34c4cf4a65886a 0x2d8a4cfc2a701aa))) (q (q (w 0x95430f8d630836 0x178e46985e313ee 0x16c42b786e302e2 0x27de33186e10aca) (w 0x2a24370857f0bc5 0x198c71a85b1004a 0x198e13889be8bc7 0x12424dfc3251ce1)) (q (w 0x114c54a4a89817a 0xcee19d8c4a88a7 0x1c7c3b28ad111e1 0x258c189827308b6) (w 0x167c059894512de 0x237254ac0b31302 0xc4c1398ad11012 0x25c473589909bd7)))) (q (q (q (w 0xa5c0ce8bde9c6b 0x1ffa5efc2c3117e 0xb5c4704e5f801e 0x4400787ec9ce3) (w 0x121c14b47ed801a 0x340088e5e9cef 0x39e666688f49cbf 0x206c527877d1929)) (q (w 0xcf46a5887b0826 0x259c4b2831316ba 0x325613988bd1092 0x256273dc2690cf5) (w 0x115c5544e7d90f6 0x35fc3108e7d1553 0x202c40d8dd50fb2 0x1d0c38f87b10ec6))) (q (q (w 0x35fe22d82731c6a 0x2b4271acad111e9 0x6143794e7d94aa 0xc7c17d829b0e22) (w 0x1df4230845f090e 0x206c3b48721149e 0x149c294887b103a 0x25c45ae833d0626)) (q (w 0x23044b9884d1112 0x9cc27c8c951afe 0x15942b185670aa2 0x119c5ef4d7f952a) (w 0x1c8416189c708ca 0x207449487690eea 0xcf447f86dd16e6 0x22144b38e530bd2))))) (q (q (q (q (w 0x119e139895b1092 0x1b625efc4f519a5 0x206c6ea89591caa 0x116c3a187b10ec6) (w 0x18c42338bdf168a 0x4f4090831104e6 0x1b2c67582330666 0x15446bf869b0a66)) (q (w 0x3992233ca950aca 0x20443908ce305ce 0x2aa431086b11346 0xdea36cc4f5128e) (w 0x1e6c37783eb071e 0x2dfc1a386f91336 0x285c40e80730dae 0x1eb43d7827504ee))) (q (q (w 0x13346ea8c49075a 0x251c36c89390752 0x8d445a884110fa 0x4f45ef8e6280e7) (w 0x33ac36582330666 0x13e4039869b0a66 0x357c5ee89491276 0x159c2a88467127a)) (q (w 0x1ce54a85650ac6 0x26121bdc39519b9 0x257c4b589411cd6 0x2a542b2855100e6) (w 0x26604c8d0680e7 0x380c38a875914c1 0x206c527877d063e 0x352c36b85270a52)))) (q (q (q (w 0x260c11a8db516ba 0x21544648a0f130a 0x154427c8c950b3e 0x1a1c2b285630ace) (w 0x1a6c5eb8b3c871f 0x25021c7c38f0a66 0x2a54039838f0b3e 0x2c7c455890480e7)) (q (w 0x244c3d78dd4871f 0x18843028aa9103a 0x2f7c48943eb9a96 0x8cc032813d0bce) (w 0x14cc6758b0d16c2 0x154404e83eb1242 0x159c2b18c3f1236 0x2cc2b28923122a))) (q (q (w 0x1e21f5c911122e 0x339a233c3fd040a 0x39ca36cc3fb1c32 0x1be613883430586) (w 0x1b4c19b864110bd 0x73415f479b8dae 0x1b220e6c2850572 0x14f429f82d30c72)) (q (w 0xd543e0453d9646 0x1f061fe8dee8a7f 0x209e36388270d91 0x1b923c7c2850f1d) (w 0x1be2455c57b06ae 0x26613882c30132 0x2c4a104ccc70411 0x446148ab516d2)))))) (q (q (q (q (q (w 0x116c3b34a959106 0x2c4e014830e8ecf 0x333258fc27d0de5 0xec15d4c498f46) (w 0x8cc19a4c958072 0x130404a851099cf 0x28cc28c4ceb88ea 0x1cc605d87309467)) (q (w 0x23da57ac2c315e9 0x308a165c2c30596 0x2e02611c285069e 0x32d42894d7f85ce) (w 0x9c44df4cb58a32 0x130c04a8a329c33 0x1b5a519c4750982 0x315a6e8cdd11b9a))) (q (q (w 0x39dc35d4c578516 0x28f45278a7b0f62 0x9c419283430586 0x11d46bd85189cd7) (w 0x39de0708c289ce7 0x255a73fc6231239 0x17bc4894e818bea 0x19e4128826c9d07)) (q (w 0xd3c5f94e858d06 0x38b6716830c9d0f 0x78a744c5e71305 0xaf2745c269037a) (w 0xb1c4e142bd86be 0x248449a88f306bf 0x3a36490893504e2 0x3a3e01e80390991)))) (q (q (q (w 0x216444a88cd1361 0x3a46729895e9363 0x38463f685f51c21 0x27542cb8dc502fd) (w 0x209c19882d3083e 0xcd2198c533161a 0x3942338e0500c2 0x331c6fd83091b0a)) (q (w 0xa141a881cd061e 0x1f02072c11900fe 0x1e20e6c07f0102 0x73408c8dfb1b96) (w 0x9c41618ce0866b 0x1f060a6836a883f 0xafa413c3251245 0x36142e94dcb8052))) (q (q (w 0x22de13888b69d27 0x22fa713ce271255 0x198c47a4e958eca 0x1e3c46982b89d2f) (w 0x70a74cc28505ce 0x273461f40ab8156 0x397c6998ab50fca 0x1ea0e1cb0b0032)) (q (w 0xb940ff81f51bfa 0x144c09e8b9483ff 0x2e562cb813502fe 0x19e274dc24f0d01) (w 0x163c6d78e050836 0x19c40b986a90b1a 0x2dcc6fd833501ce 0x24ba2c7c1190102))))) (q (q (q (q (w 0x198c4794b5596aa 0x25c44b289211b5f 0x320e6418e689d3b 0x232448d89bf11d9) (w 0x320e64188551122 0x184664182710c21 0x222448b8e1911d1 0x1846308884d1182)) (q (w 0x221448a859f0df1 0x18444af8849117a 0x248a308cb551d3a 0x259c4b989371d2e) (w 0x386618886118c22 0x7ec22c8697061a 0x1a0c2c585131716 0x348c19b81190cf6))) (q (q (w 0x6620fdc1cd073e 0x2e2c349869708ce 0x361471f82e51b8a 0x7ec13581d903ae) (w 0x2d4435486ab0582 0x7362c781cd16e6 0xc4435582c10c21 0x361471f861308b2)) (q (w 0x2dcc5a881cd0c6a 0x7362c783370232 0x7ee22a858b1c09 0x19e4340822d1b09) (w 0x19c435481fb0b2e 0x4642c78163039a 0x65c18341cd8102 0x89c1188ce703be)))) (q (q (q (w 0x14d46c2826b176a 0xd840e18451172a 0x1145b98b51039a 0x77c0898df0832f) (w 0x95c12d830f060e 0x214a0e6c07f0106 0xc1418541fb99ce 0x1a0c12b81cd0b16)) (q (w 0x144a182c2691cf6 0x274a185c1ff1bea 0xc141858d8500aa 0x3a341a18c82860b) (w 0x2d5422d871f0eca 0x245c4f089708617 0x278448a439f92da 0xc2c4b0846792ca))) (q (q (w 0xf846b58b3d073e 0x1a5c13785110336 0x96c0e6858b03be 0x39ec34186410cae) (w 0x9a403f8083008a 0x1ec43b98d068617 0x395c1cf458f88b6 0x35ac59e858f12d6)) (q (w 0x394c233439f96aa 0xf841cf895f12c2 0x1a5c13781ab0a22 0x162c0ff830704be) (w 0x8c46c241ff8d02 0x7fc12d83db03be 0x4d4185883b19ce 0x1aac16083050226))))))))) (q (q (q (q (q (q (q (q (w 0x1145b98b510d52 0x65c134807f0106 0x184c22c8e1883ff 0x19431f81130ba6) (w 0x78c11882c11b0a 0x356c73d8b9303be 0x2d440ff83370e46 0x9a403f804516e6)) (q (w 0x36146fe4197832e 0x2b5c50086d683ff 0x2ad41a18de108b6 0x1fb472f8a0f1a66) (w 0x8c40d343058032 0x7340ef828b0617 0x161c340868304b6 0x159c2b18b510d52))) (q (q (w 0x161c354439f84d2 0xe7c391868108cf 0x159c1828269008a 0x2dcc0cb85510ac6) (w 0x8841158306832f 0x2c9c4c1430584da 0x161e1928218873f 0x2aca2c7c6231b9d)) (q (w 0x29dc35c4197832e 0x184e18886118dae 0x274e2b185671c21 0xfaa53bc1e704bd) (w 0x65e351819700e6 0x3921f5c28d14d9 0xd0c74e40e58ace 0x10ae138842a94db)))) (q (q (q (w 0x285c71c8a591b41 0x134419183210ee6 0x24844798a6d06ea 0x21844c888d5126a) (w 0x198a52cc97112ca 0x248c47a8a6d864a 0x2c9e4b38973126e 0x32ea5aac5a70c15)) (q (w 0x195c3404b8b844e 0xd82641c1db0386 0xc1a65dc7231d36 0x1a0c12b8ce519ce) (w 0x76e0ed81c30d02 0x186a0cbcc87032d 0x27cc0cb4d239076 0x18c29885d2832f))) (q (q (w 0x308e1738c228ba7 0xe8474c8bb31c21 0x3940088c29078e 0x8621e3c69b1d0e) (w 0x186459383110c82 0x18d428d8a59061a 0x38fc289833703fa 0x70c27c8119066a)) (q (w 0x3a4c31a8df30db2 0x1a3436c85d3078e 0x65c34d86910d1e 0xf1e6148e98866b) (w 0x14646c2826b1561 0x1a022e9c68f0a26 0x6e41d1826b1c86 0x165c3c785311b0a))))) (q (q (q (q (w 0x174c08d81350052 0x308c37883c708a2 0x1a6c072868f0d1a 0x39544a840e5832e) (w 0x1bc40728ab28373 0x2e4c0fd863e81cb 0x7ee13481cd0cf6 0x9ac0f282311769)) (q (w 0x2e542cc8d850d4e 0x4d40fd81c308a2 0x1a4400381190226 0x9a417c43a38d36) (w 0x4d41b08d5b0b2a 0xbe634785130232 0x77c18681191ab5 0x19ec1188ce7044e))) (q (q (w 0x361413585870c82 0x2c9c17c851b0a6a 0x1141cf83a3066e 0x1a6c19a809d0d22) (w 0x2acc07281970de2 0x308c1e340e58de2 0x159c17ccab3044f 0x2ea219ac0e50ac6)) (q (w 0x13d422b86b1168e 0xcd60728563066a 0x296459386130961 0x80c19b86211076) (w 0xe8e27c8bf31be6 0x7340fd8ce51cf5 0x736134869b0d22 0x77c73d82310c7d)))) (q (q (q (w 0x32ec6ad872308aa 0x70c13483a3039a 0x15440cb869b008a 0xcd407285670ac6) (w 0x320c0ed41cd9566 0x1ac45d482e91976 0xcd40e684f508ae 0x1a4407285630ace)) (q (w 0xbe2072c1970d36 0x14d40bf859908a2 0x146408c84eb19d6 0x15843478d39012a) (w 0x13ac519819701ca 0x130c07a80e50ac2 0x3942b0868f09d6 0x158405940e5832e))) (q (q (w 0x65c04e80e500e6 0x29b43f240738d46 0x14fc54a8b0b0032 0xd5c1aa8337187e) (w 0x3d61008e7081cb 0x1eda0cbc5e7141d 0x342c1ab83551bfe 0x321c03985650166)) (q (w 0x1a6c6ff80e4839b 0x159468580b3039a 0x177a039c073149a 0x177a059c3c30076) (w 0x28aa072c5db0892 0x2ce405941cd888a 0x96c2ec40b38786 0x35140e241db8bbe)))))) (q (q (q (q (q (w 0x94c12b85da838b 0x440078e8e83f7 0xec01e85de84b7 0xcd634d853c85f3) (w 0x4640ed83830079 0x176a1d1c5110a26 0xf1e0ed88d313b6 0x12c623d847d05f1)) (q (w 0xc3229ecac9166d 0x1845dc453f83f2 0x46c29e82e48ba7 0xcc634d83308a7b) (w 0x264449a834314b1 0x1b666a68d388c27 0x1bc635484f50785 0x1ede0fe86350c31))) (q (q (w 0x7fc34784750de1 0x194457e87b71d26 0x296410c8b268de3 0x464003833706a2) (w 0x19742c580110d52 0x15433d86830c82 0xcc427c83110456 0x146c17c81ff0db2)) (q (w 0x12c4378853d0746 0x161c593405580e6 0x27419b83510c26 0x243a10cc6990612) (w 0xcdc593858713fe 0x163430980e702e6 0xa1435586a90582 0x6ac10c869104de)))) (q (q (q (w 0x76c2ef86410232 0x1b6419884f90bb2 0x1bc429e83a30a36 0x39e02a80730962) (w 0xf1c2c58cff060d 0x1fc1338ab903ea 0x37bc1c180e682e7 0x7fc1d1805502e6)) (q (w 0x1bc4258853d05f2 0x2c44174405580e6 0x1aa427a80b30786 0x32d434784750d56) (w 0x5c561800f0232 0x1cc37880550026 0x259c73c897280ab 0x172c14987208167))) (q (q (w 0xf0469c40e78f9e 0x24dc1ba88f482e7 0x14520ffc9731246 0x8b46c28597026a) (w 0x11440e686810cf2 0x15603980550cb6 0xd8415982b50f1d 0x196c2288dfb1a42)) (q (w 0x866040808300fa 0x1b5419b83431bed 0x178432082f31036 0x28c401d87f50fe2) (w 0x86429e83c31a02 0x16d42d986950d26 0x13ac35583310b62 0x15434686a909ea))))) (q (q (q (q (w 0x112c2ec403b80e6 0x9342ed4055888e 0xff401e421984a2 0x199c101861f07d6) (w 0x826104830e84a3 0x33942338ce713ad 0x7ec10c867b0d02 0x1541e380110cba)) (q (w 0x340fd83ea8527 0xcd41e3829305f2 0x1cc01d856700aa 0xf1c128853a8527) (w 0xbce1a1893484a3 0x194457e856704a1 0x1cc01d80550526 0x2b0c2b3800e84a3))) (q (q (w 0xec039805504a2 0xa4e59886d284a3 0x82217ccac3001d 0xc3e03f8079051a) (w 0xcc6128868d190d 0x70a1bac77515e9 0xcd42da85b300f6 0xec12885610ac6)) (q (w 0x92c55c41c380e6 0x32ec0e1800d07d6 0x94434684670ac6 0x17820e1c0730076) (w 0x274c1e1865d0392 0x15842b182270662 0x1cc12885b30076 0x5c418741c38386)))) (q (q (q (w 0x16d42d881c30232 0x1cc01d82510b66 0x19b41de85d88077 0x89e1aa8a968387) (w 0x14ea128c35505c1 0x2d5c6ff83318cb2 0xec455803b00e6 0xe8e333861e866b)) (q (w 0x24ec49289cd11c5 0x2bac5b843bd9222 0x2afa1f5c1c105ce 0x2b2c288453d8cce) (w 0x11bc2978d310aca 0xa9c5148d408b0f 0x161e6ff85868b1b 0x161e2c385651459))) (q (q (w 0x1772309ce4517b9 0xc9420f466798ca 0x169c62c87c88de3 0xd64374478f8b3a) (w 0x275e1438d5c8f93 0x199a170c35905c1 0xf0a4ffc271064a 0x27fc4894a2b8b66)) (q (w 0x18451c49ff924e 0x4ee09d8401196a 0x2632518c5f10fd9 0xfda519c9870c46) (w 0x2a521fbc1cd0b6a 0xd4c142866d1ada 0x19b6113829f19da 0x2e2a0e1c5b30385))))))) (q (q (q (q (q (q (w 0x72c135867d0466 0x146421c84410bc2 0x363a0e5c07d0236 0x176c0dd84399836) (w 0x11bc29b81cb0b6a 0xb941fb41cb8a76 0x14ec0e181cb0a22 0x19b432c86e906ae)) (q (w 0x161c2378565044e 0x72e34f8b228387 0x6fc2ed8a2b0bc1 0x15e429d84390cde) (w 0x89e32c85870af6 0xf1a172caff1285 0x144c05381690d1a 0x1a340e643f788de))) (q (q (w 0x11bc28880a707ee 0xfde44386a4814f 0x14441bf80a70dc9 0x89c0e1846f0a5e) (w 0x4ec6b38b7c814f 0xf041df89e9007a 0x28bc6cd80a902ce 0x70e2ba846f1b1a)) (q (w 0x32d2113c5f112a5 0x70c0534117822e 0x19f2053c0a70bc6 0x70e13581e50462) (w 0x7962f285f112a1 0x29c2c38dd3014e 0x8c62f38952814f 0x255221cc04503bd)))) (q (q (q (w 0x8c44bf45378bce 0xfc403c811c8463 0xe0c65a411d80c2 0xbac0ee43f18882) (w 0x14ee1348dd685d7 0x14622bac90511e1 0x179429643f187e2 0x22922bcc6a50a33)) (q (w 0x99c33d458781f2 0x29c2b28ad48bc7 0x19b61d285e0814f 0x24e2374c26114ed) (w 0x345c4b248878be2 0x34224f4c96312c2 0x16c429e4a2b85b2 0x1f462d087d08a7b))) (q (q (w 0x15d218ac3150e1d 0x28be3d885758ee6 0xa9a526c2791a39 0x18a431582fd1856) (w 0x24c406877d134e 0x9e416787fb0ff2 0x25844948319154e 0x212445e89651276)) (q (w 0x1df418c8c1294b3 0xe544aa4a6d949e 0x16d40dd80e494ef 0x1bb4069805c952b) (w 0x53c444405d8e32 0x31c20a7c0350062 0xeac4d64a9784e2 0x2962558c5d5054a))))) (q (q (q (q (w 0x1ec252cc93b1b4e 0x34c6564abf88b2 0x1c4457686f300ba 0x2a5e1648a9680bb) (w 0x3412d4ac38b42 0x5a41f883d684b7 0x2a7a1ebc47502da 0x4c0714a9f8376)) (q (w 0x2c9e3b184b49593 0x24a455e8c05170d 0x100255ec95b1276 0x32d463c800d023a) (w 0xe0c1e1411d801a 0x2cde3308e369663 0xfa22bdc57b169d 0x16a42d5805d00de))) (q (q (w 0xfa622d84cf18e2 0x1b822d5c66f0dc1 0xa92337c5650cc2 0x1e62541c7b11506) (w 0x27547024b4f8aca 0xa0c0b48d610d1e 0xa0e2b286e50a66 0x19bc5a78a5b1b45)) (q (w 0x2d3c6b842838506 0x3c3f742838506 0x1b923f7c011001a 0xa8c6964b7d86a6) (w 0x116c4d68ab10756 0x18ac38842a3899e 0x149c38843ab8c52 0xeac40686b7064e)))) (q (q (q (w 0x2d3c6d143ab80ee 0x18ae6ff866f1156 0x24ba4d6c30114b1 0x15943704a598bca) (w 0x293652689409563 0x29342d382a318f5 0x297463e8e130756 0x1f544d387370e06)) (q (w 0x1fe44028a17149e 0xb3c55387fb1002 0xcdc52c84cf08b6 0x13e44d68ab10c82) (w 0x159437280a70d66 0xeae2b28a6c8547 0x1f563fd89c511d1 0x1f5463d84590755))) (q (q (w 0x25ac49582790672 0x29c151895b127a 0x31c41398c3e8547 0x1e3c34b82bb0582) (w 0x3c00c8419023a 0x397c00888831852 0xa8c2bd86e117ba 0x29c3378565169e)) (q (w 0x2442151c2830c56 0x25fa15dc8e3116e 0x1b8429383e90cb2 0x269c39b8a57063e) (w 0x1fec3fc8a4f0efa 0x392419c8aa70126 0x233444a88590aca 0x9e40538961099e)))))) (q (q (q (q (q (w 0x1fbc4a1857b1262 0x18ac33782a312da 0xf5c12d42838506 0x159414184751742) (w 0x15d2141cdff0cde 0x261c5a7898118f6 0x29c4b1896f08b6 0x25142bd893304f2)) (q (w 0xa0c3378c351156 0xa8c1eb8ba08547 0xa0c3378565186a 0x5240918c508507) (w 0xa0e6ff82828547 0x19ea1d5c279110d 0xa0a1ebc635104a 0x1ca141c565145a))) (q (q (w 0xa0c05385650f32 0xa0e53b8962814f 0xfa640e86fd1a3d 0x10664a288bb123d) (w 0x1c242b2c7750435 0x49a2bac2d70686 0x15ee16b83250a3e 0x29d2315c4310925)) (q (w 0x1d944d38b03018e 0xec4a4831315a2 0x24dc13888f512ce 0x147c20f466f9246) (w 0x25f45348991064a 0xb9c49b88f50176 0x25ca3c7c92312ce 0x252418986630cde)))) (q (q (q (w 0x248c49b896711ea 0xb9c3c7803b183e 0x1e3e45b88f48cdf 0x1fc23eac66f0d61) (w 0x164a3f8c47108e6 0x116c4b448019576 0x2c84605482588ba 0xdac1318e0090b3)) (q (w 0x734200489586d2 0x16c41f548ab8706 0x1a4434683ea919b 0x29361928c68935b) (w 0x295e376832315d9 0x1b24363832f1095 0x13041da8e7694bb 0x147c0598bd50986))) (q (q (w 0x308c534868f1322 0xec4be89671446 0xa744a48cc909ea 0x2b4405d893704e6) (w 0x1e8c16b8967116e 0x136c24940b38ed2 0x17c44c74a6d8176 0x542a5839c9563)) (q (w 0x38e5fb80e3093e 0x1b5229fc28b0a7d 0x38a2a5c0591b32 0x11b426284c102de) (w 0xd0c1ba881c81c7 0x5041844b03943e 0xc9469a4141998e 0x15b427584c29643))))) (q (q (q (q (w 0x2e2e10c8ab8969f 0x24b25bbc82516ed 0x11547424b938686 0x2ece1ca8956972b) (w 0x25a25dcca9b0926 0x188c4bb4bd5905e 0x21dc4c84c0592f6 0x304e449893490ef)) (q (w 0x3662172c2e5128d 0x256a60fcc1f1aae 0x1c8a5bbcb77104a 0x1c8e186830702d2) (w 0x24c2611c5a11c95 0x29c5bb4c2b8b42 0x287c4954c219842 0x23942fa88dc98a3))) (q (q (w 0x31960e385da98b3 0x322a18ac3170629 0x19143044c6989e2 0xac24f464587ca) (w 0x166409f817e98f3 0x2045b78c838b22 0x13441c74ba99752 0x35f42da8198995b)) (q (w 0xbec14b81e7015e 0x28d418982730336 0xabc3be8a7b066e 0x30ec45142af8566) (w 0x76c0b784c48567 0x1a343478c3b80aa 0x13b41dc8a4318fe 0x12fc0b781da89db)))) (q (q (q (w 0x31fe0a2854e897f 0x347a537c4e914dd 0x1544581485990b2 0x339611581de9993) (w 0x119623285ad0f61 0x16b602f81fd0c6d 0x30fa31bcac10c2d 0x37e2560c6a505b2)) (q (w 0x3401e803719ae 0x177a673c00f0022 0xf42658ce7070a 0x220c0078c290022) (w 0x329c0e24385801a 0x3401e83850fe6 0x65c265800f0022 0xf401b8cd6838b))) (q (q (w 0x132c0078011001a 0x127a0e2c1c50fda 0x215a1c2c69f0a86 0x9c452647f388da) (w 0xaf242bc3430586 0x3c0068c95050a 0x150c5eb4c958022 0x169c5eb87ee994f)) (q (w 0x64093871f0a36 0x219c5688b4d0eca 0x117456d83130fea 0x6c4638a0f0f76) (w 0x340538331174e 0xb5c0e28011001e 0x335a673cc3f0fca 0x1fb63f68ceb89ea)))))))) (q (q (q (q (q (q (q (w 0xf401b8ceb1c21 0x1ffc6738c9505ce 0x32560078011001a 0x3252273c4e70fe5) (w 0x117438f47f3941a 0x1f9452586dc992b 0x30fc08e83130aa2 0x184c320869304f2)) (q (w 0x178457e85df0f76 0x29c039803b1a66 0x1fcc55a803d1106 0x3c008800d0ffe) (w 0x1f943cf8c74823b 0x167461f82710e3e 0x3401e88830bbe 0x2ad40e2800f0022))) (q (q (w 0x231c0cb845d0fe6 0x343ff8395023a 0x399a08ec011001e 0xcc40cb46138a3e) (w 0xcc61388574832f 0x1ed43c2802d187e 0x2ad4008800f001a 0x292e0cb8d330fe6)) (q (w 0x154c1c78b510f75 0x1fd429c88c708c6 0x44007800d1496 0x1a743f98ab5038a) (w 0x1f940cb8d33023a 0x4408e84e70032 0xdc3f6800d001e 0x3c008800d007a)))) (q (q (q (w 0x34ac2a9881e823b 0x139e1398674832f 0x1fba33ac7630965 0xf44418a8f0b42) (w 0x1f960078011001a 0x1fdc3f6cb69057d 0x30d40e28b068fe7 0x2e6c6d147f5823a)) (q (w 0x1fdc3fa82bd16d2 0x30a4008800f001a 0xaf608e8c350d9e 0x1a923fac22103bd) (w 0xb3c08e8c35038a 0xaf608e8c35057a 0xf444187eb0bc1 0x28440078011001a))) (q (q (w 0xd0c01ec2bd0ff2 0x19ec1888ca2903f 0x1b52525c5330d9a 0x283c61f8a470ba2) (w 0x269c5088343103e 0x18da40fc2bd0ff2 0x154412d86930d1e 0x231c68d86d70032)) (q (w 0x18c461f82d91496 0xf45078d3b0fde 0x1fe4508811d186a 0x4415e88050e06) (w 0xcf43f687ba807b 0xf231bc7f7066e 0x220c00686370fd6 0x28446148011001e))))) (q (q (q (q (w 0xf640f82bd0ff2 0x18de3ad81790475 0xcf41a187f30f75 0xb6410d47bb866e) (w 0xf45858c3f0fd7 0x47461a82bd0dfa 0x3401687850f6a 0x220c3dd8011001e)) (q (w 0x44007800d1852 0x1f942cf8a0e807b 0x1fec61f801b0f62 0x44007800d1582) (w 0xaf608e8c35038a 0x34cc05388c708c6 0xcdc5d047bb807a 0xf469987bb0032))) (q (q (w 0x231c22e82bc8033 0xaf601e8d33014e 0x30d465484ef1461 0x18e4596813d023a) (w 0x1a7c0e586c716c2 0x3415e87ff1066 0x15320e5c011001e 0x20cc63581cb19ca)) (q (w 0xaf43ff80371106 0xde0078011001a 0x1c440ce846b0f61 0x24c2918295151a) (w 0x85c51583251346 0x1e1401682d90036 0x1fec53d8a4f0f6a 0x2b0461f88050e06)))) (q (q (q (w 0x3c00680371616 0x47461a81c50022 0xf469980a7118e 0x13bc66b400d8032) (w 0x30d40068c36801f 0x18a435b400d823a 0x32b449340118a4e 0x24e44a688e51296)) (q (w 0x6e1ca88e48033 0x1b92016c08306c1 0xde6ba86e30896 0x19fc1c4845107fd) (w 0x245a01ec61b0f8a 0x2024481411d9806 0x1b2c2a489aa838b 0xaf61ad800c8397))) (q (q (w 0x1a921c4c26b0d05 0x1c1c495454d89ae 0x15bc3344629926e 0x1b5a3c2c00d0cd3) (w 0x21e2124c6d30492 0x1ed601880330552 0x1eee2a987cd1a35 0x1f1668d8a011a55)) (q (w 0x2a0a3e6c45d1961 0x9e449547e58c82 0x115c5a947ed927a 0x2634149898e8fdf) (w 0x24bc48288ec8fe7 0x162c33c47f79282 0x23bc4fb88ec8fff 0x2f6240fc5a10b3e)))))) (q (q (q (q (q (w 0x63c1bc840b042a 0xbf417d85070d7a 0x63e3bf87b91022 0x129210ac5b11949) (w 0xbd21bcc49d0d1e 0x177a205cb9d0c8e 0x12760e0868d13b6 0xa5c35280f106d5)) (q (w 0x23cc3b486fd0e06 0x9cc189881d1042 0x26444a382d90daa 0xcdc24e835b06a2) (w 0x24844d6898d0c82 0x264450a8ae2893b 0x25ea252c98d09ae 0x362c3fe80070aa6))) (q (q (w 0x19644c884a515c6 0x59c0b7897109ae 0x26b44c6864101c2 0x23cc0e082bf1242) (w 0xafc6978691093a 0x1e34881c1093a 0x165c2ca845709ed 0x197432d800c893b)) (q (w 0x258c28f8978894b 0x220e0e082148ffb 0x2d8c258818716c5 0x17c44ac41878b62) (w 0x263c34084570963 0x151418049ab8ca2 0x5f42cc859b0e7a 0xc06265883b0cee)))) (q (q (q (w 0x19e420a818715f9 0x16c418081878c2e 0x16c40c343018ca2 0x333c15441878ca2) (w 0x165a154c9371246 0x17744b9851b0e7a 0x19dc0be89230552 0x269c0c386211076)) (q (w 0x2a9c3fd87f9149e 0xb3c0d583011322 0xb4a0c3c98f126e 0x19e43668a41082a) (w 0x18c442586190c2e 0x19442d881bb030e 0x220c4d5826904d6 0x18cc22a8678830f))) (q (q (w 0x259c2a2859a8553 0xc063528d1f0996 0x176a20ac51b0d6d 0x61e32885b1030e) (w 0x4fc20a8a510601 0x153447a43019322 0x5d44138370882b 0x177402a85968bbb)) (q (w 0xc0420a88050e06 0x19e431086311322 0x34551845112e6 0xb3c1548065030e) (w 0x26ac130826b04d2 0x24dc32885b1131e 0x6ac10a41879106 0x105628f8d548603))))) (q (q (q (q (w 0x1ee03e807b0019 0x284468d882f0969 0x1e403d407d8e6e 0x1ee23187ba80f3) (w 0x1e22eec1711685 0x255223dc47d08f6 0x351c478896309b6 0x1cf60b085928c67)) (q (w 0x25bc47884d512a9 0x12fc26047bb9942 0x30ec2604827898a 0x276e2d983bf1357) (w 0x283e1d9839907a9 0x6960d287f51b3d 0x38ba2d4c5a917d5 0x2a4c54d47f5840a))) (q (q (w 0xd7a525c9df1463 0x30c03c435f84e2 0x15fe2bf800c8187 0x29461ab83550019) (w 0xc34183816906c1 0x213e1a7884e956b 0x272a560cc4d0611 0x5c400649cb864a)) (q (w 0x1b843718b57160f 0x11e423b80789617 0x10ae2158a1e88f3 0x186430f841b07fd) (w 0x206c52789a28837 0x9e46688bba8c3f 0x20bc50c892c9687 0xb6040802c905f)))) (q (q (q (w 0x2da60b18161057d 0xa7413b832319dd 0x2eee67c82990016 0x325f5c69f16a1) (w 0x2dca32ac6550cae 0x16d422646578d3a 0x26b45b9444d802e 0x2ac64ac8ab11853)) (q (w 0x7042d985df0766 0x264443b880c986b 0xf44185867c986f 0x341348e8b03ba) (w 0x7760e085e118da 0x1140e181a703c1 0x178406f81dd0876 0x2bac6978d010b6a))) (q (q (w 0x7045b88b9b02da 0x259c27289a08387 0x38ac231845d12e6 0xc4c4be82970eca) (w 0x2bc4a48cb504e6 0x35f41a8816902e2 0x9a422b8ab883bb 0x2ac463681dd001a)) (q (w 0x16840e086930b6a 0xb0449188831316 0x77661a8c1d0386 0x9cc1608abf055d) (w 0x259c0cc87f083c3 0x28d471a81e70336 0x1c7c3bf876505f6 0xc4c13984590e42))))))) (q (q (q (q (q (w 0x2bc0cc8d7c855f 0x28d414b81e70336 0x1c7c3bf876505f6 0xc4c13983370e42) (w 0x2f64206860889cb 0x11a42818505086e 0xfc44be440d97d2 0x7ac0f6840d07e3)) (q (w 0x1dec17e82fb03de 0x21943b587650fbe 0x262c2d088d91142 0x1a7c003440d874a) (w 0xf3c40a80c515fe 0x6943c1804507a6 0x6640f3820b05f6 0x2bc4b38d7d015a))) (q (q (w 0x28d414b8e350336 0x78415784e5081a 0x5a44a482730626 0xf1c3208b67097a) (w 0x177c2ed80e515b2 0x70419b82b503ba 0x248c441898b0b42 0x70c173898f0582)) (q (w 0x263a003cc35183a 0x2c9c3a140c5986e 0x116423183f082d3 0x5bc4b984d71a5a) (w 0xe9425280e102ce 0x31c4c785df0bb6 0x34b20d2cc1d057e 0xf4c1e784a11842)))) (q (q (q (w 0x9a458a81a703be 0x1a340638209198e 0x2a405285b50d26 0x263c06f897309ae) (w 0x36c69785e1074a 0xb9c47a81a51a02 0xafc44181c30582 0x70461a8c1d000e)) (q (w 0x118c29c897c814b 0xc4c06281691842 0xe94052894904e6 0x25cc69784d70bc2) (w 0x69468080df01b6 0x23d400382bf018e 0x70c16082e7131e 0x168461a8c1d1246))) (q (q (w 0x1e44181c11316 0x296223816f0019 0x2a61e1843b1515 0x1e02062c28d00f1) (w 0x15c400641a58f26 0x1e4c3f041c38ade 0xc0c0d2850c83bb 0x6e00d88e6834b)) (q (w 0x2c67c8a570539 0xabe3118906851b 0xe3a15ac44b104d 0x162c341438f8aa6) (w 0x1aa42a380650456 0x1a6c36386c9028a 0x243c59488f8828b 0xf3e1a48d728787))))) (q (q (w 0x248a01cc0db0071 0x1b8206dc94904e6 0x20b21e9c6e302e2 0xfc60a2863d0c62) (w 0xaee49282bb1275 0x20a4206c1c30dc9 0x70c2338b52886f 0x11a41ed86e088d3)) (w 0x1e94633879688d3 0x4f423444bd8946 0xfc40a286390d96 0x4698d36))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,1144041311227420798),(4,136903694672041),(5,1387139475112747028),(6,13825851550),(7,117111478861960),(8,1711436585058869325),(12,529902417262117732079463186504),(13,116561654882328),(18,140203505017022),(19,4612100382032457539620),(20,14362566807),(21,117112149319766),(22,139651869827254),(27,140201625600182),(28,873798943896756375),(29,1144051209248342203),(30,4827797864400075862003039216156828),(32,145140367032329),(33,1376393),(34,1638537),(41,307037240588836579333829165060),(42,127008761438415),(43,11437526295343385591830),(44,210015244632123),(45,122060556337185),(46,140706207402770414577313733230421839910680591713272024777334243332),(50,13691617436),(56,14942214005766452543494),(57,136904634491092),(58,1711436583582212125),(59,208915598581789),(60,13020446866),(61,4685882870672667492414),(62,8377174963176078972715021942439998),(66,110514207752328),(67,210015244574767),(71,945889557857503962288917987359),(72,11363757330148522106900),(73,1697925783156621341),(74,126457461932231),(76,51510161012201296523880265518810185732),(78,16712114228),(80,1270064574820999191),(82,122608902586519),(83,2089179),(84,963880284776317104),(85,67405695067792645098496158),(89,8539523391940764817452158882848793),(95,10182836931263069331474),(96,10182981046451145187346),(97,959373384130732181),(98,106665178718370),(107,10256632915856673923090),(108,10256777031044749778962),(109,139650460008499),(110,968380583385489559),(113,5132053809752971201351160971174070),(114,127008761307302),(115,127243427452557489923858453),(117,15532721510050549112852),(119,153937533927429),(122,12214280245),(125,1369127825113989160),(136,13422764084),(139,579423041849166354041235824787),(142,64682217263780178495438898),(147,227807264501303328064137478169),(151,841895944026646574139248672797),(154,1319067),(155,103916332343447),(157,579423041849166354041236045975),(160,9298014799895098245269),(161,15436030004),(162,16980582636),(165,1297054836503805975),(166,210015244001311),(167,1540348726211158023),(174,130869688371029469389119510),(175,517250301749771223843806740208948506312708),(180,29621929599373639917387798),(181,122608030015637),(185,9187519002281500098767),(189,1297054836638056472),(191,10805821596),(195,9372063011360159899774),(197,11363464596172608692259),(198,15436415028),(199,314292731177193859994764824924717227140171976188936196),(200,145655974592827369775372087065332959723524),(203,4685968440714922221590),(209,14056833363716747206724),(210,1866207013408813317691601699815450),(211,11544076450),(212,7018411948854286449054533474811925),(214,1396185707164540963),(215,3800470677031586553897),(219,10847144907794660253730),(220,9371999958214516793416),(225,17114587310),(226,11364176226488867577909),(229,139104597401788),(230,127008761307339),(231,127008760520743),(237,1040455772562571422),(238,2974043),(240,567629373417764058625741401782277995192373),(242,15436677241),(249,6369414459848786694579663816376346),(253,127008761045163),(255,11438125357665233125438),(256,466999),(259,8707921659766834151599),(260,70729171052474814881349786),(264,1342130966160039973),(265,1103512766093451455),(266,15772475558),(267,96725429042773705840017453),(268,127008761061551),(269,8518926508084899576100688876322820),(271,1441211808303480877),(273,1400997),(275,128656283213930),(280,128658297127018),(285,96725281459813916304801824),(292,210015244501039),(296,140203236221103),(301,8191322758109472342174),(306,1369121227842879528),(310,97318457409704),(321,1117009269243183173),(326,419240505051333842832675678643351265001476),(327,129208120033446),(329,4686036005155095937084),(336,97318457401512),(337,23575750731573682906464262),(340,15973834957),(342,12416589961),(343,1053934680170930216),(344,215427259202817860231529644057),(345,4612172439626495483952),(346,591805162583427259031927537862),(349,11364149214792882028602),(350,1148531167496429742),(354,100059383767081),(357,11274756151),(361,139101912670395),(368,140203236188335),(370,14020660531780699783226),(373,9150404812460485034148),(376,8120639540),(377,1135007170179334207),(378,14610172612439680614406),(379,1144042963648503860),(380,127007418769566),(384,15772475431),(386,7010605019008362463400),(389,15906152610),(391,70729318639943150436868250),(394,14499483149046451929092),(397,11363613216609780801565),(399,114859537981652103437107245),(408,2576175530969749446080843514691588),(410,136903896236219),(413,1414162722144378906),(421,115463853326510728799469615),(422,115463853326510728799469599),(431,11363577185613537116185),(433,1441184320042999840),(442,1896049531674861590),(443,569483248557709473859642834972),(444,990910679573102740),(445,12544177830024219893785),(447,13624737989),(448,124808798503109),(450,1139529467276443796),(451,981900731069595851),(452,129756332138665),(455,314464276287901637862501048345),(457,563010433741979690),(462,112163609419970),(463,138553901777020),(464,116561924366530),(465,8671010170415783207082),(467,11363577186163293044765),(469,900822188176105523),(470,4685936913868196036687),(471,441397847418904617),(477,549710667370027351063374610590),(478,64079931448095725771743290),(481,93094003481807003234779186),(482,1396148323836420118),(483,1040455772562514078),(485,1764780107389483911016690844114966),(487,115457101728133599696740407),(489,17114710175),(491,130857656139949),(493,1076490617969410208),(494,999917329072120009),(500,1724945183575547960),(501,9187519004478375608489),(504,16980582621),(507,206720400826456),(508,932356736383549611),(515,11806479191216153337904),(517,539058779363744066309375856710890431840262),(518,17114316974),(522,841865121066997047756220702788),(523,73752592536779443454697672),(524,74960263567918360152178708),(525,71939757254718455763452074),(526,118761014730912),(527,4612100382582146244628),(529,1040449724912943158),(530,15436415097),(533,4685914399168258302005),(536,210470662604424519479910858758),(539,2089150),(540,900816693840101540),(541,963885232645791938),(542,129757339050160),(543,76169337240740646033260698),(550,1040449175089889443),(553,139101979877552),(562,1878059874324602930),(563,136905574047953),(564,140204713124009),(565,14647124667723489001476),(572,14430134434),(573,14698569890),(582,762599174861357561160967536676),(590,9150584980637855940768),(594,16040911006),(600,139651399532665),(605,1121530462063976647),(606,40546261347273999903469746041914835092),(607,8523413698179575169175),(611,1878060973500547109),(627,463915845555757097),(630,136904701567177),(652,15436030009),(661,230284051237417362433687814148),(662,126451958202425),(667,136352864600167),(669,8781505963632006348969),(670,129208119845033),(671,846779545894019226),(674,14832804012),(677,1720477324451766382),(678,1693419986183716889),(690,6308143861286867499890438486147076),(698,21104029949704187462406865011511181316),(700,206723622051928),(701,37782289562238477230555161),(703,1148540514956066990),(705,314464276287901637862232571929),(707,84628054252200187905843208),(708,7748194932568920649095976520384518),(710,309503750237832158852378001430),(711,8633895951455629451327),(724,1878057675569782834),(725,140203236507823),(726,9335124487216131694765),(745,16913113277),(750,968389381894693023),(753,130857722831021),(770,1720477320760508468),(775,1630363545428901930),(776,4686036004055584063548),(777,309514631861629412056656019506),(778,136353804877913),(783,210564866211893),(788,115461787683056913834795062),(789,462798642244637798881258491452544629473286),(793,136353670561881),(795,960738186764885778271916236825),(796,16980484252),(802,109411771653785653128945743),(810,16040943774),(811,136903493345449),(817,26297272802366881110859801),(819,309517654212945820042580606996),(820,17114685647),(821,140203504623791),(822,130857387212871),(823,76775976996971740111642750),(826,15827729801992118878230),(837,237501088940082),(854,999917878962200774),(863,139104597410005),(876,75264155666690048808730770),(879,16711852233),(884,8781505959233354866731),(885,38388006868658304236109877),(886,14351864145614343290884),(887,14499438098204019703812),(888,563000534647611412),(889,14647012050793696116740),(890,14794586003383372529668),(891,14794631044877875544068),(892,2576175534295291583223646478450692),(893,229256563884124),(894,3449209),(895,3800452668132514504777),(896,1058467972988494019),(897,3547457),(898,227057674731575),(899,1720444884026613847),(900,11437553330685045260313),(901,9777116656828877504516),(902,13909259411126936551492),(903,14499483139698522718212),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,233103042428978),(908,14351918195407746891782),(909,1071983720075174051),(910,1040453574143418569),(911,227055728476210),(912,231453774987314),(913,76775607935975732257636522),(914,1873567271357235262),(915,3252501),(917,3186967),(918,28317832031714857941190544562782150670487830790150),(920,14623232097116294079490277806277050376),(922,3449113),(923,3383639),(924,2793753),(925,3186971),(926,8191345279406278172823),(929,235302065684530),(933,38387453497865138430525490),(934,3186983),(935,3252519),(936,3481897),(937,314470019054511214022663528498),(938,3219755),(939,3285291),(943,1825538196356770724629394328084501),(945,3514711),(947,28413151358217949832331284),(948,3449141),(951,3547445),(952,71939609207815877536702489),(954,3449143),(956,3547447),(957,3383611),(958,3416379),(961,3547451),(962,140203504550046),(967,93096659623816177224441909),(968,3383643),(969,3514715),(970,3858156880637391879129872562009310750438457350),(972,17114652894),(973,14094370921041806483550),(974,3416411),(976,14647174186978827886626),(977,3449173),(978,130305551278274),(979,8523395679381676802206),(981,14228742341),(983,3449175),(984,229254751731762),(986,1396215943801511943),(987,1071985919098577069),(989,136353804779609),(991,2580789),(992,115464222261395501860978719),(994,4685882870672667426838),(995,819721658540924933),(996,1148548761762848943),(998,37782916801080430097506354),(999,3449189),(1000,32342234058941789287006258),(1002,9372067504513151737982),(1004,208915598770235),(1005,3416427),(1007,3481963),(1009,3187055),(1010,8458532397366665131814897666416690),(1012,8781713157805590405283),(1013,8518926508087076318922984367636484),(1014,963872587053187123),(1015,140201222856873),(1017,628949711433734454281432170556),(1018,1058449279075770522),(1019,11438017255881013248087),(1022,9150566961835326505053),(1023,130857723207897),(1024,67103352936929245156360352),(1027,1071985919098699949),(1028,169328750534697),(1030,4612231013361833705528),(1031,11363757331797856657449),(1035,70730351788228314701947027),(1036,1116992771199557683),(1039,17113571352),(1042,119861129420883),(1043,69823804983961882663174342),(1045,15237582610421116452943),(1047,539796867939254269538783125557),(1049,16980287676),(1051,16980582601),(1053,15906726044),(1055,1693419986049638456),(1057,130857387475139),(1059,71939757254703061325463722),(1061,16980353196),(1063,8670811988391068295322),(1065,7010609527555859275949),(1067,314474550939730096870578503684),(1068,4464535452037144838166),(1069,29621708112329671178600470),(1071,1071985916682657955),(1073,1099007515990450354),(1075,1148554810620690556),(1076,12618072894360322195535),(1077,1103503969195040922),(1079,1720477324451766366),(1081,120960776274076),(1083,1144052859521712237),(1085,210015244501051),(1087,1071985916481134748),(1089,129208119910569),(1091,109963646017594),(1093,139649252049017),(1095,1071983718196175017),(1097,1053942376752324662),(1098,29230902579136943336392081341416150767514767376388),(1099,103366625961301252495564825),(1101,126458199482454),(1103,571995401465880107155968999574),(1105,11806479189566885912624),(1107,1396185707164639270),(1109,8634116682268498550983),(1111,1711436585125765173),(1113,38386863039906499629850649),(1115,11363577188362450542617),(1117,4612172439626495467540),(1119,1387141674270367780),(1121,103367843446410118131081241),(1123,981897980142665818),(1125,1387177408398270500),(1126,9187537021625664159913),(1127,11437553315291949621286),(1129,113262516822174),(1131,9150409311109021220904),(1133,1103481972586381366),(1154,1396163717200535577),(1158,139651399876734),(1225,8523301092793580413097),(1226,8523413693780588945577),(1227,1040455772025462947),(1228,3121461),(1229,14462598659850004201478),(1230,1582191371073917402547305542893572),(1231,421967250557172199599835668075929242042372),(1233,208915598770229),(1234,187475122028636),(1235,3383607),(1236,13909390001220465631254),(1237,8523413694331284504774),(1238,1121531012893302953),(1239,8228103641420921094303),(1240,579387977797812130688010534940),(1241,1062978718233223331),(1242,529900603504439915668638515355),(1243,139104060408019),(1244,29622040284343330935291924),(1245,17114685630),(1246,1099007517198532786),(1247,21104029944754542925449669512970420228),(1248,1139541563380875466),(1249,93090424309049696622772249),(1250,206716306890777),(1251,93694961032856553415655449),(1252,3481957),(1253,93091900179181632049414169),(1254,38388006850642804201660441),(1255,11363464596172608782371),(1256,17114579151),(1257,1004423126850060456),(1258,139104597156043),(1259,1099005316765769891),(1260,9335043397681277264042),(1261,1040450275608510659),(1262,37726237701609613682603340368872850858710633857028),(1263,1711436585126027349),(1264,563010433742094389),(1265,1630371791967707210),(1266,129208120066218),(1267,1071985917487964323),(1268,623996741834678803559212351544),(1269,14130485216627453763609),(1270,2576175530365434110226118603751428),(1271,11363757331797856657444),(1272,309511307094174456653900324889),(1273,16712106199),(1274,116554340130821),(1275,17114685671),(1276,8781690634857973399710),(1277,1531273906991308805),(1278,1040455773166575782),(1279,495231026451117033356609912852),(1280,3137879),(1281,1544804498559189054),(1282,1040449725718405270),(1283,1387139475112869893),(1284,11400367093718708535338),(1285,11584834533905645584426),(1286,2040021),(1287,8523368656685273522371),(1288,3383679),(1289,3137913),(1290,207266465562686),(1291,3416405),(1292,4686036004052966744086),(1293,2793781),(1294,3514709),(1295,210015244501047),(1296,38387859294705713016143897),(1297,1121530462130856105),(1298,36573252940546272940818452),(1299,36573400640615597048528916),(1300,2629943),(1301,563016480049528885),(1302,17114685662),(1303,614054530876090751923796762674),(1304,14056981984153784983572),(1305,1135043461243666541),(1306,1387175209643450404),(1307,140202162692246),(1308,102265051635863),(1309,122060220735648),(1310,8438017250203577189429330403844146),(1311,16711876819),(1312,102266125508775),(1313,136905573982409),(1314,16711868629),(1315,1396149973036736550),(1316,16711876821),(1317,4612172457220829257748),(1318,21104029887807487729592752175069577220),(1319,3416445),(1320,140201558532283),(1321,17114652862),(1322,169881123831858),(1324,126456051998774),(1325,2089167),(1326,139104597409979),(1327,7748648061243099940566988172492855),(1328,1342132618984276011),(1329,3219739),(1330,234990830374753901008364076009824521238251360695222278),(1331,210015244378174),(1332,16980582616),(1333,1720444883556851791),(1334,102761830983071316656431129),(1335,1040453574143320214),(1336,3514649),(1337,3416421),(1338,120411020517526),(1339,1117002666804420677),(1340,999917328870744214),(1341,3416373),(1342,13909268418326325510214),(1343,139102651064468),(1344,11585118262331840045082),(1345,8458532399486712534718189014540338),(1346,1071983720075550921),(1347,140203236507855),(1348,102762089264516544363667485),(1350,11363685296194319745077),(1351,1148547113099509926),(1352,1071983720075288745),(1353,3121493),(1354,127007485927587),(1355,4464553466435654311989),(1356,169882935853116),(1357,12544348970109601751060),(1358,128651249950725),(1359,1148544913740472483),(1360,118488824206697214043758598),(1361,127008761372879),(1362,972895730905194646),(1363,206716306915383),(1364,15839338671),(1365,130855843782825),(1366,1071983720075485385),(1367,140201625723056),(1369,15436677288),(1370,76773726363573865208463530),(1371,37782916801080429493321778),(1372,127007553093807),(1373,121510263562434),(1374,529902416745590831939368665158),(1376,855787295844221077),(1377,4464593998832300646453),(1378,8523224525002375504008),(1379,122060556378313),(1380,100066498166935),(1381,128656686538949),(1382,470968576149796767899684002923542193684484),(1383,7748194937405214223364851924860934),(1384,11363577188362316300313),(1385,208915598639157),(1386,122060489269449),(1387,103366958029716727928602697),(1388,127008761045161),(1389,309512516130751096919064748057),(1390,2089303612203088261587729672962052),(1391,31606021166182012653198222890172974050588663791620),(1392,117661166936150),(1393,1693419986250801177),(1394,8191327264458147291295),(1395,12544182333624451112980),(1396,120960238477345),(1398,14315015698961427202052),(1399,1711436583985127484),(1400,1099002567986733239),(1401,140203505017054),(1402,1396149973036736534),(1403,1121517267924459668),(1404,10330573027183562006550),(1405,140204444655831),(1406,15772475590),(1407,208915598762044),(1408,3791251922284464986053451287997968896386711556),(1409,572008833413980182),(1410,1391666166430654517),(1411,122609372487854),(1412,1121530462063894712),(1413,140203706138811),(1414,139104597270716),(1415,9039904513996642443465),(1416,127006882062499),(1417,7896062250293172453527),(1418,963880284776161431),(1419,109963646402618),(1420,9187518980838405775496),(1421,12544200349672563974212),(1422,11363464597822077575204),(1423,119988322814695694584037380),(1424,4612172437977026674708),(1425,139104597278907),(1426,11363464596172608708628),(1429,1121513418693992617),(1430,139104127262869),(1431,12618253041644019048530),(1432,963883583579685063),(1433,1711436584052023349),(1434,9335110951675620638893),(1435,17114259631),(1436,127006881947811),(1437,11438116350465978368062),(1438,15705358435),(1439,9335174026262008783034),(1440,116561655160916),(1441,29621708125842119395303462),(1442,117661166788694),(1443,136901614297225),(1444,102266795630643),(1445,17114710231),(1446,16980582615),(1447,1121514518809403542),(1448,16980541627),(1449,140201692618921),(1450,13355938164705535516714),(1451,17114292399),(1452,17114521775),(1453,1396148323836420134),(1454,572025878461775931),(1455,1711496513744511068),(1456,13758865594),(1457,119860459299015),(1458,1076488965346123938),(1460,824256599485063327),(1461,242661032893111665791353634836),(1462,1720444882482872351),(1463,1004421478052601992),(1464,8523251547150365376681),(1465,136905573720233),(1466,126458065264724),(1467,119861130461267),(1468,7010609527555859161245),(1469,846820508001854123969818067026),(1470,140202632241335),(1471,1720444883825385566),(1472,136903627710648),(1473,767592648161838580105249964054),(1474,1071983720075436227),(1475,11437945212580626333755),(1476,127008760520775),(1477,127008761315503),(1478,11363865418738669363250),(1479,1693419986049474585),(1480,71335294344894647226482863),(1481,981884782848458815),(1482,129756130803880),(1483,12618144953603694714950),(1484,93695846661222974798356530),(1485,8523224525002509721750),(1486,11437481256048577101871),(1487,1711436584051974173),(1488,17114521790),(1489,1067481766225600674),(1490,8781713157805590569165),(1491,1148531167227994270),(1492,8486475169087610232968),(1493,1004406083547447455),(1494,116561655308372),(1495,15532428756830967447588),(1496,1040449725382860996),(1497,1135017065582338117),(1498,15839387824),(1499,14966972592),(1500,841875396419801814003538870292),(1501,51177002013388223837156702477665484804),(1502,11275280441),(1503,136354072313897),(1504,102265856663610),(1505,139654621102206),(1506,15385620503041577467954),(1507,117659019452502),(1508,11275280436),(1509,12544200349672429731917),(1510,1878054926186668085),(1511,756651470199521301),(1512,1040456323392266441),(1513,16644374580),(1514,981902378725490711),(1515,139104597401820),(1516,15121510078609214046209153087049875460),(1517,11364338356077868834869),(1518,927843789497942074),(1519,136903963254944),(1520,117572721930475793989894150),(1521,11437553315291949621270),(1522,3137857),(1523,38365611197765780921311502653806152128594427559940),(1525,16980287675),(1526,1878059874593038386),(1527,77078319019720707825705013),(1528,14351949740946371952644),(1529,1103511114074251439),(1530,109956867596340),(1531,100066162565269),(1532,128657827389637),(1533,8781713155605359280303),(1534,116559507824724),(1535,138555109474428),(1536,14905469169396917846062),(1537,4685914397519326462002),(1538,1135035763588440154),(1539,11363577187812761837597),(1540,127248593063336578107744306),(1541,12618117933655130808342),(1542,1896074272699867186),(1543,128657222557782),(1544,11585406543835483824178),(1545,1135035761172521014),(1546,136355146301539),(1547,11400484201054459207700),(1548,242662544862056434120058617881),(1549,13423149177),(1551,139650460467263),(1552,117661972283475),(1553,767593554413035580243594108978),(1554,15704285236),(1555,16980582613),(1556,136904701305001),(1557,128655075074102),(1558,16643334151),(1559,16643334161),(1560,140202632339607),(1561,9150639029325103300719),(1564,14499546182396724600850),(1566,77076621914775524683792534),(1568,1387141674135920659),(1569,208915598319661),(1570,6369374840931900075437192479227932),(1571,1071986469458690091),(1572,15532572889063621042201),(1573,1414164371814653978),(1574,1269909),(1575,8781690634857772146863),(1576,14094276342698436444246),(1577,1071983720075288751),(1578,130857387614403),(1579,1099007515789058211),(1580,13423149080),(1581,14647093112288856678418),(1582,1053954476615459010),(1583,9187519002281500098761),(1584,7728132914075768724591176608833586),(1585,12617996333166656823363),(1586,1071983720075288739),(1588,1121530462332428436),(1590,127007486189734),(1591,13423149108),(1592,4464553466435654320178),(1593,1040453574143393993),(1595,102762052371028396944760900),(1596,73752592536779439293276246),(1597,1878059875398467634),(1598,1540279456911474695),(1599,9298154428528259072189),(1600,1098999269787607188),(1601,122060287901854),(1602,176480005750844),(1603,16712106185),(1604,117661368910023),(1605,1098998720098902164),(1606,187473309876274),(1607,4612172441275964235802),(1608,1039908020416364322709259640882),(1609,693273021504043199033845661704),(1610,1860040528281378866),(1611,188574365057080),(1612,6369414459848860486064506487029797),(1613,12765570287955625025562),(1614,1720444884026613839),(1615,13422108696),(1619,139104597401813),(1621,9187518980837935972488),(1623,102265856147493),(1625,9039945049691890835657),(1627,229253677752355),(1628,231452701007907),(1629,1144028667380678814),(1630,1324119316228276263),(1631,11363640238757300838436),(1632,7890624882220976496232911356428294),(1633,1342104577746755623),(1634,230905831194677),(1635,855786745484386458),(1636,1004372539583406102),(1637,1764780104064937907077560326832147),(1638,12544200349122673680409),(1640,170980635459634),(1641,120960776216736),(1642,1062978718635778217),(1644,1785062519713513841494781069770772),(1645,215427259018350419494434127897),(1646,12544177830023884349465),(1647,17114316895),(1648,37782326334113491792052244),(1649,12483739699),(1652,851280946900861084),(1653,136902688161928),(1655,1724175665335251888982071854546948),(1656,9408915964910835785879),(1657,1071983720075354287),(1658,215427259018345915894806757401),(1659,309511307094174455004498640921),(1660,1387139475112828948),(1661,16711868595),(1662,1751954682080706564),(1665,1058472921193439433),(1666,8228103644170304176287),(1667,11437553313642615029798),(1670,12544200351321898524692),(1671,16980582584),(1672,4464494904794943995929),(1673,14020660531781639405628),(1674,12684894366),(1676,8523364145386782736542),(1677,1720444882751512638),(1678,1878129702909657138),(1679,1693419986183954488),(1680,130855843774632),(1681,1071985917487825052),(1682,52178243255081260601996605983754985491),(1683,2535519103596072269038510754144281),(1684,242662847204281874212022796308),(1685,12618144953603694714902),(1686,36573253062157757671997462),(1690,37782916629923850497703956),(1691,8670956120623252308167),(1693,1720444883825385534),(1694,93091900048575592447320089),(1695,7932955736241568268447),(1696,11806479191216153337888),(1697,129756332286127),(1700,113811936993429),(1701,572025879401316411),(1702,1040449724778561682),(1703,140203705950367),(1704,17114652887),(1705,1071983719337238694),(1706,102766738411480520912969796),(1708,9298194960917522522197),(1710,1099005316765728931),(1711,963886880972759098),(1713,1062978719843868847),(1714,9150539925939548536882),(1716,6937163509908387632136418250014814),(1717,139653413404798),(1719,9298212981914779746415),(1720,138553901154425),(1722,113812272791734),(1723,94909827262544455701856282),(1724,954873080286224471),(1725,8191322758108935536795),(1727,1121514518205620393),(1728,115461787773155301506318398),(1729,1135024768069632083),(1730,14832853164),(1731,138549740404773),(1732,1053944575909773375),(1733,1135009369202589759),(1736,9297996782744386895935),(1737,12483272765),(1738,65289927305006456960729237),(1739,11585118260682169860122),(1742,986394981894971547),(1744,102767992790143506276089924),(1746,106663500767381),(1748,6937153597319948578877451872649270),(1749,169328549183493),(1750,139646433435705),(1751,623959259710356020936250417205),(1752,990912328102043799),(1753,68311282479222263150575779),(1754,1035930177400258623),(1755,106663500800151),(1756,14094366441083222614110),(1757,900822188578897983),(1758,208919692550236),(1759,8523251547150365376687),(1760,126456320819258),(1761,8486466154185934815321),(1763,128654135730282),(1764,136355146694762),(1765,7896062248094149165211),(1766,1035927978377003071),(1768,14094366441082954178654),(1770,12618036868861838139465),(1772,1144050657008746559),(1773,116559507521573),(1774,1053944575775580218),(1775,138554169589859),(1777,128656283598954),(1778,138549740404809),(1779,138551888248956),(1780,121510263587013),(1781,1387201049911582773),(1782,136347831435325),(1783,67103463590368790980288686),(1785,1103511666849964207),(1793,11585118262331840045098),(1795,14094267337698205089876),(1796,8634112156673470488634),(1797,1878054926186635317),(1798,122060556394697),(1799,25502392365),(1801,175926021652497),(1802,9150512907099087233144),(1803,7822176161817625788475),(1805,77076621919280773914279994),(1806,960756323050346804231322861572),(1807,841825826218405933860268695589),(1808,117660227125299),(1809,11806461176817845182512),(1810,1139540462862434491),(1811,963886880704323638),(1812,15200531495736849113113),(1813,1860040527677186101),(1814,846779546229661850),(1816,1139544860908822677),(1817,11437526295343385714710),(1819,140203705950383),(1820,12544920994890564730972),(1821,136351924936762),(1822,1878054926186668087),(1824,1035937877941231674),(1827,112162871017627),(1829,767593554413067105440985702450),(1830,139653412798585),(1831,11364248258245455994916),(1832,15495544278082228994074),(1835,9371999949412451016790),(1836,175925887434769),(1837,116554205945929),(1838,1144030867007455301),(1840,569519521387309357603501818011),(1841,109963645870138),(1842,102265856516154),(1843,29622077177831479294066738),(1845,4381532852078945090857401995157557),(1846,8438017250203577189429330336718898),(1847,38387010726461174886883353),(1849,8191340775256492654774),(1850,38387010726462824154325017),(1851,968387181864665239),(1854,29621818896379103754469401),(1855,128651249950772),(1856,138551887888425),(1857,109958075416617),(1858,129756332130472),(1860,138553901154377),(1861,828762948495548552),(1864,9371999958215322099796),(1866,1855516035516899364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13962e58b1d17e9 0x16844778ad112c1 0x308c38f4505984a 0x32f2286cce3134e) (w 0x15443a5840b0e9e 0x19dc1b385970116 0x6ac0a8843904c2 0x7445a182a71c96)) (q (w 0xbf434587790f16 0x102e390877f05f6 0x102c4878ad111c1 0x2e1c0a784e50336) (w 0x1de43b189c903fe 0x141434587430e2e 0x307c67186210576 0x1c7c2868c2a8817))) (q (q (w 0x321c278840b0eca 0x338c09e831109d6 0x1aa426586ab0582 0x2dcc2348c1f0c62) (w 0x1a6c1f886cb1646 0x32205c1450c72 0x119c234c4a51556 0x2cfc2b380730ac6)) (q (w 0x18c427584f116ee 0x1aa41f88b23028a 0x1e2205c40b0d36 0x346c48b40ad815a) (w 0x143619e893e89cb 0x2e2c28b85b30801 0x274c23385630156 0x18c459f856700e6)))) (q (q (q (w 0x1b2c09c8b230c76 0x102c0a2863907e2 0x23da055c69b184e 0x237447f89010562) (w 0x9cc47b42b18bea 0xac42fa853991f6 0x119c1278ab88563 0x2cfc03980ab13a6)) (q (w 0x5141748b230c62 0x1a6c20583f10d56 0x2c146f540ab984e 0xac4489894b1272) (w 0x2ac5bb82c10b42 0x18c46138b231bc6 0x1b2c188840b028a 0x13ac34d86ab07e2))) (q (q (w 0xaf2055c69b0d52 0x296c21b8145966e 0x20403f86708563 0x1a6c64380aa857b) (w 0x150c71883848157 0x139c48a43f19066 0x102e49d88ff12be 0xf6112822b0079)) (q (w 0x38c0b78bf70941 0x2d0a071c4c1098a 0xe54536474f8672 0x9cc3a1478191ba) (w 0x6461f281908f2f 0x1f8627582e90d61 0x323f8c1bb13f9 0x12ec59c482993a2))))) (q (q (q (q (w 0x107a25dc4790d1e 0x274220fc3250176 0x13ac51f482d8afa 0xb5c16f88f690cb) (w 0x1a5c34983ea9343 0x274e5188ad28d2f 0x16ac51fc3570019 0x1122d5c6e5150e)) (q (w 0x26b43574a5789ea 0x20408b4a5b85ce 0x39ca08bc47d002a 0x15dc08b447d839a) (w 0x346402a847c822f 0x1560098117001a 0x24d208bc173102d 0x251c6c189711cde))) (q (q (w 0x13d43ea447d9bbe 0x75c3404817814e 0x11f44794a6d8bb6 0x293c28d8dbc88fb) (w 0x159c23e881b0b22 0x29b432084a50a96 0x1aa4358868d135a 0x29c01d84f508ae)) (q (w 0x205e055881700e6 0x1da44b68c911279 0x2ec56889cd1642 0x116c0734a8b864a) (w 0x29342d08623072a 0x23bc47288e90436 0x293643688a51062 0x2ec54588931641)))) (q (q (q (w 0x3d667180f5149a 0x239c2bac5751251 0x212445e888512b6 0x3d6671847d01ea) (w 0x39744b989f1126d 0x3d44a488f51322 0x39d448740f5983e 0x244446f8c25122e)) (q (w 0x245207ac0f51246 0x259c4ad88e70aea 0x212445e888512ca 0x69a07acce301ea) (w 0x2b1422681a78452 0x8a617381c11956 0x2ac40b804501ea 0x3d603980a70076))) (q (q (w 0x69e65581a71589 0x26b458489d7008a 0x13ac358447d85ce 0x13ac413457581ea) (w 0x1a3402a8aa31a9a 0x1564f9847500e6 0x11d423e81bb037e 0x1b6240bc07301ea)) (q (w 0x13ac2b08a75022e 0x130a08bc47500e6 0x29c01d86a70276 0xbe42bb89f308ea) (w 0x78c08b8017152a 0x11440b807301ea 0x16d467d8198822f 0x82c40b807301ea)))))) (q (q (q (q (q (w 0x9a4053803b04d6 0x15408b857503b2 0x11d423e811704d2 0x129201dc07301ea) (w 0xec62f8d530aee 0x1cc07a8475102e 0x29d40b9813a8077 0x156347856113b6)) (q (w 0x243a07ac3431245 0x45e10088e105ae 0x178209dc2e7034d 0x283401d4199894a) (w 0x66e0cd8caa834f 0x2eba0ecc171078d 0xa520f1c21b064a 0x1c7c74a420b9532))) (q (q (w 0x193a1e3c271033e 0x1842037c06d00de 0x159452345758956 0x1a9e2748aa48acb) (w 0x1b66006866513f1 0x347a062c28b0189 0xa2e267845b0e1a 0x1c3622d84cf1055)) (q (w 0x116c2678a7d1a3d 0x2ef46c9880c902f 0x224e6ac895e904f 0x1e16335835b0f09) (w 0x12cc56b80cf11c9 0x243a259cb7b1b52 0xbcc4c840f581ea 0x13442a9867485e7)))) (q (q (q (w 0x23cc4b88777019e 0x25ec49a89651676 0x147c47f467596ee 0x2bbc47949d79206) (w 0x47a4f8c8e711d6 0x5408f40138026 0x25e04b8078802b 0x1e208fc28900f1)) (q (w 0x46c03c428988e6 0x37e06f80788237 0x1e208ac11500f1 0x43c03c41098212) (w 0x43e143811e80f3 0x43a08fc4710511 0xa1442742899326 0x11ce2a18ac688e3))) (q (q (w 0x365223bc47713b5 0x454187484f88f2 0x264e05387d4861f 0x272a322c5a70c89) (w 0x9c466549cb85ae 0x12ce25384b293b7 0x15922c6c2710b19 0x301c53245658586)) (q (w 0x225616f8894949b 0x42601c81090159 0x2b424d5c4e91355 0x7645794a658ed2) (w 0x10ea012c0251aea 0x2d4c2d985e108ae 0x15ac0e181d911a6 0x1964529803707a6))))) (q (q (q (q (w 0x2bec4f940378f32 0x2444671857a83b3 0x1aa4278893b11c6 0x251c14f80a7127e) (w 0x29f60ec893d0156 0x19ae3c2866b0819 0x2a2e13b80b50531 0x252254ac5e51281)) (q (w 0x1e8c6624a99814e 0x251c04e88e3199a 0x2a9634e893b0d36 0x16445c5816517b9) (w 0x13d422b8bdf076e 0x1a340218b1719d6 0x24fc03989ad0a36 0x24ec34d89470a3e))) (q (q (w 0x2a9655289250d3a 0x1b841ad865f17b9 0x249459b81c30dca 0x2ac61a286d49557) (w 0x244255fc34716d9 0x2a9471d4ac585b2 0x285c677849295d7 0x1fec13b82750522)) (q (w 0x357c2678d1f18e2 0xc8c4a3869f1276 0x22d443e8d930642 0xa4648884a71082) (w 0x24e449f855115a9 0x284426987070da6 0xb94311880b101a 0x250c4a4869f128e)))) (q (q (q (w 0x24fc299849c8647 0x1a8440b85510aa6 0x2da414883231276 0x2f7432083a50b42) (w 0x2a442ef894301ca 0x2f040e0888315b2 0x2b1425386910d1a 0x2a944a28aab1292)) (q (w 0xa465758941124a 0x2bb40af8be10da9 0x1ada191c0770022 0x293c293828b0822) (w 0x289a208cd1f0ff6 0x1c6205cc5290172 0xafa21ac435047a 0xd72513c1c10512))) (q (q (w 0x26ec3468d6307a6 0x2aae329863117ae 0x10dc1e981f706b9 0x194c318868d0c32) (w 0x7de1588aab1096 0x151c0fb803d0395 0x194c55585491096 0xf605386310562)) (q (w 0x70c5438e1b0dc9 0xdc5e041f785c2 0x2ac4a28e4103ee 0xd740b1859883ef) (w 0x2d6427482b108ae 0xb860fb856b1742 0x24ec4a085a7152d 0xac449284730f32))))))) (q (q (q (q (q (q (w 0x2d4c5e043d39222 0x251422b83d30386 0x250c0fb82e1127a 0x17c44a241f78156) (w 0x1c7c3cf849085c3 0xf4e4888ce30176 0xf4c28f80ab128d 0xa7c4a0845d0b3e)) (q (w 0x1cc49f893b11c6 0x364c534894687a7 0x338c38f87650576 0x167c14f83d30996) (w 0x250449d893f08ba 0x35fc73243d380e6 0x24e41e989251282 0x24ec268893d09b6))) (q (q (w 0x2ec07543d391c6 0x147c6de89111022 0x24ec47180ab128e 0x3ae1e98073127e) (w 0xf4e34e8a231b81 0x3aa21bca4501d5 0x13cc73143d387a6 0xf4e4a080eb07a6)) (q (w 0x21f447183311221 0x251c4a48841116a 0x249421b893d0156 0x29f449243d387a6) (w 0xf4e1e980eb0d3a 0x37041e98b2b1cc5 0x1592075c94101d6 0x210445a887d183e)))) (q (q (q (w 0x12e21e9c949124a 0x26fc4714437818e 0x22d443e8c1f19c6 0x29c4a489111082) (w 0x1302279c51f127e 0x288e1dc84750ac2 0x24443b48caf1395 0xa7c5528c8694fb)) (q (w 0x24fc511893d09e6 0x13d453489470a3e 0x66c4e544f381d6 0x2444075876914fa) (w 0x20ac3cf837a94fb 0x204410d8e0f02be 0x29c4a483bd14fa 0x21f428f8527127e))) (q (q (w 0x116c23f8841116a 0xb5c0228939099a 0x25221bdc8e31222 0x2c340fb893f0b06) (w 0x33c1e583110396 0x2c5c173892519c6 0xdec4a3869b0d56 0x133422d891105ae)) (q (w 0x7de47184f31272 0x3ac06f80e105f1 0xb0c1ba821a86f7 0x31c1bd8925183e) (w 0x24fc2b08a7502e6 0x21944a489470a3e 0x13ac0ec8b4d08ee 0x22d443e81f7127a))))) (q (q (q (q (w 0x5ce48880eb1082 0x7de249873901ed 0x24ea1bac2891199 0x1c720b9c173141a) (w 0x66c15d437b8aa2 0x1dbc58b8d931396 0x244449e8ccd0f52 0x3ac471804509d6)) (q (w 0x251c506893b02e6 0x1bc20cdc4f50156 0x2ec055894702e6 0x5ce506893b1222) (w 0xb9c49e84ed162d 0x1ac40b98925154a 0x238c0cd80eb0d52 0x5ce022813a81d7))) (q (q (w 0x66e1f58375050e 0x2032148c2911279 0x287c54c42bb89ae 0x1c8423184a9127e) (w 0x284445f8aa70b76 0x204440587690dfa 0x2d8a1bac0eb128a 0x29041e98063014e)) (q (w 0x194430b86190356 0x250c310821515fa 0x364c1ba8aff1346 0x1a7c4a3891119c6) (w 0x152a1bac29f0d1a 0xa7c4a48c1f0fca 0x940758945059e 0x1a3454b85a11286)))) (q (q (q (w 0x1fec14f8ce31222 0x347c3fc89a71422 0x251416783751276 0x24f41ba8d5f01d6) (w 0x170424640258522 0x1a3c34689aa8523 0x9601283758772 0xee434782b51965)) (q (w 0x38ea15ac68d150a 0x96012894101d6 0x1b5a1dec32515dd 0x346a1e5c559068e) (w 0xd0c3f543d39426 0x8541eb8a4087d7 0xb82246c6510d1a 0x96012893901d6))) (q (q (w 0xb8627183c10981 0x1b9a279c44f0cf1 0x188c47745838386 0x242c16f88f28b83) (w 0xabc16f85c08dcf 0x188c4a942df8dce 0x1ce631189608dcf 0x23a3f2c62312d9)) (q (w 0x18bc4d8408f8aba 0x265c23c48418c46 0x315406f487d8d26 0x188c4bf4997894a) (w 0x29f62f886e69357 0x3a2c44783d10cf9 0x5b400684a5049e 0x31b41448b711736)))))) (q (q (q (q (q (w 0x115c33e416d8382 0x31b400684a504d2 0x78417243d18382 0xafc3fd8351149e) (w 0x16cc3f280390a9a 0x2a446a9859d0b6a 0x170416082890382 0x39fc19282e71466)) (q (w 0x1acc31083d102da 0x21040638af883c3 0xcdc1a2855b144e 0x284453886d50da6) (w 0x28ac3fc88030826 0x170416084d70a9a 0x5b41738a331cfe 0x190431083d1028e))) (q (q (w 0x78432c86b310ee 0xafc34985dc82db 0x1f9407089950772 0x70414483d102da) (w 0x13a4262416d8c42 0x7861dc8b1108f2 0x2c440f080e1132d 0x3c1c041e18772)) (q (w 0xf6433e826d00c6 0x7240068043089e 0x188425285d90bc2 0x36c4602438182da) (w 0xe3414581970a36 0x28cc30a87390f56 0x1f94675800f010a 0x19643598877018e)))) (q (q (q (w 0xe402188430c82 0x5b416f8b110702 0x322a007c1e10d66 0x36dc6d2828b90d6) (w 0x14bc2c9816105f2 0x118c39c8c0509de 0x154422b86b308b6 0x34b43fc8737096e)) (q (w 0xe0606384d70a9a 0xf461ef8abb0b21 0x13d422b8a0d014a 0x10c1c08a331552) (w 0xe941db83b30b82 0x5b416f8621001e 0x3e0f087e50d66 0x115c27a8a0d07a1))) (q (q (w 0xcdc50a854c8703 0x19642eb8877057e 0x1acc0b682df0c82 0x19e400781e10fca) (w 0x18841c08a33001f 0x10c2e0810f0d66 0x3a1c0c45702da 0xe82007c4570c42)) (q (w 0x341ef8165083a 0x28cc55484f5141a 0x1acc22b8381001e 0x10c2e0810f0c42) (w 0x17cc519400f82da 0x3e00786e68703 0x21021e8c5f3055d 0x156c049836904c6))))) (q (q (q (q (w 0x1acc172887b067a 0x201438187f91422 0x293c5af84130d6a 0x19646a742638ff6) (w 0xb7c157826310ee 0x7843f286b302da 0x284c3834263828e 0x33ac1c042e58a9a)) (q (w 0x5b402186b3055e 0x98a007c6e7001e 0x15440428acb1bde 0x30143fc8a110da6) (w 0xb7c172854d0086 0x19042d981db02da 0x28cc0f087e50cba 0xecc421865910ee))) (q (q (w 0x33aa042c5c10d66 0xecc04281db8086 0x3e373816d001e 0x1b9c1db816d03b5) (w 0xf44519400f801e 0x1acc373816d001e 0x2162fa82ae801f 0x1acc00785f11465)) (q (w 0x3c614808482db 0x7042f0400f82da 0x15a42b6800c810b 0x76e28f876682db) (w 0x6da131c4df0b81 0x6de576874d0bee 0x11d40db8c730dcd 0x1f94602805704f6)))) (q (q (q (w 0x2afc2ac8159069a 0x173454e862d1082 0x15442c78a67059e 0x2a9c3fc89a7143e) (w 0x6de359800f1826 0x33c3f28a6f14f9 0x15c1b780c702f6 0x6dc0368247047a)) (q (w 0x1fe440289a70e06 0x163c36a82cf154e 0x3c6098a1f0aa2 0x2a7438787470d66) (w 0x2f4454241b78c5a 0x1f9426b85c0848f 0x154413186e7048e 0x19043598c13143e))) (q (q (w 0x98e007858f0daa 0x6dc4028703043d 0x304c1678263154e 0x6de007858f0d66) (w 0x6dc03380691081 0x3c2c7862d14ce 0x12940b08800836f 0x115c1238a6f0e3a)) (q (w 0x12945fd800c84c7 0xee45d882630ada 0x1c72131c45708ee 0x1f9439c82630ad2) (w 0x1704131c54d138a 0x2a9c26585f10dce 0x18840db881d0dfa 0x3c3598c13059e)))))))) (q (q (q (q (q (q (q (w 0x132c3108262836f 0x24c2f886e7154e 0x1acc60982cf036e 0x6de2e0800f0b1e) (w 0x11444518b0b1bb9 0x188433d867904c2 0xabe0e186e084c7 0xb3c13142df96ae)) (q (w 0xbf427f8a8284c7 0x1dd4527877d16be 0xb3c131878b0f12 0x304c13c80a7180a) (w 0xb7c6ee8319001e 0x1acc0db88770cb2 0x196416f8ddd0672 0x3c60981b710ee))) (q (q (w 0x86415741b78d66 0xb0409342198d1a 0xc7410c86ab0b82 0x338c3f280eb0a3e) (w 0x76416f87391cfe 0x29c602800f141a 0x6dc51986210cf6 0x15460241278d66)) (q (w 0x1f9456d89f309d6 0x304c33184db058e 0x283439c82ef001e 0x6dc5198e7f063a) (w 0x115c37385c10d66 0x304c09388770692 0x1acc3108679001e 0x1dbc2df89c280ab)))) (q (q (q (w 0x2a6c3cf87a90e3e 0x170426d82c70176 0x1b9c602827108ba 0x115c39c83351cfe) (w 0x19e40078c13141a 0x28cc02a80eb0c42 0x170202ac6b3036e 0x1b5473f832513d6)) (q (w 0x196443b86410686 0x1acc0078c1300aa 0x49e40d870680ab 0x22da0dbc5c90929) (w 0x26aa10cc27114aa 0x14945cf426380aa 0xd2622b868285cb 0x98a1c0c545158d))) (q (q (w 0x15f42bf43b78bca 0xf662f3826287a3 0x18422a842110e5 0x10861a387c0883b) (w 0xf72227c56d15c9 0x98433f43dd8ad2 0x39fc05d89d2898b 0x11fc0398c050a3e)) (q (w 0x1acc1db8a3300aa 0x15f61568ba88ab7 0x115c27a86830d62 0xf6436f86e68aff) (w 0x1ce435983b71466 0x33aa2adc55b0b1f 0x19e45a386710892 0x188422b8aa90d62))))) (q (q (q (q (w 0x1acc1db8a3300aa 0x156c26583d90dce 0x39ac04e45d78d9e 0x13443f28a430d1e) (w 0xf643738055167a 0x156c26583b71466 0x163c35985d71826 0x13440ec87e480ab)) (q (w 0x15443b86df0e72 0x1acc1db8a330ab6 0x1562e083d90dce 0x37a1dbca3f0dc9) (w 0x9440e1455b8b66 0x27435442518b56 0x1af418e89168b1f 0xe546aa87a31022))) (q (q (w 0x2534265851f07b2 0x256c053896909ea 0x94407584eb09e2 0x16ae5ab840c87b3) (w 0x253452985e712d5 0x12ca2e0c4eb09ea 0x17343a1876319be 0x24a456d890e8baf)) (q (w 0x177649a88e1125a 0x30842658ce30bad 0x23722ebc5a70d9e 0x14e448188ff0af6) (w 0x1ad617388f71216 0x275c47b8e2b1c51 0x2ac48588ff11ba 0x1b7c745840c8dbf)))) (q (q (q (w 0x13c461080a70d6a 0x13d402286cf09d6 0x103605580eb0b82 0x308435584e70139) (w 0x3ac36784eb09e2 0x13c427a85d7081a 0x139e2e085a709d6 0x1ad64a5857b11c9)) (q (w 0x1b7e47580bb12b9 0x1b7c2f786b512ad 0x38ac1898765052e 0x139c1608e8304e6) (w 0x29c2d385d7081a 0x13ac2788c2109ea 0x2ac07585c10d9e 0x257c2bd88ec881b))) (q (q (w 0x68c35e44e79306 0x26ec18c8263072a 0x224c4af89511306 0x170407580a70156) (w 0x294c26584f109ea 0x13d45298231081a 0xe945c141a39376 0x8c634581690ef2)) (q (w 0xb1446f82d1121d 0xa145898c3c84c7 0x68e2d581a2858b 0xd5c168c1c31051) (w 0x38f21aac1a306aa 0x1b3c27584f11842 0x10363d6835501d6 0x257c50b8cdd1235)))))) (q (q (q (q (q (w 0x28b42a884b28af7 0x15ec59e87ad0967 0x224c1ca82791cce 0x25444af88ed125e) (w 0x3ac3678c21014e 0x2414493457b8156 0x16ae3b985e711ca 0x34722e0ce3d124d)) (q (w 0x308413c840d0966 0x15ec2d5859f0d9e 0x13c427a835501d6 0x1052206c4cb09d6) (w 0x24a44968935072a 0x16ac50b85c1081a 0x29c055857b0b3e 0x13c461084f50996))) (q (q (w 0x13ac1aa80eb0d9e 0x10561898662881b 0x10341ac835b05a1 0x7bc56f42d18346) (w 0x124c27e850103d6 0x287462582fb0922 0x1d943b6877b0f22 0x388405d831315a2)) (q (w 0x222442688c1122e 0x25ac27a8b44881b 0x1412168c4eb05a2 0x1dcc6128a7b0626) (w 0x308406789c70462 0x12ce67183370d9e 0x245c61280cf0461 0x2fbc33189708463)))) (q (q (q (w 0x198c1ec44fd866e 0xd7411884fd0626 0x13c461084cb157a 0x3ac19b86cf09d6) (w 0x2ac1aa8ce313ee 0x17641d286ab0582 0xb4432c85db04b2 0x132c05385dd0346)) (q (w 0x2ac1aa80eb09e2 0x2d0a118c6ab0582 0x6ac11888e1103e 0x196435585db0582) (w 0x1b3c27584f11842 0xd5407581a3066e 0x2ac479423185a2 0x239c00d8e670a3e))) (q (q (w 0x13d426580a711d6 0x1b3c27584f11842 0x256c206896c89fb 0x80460c894d12d2) (w 0x33d2100cce301d6 0x249c4878395022e 0x13f4100892b1252 0x132c05382310b3a)) (q (w 0x13ac2788c2109ea 0x3ac0d183370d9e 0xd5467182d113ee 0xe542d086128403) (w 0x249c496893111b6 0x308405386a31252 0xf644b842318d9e 0xf6616889f709d6))))) (q (q (q (q (w 0x13f2206c2c70965 0x8c41ec840d103e 0x804346869b013a 0x13c427584cb19c6) (w 0xd5407581a309ea 0x32100c2d113ee 0xd641ad81c3150e 0x68e16881a30402)) (q (w 0x70c2b782570589 0x2df43718ba10ae2 0x68c354420186a6 0x84e10986e08463) (w 0x1b8a162c6e30462 0x38dc0e142138426 0x9cc2c742d18dc2 0x338c0d1820101d6))) (q (q (w 0x1e8c0c7420185be 0xe542668e671636 0x25444af889312d6 0x224442a88c912ea) (w 0x1d8c72d8ad6831f 0xd4e075859f0f2e 0x24ac4ad821911d1 0x63c2cf801906a6)) (q (w 0x3ac18e86cf1842 0x81c02a4019814e 0x141c35e83e10c42 0x1fbc20581c50a3e) (w 0x1c7c3dc88110eca 0xc743678c210e42 0x25aa0c7c0a701d6 0x63c2cf897509ce)))) (q (q (q (w 0xcdc2a881c30032 0x2bec43386e30dc2 0x8c434e869b013a 0x29c162820105a2) (w 0x19840e1401985be 0x364c28d8ab6831f 0xd6c1ab859519c6 0x3459e805502c6)) (q (w 0x9740d1865f145a 0x308443386e50032 0x1b3c0ec82310d3a 0x6432c8019031e) (w 0xd0c63089a28033 0x13d435741a384e2 0x2e2436a41c5813a 0x16743b1881d096a))) (q (q (w 0xf1473787770eea 0x1f1448c833501d6 0x116c00c892301ea 0x244c26a80cf08fe) (w 0x24520e2c90f038a 0x71646f81c5141a 0xb2c0e287e1122d 0x2f4c174818d121e)) (q (w 0x7160e183b6831b 0x7ec0ecc2a10cf9 0xea426a889683f7 0x11bc34e86988403) (w 0xc6924207866a 0x31340a040038182 0x1c645f08c9c8283 0x61c4c242318796))))))) (q (q (q (q (q (q (w 0xa86351888b0bca 0x22da162c6510c31 0xf341bc42cb863a 0x576066815c86a7) (w 0xd5655f8a011185 0x26721abc0ab1321 0x23d2066c0cd0196 0x28341d040b38166)) (q (w 0x33ac1ef837d083a 0xd6622b84f50086 0xd6e041807f0b01 0xd441d0c34f0019) (w 0x33cc55a43cd860e 0x21ca1ecc3070e46 0xd64486440b8a82 0x102e22a840a881b))) (q (q (w 0x12ce075831d19c1 0x2b2225aca2916b5 0x135638e8a0502de 0x1034003865700e5) (w 0xb1c25944e7814e 0x36c4b388f50176 0x248c0558991066a 0x24dc28d852f014e)) (q (w 0x153a06dc0a709ce 0x229202fc06300be 0x12ce18e82731a22 0x69c0cdc5b10335) (w 0xb6c16588a91162 0xa5c452847f00e6 0x22920d3c31d04e6 0x12cc46881a70176)))) (q (q (q (w 0x2ccc53d851f118a 0x17941bb41a7949e 0x12ce2f888b88597 0x28d2273c4ff0f61) (w 0x29ec52788af0b8a 0x346c63488c489fb 0x140634e8af71182 0x2bc14b82d71149)) (q (w 0x146c3c38a110a02 0x9cc19e8ad306da 0x22c53d8a4f063a 0x22f427e88d1011a) (w 0x6446c41a7834e 0x13f446881a706db 0x13f62fd8054834f 0x293c18e86b313e1))) (q (q (w 0xb162d882c48a03 0x11fc568850100e6 0x140653d831d04e6 0x1abc24f82c11719) (w 0x2572282c4f10d3a 0x257c039859f09ce 0x15428082c5141a 0x18847018a8103ce)) (q (w 0x9cc4d1833d15a6 0x376a273c77d149e 0xa5c4f7880f179e 0x41a280c31d04e6) (w 0xb1c46e454180da 0x14122a7c26311f2 0x9cc039850588de 0x139c06d8a7b063a))))) (q (q (q (q (w 0xc7413985048af7 0x36e27380db14f6 0x1034003878f126d 0x15ec06d8967014e) (w 0x139c53d831d014e 0x25f4577896681b7 0x139c527831d0032 0x365a06dca0d01b6)) (q (w 0x141627f846b030a 0xce42ce8c471c05 0x1df413989330f62 0x21744ce457b81b6) (w 0x16743d8458f9132 0x25e4231896e8b57 0x118c44485048b83 0xc6c10e852b0e22))) (q (q (w 0x9cc16c8a35140e 0x104c0d3877d14f6 0x293c18e86bb115e 0x170605380db0b82) (w 0x28dc2ebcc310981 0x17042eec56b09c6 0x14122e0c45908fe 0x121c2958711110a)) (q (w 0x281c14b831b043a 0x17043fe82d9146a 0x69c3be8a7b04e6 0x22bc20980a701b6) (w 0x1706527831d0d76 0x9cc16c8a8d0f61 0x293c18e88af14f6 0xb442bd45ef8b82)))) (q (q (q (w 0x293c45786210ca6 0x22bc02a85ef0b82 0x13f4457457b949e 0x84470144fd949e) (w 0x9cc28284c68b83 0xc7435d88af0efa 0x150453044c7949e 0x41c0a98e031502)) (q (w 0x9cc24380b50f62 0xc7435d88af0efa 0x7cc28f8a4f00ea 0x1d0439487590006) (w 0x310c65b86f70e2a 0x7c0d3877d04e6 0x1aec09888af0826 0xc7414d8a4f063a))) (q (q (w 0x22bc02a85fb14f6 0x3872001c273149e 0xb74058889919fa 0x36c0d387b10006) (w 0x22bc209801f163a 0xa6c52786bb0262 0xe53d8273063a 0x69c3948c430ded)) (q (w 0xc7435d88af0826 0x195430c4505949e 0x141416b80c08a83 0x2c740018487013e) (w 0x293c35d8131003e 0x29ec139831d0536 0x149426387108007 0x1aec2098021034e)))))) (q (q (q (q (q (w 0x293c457821d063a 0x13f40f9409f8006 0x14ac04f84ff0002 0x1df453d8297090e) (w 0x1ec410e87150eb2 0x1aec45784130b7e 0xc0108a4f063a 0x1702000c273034e)) (q (w 0x28c083806d02a6 0x1df41398aff03e6 0x1c543ac86f70e82 0x1aec20981a70042) (w 0x293c457821d063a 0x16fc3d884ff0006 0x380c54081850252 0xc3be8273067a))) (q (q (w 0x293c457831d0d76 0xc6c16e88f48007 0x29ec527831d0d76 0x15ec00180db131e) (w 0x27e1c6837880db 0x263c0368dad0001 0x62bd80db0006 0x1032001c4e91445)) (q (w 0x33dc4b9406d8faa 0x13ac49b8271058e 0x1b400388f51246 0x39744b38d0f1322) (w 0x1b62068d6b141a 0x25cc66d832506ad 0x23d4275893704e2 0xb0433782e71246)))) (q (q (q (w 0x259c2068e5d00da 0x2cc408406d941a 0x259c4c9897d15de 0x20dc4c88923064a) (w 0x1b427a8a0d081a 0xca4316871480db 0x1c52051c6bb0d6e 0x28e05185250a46)) (q (w 0x2ce03682a1131d 0x2f0a094c5b11a05 0xb742a6415380da 0x22343838888830b) (w 0x22c19c836683e7 0x894425429b811a 0xf5c125826c844b 0x194431886190cf6))) (q (q (w 0x2ac617424b8b62 0x75416d88a484db 0x7560cf808d0112 0x1d443c682d51cb1) (w 0x8540d581d5064a 0x756456826d11aa 0xc9416a8c851cb1 0x188c05588d5115a)) (q (w 0x11c4d880ab11aa 0x12c033806900d6 0x75661781d50092 0xdda136c3990935) (w 0x11c02581d50bd2 0x19c034804900d6 0xa861928e5883ab 0x161a163c2e31149))))) (q (q (q (q (w 0x2bc1c2431b818e 0x1da40d3829711aa 0x3964139878b0f12 0x69e45682c70626) (w 0xc4446a8ac10709 0xca64568e590542 0x146c64083750595 0x2bc53f88d515a6)) (q (w 0x1e2439a8a4f01e6 0xafc06383290f16 0x69c45a8285069e 0xf74227800d037a) (w 0x137c45e88b908da 0x11c02488a509ba 0x1a4033804b0116 0x754454808900d6))) (q (q (w 0x3ce26588ad058e 0x3cc46084d71149 0x22a40e082ca81e7 0x1ac023804b03aa) (w 0x69e03380690092 0x224045831b057d 0xcdc45a8285034e 0x1c0c72c836f0626)) (q (w 0x1a94401880514e2 0x23404588ad01e6 0x1e40324089858e 0x2d5c32f81c481e7) (w 0x2d4c15741a785be 0x22920e2c4570cb2 0x354c46083430ee2 0x71446c80891162)))) (q (q (q (w 0x75445485e51192 0x384c5f286d4855f 0x22445882c70686 0xb7e0638a6e8597) (w 0x236415786410595 0x22a42f288c9038a 0xb2c46c41c583aa 0x7160e284b2855f)) (q (w 0x234045834306dd 0xb2e04488b1058e 0xa6e45a84b50535 0x23243208659055d) (w 0xb4c14d42af8bca 0x22445882c70622 0xb2a14dc1c50356 0x2d6c46c87750f16))) (q (q (w 0x22c416388b5006e 0x23240e281ab0112 0xc6e0ea88a90bca 0x1a34348821307b1) (w 0x2e8c14d831b16a2 0xabc33c86310c76 0x23240dd81bf0112 0x7140ea88a90bca)) (q (w 0xa6e2f888b908ae 0x15442558a6f1181 0xaac3528a1f018e 0x1e1c3ba86fd1422) (w 0xb1c16583430f16 0x7140d580891162 0x179446485f11172 0x22d431082b2838b))))))))) (q (q (q (q (q (q (q (q (w 0x71446c81a70cf2 0x22c4163808d055e 0x17c445c84570112 0x84a044c29b11aa) (w 0xdb4468408d8cb2 0x2ac46841c58112 0x107c45242138112 0x296c458821311aa)) (q (w 0x75445484eb115a 0x163214dc08911a2 0x31c60f82ab8586 0x147c4628a75066a) (w 0x1b3c045847f0536 0x22c4456821311aa 0x75445484eb14b6 0xa6e0e2808911a2))) (q (q (w 0x234414d8a0d1179 0x33c452429b8112 0x235404583430556 0x71414d88c10426) (w 0x22c61488b08117 0x754454808911a2 0x179c1bb408b915a 0x1ac023804b0116)) (q (w 0x22e403380690092 0x71604488d11702 0x22f457b851b0d75 0x293c14b8ad1015e) (w 0xa843c587890ed2 0x9c445282c1064a 0x71445682e71162 0x754454808911a2)))) (q (q (q (w 0x71405588d4838b 0x1f120e2c08911a2 0x6446c80cf0686 0x2304268808911a2) (w 0x22c214dc8a5038a 0x754454829b0012 0x22f20eac08911a2 0x22446881d51492)) (q (w 0x22452488d083ab 0x22e428f86fe8537 0x75427884f5117a 0x234400c88d90aa6) (w 0xddc0e288c10112 0x1ac023804b0116 0x235403380690092 0x13c414d40478426))) (q (q (w 0x22c02388c500e6 0x102023c08911a2 0x76023801d0e16 0x2d3a020c5271795) (w 0x1a3c10a81bb01ba 0xefc1e0853d001a 0x20f44df88e08093 0x1dcc5c388cf0f6a)) (q (w 0x25c2025c04701b6 0x24d44798965082a 0x3ac60f8b490096 0x13442a981da8097) (w 0x2384494892d0176 0x2a3435c40679256 0x1dcc5278a7b0f62 0x9c408b8325114e))))) (q (q (q (q (w 0x19d2033cb7700ce 0x81c033806985e6 0x12410a81ab0096 0x1b42d883a5022e) (w 0x1a744d6809d0d22 0x12657e869b0032 0x2ad2025c0ab12f1 0x19e03f8081079a)) (q (w 0x45408583f300c9 0x256a035c20503fa 0x1fe6bc894d09b2 0x22655c824f14a5) (w 0x1ca045c27b163d 0x226206dc5cd141a 0x36e06d810b8bca 0x1a020e2c01900d9))) (q (q (w 0x13d422b86b10afa 0x173432085e71102 0x207425381f3094e 0xc42a984b90f5e) (w 0xd406d888d08c6 0x36e08581c50216 0x45c3da827119a1 0x290c6bf809d10f2)) (q (w 0x179c2f4888110e2 0x1cc446845d0b3e 0x22242e68a45110a 0x21c206dc10b01b6) (w 0x136c398410b8bea 0x21e408b888504e2 0x12ec23e8875148a 0x2204019802f0062)))) (q (q (q (w 0x21b406d889109da 0x224427688810216 0x2ec43a410b81b6 0xbc018839503ee) (w 0x222444284cd08b6 0xb5c43a41c58216 0x716506886d038a 0x220427a8a5b06b1)) (q (w 0x75606d8891038a 0x1d8c2958489029d 0x4b410f8413052e 0xc9415587770aa6) (w 0x2b4c4d182710586 0xc441188a71606 0x1d943c3880b0066 0x21d402383431112))) (q (q (w 0x13d453488a1113a 0x714440810b0032 0x21b2019c1d510f2 0x1cdc442814f09a2) (w 0x283408588890066 0x42e2f888808067 0x4b61dc887d18e5 0x53e43880331859)) (q (w 0xbc01884dd1925 0x12920e2c0331132 0x2c442ad41d58ada 0x29c40e2887483b7) (w 0x137417186a51006 0xcc44c888510da 0xee40ed89fc838b 0x22440e081c5140a)))))) (q (q (q (q (q (w 0xe425241db81b6 0x2b8a0f9c0db1122 0x21b440e84d70dfa 0x289c43a83370daa) (w 0x17842d9864103e6 0xcc44c85df1622 0x222406d88910382 0xd4c2c941f383b6)) (q (w 0x3e42a880af02ea 0x29c429784b701ee 0x200c44684ef0e6e 0x135c5718a210ff2) (w 0x21d419b82c110da 0xc401a8a271736 0xcc44c81c5005e 0x222406d88910512))) (q (q (w 0x2bc14540f983b6 0x2e5c07b8551111a 0x200c39b8a71096e 0xa435284ef0ff2) (w 0xc401a82e309ae 0xcc44c81c5005e 0x7cc07c886d1112 0x220c007402983b6)) (q (w 0x2264014810a801f 0x32014c14f0066 0xb8467880e10f92 0x22440e2856b146e) (w 0xbe01488a101b6 0x135c018cc9718f9 0x118c019889905c6 0x29c446802f1112)))) (q (q (q (w 0xa643680291142 0x226401584590061 0xbe0e280290066 0xac01784d710d9) (w 0x71401480331132 0xa4171886c8053 0x213a014c0331132 0x220426a83b908ee)) (q (w 0x268c2e288ca805f 0x1ed43b98a4f14f6 0xa443c82cf10ea 0x2222018c0331132) (w 0x135c26f8c79005e 0x36c44886a50996 0xb3c43685430d3e 0xcc44c802910f2))) (q (q (w 0xbe0e28031113a 0x21e416787b510e9 0xa601988990052 0xa43bc8805005d) (w 0x18841f0861a8053 0xc62258678805f 0xce2d985b501b9 0x24ca01ac8191289)) (q (w 0x36e4a28909035e 0x3de24d841d0739 0x260207cc463071d 0x17c44ab40db81b6) (w 0x53e2f388ec8217 0x2b320d7c3591565 0x2bb20e2c029008e 0x11c38741db808e))))) (q (q (q (q (w 0x7de023871083e7 0x1bda102c0470e29 0x11c0384207808e 0x11c38940718052) (w 0xa438c42138052 0x11c17a421f808e 0x11c4cd424f8052 0xa437642898052)) (q (w 0xa6e01486f28517 0xa86023802917cd 0x1bd2155c0290ddd 0x11c39642af8052) (w 0x11c29542b38052 0x11c0148a4c858f 0xbd60148bf08597 0x330218dc04715b9))) (q (q (w 0x10c2194c0470052 0x2a821a9c029008e 0xa423543578052 0xa402389dc86db) (w 0xa4023879486ef 0xa40238be0870b 0x11c014821a871f 0xa40238bd88437)) (q (w 0x11c0148ace873b 0x11c0148b0087e7 0xa4023815e881b 0x14e023805282bf) (w 0x104e014804713d9 0x26601480470131 0x105602380290df1 0x17220ec047133d)))) (q (q (q (w 0xa8a02ec029008e 0xcc2151c029008e 0x2252198c0470052 0x215a20fc029008e) (w 0x18aa218c029008e 0x33ba235c0470052 0x1faa259c029008e 0x2eea25ac0470052)) (q (w 0xa3225bc0470052 0xc52146c0470052 0x11c1914315808e 0xa40f143238052) (w 0x11c2b241e3808e 0xa421a44bb8052 0xa40c84435808e 0x11c1184191808e))) (q (q (w 0x11c2c442318052 0x11c06644c78052 0x11c1f540cd8052 0x11c2c743eb8052) (w 0x11e02380a289ab 0x245a014c0290115 0x22e42689710862 0x2462051c21f03b5)) (q (w 0xd0c06789cd0f8a 0x13c614581da89bf 0x1c7a27ec7f712d5 0x15435b44ff806a) (w 0x4ce09982c68a0b 0x14ae47684d712d5 0x322adc6051245 0x159655184a518a6))))))) (q (q (q (q (q (q (w 0x25aa226c1bb0899 0x7ac0c8457b9cae 0x18ec366457d83da 0x281432d84be8b0f) (w 0x25d225fca850e3a 0x291436f45898bca 0x2144198843112d2 0x10c4496458d91d6)) (q (w 0x1884173882e8b1f 0x253c27a857f0d62 0x24642e684a70bce 0x15fe00c806d12f6) (w 0x13ac35882e70b1d 0x246405d857f12d2 0x25ec4ae885111d6 0x15fe506801900da))) (q (q (w 0x25ec52d858d1259 0x25d448c801900da 0x2734496458d8afe 0x13d44b480450452) (w 0x2464475858d09d6 0x64036897b12ba 0x12c2bf8975141a 0xd644a7404b8d46)) (q (w 0x12e02589030bea 0x3482114c903177e 0x300a2bfc6590112 0x1a4c24f458d867a) (w 0x2bc04f458f8d1a 0x269c20e45c18a36 0x10763fd87f90b52 0x16a605a80bd09e1)))) (q (q (q (w 0x1ca2f7c7550511 0xe3c0ed40038006 0x167c4dc804a8c0b 0x28344b2898300e6) (w 0x124c50b8a3c8c27 0x12c33a845d10ca 0xbcc26d89911766 0x9c405d82cd0032)) (q (w 0x28344b2893511e6 0x124354462b92ae 0x17d4485862b0076 0x3a244908957141a) (w 0xbcc3e2462b92ae 0x25c406780191322 0x368232bc8f3126a 0xb341e28773142e))) (q (q (w 0x25c406789651766 0x25ec19a80eb11e6 0x24d450684eb0cae 0xea166c62b0996) (w 0x28346f280730336 0x184a0cdc2cd12ae 0x23cc23e84db0176 0x28344b28bb312ae)) (q (w 0x24844328273059a 0x368223ece811216 0x2ecc4908e2b0f3e 0x66c6ef804b08ba) (w 0x259423e8971099a 0x5ca0cdc957141a 0xe7c4d686971aba 0xb340cd8947050a))))) (q (q (q (q (w 0x4ea0b9c9571bca 0x379c74488cd050e 0x5cc1668957008a 0xf2c12482888277) (w 0x1244092850882e7 0x1e7440e87a30a42 0x454184419b9036 0x24841898dae850f)) (q (w 0x364449a80eb12ca 0x283419a80191322 0xe7e2b48b0e859b 0x32ec3a58bf31add) (w 0x130c5a78551001a 0x251c57a80c70d4e 0x19d43d883130ee6 0x24d417982710432))) (q (q (w 0x167c4c8835905ce 0x1cc025845d1306 0x115c50689650032 0x1a3c27a86b111e6) (w 0x11f609d8c87013a 0x296c4b882cd00d1 0x11f427a835909da 0x644c88a0d0276)) (q (w 0xf8c0f584f080d3 0x2ac034413b87ce 0x11f63c088fc859b 0xa22145c28b0c6d) (w 0x412083c10714c6 0x2392276c09b024a 0x3312309c9130176 0xf441db462b8e42)))) (q (q (q (w 0x12521dbcb57105a 0x39b21e8c023003e 0xd6231bc2710686 0xe4414546579afe) (w 0x310424a8cf906a6 0x238465c80bb1396 0x1da4381863707a2 0x204440a8a4f0f46)) (q (w 0x147c22e8ad3064a 0x1a3c036835903a2 0x1ac41608a43013a 0x12c00c865709ea) (w 0x195e23f83350517 0x320c5db82ad16dd 0x2f7a156c4570102 0x2eac0b285d318fe))) (q (q (w 0x1a4419a80190b02 0x13d435882ad190e 0x4fc0b1843e855b 0x1664641805f026a) (w 0x321c34882ad0b22 0x195c19a84f508ae 0x213202fc47f0d66 0x104c16b802319b6)) (q (w 0xc145413f84e6 0x12401d400388fe 0x4fc474428b80e6 0xc145804b0dd6) (w 0x27418e8359067a 0x11fc02f80eb190e 0x24aa001c01900da 0xef437888111892)))))) (q (q (q (q (q (w 0x1baa02fc51f0176 0x17c47488e10686 0x243c26884de80bf 0x13e402f891711be) (w 0xec17486aa80bf 0x1b44f9805f0096 0x10ea01dc47f0032 0x29b46c284670e02)) (q (w 0x194457e82e907ae 0x12c03985b10d56 0xec35484eb00be 0xc23f801900da) (w 0x290469b89e48077 0x194410a8afd07ae 0x153c47b405f8b62 0x11fc280413f84c6))) (q (q (w 0x1f64408876918de 0x13ac160805f00aa 0xcd435486ab01d6 0x2dcc001847f00e6) (w 0xc637405f8076 0x12a131c03b16e6 0x272c47242ad877a 0x1da423e819f0bea)) (q (w 0xc15688110f46 0x12c22e803b16e6 0xb1201dc26300be 0x2684280405f891a) (w 0x11fc19a80eb0ed2 0x152131c03b013a 0x274457862100be 0xcd407580730076)))) (q (q (q (w 0x98c408405f88fe 0x17e0018c5900be 0x2a2c69e832b0965 0xb6c24a800b053a) (w 0x11f40cf8c9f0176 0x98e3d1876907a2 0x1c7c50e85bd0929 0xa6614c87650eda)) (q (w 0x147c13188110559 0xc02f804b08ba 0x53a02fc03b013a 0x2ec02f80550092) (w 0xc309803b013a 0x23bc02488ec829f 0x204407385a10b3e 0x2ec1ca814f13be))) (q (q (w 0x117404e80030c26 0xec02f828b0096 0x20441de404988fe 0xc00d84950f46) (w 0x12c28f845d013a 0x11fc01d805f0516 0xef404e401b8092 0xec23f828b0096)) (q (w 0x12542e489ca81cf 0x39c40887a30ed2 0x12c28f845d013a 0x39e23f803b0516) (w 0x1ac416b82e713fd 0x132c28f809d0006 0xa2c0258a4b09b6 0x6c073847f0076))))) (q (q (q (q (w 0x1862001c05f0092 0x18c5ca401b83b2 0x1260e68b308077 0x24a404c863716ed) (w 0x321c358868f05ce 0x23fc2f3894b09ea 0x257c03988490bd2 0x293c00c806d0006)) (q (w 0x17e56988110eea 0x18e1e58a6b043d 0x2600484f51681 0x10541a184fb1165) (w 0x6bc47380091252 0x257419288490b3e 0x1b4001895f00e6 0x12ea004c05f0032))) (q (q (w 0x2834004405f8686 0x338413b810480e7 0x298c1b6850909da 0x9241928173049e) (w 0x202c3c886d7068e 0x1474283409d95a6 0x1cc16640e787c6 0x12c2f8897880e7)) (q (w 0x6be235829c829f 0x293c3d885bf0d71 0x6d419f82a4839b 0x98e4fa836c83b3) (w 0xa2e4b1845d18f5 0x141c35e81e7005d 0x1e0c3c9881105f6 0xbe34587430e42)))) (q (q (q (w 0x272150c7210541 0x141c1498125085e 0xa7434482750a12 0x2664192820b004e) (w 0x2834494402795a6 0x249a04ec2cd0006 0x2fac671420b8be2 0xe6c06180648527)) (q (w 0xab608f849b093e 0x19f2162c16f0e79 0x104405142db8ca2 0xb9e35287f91056) (w 0x23aa171c2e311d5 0x120c04c42e9938a 0xfac3b487750122 0x12c2f289788133))) (q (q (w 0x25d21dec97506db 0x17cc2f289031106 0x268a1e8c04b12f2 0x27440a243d780aa) (w 0xabc3a441458dca 0x60c069812b0296 0x2d6c1e28363120a 0xac44bb892d08ca)) (q (w 0x214443d897d007a 0x1c0c3fc89a71422 0x29ec14b8a35100a 0x25e416c82730626) (w 0x1fec000897b0096 0x12b471540d3927e 0x25d44bb83c50b4e 0x5143cc803d125a)))))))) (q (q (q (q (q (q (w 0x269c025897905b2 0x44bd85510ff2 0x30e20a2c93f0ff6 0x312c09583570136) (w 0x14342ae836906d6 0x1fe4508877d12fa 0x29ec14b88050e06 0x24fc13983130ff6)) (q (w 0x60e025897905b2 0x60a157c75b04c9 0x23aa069c0d3028a 0xd8e352814589ae) (w 0x12c4bc82d901a6 0x25e401585dc8877 0x23aa21fc9690096 0x10ec21f895d1a22))) (q (q (w 0x9cc177804b12f2 0x17c44a7443b8626 0x240c2f68974887f 0x5243af40898112) (w 0xda40e9812b046e 0xbec625836b042e 0x1df43818a35052e 0x207440d88210ed2)) (q (w 0x4ae189827305b2 0x312c07882430545 0x29ec3be829705f6 0x5ea0e9c31304e6) (w 0x131c13284d7009a 0x10d411e87450eb6 0x5340e9878906d2 0x21ec02c831305b2)))) (q (q (q (w 0xbbc286812b14ce 0x12c4bc843b12fa 0x26c092810683a7 0xbec625824302aa) (w 0x1e243b4877d052e 0x26e18982730f16 0xdac35285f303a5 0xb6443d8a670136)) (q (w 0x143409580590626 0x25e421d897d05de 0x34c2af41078096 0x8f410987c3020e) (w 0x26c1b58369029a 0x4ac02c887b14ce 0xb6421d897d0a1a 0xc4c177804b12f2))) (q (q (w 0x41e1a0828881a7 0x25e2092c3b712f9 0x25e20a6c04b05c6 0x1d220aac04b0bee) (w 0x18b40f941d3840e 0x8de2f589748427 0x341f783f901e5 0x1ae10181fd00d6)) (q (w 0x25f2079c2710695 0x974583418f831e 0x7044d784a48487 0x12c4bc82850b12) (w 0x10ac0b68b7684bb 0x1a7c48c85a10cba 0x3412171c55116a2 0x182c252831103ce))))) (q (q (q (q (w 0x25ec6028aff0b42 0x293c4bb83bd05c6 0x2e4c36d881b0fb6 0x97449685510c82) (w 0x974328858884bb 0x246212ec04b12f2 0x974171c93f01a6 0x112c121818f0452)) (q (w 0x240c0428974831f 0x12c4bc85f30bca 0x231c1b084470487 0x9760b8818f0386) (w 0x17c44ba8d53129d 0xd0602589790bca 0x20c0b8818f0b02 0x222041c25d04b2))) (q (q (w 0x253c044c45716a6 0x12c4bc8083029e 0x6ac1a0408384ba 0x1b5c40e8775148e) (w 0x63c2a883431232 0x8a212cc56b12fa 0x5b40c78341037a 0x1ba212cc259125a)) (q (w 0x2d6c45182fb0356 0x19ea12ec2790632 0x1f621a0c2690c42 0x2e9c171436180aa) (w 0x972171c5710ade 0x269c3fd877d0672 0x97640287030ff2 0x12c4bc80890385)))) (q (q (q (w 0x25d410088ea8113 0x24b4041855114a6 0x25a4044894f05c6 0x1a943fc873704b2) (w 0xb3c044894f09a6 0x12c4bc82e3125a 0x25e2044c25912d2 0x1fe2100c04b0d4a)) (q (w 0xb3c2a882010e0a 0x2244be804b12f2 0x25e412c8969028a 0x5144b442e38096) (w 0x516025897904b2 0x257440b83a50485 0x284443d893f17d6 0x63c2a882010ff2))) (q (q (w 0x2244be825912d2 0x24b44bd804b12f2 0x5160a6814505c6 0x24b40aa800f1205) (w 0x15443fc8a11143e 0x1fec52789191346 0x25a44a784d30d4a 0x12c4bc814d04b2)) (q (w 0x8dc044897d028a 0x3e0258979129e 0x29415c8a2705d9 0x24fc49682850486) (w 0x1fe4508887b143e 0x25d4025835b0106 0x2244be800f06da 0xd8c2a8818f04b2)))))) (q (q (q (w 0x25e412c8969029a 0x1bf41b1400f8096 0x1c741b189688107 0x12c4bc82cf001e) (w 0x6ac336807c8113 0x135c38480570d12 0x1b5432088eb17aa 0x2243fc8a11134e)) (q (w 0x1c744b489791726 0x1f6496804b001e 0x1a02044c4570afd 0x196433c8381045a) (w 0x3c22b807d12fa 0x268c48c407d92ba 0x5140418810828b 0x5341148883180a))) (q (q (w 0x25a403e847312f6 0x3c02589790e3a 0x12c4bc858912ba 0x47c13682ac80fb) (w 0x25e403e843e8107 0x121c0e6407d8096 0x1fec53d8091117e 0xb3c03e86a51456)) (w 0xc94138804b12f2 0x28b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,16711131221),(2,30830375736082308503060484),(3,1144041311227420798),(4,1121522765280550965),(5,1387139475112747028),(6,13825851550),(7,14967062618),(8,1711436585058869325),(9,981874339568910491),(10,981891931754954907),(12,2089209),(13,71939794188743398009454760),(14,2804229382568962916361),(18,16443195450),(19,520008948342187202870274350432828782837764),(20,1787965339641208836),(21,117112149319766),(22,139651869827254),(23,2654108564821225179039410461579051854360698930),(24,129757339058383),(25,1040456322922045591),(26,1116994974384062515),(27,1148544911056224425),(28,873798943896756375),(29,15839371432),(30,140204713009338),(32,12544348968460132958285),(33,1376393),(34,1638537),(35,14943574136288721600516),(36,8523413693230967488711),(37,16711893082),(41,37480131907816965250711556),(42,15704498285),(43,11437526295343385591830),(44,210015244632123),(45,122060556337185),(46,2096685877483642318506743509030667542080291982192874323972),(47,4686035974915774267396),(49,14353287334229588009006),(50,13691617436),(51,9371792768990681841823),(52,16913473660),(53,8670884048183659610267),(54,17047691390),(55,1648378493627318303),(56,222656339492894),(57,16711991349),(58,1711436583582212125),(59,208915598581789),(60,873801142919995547),(61,4685882870672667492414),(62,14630469716),(63,963886881912594521),(65,73752592536779442850463906),(66,1071983718196240553),(67,210015244574767),(68,140203236335784),(69,9298122853294631477268),(70,17114767591),(71,115465033918149040544563231),(72,11363757330148522106900),(73,1697925783156621341),(74,126457461932231),(75,13020446739),(76,21104030033898618571971315593841647620),(77,6510928334176216541603665642192949),(78,16711598134),(79,990910679572709445),(80,1270064574820999191),(81,23576857594774246886965252),(82,122608902586519),(83,2089179),(84,963880284776317104),(85,2072825),(86,63475763668198435427893396),(89,17047576702),(92,309521583074398219282258567193),(95,10182836931263069331474),(96,10182981046451145187346),(97,959373384130732181),(98,13020651699),(102,215425143324316055107249823748),(105,119852807708725),(107,10256632915856673923090),(108,10256777031044749778962),(109,614087779583185000446676451410),(110,968380583385489559),(111,968380584794800279),(113,5132053809752971201356658663538870),(114,127008761307302),(115,104576031423285595912945741),(117,16711630906),(119,153937533927429),(121,115463853326510728799494191),(122,139650191056948),(123,73752592536779443454673090),(124,38386752476550491359600665),(125,1369127825113989160),(131,1765453939111026734),(132,519993456154421085755086708884),(133,138551887888505),(135,13020618931),(136,13422764084),(138,873801142920011931),(139,1491001),(141,986394983572717723),(142,64682217263780178495438898),(143,14295916706),(146,981902928817143898),(147,1873567271357210711),(148,129208120172745),(149,14130750945498612850741),(150,1040453574143320233),(151,841895944026646574139248672797),(153,28110846098317550266187780),(154,1319067),(155,103916332343447),(157,2170443155347414701820859834843140),(159,12215189561),(160,1135011572252819605),(161,15436030004),(162,8043343415574715097141),(165,1297054836503805975),(166,14630469689),(167,14630469705),(169,17047027838),(174,1072084487135599528868707557401),(175,7707630123939681408462028804554756),(180,29621929599373639917387798),(181,122608030015637),(182,14967038126),(185,14463967798671241338958),(189,1297054836638056472),(191,10805821596),(193,933483564454340394127431753781),(194,1693419986183692313),(195,9372063011360159899774),(197,11363464596172608692259),(198,12215189556),(200,264946674236686412472698241028),(203,4685968440714922221590),(204,127006881923230),(205,115758115625862551181082653),(209,4381532852078945090862897607139381),(210,1866207013408813317691601699815450),(211,2089147),(212,7018411948854286449054533474811925),(214,1396185707164540963),(215,462835196075376549284514938252577822900242),(219,102762716471829448997773332),(220,9371999958214516793416),(225,17114587310),(226,7017978670445036409790575547867140),(229,139104597401788),(231,127008760520743),(233,1301582076704948228),(234,131407143493847),(236,11437445227251558137903),(237,1747438439814627332),(238,2974043),(240,127008023060663),(241,314474551197998042845618143236),(242,15436677241),(249,1769956437951479812),(251,1783467236833591300),(253,71939794170728999499948200),(255,11438125357665233125438),(258,1823999633479925764),(259,1805985234970443780),(260,70729171052474814881349786),(261,109963377582134),(264,1342130966160039973),(265,14499703851815465615364),(266,15772475558),(267,96725429042773705840017453),(268,29621818896379103888711705),(269,126941897095514827610562564),(271,213860246470686),(273,1400997),(274,139103053521067),(275,128656283213930),(276,14631108698),(280,14353287334229856444462),(285,96725281459813916304801824),(291,1071983719807115465),(292,210015244501039),(293,139103993389224),(295,217708537167902),(296,17114652859),(301,8191322758109472342174),(302,933478727717994744377690751031),(305,1788045606406217762),(306,1369121227842879528),(321,1117009269243183173),(323,58639912860837070832418975),(324,215509513912350),(325,1032516953986783234313620774962),(326,6247170344760028166065747717668868),(327,129208120033446),(328,762600988545306953025147281458),(329,139102516592691),(332,2211010453457959771250509704626196),(333,1787965338231652356),(336,145657137991884338798340874955976585134084),(337,351306061917151256),(340,15973834957),(341,1769950939722170372),(343,1747423596542001192),(344,2089143),(345,421968579764885573702909716409178833223698),(346,1103508916796055753),(349,37783396461459591959871513),(350,1144045712696983711),(354,990910679237255319),(355,28110846098317549125206020),(357,427445830382119131187872109894350653554741),(358,2039932),(360,17114710199),(361,139101912670395),(365,1062978720179552432),(367,1040453574143320087),(368,8523395679382884991183),(370,1711436583984865309),(371,11602063207600238939656054842372175021823379079172),(372,1693473314779643989),(373,9150404812460485034148),(376,8120639540),(377,1144052856032034879),(378,1751946989861617668),(379,1144042963648503860),(380,127007418769566),(384,15772475431),(386,7010605019008362463400),(389,15906152610),(391,8633950029289935356063),(394,1769956439092584452),(397,255041944849009797557095907332),(399,114859537981652103437107245),(401,63478344428853673424253514696039317508),(404,117579473290159948114051094),(408,38388006850626311392796676),(410,136903896236219),(413,1414162722144378906),(416,130853629141101),(420,15839338672),(421,115463853326510728799469615),(422,115463853326510728799469599),(425,3136257270044453732370),(426,4685869359323693703193),(427,14463967798669093511201),(428,16711753896),(431,11363577185613537116185),(432,208922913775675),(438,14630576218),(442,134705678311625),(443,562164749229097570219685738814962668101636),(444,990910679573102740),(445,1040449725718405215),(447,13624737989),(448,122060086517932),(450,57491017589530227767376192838092308498),(451,981900731069595851),(452,129756332138665),(455,1751970081485447198),(457,563010433741979690),(462,225328059175747842285173432324),(463,1103500670391673033),(464,927846539149631646),(465,8671010170415783207082),(467,11363577186163293044765),(469,900822188176105523),(470,4685936913868196036687),(471,441397847418904617),(475,17114521787),(477,549710667370027351063374610590),(481,93094003481807003234779186),(482,1396148323836420118),(483,3615931166605556752425),(485,210015244476447),(486,7600905337914900496554),(487,115457101728133599696740407),(488,129207247495258),(489,1697926884614660158),(491,208922913775669),(492,628943363761831025346809839786),(493,1076490617969410208),(494,118211795869897),(500,1724945183575547960),(501,126941897095547263136473092),(504,1139544860640583890),(505,115457101723629448165965854),(507,206720400826456),(515,11806479191216153337904),(517,118761551667356),(518,56494056020445599944195915579765571588),(520,4612231001816760426552),(521,38388006841621311161311236),(522,38388006900180750835294212),(523,73752592536779443454697672),(524,74960263567918360152178708),(525,71939757254718455763452074),(526,62641958614884720797132731964388163588),(527,53170702047531346281834648604441255940),(528,14094753694017871347743),(529,1040449724912943158),(530,15436415097),(533,4685914399168258302005),(536,4686035974915774119940),(538,1751961284318208030),(539,12618253041643951898694),(540,900816693840101540),(542,129757339050160),(543,119860190191706),(550,1040449175089914019),(551,972895731106373791),(553,139101979877552),(564,1040445876957683870),(565,6896237168381181342620529107042322),(568,1058448729051619482),(571,127008090284227),(572,14430134434),(573,14698569890),(582,1103511116825706667),(590,9150584980637855940768),(594,16040911006),(600,139651399532665),(601,25692219515670119061798916),(602,126941897095547263606235140),(603,762596756419363973098348118020),(605,38388006738036320708640772),(606,40546261347273999903469746041914835092),(607,1040455773166674121),(610,130857723101233),(611,115457101651563058035015710),(618,614054530138126393590352691218),(626,14094276312459450499124),(627,15385706023608358756405),(632,22972025741072761161400324),(633,130857723093193),(638,11438017271274445127782),(639,124830741298040616528920658),(642,208922913775708),(646,981886981871714367),(652,15436030009),(661,1035945570160394329),(662,126451958202425),(667,136352864600167),(668,102265856090152),(669,8781505963632006348969),(670,129208119845033),(671,846779545894019226),(672,1062978719843696798),(674,14832804012),(677,1720477324451766382),(678,1693419986183716889),(685,1720514708115275828),(690,1040455773166428318),(698,314474552895247135107103293463),(700,206723622051928),(701,9371999958215456317526),(702,264946674236744958718098243588),(705,140203706007726),(707,139102986543292),(710,4685914397519326437426),(711,1022438076189417620),(724,210472778704296257388619669508),(725,229263408775218),(726,9335124487216131694765),(736,972894623742074901),(745,16913113277),(747,9408839395470833500311),(750,140202162692306),(753,130857722831021),(759,164382223220766),(770,314470321617926425320769159172),(775,1630363545428901930),(776,4686036004055584063548),(778,136353804877913),(783,210564866211893),(788,115461787683056913834795062),(789,4612127421773908451378),(793,136353670561881),(795,125736255201750653824589877),(796,16980484252),(802,13355929156956256428111),(810,16040943774),(819,309517654212945820042580606996),(820,17114685647),(821,17114685623),(837,237501088940082),(854,999917878962200774),(863,139104597410005),(876,8671010170415716090014),(879,981901273039544341),(893,229256563884124),(894,3449209),(897,3547457),(899,1720444884026613847),(902,15237582628563058335823),(907,233103042428978),(909,1071983720075174051),(910,1040453574143418569),(911,227055728476210),(912,231453774987314),(913,76775607935975732257636522),(914,1873567271357235262),(915,3252501),(917,3186967),(923,3383639),(925,3186971),(929,235302065684530),(933,38387453497865138430525490),(935,3615931166055868063782),(937,314470019054511214022663528498),(938,3219755),(939,3285291),(945,3514711),(947,28413151358217949832331284),(948,3449141),(951,3547445),(954,3449143),(956,3547447),(957,3383611),(958,3416379),(961,3547451),(962,140203504689335),(968,3383643),(969,3514715),(971,1927594522087743541),(973,14094370921041806483550),(974,3416411),(976,14647174186978827886626),(977,3449173),(978,130305551278274),(979,8523395679381676802206),(983,3449175),(984,229254751731762),(987,1071985919098577069),(989,136353804779609),(991,2580789),(995,819721658540924933),(998,37782916801080430097506354),(999,3449189),(1000,32342234058941789287006258),(1004,208915598770235),(1005,3416427),(1007,3481963),(1009,3187055),(1012,8781713157805590405283),(1014,963872587053187123),(1015,140201222856873),(1016,8523413693780588830883),(1017,628949711433734454281432170556),(1018,1058449279075770522),(1023,130857723207897),(1027,1071985919098699949),(1028,169328750534697),(1030,4612231013361833705528),(1042,119861129420883),(1043,6862945468884949237848),(1045,15237582610421116452943),(1049,16980287676),(1053,15906726044),(1055,1693419986049638456),(1059,71939757254703061325463722),(1061,16980353196),(1065,7010609527555859275949),(1068,4464535452037144838166),(1069,29621708112329671178600470),(1071,1071985916682657955),(1073,1099007515990450354),(1076,12618072894360322195535),(1079,1720477324451766366),(1081,120960776274076),(1083,1144052859521712237),(1085,210015244501051),(1087,1071985916481134748),(1089,129208119910569),(1091,109963646017594),(1093,139649252049017),(1095,1071983718196175017),(1101,126458199482454),(1103,571995401465880107155968999574),(1107,1396185707164639270),(1109,8634116682268498550983),(1115,11363577188362450542617),(1117,4612172439626495467540),(1119,1387141674270367780),(1121,103367843446410118131081241),(1123,981897980142665818),(1125,1387177408398270500),(1129,113262516822174),(1131,9150409311109021220904),(1154,1396163717200535577),(1228,3121461),(1233,208915598770229),(1234,187475122028636),(1235,3383607),(1236,13909390001220465631254),(1238,1121531012893302953),(1241,1062978718233223331),(1242,529900603504439915668638515355),(1243,139104060408019),(1246,1099007517198532786),(1248,1139541563380875466),(1249,93090424309049696622772249),(1250,206716306890777),(1252,3481957),(1253,11363757346091306352665),(1254,38388006850642804201660441),(1255,11363464596172608782371),(1258,139104597156043),(1260,9335043397681277264042),(1261,215427258796989490610053750803),(1263,1711436585126027349),(1264,563010433742094389),(1265,1630371791967707210),(1267,1071985917487964323),(1268,623996741834678803559212351544),(1271,11363757331797856657444),(1276,8781690634857973399710),(1277,1531273906991308805),(1281,1544804498559189054),(1282,1040449725718405270),(1284,11400367093718708535338),(1285,11584834533905645584426),(1286,2040021),(1287,8523368656685273522371),(1288,3383679),(1291,3416405),(1292,4686036004052966744086),(1293,2793781),(1294,3514709),(1295,210015244501047),(1296,38387859294705713016143897),(1298,36573252940546272940818452),(1299,8523301090044801261718),(1301,563016480049528885),(1303,614054530876090751923796762674),(1304,14056981984153784983572),(1305,1135043461243666541),(1306,1387175209643450404),(1307,140202162692246),(1308,102265051635863),(1309,122060220735648),(1310,8438017250203577189429330403844146),(1319,3416445),(1320,140201558532283),(1321,17114652862),(1323,16711884937),(1324,126456051998774),(1325,1121523315305275561),(1326,139104597409979),(1327,7748648061243099940566988172492855),(1329,3219739),(1330,15532541349020674965529),(1331,210015244378174),(1333,1720444883556851791),(1335,1040453574143320214),(1336,3514649),(1337,3416421),(1339,1117002666804420677),(1340,999917328870744214),(1341,3416373),(1345,8458532399486712534718189014540338),(1346,1071983720075550921),(1348,102762089264516544363667485),(1349,11363577186163292930067),(1350,11363685296194319745077),(1351,1148547113099509926),(1352,1071983720075288745),(1353,3121493),(1354,126456320434234),(1355,4464553466435654311989),(1357,12544348970109601751060),(1359,1148544913740472483),(1363,206716306915383),(1366,1071983720075485385),(1367,140201625723056),(1368,210015244632111),(1370,76773726363573865208463530),(1375,210015244443679),(1377,4464593998832300646453),(1381,128656686538949),(1384,11363577188362316300313),(1385,208915598639157),(1388,127008761045161),(1392,117661166936150),(1393,1693419986250801177),(1395,12544182333624451112980),(1396,120960238477345),(1400,1099002567986733239),(1401,140203505017054),(1402,1396149973036736534),(1404,10330573027183562006550),(1406,15772475590),(1407,208915598762044),(1416,127006882062499),(1418,963880284776161431),(1420,9187518980838405775496),(1422,11363464597822077575204),(1426,11363464596172608708628),(1430,139104127262869),(1431,12618253041644019048530),(1434,9335110951675620638893),(1437,11438116350465978368062),(1438,15705358435),(1441,29621708125842119395303462),(1445,17114710231),(1448,16980541627),(1449,140201692618921),(1450,13355938164705535516714),(1452,17114521775),(1454,572025878461775931),(1456,13758865594),(1457,119860459299015),(1458,1076488965346123938),(1460,824256599485063327),(1461,242661032893111665791353634836),(1465,136905573720233),(1466,126458065264724),(1467,119861130461267),(1468,7010609527555859161245),(1471,1720444883825385566),(1474,1071983720075436227),(1477,127008761315503),(1479,1693419986049474585),(1480,71335294344894647226482863),(1483,12618144953603694714950),(1484,93695846661222974798356530),(1486,11437481256048577101871),(1488,17114521790),(1489,1067481766225600674),(1490,8781713157805590569165),(1494,116561655308372),(1497,1135017065582338117),(1498,15839387824),(1500,841875396419801814003538870292),(1502,11275280441),(1506,15385620503041577467954),(1507,117659019452502),(1508,11275280436),(1510,1878054926186668085),(1514,981902378725490711),(1515,139104597401820),(1517,11364338356077868834869),(1521,11437553315291949621270),(1522,3137857),(1525,16980287675),(1526,1878059874593038386),(1529,1103511114074251439),(1532,128657827389637),(1534,116559507824724),(1535,138555109474428),(1536,14905469169396917846062),(1537,4685914397519326462002),(1539,11363577187812761837597),(1540,127248593063336578107744306),(1541,12618117933655130808342),(1542,1896074272699867186),(1543,128657222557782),(1544,11585406543835483824178),(1546,136355146301539),(1547,11400484201054459207700),(1548,242662544862056434120058617881),(1549,13423149177),(1551,139650460467263),(1552,117661972283475),(1554,15704285236),(1561,9150639029325103300719),(1568,1387141674135920659),(1569,208915598319661),(1570,6369374840931900075437192479227932),(1571,1071986469458690091),(1573,1414164371814653978),(1574,1269909),(1575,8781690634857772146863),(1576,14094276342698436444246),(1577,1071983720075288751),(1578,130857387614403),(1579,1099007515789058211),(1581,14647093112288856678418),(1582,1053954476615459010),(1585,12617996333166656823363),(1586,1071983720075288739),(1590,127007486189734),(1592,4464553466435654320178),(1593,1040453574143393993),(1595,102762052371028396944760900),(1601,122060287901854),(1604,117661368910023),(1606,187473309876274),(1607,4612172441275964235802),(1609,693273021504043199033845661704),(1610,1860040528281378866),(1612,6369414459848860486064506487029797),(1613,12765570287955625025562),(1619,139104597401813),(1627,229253677752355),(1628,231452701007907),(1629,1144028667380678814),(1631,11363640238757300838436),(1633,1342104577746755623),(1635,855786745484386458),(1636,1004372539583406102),(1638,12544200349122673680409),(1641,120960776216736),(1642,1062978718635778217),(1644,1785062519713513841494781069770772),(1646,12544177830023884349465),(1648,37782326334113491792052244),(1649,12483739699),(1652,851280946900861084),(1660,1387139475112828948),(1667,11437553313642615029798),(1670,12544200351321898524692),(1672,4464494904794943995929),(1673,14020660531781639405628),(1674,12684894366),(1676,8523364145386782736542),(1677,1720444882751512638),(1679,1693419986183954488),(1680,130855843774632),(1681,1071985917487825052),(1683,2535519103596072269038510754144281),(1684,242662847204281874212022796308),(1685,12618144953603694714902),(1686,36573253062157757671997462),(1690,37782916629923850497703956),(1693,1720444883825385534),(1695,7932955736241568268447),(1696,11806479191216153337888),(1697,129756332286127),(1700,113811936993429),(1701,572025879401316411),(1704,17114652887),(1713,1062978719843868847),(1714,9150539925939548536882),(1716,6937163509908387632136418250014814),(1720,138553901154425),(1722,113812272791734),(1723,94909827262544455701856282),(1725,8191322758108935536795),(1728,115461787773155301506318398),(1729,1135024768069632083),(1731,138549740404773),(1732,1053944575909773375),(1733,1135009369202589759),(1737,12483272765),(1742,986394981894971547),(1744,102767992790143506276089924),(1749,169328549183493),(1753,68311282479222263150575779),(1754,1035930177400258623),(1756,14094366441083222614110),(1757,900822188578897983),(1759,8523251547150365376687),(1761,8486466154185934815321),(1763,128654135730282),(1764,136355146694762),(1765,7896062248094149165211),(1766,1035927978377003071),(1768,14094366441082954178654),(1770,12618036868861838139465),(1772,1144050657008746559),(1775,138554169589859),(1780,121510263587013),(1782,136347831435325),(1785,1103511666849964207),(1795,14094267337698205089876),(1796,8634112156673470488634),(1797,1878054926186635317),(1798,122060556394697),(1799,25502392365),(1802,9150512907099087233144),(1803,7822176161817625788475),(1807,841825826218405933860268695589),(1808,117660227125299),(1809,11806461176817845182512),(1810,1139540462862434491),(1811,963886880704323638),(1813,1860040527677186101),(1814,846779546229661850),(1817,11437526295343385714710),(1820,12544920994890564730972),(1822,1878054926186668087),(1827,112162871017627),(1830,139653412798585),(1831,11364248258245455994916),(1832,15495544278082228994074),(1835,9371999949412451016790),(1840,569519521387309357603501818011),(1847,38387010726461174886883353),(1851,968387181864665239),(1854,29621818896379103754469401),(1858,129756332130472),(1864,9371999958215322099796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2268668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd44ba82df15e9 0x4941a183eb0132 0x133c26c8969129e 0x1f40078851028a) (w 0x24fc0258979059e 0x1374475409981a6 0x49603e804b12f2 0x2f540a2c68f14f1)) (q (w 0x1fe44d38af5018e 0xa7c00781250d4a 0xd0c0258979059e 0x24fc5a881a712fa) (w 0x2644bd843f01a6 0x26648c804b12f2 0xdb44ba8a910451 0x24640c18b510d1a))) (q (q (w 0x25f436a86410dae 0x2644968d1f0562 0x55603e804b12f2 0x231c1c380e10991) (w 0x6c22a845116c6 0x18c42d888831382 0x21c324897512ee 0xac44be800f046a)) (q (w 0x6e04c892d0c82 0x25e40c1c1e1087d 0x63e04c892d0096 0x96c42583ef1c49) (w 0x1a3c6f989c10b5a 0x34c49f8b510d1a 0x34ec4bb86311232 0x131c0a3818f12ea)))) (q (q (q (w 0x19040aa89690036 0xac44be800f0daa 0x1f200dc099125a 0x34e025897905d2) (w 0x55622b84e91905 0x53e007814f129e 0xbb42f281c112e9 0x53c07082bf0572)) (q (w 0xa1419b804b12f2 0x1fe4508801b0a1a 0x24b4158897d01a6 0x33457c414f8132) (w 0x33e4207839103b6 0x23ac36f8ccd19ba 0x1f4267847f10a2 0x32dc10f804b12f2))) (q (q (w 0x53c4b488250e1a 0x6c1a283471232 0x285c53d8a1114e2 0x34c3fd87f91006) (w 0x25f4025897900fa 0x53404c892d0562 0x60c4ba401b92f6 0x264496896906da)) (q (w 0x1b92066c04b12f2 0xd8449f40d38f0a 0x293c00781a701a6 0x53409286a50ff6) (w 0x25e404c892d0036 0xf444bb400f8096 0x383c3868abf0646 0x2844066800f12fa))))) (q (q (q (q (w 0x1a943fd87f9149e 0x25e403e8851024a 0x5340258099125a 0x56c605400f8036) (w 0x74c0a5401b82ae 0x1f61a583f28097 0x2a7a04cc2770535 0x83c62240cd8b6a)) (q (w 0xd5c1b28a6303e6 0x227c15f40d3867a 0x16d42d9830f01be 0x4961428af1137a) (w 0xf320a6c5b90fd1 0x187430c8ab5088a 0xf8c278414f9722 0x1b44c7415787ce))) (q (q (w 0x60e075894482b7 0x63e1f0838d084d 0x8600f80210539 0x9cc08087211ca1) (w 0x74e00182cc839b 0x2dcc48a89ad00e5 0x83e53581728403 0x2ac03480030401)) (q (w 0x8a65d280648403 0x23fc2fa83591295 0x2ac03480030402 0xa144de4069941a) (w 0x218c62b80de8157 0x12ea100c46d050a 0xd0c42489150602 0x1b41668003141a)))) (q (q (q (w 0x8b6034809d0032 0x283411680091229 0x68a004c2cd0006 0x105422c8b7709d6) (w 0x1684311801900da 0x1a404e89150586 0x244b08849066a 0x642004c1d3059a)) (q (w 0x6740ab4069847e 0x2650680088347 0x385a0e9c5ef03e1 0x1b41668003141a) (w 0x7c600480eb0032 0xb5c5f180e90861 0x296c52b8b1881d3 0xdac13080e9013a))) (q (q (w 0xc6419e82d706d2 0x1b427387890ee6 0xb3400480eb0032 0x2834424807311ce) (w 0x24540f882cd0006 0xe1668003141a 0x1822004c10105fd 0x3a00cc60b0afa)) (q (w 0x9e442d406d814e 0x27616c82f080e7 0x14ea074c65905a1 0x2ffa075c203069e) (w 0x1ac30b41f18006 0x314143406b8c32 0x26341c98986845b 0xc17642378006)))))) (q (q (q (q (q (w 0x96600185368487 0x1734138841d1789 0x179412c425b8ff6 0xdac18f804a84db) (w 0x3fc0ed404b8632 0x118c2cf8a2e850f 0x24cc01a896f128a 0x3c3348a510bca)) (q (w 0x194c5a5866b014e 0xe0c20d429f8006 0x234c12a8a8f0746 0x16c457981710386) (w 0x14ac4064255814e 0x26044c18d630c42 0xc14f86531696 0x1494291804a855b))) (q (q (w 0x30643c487831016 0x1a2c38f802f00e6 0xcdc156859d0b56 0x25ac231827910aa) (w 0xc64053800f1696 0x24bc16789411306 0x19ac6ba82551302 0xbe001829f0ca6)) (q (w 0x194c01785510dc1 0xc2958980805f 0x168c2d2805c8097 0x269c39b87b100bb) (w 0x1fe4049862f0c5a 0x12c553880d0ff6 0xb3c017800d028e 0x260c42a83370632)))) (q (q (q (w 0x250449782791302 0x35d412a896b08c6 0xa7c3298b4b0cd6 0x69c00180a7001e) (w 0xf60d3803c805f 0x109455387ef1b85 0x24bc4a082cf04ba 0xc2c189811306)) (q (w 0x69c52985e504ab 0x19ac5a5803d005e 0x1fbc06d425d8ca6 0x25bc231859f04da) (w 0x9542c180a7001e 0xf401781a714a6 0xc329866b1696 0x1794476402f84ba))) (q (q (w 0x12602485d8807b 0x23c2053c0031301 0xc48f40db8006 0x976001896284ab) (w 0x25ba136c00309ed 0xc4aa429f8006 0xb36001898c855b 0x24ca168c0030d41)) (q (w 0xc4c342df8006 0xba6001885c85c7 0x235a176c0031211 0xc6e442f18006) (w 0xc7e0018d648633 0x35da19ac0030c29 0xc6f643578006 0xd6e0018dd886b3))))) (q (q (q (q (w 0x38521b0c0031811 0xc51943638006 0xdb600189e886cb 0xa0a1c3c00314ed) (w 0xc20c42838006 0xbae00182ea8727 0x1eea1d1c0030c65 0xc3f943bd8006)) (q (w 0x61e001818687a3 0x30521f7c0030939 0xc26a43f98006 0xd60018034881f) (w 0xa2a20ac00309fd 0xc619428b8006 0x16cc06f82be8007 0x106634a85b50392))) (q (q (w 0x345220dc515001d 0x14b4053441d82c6 0x61e0178186884f 0x329a21dc5b50fe1) (w 0x1f1c174443f8d3e 0xe7e274839e888b 0x2ab2211c1e10845 0x196c27944478cb6)) (q (w 0xb8623682e08897 0xf32232c69f0d7d 0xb0c04843cd850a 0xb0e5e3829e8123) (w 0x12ca233ce4f05c5 0x16c436c44738046 0x426087810888fb 0x39a243c01f0b51)))) (q (q (q (w 0x35a417140e788ba 0x12ce5ba825c893b 0x2e209fc13f0785 0x18420540b989ba) (w 0x5762aa815c80c3 0x12da0cdc45d0335 0xb2407940238046 0x38e34f80e281e7)) (q (w 0x3a02ec68700b9 0x11d400742c988de 0x102e23d800e8787 0x3a1fac3f5001d) (w 0xfb400743fd87fa 0x11be2b9800e87db 0x3a1fdc3fb001d 0x14c400744758a5e))) (q (q (w 0x12de299800e88f7 0x3a25dc535001d 0x158c00744c78ac2 0x134e2b3800e89a3) (w 0x3a26ac577001d 0x44c00741198232 0x436086800e8227 0x3a08dc11b001d)) (q (w 0x144c00744d99b3a 0x137e288800e89b7 0xffa007c517001d 0x13e420143ff89f2) (w 0x5627c80148807 0xb82009c4f90025 0x53403542e18ad2 0xfc634f83f080d7))))))) (q (q (q (q (q (q (w 0x2ee20aec17702b9 0xac401b417788ba 0xa463438290806f 0x172071c46d01c5) (w 0x6fc0cc405d8d0a 0x139e1398b6a837f 0x60c1fc84631685 0x952275c29f05be)) (q (w 0x55c28744ed8222 0x13ce0a1825489e3 0x69c27680370111 0x9fc1ce44ed89e6) (w 0x13ce3ce87b11936 0x1e7427983e70a0d 0x13d62f482ec89e7 0x262ff8009071d))) (q (q (w 0x28a27bc1010511 0x17f4285810101fe 0xbfa27cc6470c92 0xc5427b44fb8622) (w 0x136a27bc2fb0606 0x13fe5fc8acb1a92 0x5ae26f816b001d 0xbb2280c0350ea5)) (q (w 0x17d4156450b8bea 0x144634886c68a1b 0x11be26a846f0019 0x72426ac243056d) (w 0x144e1428ad9069e 0x60a28ac0bb01b5 0x46c0074517834e 0x74e12081d28a3b)))) (q (q (q (w 0xd92120c40b09bd 0x5a2295c62108ca 0x136a0b4c5a70752 0x3f426d43a99822) (w 0x1b742ab821e8a5b 0x3fc2ff81ed03b6 0x3fe17e82fb0202 0xc4c16f83f9078d)) (q (w 0xbb412e845d0306 0x14c629582550a5f 0x22fc10e862501fd 0x1c8440d87650efe) (w 0x56c1fc8bcd1c56 0xd417182e9006e 0x95418982df0672 0x14ac12e845d0306))) (q (q (w 0x171445f421d8a62 0x29c2d384150eca 0x974171845d043a 0x95418982df0a56) (w 0x2841ab421d8306 0x117c39d877f00e6 0x2f424381db181a 0x954189833905d2)) (q (w 0x131c29644158306 0x116c3bd829f06ae 0x97414b84e70eca 0x22fa22fc2550306) (w 0x10540ce81ef1412 0xfe4312862708be 0x87425b86c70d1e 0x14ac12e82e30c42))))) (q (q (q (q (w 0x45c16f8339006a 0xd940c182550626 0x1dfc40e80fe843b 0x18041ce81a481ff) (w 0x303439085af0c06 0x154426d41a588ba 0x2541e084008673 0x28e40a284c90706)) (q (w 0x131c26f84db0272 0xe0e1c18c5c873b 0x9920d4c1570351 0x8e61e383670472) (w 0xf0611082671569 0x6b414c8a8b0351 0x76c39d845d033e 0x18943138271074e))) (q (q (w 0x229c0d582ea8353 0x1d0c3c981a905da 0x1ec43b9871f0eca 0x95408b845d04e2) (w 0x6a617482df04ba 0x6a411187230cf5 0x1b3428d884b0782 0x2d4434882ef0c42)) (q (w 0x8e20d4c1a702b6 0xc440a5c8b70296 0x7cc3a3875d0352 0x1d944538af5074e) (w 0x1ec438f87730f12 0x45c312862704e2 0xfe40ad835b04aa 0xb8c16f82e9034e)))) (q (q (q (w 0xb34295825d08ba 0xd9a0d4c21d00aa 0xa7c13284c700b6 0xa940d6845b0362) (w 0x29ec4d3871f0f12 0x56c0ce88bf0eca 0xa9a02dc27100da 0x1dcc3b282a50296)) (q (w 0x1c843d8871f0f16 0x1d1c3ae805b05ea 0x9c417481db03e6 0x136c09a859680b7) (w 0x116c14f84c70297 0x16c1d387650e3e 0x1a3c18882d308aa 0x18943138b510d9a))) (q (q (w 0x9c41b283f9096e 0x18841ad8255022e 0x874295825d05be 0x16e17181a900da) (w 0x67622884d10b2d 0xd92018c4510061 0x12ec03241a98a86 0x11e41c541ad88f6)) (q (w 0x6c600b85b3077e 0x162c2fa838905d9 0x8760f082ad089e 0x1b240e3822f1b65) (w 0x88e349868f08f2 0x87400684a50bc5 0x37a40d8810f0446 0x9620d8c84b03c2)))))) (q (q (q (q (q (w 0x1ffa10ec0a702aa 0x6c410e844f057a 0xac425b85470806 0x9cc0d280fe843b) (w 0x60c12a8311067a 0x8743478b510d92 0x12dc312862702b6 0xba431083650562)) (q (w 0x97428d805b05c6 0xa1466340ff8352 0x1d2c19b833d0306 0x142428380fd0bfa) (w 0xa320d2c7210f72 0xae424382c1036e 0x59c3d1876906e6 0x326c00687b9061e))) (q (q (w 0x7e40fa827704ea 0x331c183825501fa 0x16c1748363065e 0x9bc17186270c4a) (w 0x12540ae80be82cf 0x7dc23982890e4e 0x2fe22d8317062a 0x2fc17f8009050d)) (q (w 0x1ee43de87a30f06 0x17fc324864709f2 0xa0413f881b0dba 0x60c19e84f304e6) (w 0x56c2a981a502ce 0x12dc42586250c4e 0xba41b283f90562 0x116c28d805b05c6)))) (q (q (q (w 0x6a412e80ff053e 0x2fe12482308013 0x190400181c904bd 0x99c1e6831107a2) (w 0x331c08c800d03ea 0x2d740c1828506c6 0x16a07fc2cd0d9e 0x13cc392415d8562)) (q (w 0x6de0b38183067a 0x12dc0d680ff02b5 0x19e207fc51b00da 0x13cc40d86dd0c82) (w 0x6940b38183067a 0x212c10683f90c4a 0xba4310815b06ca 0xa7c22d85850a36))) (q (q (w 0x242a880ff04ba 0x16c15882e300b6 0x69431281b681ff 0x190425280a70b4e) (w 0x212c10682670cfe 0x15b422e815b06ca 0x3fc263856b02da 0xb8c174862104ba)) (q (w 0x16142a8851b00b6 0x552004c1a90012 0x154c6ea40ff8102 0x60c07e830c82ab) (w 0xba43ce84f31936 0xc1c0c1416788ba 0x206c36e8337067a 0x8ac137862502ce))))) (q (q (q (q (w 0x154421e81a50442 0x2428d805b0c42 0x97422e884b041a 0xc1b284b70a86) (w 0x29c2d3815d02b6 0x39c27941a985c6 0xcf436e881b0f3a 0xf541c341b788ba)) (q (w 0x112424a84cb071a 0x55c33f84870336 0x59c283822107ce 0x207440d87a30f3a) (w 0x169c22e820d05d2 0x183c0ee8c9a82cf 0x103c0e980fd07ce 0xcdc1a283470612))) (q (q (w 0x9dc13a81670dba 0x60c16982550c4a 0x18840d2826f036e 0x834228842905d2) (w 0x9620b3c5a708ba 0x59c2a9829f01fe 0x151c2a1825d0006 0x56c25b851b1096)) (q (w 0x29c17181a902ba 0x3fe02d800906ca 0x19fc156826b0a15 0x212c07f865b0896) (w 0x1884004845106ca 0x114432d86788013 0x5763108e8481ff 0x165c0be8ce916d1)))) (q (q (q (w 0x9b20b3c1c102da 0x5840b1817d944e 0x166a0d2c5970b22 0x5940b8816f02fa) (w 0x9a40068167034a 0x1b3407f805b02ba 0x1a0c23f86210012 0x305c56840ff8c42)) (q (w 0x11fc06d83a30176 0x9541398457055a 0x3fc22a82d30306 0x188400486cd0622) (w 0xbc41a4843881ff 0x9541fc83af05da 0xcbc117822b0306 0x1b3402d85cd01fe))) (q (q (w 0xe7207fc0090c42 0x4d42cb845505a6 0xa7c36384c709b6 0x3fc22c845d08b6) (w 0x3fe00486210d9a 0x57600684a5189d 0x188407f846504b9 0x9a41a440ff86ca)) (q (w 0x17a42f382ed055a 0x93428884d482cb 0xd2422b8d4304d2 0x29c310816482cf) (w 0x115c33c416581fe 0xac4338825902df 0x29c310816500b6 0x34542cb405b81fe)))))))) (q (q (q (q (q (q (q (w 0x16c01884510102 0x2431083650d9a 0x113c68a85948013 0x16e08d84da8063) (w 0x3fe6df8e770571 0x59628d8d0d096d 0x6da0b8c4b70481 0x134426f417d8aa6)) (q (w 0x6b426f41a587f6 0x12422688070816 0x6b61fd86168353 0x192086c10d09b5) (w 0x72630b87b707ea 0x6b62d886650359 0x1c6a0eec4d309bd 0x16dc30b41f58b6a))) (q (q (w 0x21fc08d421d87fa 0x1f3210ec113043a 0x7bc18142238a3e 0x147c4d2817683df) (w 0x136c4ea8e468457 0x1b1c365823309be 0x388417e893c845f 0x115c1c484f48467)) (q (w 0x8e612c884b0c7a 0x112c34182210799 0x372c184422188ae 0x2ed420183630362) (w 0x143417682f104d6 0x29c25b85430442 0x2974348854705a6 0x103a110c84b0c7a)))) (q (q (q (w 0xa942ac8189047e 0x4c19b8509012e 0xc3418380fd002a 0xf941f381e700ce) (w 0x17ec00486090c16 0xf0433d40158d9e 0x1f743b980150c82 0x9c439087b10f72)) (q (w 0x954110811705be 0xb4c52e83f90d22 0x151c28d86cf0bf6 0x1174425863d0a92) (w 0x8e425b854304ba 0x19ec135852e802b 0x51c00c41898c7a 0x301c0c48641094a))) (q (q (w 0x60c00482e9022e 0x1c7c3b287210fba 0x117401a85fb07f2 0x150c425825504ba) (w 0x5411c80a7096e 0x88622b850c8313 0x6c4174817d053d 0x19e4320865b0806)) (q (w 0x9742a384b70a36 0x212c31e820d0a86 0x540c18239014e 0x5f62fd83f90312) (w 0x19041bb879f091d 0xa7c33d8553099a 0x100c17681b104d6 0x114411082ad0506))))) (q (q (q (q (w 0x24174817d08ae 0x212c31e85470a36 0x12dc2a1825d08ba 0x540c18239014e) (w 0x562fd83f90312 0x206c0f587db16a9 0x5f619e86dd036e 0x38320c4ce0d04b1)) (q (w 0x9641e781b18aa2 0x14040c141b7802a 0x4ec305422185be 0x17ec00482e90c12) (w 0x8e62f289508277 0x2642083c33f020d 0x130a11fc8771346 0x94c5d142418bae))) (q (q (w 0x94e2f88dba849b 0x126a071c37d01c5 0x4a0b5c16b09fe 0x4e0fc853f00ce) (w 0x19e0078bf909b5 0x23d212fc5e509f9 0xa7a133c8e91a36 0x56c06d818301f2)) (q (w 0xb2411740f985be 0x62c14d426d8d3e 0x2fb4189824f0192 0x24f40798e33114e) (w 0x156448b892b12da 0x15441368d1b04ce 0x36ac0ff86d714ce 0x1fe453d8a11134e)))) (q (q (q (w 0x338c08b86a50ff6 0x3da064c3bd183e 0x150c34f849b01c6 0x9b2071c46d09c6) (w 0xa7c07c80cf1992 0xb7c0ad80db04aa 0x2fac07183bd0192 0x1b2a064c543087e)) (q (w 0x115c439859b027a 0x1a7c06480e389de 0x3d427240c98a86 0xb2420b84de81ef) (w 0x309408e40f9898e 0xb420084de823b 0x7e40098307098e 0x4e03280c505a6))) (q (q (w 0x3064053833714a5 0x13b413883f902d2 0x33c03682e308c6 0xa7c15683bd01b6) (w 0x5a623685dc805b 0x2cf42d08037120d 0x17cc25e84590f62 0x45c1de86a50ff6)) (q (w 0x20cc596863b0526 0x2fac2a1869f0d8e 0x7e60648169087e 0x45c0fc802d05bd) (w 0xb60648169087e 0x4f401684ef19a5 0x1a7c41986c70c72 0xce436b402d8a86)))))) (q (q (q (q (q (w 0xa5c3b28a111a36 0x2bc06d8c4d05ae 0x2cb423240c984aa 0x128c2a1869f0d96) (w 0xcca0fcc5430d3e 0x1b2c23281390c7a 0x2fac2a1869f001e 0x245c2a9855a83ff)) (q (w 0x38ac281823284cf 0x24f46078313067a 0x94c36b42338aa6 0x2fac21f82670466) (w 0x1fe450887fb0efa 0x7fc129c4b10d4a 0xef404e81f906fe 0x128c1bf81fe83f3))) (q (q (w 0xc4c19e80c91806 0xa7c0c183f904e6 0x1a7c0fc815b04aa 0x3265f5843f0a86) (w 0xb241de809d04a5 0x9cc2c641f98192 0x95414f818307f2 0x32416481f902b6)) (q (w 0x38a064cbeb087e 0x162071c5430d3e 0x154c49e896b1cae 0x1a943fc8a111b72) (w 0x32607180c883f3 0xfc2071c1bd03bd 0xac406484e308da 0x19c24d402d805a)))) (q (q (q (w 0x6ee0dd85e08193 0x6f610e81190ca9 0xaaa007c3f5001e 0x346426441df87ce) (w 0x16cc1a7835101be 0x2bc42da8af1024a 0x7fe16b80da824b 0xe12038c0711801)) (q (w 0x77e3ce8cb703be 0xcea10ec00702a5 0x9d404c42538202 0x19041d280848133) (w 0x97e3b9825e84db 0x36a02dc40b00b5 0xf0c26f42839186 0x5c2143c4c7096e))) (q (q (w 0x44c3fa429393ce 0xff4169806500b6 0xa4e25b829307ea 0x3562ae80d510b1) (w 0xa6606a87ed0699 0xa6214dcabf1255 0x31da14cc29b059e 0x8b214dc45d072e)) (q (w 0x11c4006422d86a2 0x2ec16b8cd8857b 0x6c09742c181b6 0x9dc04c8473049e) (w 0x2fa00dc391099e 0x14e0ed80530aa6 0xee4447816d0259 0xbf61e18c7285d7))))) (q (q (q (q (w 0x347a17fc4d10019 0x229c495430387a6 0x32c67c8472861b 0x34ac0cd80bb19ba) (w 0x1e8c12e833501b6 0x154c40e87af0ed2 0xcd414140cb853e 0x66e12e829f08b6)) (q (w 0x3ee1b780fb06d5 0xa0e1e184c70981 0x25ac6e683e90da9 0x1ec18680f6861f) (w 0x1240d583a502e2 0x19042a885db0bb2 0x269c50886d50dae 0x45c03f86a50ff2))) (q (q (w 0x126226868d005a 0x12602483430415 0xb4c1b484550989 0x18e403dc6cd0622) (w 0x1a3c25b84db0226 0x346c570417196a2 0x1b5c320855102e2 0x1c0c3fc8a110daa)) (q (w 0x45c03f86a5100a 0x12460d4171805a 0x7d4205430d96a2 0x3da18ac4b7045e) (w 0xc52119ca110466 0x15442a586410092 0xc34508886f0466 0x1a943fc87fb0efa)))) (q (q (q (w 0x126016811700fe 0xc4422c8a83027d 0x29ec08b86cb045e 0x12dc3fc89a70ff6) (w 0x312c52f890e827f 0x136c26f80fd1912 0x4fc346868f004a 0x154411984b70092)) (q (w 0x338c2a5886f0c82 0x1fec3be830d183e 0x1a943fc89a71422 0x12c4016811700fe) (w 0x4fe2f28dcc8093 0x38240fc83130595 0x360436a817105ee 0x29ec0248dd1027e))) (q (q (w 0x1fe450887fb0efa 0xb408b807f0d4a 0x179418740498962 0x46426984da827f) (w 0xf620fcc4b702e3 0x19e40fa86c31746 0x2d443468b8b0d22 0xc361a186288597)) (q (w 0x1fe4508830f8daa 0xc5e32083350d4a 0x7e401681170596 0x1a345c58447001a) (w 0x2d44347804908ae 0xb2c18b8d208597 0x111c5c5800d03f2 0x115c5a8868d0d1e))))))) (q (q (q (q (q (q (w 0xb2e024802d022e 0x6742cb84d308d1 0x1b2c3638639027a 0x8cc4374317896e) (w 0x1fec3fc877d1422 0x137c31d88aa8467 0x19042a885d90cf2 0x152c437868d0d1e)) (q (w 0x8cc50884b7062e 0xb419a86a50ff2 0xb2c024811708ae 0x634095831e865f) (w 0x4f42cb855110de 0x1b2c36383110c72 0x12dc6718457005a 0xc7e09a84da831b))) (q (q (w 0x2e2c00684d30295 0x634346868f088e 0x25820c6c457096e 0xb0c68f8c030b42) (w 0x338c197818d0466 0x45c02482cb183e 0x4fc259418d805a 0xb4c12b89d8827f)) (q (w 0x3413484530d02 0x7e465d814b09a2 0x2d443478457096e 0x11741a1825a8467) (w 0x21344ad892b12d6 0x374407b85530aae 0x95e08b87f91422 0x12cc09f8d1f0af5)))) (q (q (q (w 0x1241198424827f 0x63408b813f04ae 0x11640a542cb805a 0x36e467185510f62) (w 0x95c50884b70596 0x2cf409f87fb0ff2 0x115c0168117031a 0x2a5c49140498092)) (q (w 0x25cc49b898b0b42 0x126016804912ce 0x212c36682a905a5 0x16c432886310f6e) (w 0x24ec5058914827f 0x243c1898924831b 0x1c411e834b06d2 0x338c08b818d0532))) (q (q (w 0x269c381854b14ce 0x1fe4402877d1422 0xcd4352418d8ff6 0x25245ed892284af) (w 0x1fec53d818d030e 0x79c09f8c1f04ae 0x173432885b10c32 0x45c31885fb005a)) (q (w 0x346c44d418d8092 0x154432087b70526 0x1a340c686d70daa 0x24a2149c04916a2) (w 0xd0c493892b02aa 0x5bc320830c8533 0x1b34169800f0532 0xcdc6e68b351096))))) (q (q (q (q (w 0x1fe439b8a110526 0xb408b818d04ae 0x18c45a886910d1e 0x3c71242938092) (w 0x2d443478631096e 0x12414980b28533 0x1b341d480248527 0x18c425b8bd7136e)) (q (w 0x25ac22e825a8553 0x99c68d895b1256 0x299c36b85510552 0x307c3fc8a110efa) (w 0xb408b8ce31b56 0xa4c05987fb14f6 0x45c016818d04ae 0x5fc2cb40498092))) (q (q (w 0x44c08d801308aa 0x131c0fc84db0f4e 0x4e5a8868f096e 0xfca0bfc2710221) (w 0x1ec40c6c34b0b42 0x2a145d6845d02fe 0x269c36a83cb0c82 0x45c3fd87f91422)) (q (w 0xad41d1417f8b9a 0x82a12dc6a50996 0xd0c0bf420b8846 0x45c346825b0416) (w 0x2d44024802d0026 0x136c7068e6082ff 0x12dc133c4c7050e 0xbda149cb510d1e)))) (q (q (q (w 0x360436a845d1c16 0xad63fd87f91422 0x50c13887b10c6d 0x1a9425984cb08ba) (w 0x2cf408b8343056a 0xb40bf829314b2 0x5fe5a8868f0092 0x1242f8837512b1)) (q (w 0x5fc726817f16a2 0xa4e5b0858682ff 0x136c14983831af5 0x12dc1e184c7050e) (w 0x98c28181ee856b 0x192413c824f0f62 0x7be3be89611276 0x7bc22e83ab0f61))) (q (q (w 0x7bc343818c83df 0x152c4378a670796 0x1fec3fc8a11134e 0x154412382cf0b9a) (w 0x28442a5886f0c82 0x754175418d8ff2 0x23fc4a5812d825a 0x73a0eac5f30be2)) (q (w 0x28f4152854b0d26 0x338c08b87731036 0x16ec2338942839f 0x11743d881ef8b42) (w 0x132c0e78a7b03aa 0x338c08b818d0d4a 0x63615a802d0416 0xee4537856d0331)))))) (q (q (q (q (q (w 0x31c0d5883f12b2 0x1ec40398b430ff6 0x117413c82cf0b42 0x259c49b898b1292) (w 0x12401682b5031a 0x38220c6c17f183e 0x36042a5845d1c7a 0x307c3fd87f91422)) (q (w 0x12dc1e182668333 0x152c05a82b2839f 0x1d942ab8559052e 0x10ac18987731036) (w 0x50c47187b10e3e 0x66425989c508ba 0x45c59e8c1f094e 0x73c0bf802d19c6))) (q (q (w 0x63452c818d0092 0x1f205ac18d1c9a 0x5fe50889a70796 0x12345eb82250395) (w 0x19442d8813f0c32 0x63605a813f8c62 0x19043db884b00f5 0x201450887030daa)) (q (w 0x2d4434686310ff2 0x1b542e788ec80f7 0x31c1538775103a 0x9c431b84c30f62) (w 0x271422e81430996 0xd0c03d84b30d4a 0x1a3c0e78117005a 0x2d443188df302da)))) (q (q (q (w 0x2e642a5407b94b2 0x5fe50889a702fe 0x388c13083490471 0x20fc4e2814311c6) (w 0x45c3c387f90966 0x24bc2cf8c948333 0x338c0cc817f1252 0x17ec016807b183e)) (q (w 0x73c05a81170c62 0x6347268049031a 0x1d2c2a981f88093 0x6ac2ed8641094a) (w 0x116c3d887731a0e 0x2d44347868d07f2 0x1a203dc25504e2 0x1294304860b028e))) (q (q (w 0x6ac0d085db0c82 0xe1c68383a70b96 0x1dcc3e587650fba 0x1ec438f872106ea) (w 0x1ec14f801308ba 0x1a3412a811704e2 0xb412e82e916a2 0xb8c00482df06b6)) (q (w 0x4e02483f902b6 0x143c29081010c09 0x13dc0f58607038a 0x88407386470c92) (w 0xd40c182e90aa6 0x1e8439f406988b6 0xbec0c580a103da 0x229c60388091896))))) (q (q (q (q (w 0x95408b831315ea 0x1d943c1879300d2 0x1c7c34587430ee6 0x60c16f845b0f62) (w 0x191c1594069806a 0x94c56880190206 0x45c1898c071896 0x1d943c187dd04aa)) (q (w 0x1c7c34587210ee6 0xa7c15a845d0f62 0x4c0c1803500d2 0xb412e82e90b9a) (w 0xb8c00482df06b6 0x4e02483f902b6 0x9643a585530465 0xbb4138835b08b6))) (q (q (w 0xb412e82550bd2 0x6602482df02b6 0x117412c81b10e95 0x9c400c829f039e) (w 0xd6c016825d04aa 0x29c0ad801505be 0x39bc06d40198092 0x1a60c182df08b6)) (q (w 0x73c145881b036d 0x60c01a8069053e 0x4c05380030032 0xb412e815b07f2) (w 0x4e02482e305be 0x1b74156864102dd 0x96200cc55302aa 0x6414f816d028a)))) (q (q (q (w 0x1de43d682a7018e 0x1c8434587b1103a 0x2d4414c8df308ba 0x167c12a82710c62) (w 0x79c2698540806b 0x1a343bf82fb0552 0x12dc0e78bd706c2 0xb7c12a82710c62)) (q (w 0x1d5c39740698306 0x2c7408180d90422 0x6d41ab82fb0032 0x1d8c3bf881d0ede) (w 0x1d3c0398219039a 0x11743cb87210d16 0xd40c1831300d2 0x97409f80a70b3e))) (q (q (w 0x45c31885fb005a 0x4c16f825504e2 0x4e024815b06b6 0x44c71682ff09b5) (w 0x7e425b86390d86 0xb4a01acb510d1e 0xd4024c6cd0076 0x12dc0fc84a51522)) (q (w 0x2d44347868d050a 0x207437e825680d3 0x2864ad8d1b00f7 0x28405ac1e11759) (w 0x31c19a819681b3 0x2a440e08641057e 0x39e19b895b17fa 0x4060e08d3f0ac9))))))))) (q (q (q (q (q (q (q (q (w 0xb6406c80b501cd 0x1a34142802d122a 0x1b5205ac06916a2 0xb0c548864100f6) (w 0x2a4460d407b8606 0x1fe450886d50c82 0x1a3403d81e104b6 0x212c1f7407b813a)) (q (w 0x372c5b480a5198e 0x2b6425285df057e 0x1a341428a910382 0x77c0b940a596a2) (w 0x1fec3fc8a110e1a 0x31c42a98d1f04ee 0xd1422e8901106a 0x36618c85f30b42))) (q (q (w 0x27417780a51792 0x1a405a807b066e 0x165a073c02d16a2 0x82433f81350d82) (w 0xc140e384510cb6 0x144c15b80ff02da 0xcdc07381010486 0x1a34142802d00f6)) (q (w 0x1ee05a806916a2 0x2a4405283510949 0xc52052cb510d1a 0x23fc3208a910d1a) (w 0x21ec2f98e070aa2 0x24ec48a833d0256 0x16cc05440b5805a 0x19cc33b8a910bc2)))) (q (q (q (w 0x12dc363831708ae 0xe0c0ee40a98382 0x1a3c54885df094a 0x12dc0e080a90d1a) (w 0x240429c8c708153 0x16846e340e78be6 0x2a405a8bbd01ce 0x2d603d84b70526)) (q (w 0x13240ce80e102b9 0x136c1c181350d1a 0xf0c2638287045e 0x1ec25b8293016a) (w 0xcf416c80a0816b 0x286016893b122a 0x299c625823d0545 0x1dfc711836b00b2))) (q (q (w 0x344439087891036 0x388449e8313179a 0x11741818917181e 0x31c13782be81cf) (w 0x24f42a9885918e2 0xcdc6c4833d0b42 0x40e0e0809d01ce 0x39c19e80d91221)) (q (w 0x1ec0508103177a 0x442050c013016a 0x1904548859d179a 0x1fe450887fb0daa) (w 0x1174443833d0d4a 0x2eb460d809d0746 0x1ec05a80a103c2 0xdaa03dc013005a))))) (q (q (q (q (w 0x262050c6d715d2 0x6e4127896b18c6 0x26632386d10c86 0x136c26f83ed1369) (w 0x246c04c8c70816b 0x1b4c5bf896b10aa 0xd1405a8551093a 0x1fc0508337068e)) (q (w 0x1344338407f967a 0xd240a5867904d2 0x1cdc381807e8133 0x95c3fc88051422) (w 0x115404c851908aa 0x13440b3800c80ff 0x2d4434781f90296 0xd436682d308aa))) (q (q (w 0x2dd204cc4b7050a 0xec188828500fe 0xd40fc86cd05a6 0xb45a882850d1e) (w 0x1fe25b807b0026 0x3a4419e812b1c0d 0xbda050c93b122a 0x3f419e80591896)) (q (w 0x2d611784db004a 0x4f420d819d0801 0x1b2c00b86390272 0x2d4347840b136e) (w 0x1df45088db90aa2 0x12dc14987fb0ff2 0x366267889a816b 0xb405080b50af2)))) (q (q (q (w 0x389203fc07f00f6 0x109201ac4b7006a 0x1b34185867701c6 0x100400b8035073a) (w 0x165c070800d08aa 0x11409a84c9033a 0x136c70680950d22 0xf0c2638287045e)) (q (w 0x1ec00984b700fe 0x8341c88486802f 0x146c4258165091e 0xc0c69d896a806b) (w 0x11742908a88808b 0xd14002838480ff 0x1142a98b970e1a 0x9dc2f2897f12d6))) (q (q (w 0x284439b89fb04ea 0x1fe450b879d0f62 0x117459e85790ff6 0xf2417780d90286) (w 0x1ec00b8b7503ca 0x214a002c09d005a 0x2de2022c84b0d8a 0x166c0b386390d86)) (q (w 0xe7c006834f008a 0x1a3c227828508ae 0x794022c4e916a2 0x1603d8013000a) (w 0x15e43fd8bcd1529 0xf2050c45d167a 0x50c050803d89ba 0x5c03d802d16ea)))))) (q (q (q (q (q (w 0x8740094005800a 0x160028e4d000a 0x2dd4016888317f9 0x3f427d4017805a) (w 0x1ee25b84db0d9a 0x4c00288830495 0x31042358a248143 0xc4447680b58176)) (q (w 0xa6c03f80350d9a 0x18c4213891b196e 0x285c00b829908ba 0x17942bc87fb14f6) (w 0x1904623807a81b3 0xcf443d80590aa2 0x2f5c4db868d004a 0x388a03dc631096e))) (q (q (w 0x246c1f986d5047a 0xd2070cdb51282 0x24445eb8cb70536 0x9622e8a17004a) (w 0x9cc1898c991469 0x1d54012833d0286 0x3840438a6b0512 0x2844381807b0796)) (q (w 0x1fe44028a7b0efa 0x5c2fd85790ff6 0x4c00280a101b2 0x1b140fe814e804b) (w 0x28401e40359096 0x4c0028017004a 0x131c01886cc802f 0x2ca012c4b70786)))) (q (q (q (w 0x8a002c005002e 0x29cc53d85cb0a2a 0x196c1e64017833e 0xe9458885d916ca) (w 0xb5400b87ad172e 0x97414f80a505da 0xfe43468009005a 0x1b0c31e806904aa)) (q (w 0x387c2e5401796a2 0xc65398a170f62 0xbc408080e506c5 0x78415685f505da) (w 0x12201ec5cd050a 0x4c01e80a5002e 0x56c1718015005a 0x5e0028b510d1a))) (q (q (w 0xf6053809904b1 0xa2419b8a030335 0x79c0f482ab060e 0x191413b839108e6) (w 0xa2c65b803116aa 0xa1417182e90fb6 0x97414f855308ba 0x65412640498012)) (q (w 0x31c19b82bf13b2 0x1eb440d8d2b0dba 0x18e436181210092 0x2d4414282e3002a) (w 0xa7c2a9825507f2 0xc40c786088093 0x1b3416981270fb6 0x179c15684570092))))) (q (q (q (q (w 0xb8c00a8009053e 0x97422e825507f2 0x11602282588063 0x29c001803d0062) (w 0x56c0168013002e 0x16841d74017800a 0x116c1d782ec8063 0x974009829f0152)) (q (w 0x141fc8255005a 0x1b341ed8a908093 0x1a341ce813505da 0xab411784db0bea) (w 0x1240f084c70786 0xb8c00a80130526 0x126002818302b6 0xbb2034c00504a9))) (q (q (w 0xc43e8874b04da 0x9cc0ad833d0b42 0x56c009829f0aa6 0x14016825d08ba) (w 0x9cc1ca82c08063 0xc40f082ad0626 0x4c024845d00d2 0x60c171802d04ba)) (q (w 0x106a018c005002e 0x18242a880fd07c2 0x1dfc3ee874b1896 0xcf414f836108b6) (w 0x12613980a70b4e 0x182406d8a650fb9 0xc4c024828707c2 0x54004825504e6)))) (q (q (q (w 0xb8c05385a70006 0x206c3ed813a8093 0x1b74290827f0502 0x24174817d0e96) (w 0x117417185a7067a 0x154c0c4829e80d3 0xc02480690aa2 0x5c0c18031014e)) (q (w 0xb8c00a802d04ba 0xe8a00bc00502b6 0xb4009833503c2 0xf40c14031802e) (w 0xf6016825d0092 0x5c024c02d0669 0xc40538013008a 0x115c1d14045800a))) (q (q (w 0x60c03485510b22 0x29c001803d008a 0x5400b84cb0062 0x9740ad801305c6) (w 0x6ba00ac02d000a 0x1eb42908a1714f6 0xd1418d8b970ece 0x9dc13a80cb0dba)) (q (w 0xa7c2a9845d05d2 0x97406d80bb05ae 0x11742cf80db1cfa 0x190432a814704ba) (w 0x1b34188825902de 0x4fc0538255005a 0xd200bc6310532 0x4c14280150c62))))))) (q (q (q (q (q (q (w 0x1a0a018cb510d1a 0x2da40b082b903ae 0xec2cb8d15083a 0xb4c22a828502da) (w 0xcd400b40358d9a 0x2d446f98031006a 0x54318802d0026 0x150200bc00502b6)) (q (w 0xaa45eb84d30d1a 0x1eb40f38019096e 0x1dfc40e8bcd05f6 0x18c414f836108b6) (w 0x9cc19e80a70b3e 0x6612a81830626 0x25426d81370991 0x131c1e186cd09d2))) (q (q (w 0x9625b8025050e 0x1a2c3b78ad101b5 0xc4c00c802508ba 0x167c00b818304e6) (w 0x18c412a813f014e 0x140ad825d002a 0x20e2002c02d0026 0x2ec5734013888a)) (q (w 0x5653d8a171386 0x306a00bc90501b5 0x94401b80198112 0x1ec412f4025800a) (w 0xb461081a719c6 0x9459e80050d9e 0xd600283b70063 0xd740b18a3b03c9)))) (q (q (q (w 0x15ac5d08b59006a 0xbc01280050062 0x9600282b1000a 0x6845ce88690145) (w 0xa6c58e818b0276 0x1e7c3b287df017a 0x73427387730f5a 0x276c3d8871f0e2e)) (q (w 0x1174174829f09d6 0xb8c1fc82df04e2 0x60c1898d510306 0x13b45298251066e) (w 0x14036802d04ba 0x22fa018c025022e 0x55a01ac1a10642 0x564152850f0366))) (q (q (w 0x87c083815101a2 0xd40ed81f30652 0x76403f829b0c8a 0x1e7c3b287930fbe) (w 0x1c7c3a187170ee6 0xba401880a70516 0x45c016825d08ba 0x2427682df04e2)) (q (w 0x1b401282e307f2 0x12241504031800a 0xa7c03984e70956 0xb7c138845d05d2) (w 0xcdc0c18d510626 0x13b40368a5304a2 0x45c016825d000a 0x6440688156806f))))) (q (q (q (q (w 0x11e457a86090302 0x2d2c12083370c82 0xd4024856b1742 0x1d943ef81d9074e) (w 0xa2c38f87170ee6 0xc42658037014e 0xba400482e307f2 0x1b4016825d08ba)) (q (w 0x9416f8271022e 0x14017800509da 0x143a002c0050562 0x116c48b4025820a) (w 0x2e14062402d922a 0xd628d84da8063 0xde47382dd1229 0xf7a01dc2dd1925))) (q (q (w 0x2ec694403d89de 0x9dc239404589ba 0x114024c0b904ea 0xd54386832280d3) (w 0x237c48b802d1c1e 0x248448e8923122a 0x1fe450887fb149e 0x1a944018a7101de)) (q (w 0x1ce0028335013a 0x361c6d080bb0045 0x8e002833511e6 0x6c0298345025d) (w 0x2ec65b8cf9072e 0x38e46d0870d0f62 0x26246ef88f31b06 0x284453d8a1712e2)))) (q (q (q (w 0x201438187f90e6e 0x1fec4018a7101de 0x1419a809d0d4a 0x1a943fd8a4f07ae) (w 0x222a00dc335013a 0xc941b64053800e 0x14c00d807b92ca 0x1404e833500e6)) (q (w 0xc441168d928037 0xecc20f847d038e 0x17640af8235042a 0xd54386841105ce) (w 0x23dc60d8e0f00ee 0x245446f8917005a 0x293c3fc89211246 0x3bc40287030ff6))) (q (q (w 0x274352880314e2 0x19442d88883066a 0xcdc25a4053800a 0x11f408780390572) (w 0x85462983b3038e 0x306c32885b10bb2 0x200c53880ef0dfa 0x29ec44180230486)) (q (w 0x27435287fb142e 0xc9405a4039866a 0xe461088f500ef 0x293c50b802300ea) (w 0x27435287fb14f6 0x6c0298883066a 0x6e00d888317fa 0x337467c852908e5)))))) (q (q (q (q (q (w 0x9dc3d18769199a 0x268c69a881104ea 0x8e05d82d7064a 0x102c3b68a1d1535) (w 0x2ac176814d164a 0x188400488830ca2 0xb5c05d81830046 0x56c14f83250826)) (q (w 0xb3412a825d01b6 0xcd4168801b05d2 0x9c4022401b800a 0x24d46ef88f31b06) (w 0xa440344023800a 0x2ec00582f50926 0x1a943fd8a7b142e 0x23a456188e08073))) (q (q (w 0x149c0ed803911de 0xcb43fd8a4f0a0a 0x203400986a50656 0xcd40118055022e) (w 0xcc44944023822e 0x259c473896512b6 0x1cc01180539092 0x6ac02b4023800a)) (q (w 0x1fe44d380f5051e 0x33c69686a5074a 0x237c48b802d121e 0x6c0118117066a) (w 0xbcc4d483f6805b 0x25c449a88f3019e 0x2a5a02bc005066a 0x238420880d500ba)))) (q (q (q (w 0x389c03b405d91d2 0x293c03a8a7b142e 0x31c2034c6a50ff6 0x9c41af808b0b76) (w 0x310c02e80bb00d2 0x29ec4d3873700ea 0x1a943fd87f9149e 0x45c19a80570026)) (q (w 0x15e002802d0036 0x8c02b81871115 0x6c01680530036 0x273416f4023800a) (w 0x97406d815b053e 0x6c01182cd04aa 0x784088401b800a 0x1408540238036))) (q (q (w 0x3bc01c81da805b 0x29c411380110a0a 0x200c195832d149e 0xb74571880d0ff6) (w 0x17c4472401180aa 0x784016801100a7 0x444418c1a8023 0xe8c0118bad03c2)) (q (w 0xbf2008c01b03c2 0x277c4898023898e 0x1449080550be2 0xb40948110805b) (w 0x137435287fb149e 0x45c00d891511be 0x31cc085402d8022 0x11422c845d098e))))) (q (q (q (q (w 0x24d46ef88f304e2 0xe40294057800a 0x131c1e181db18e6 0x293c28289df0a4e) (w 0x20343fd832b065a 0x15c02a80130d4a 0x16841114039822e 0x108c477828304e2)) (q (w 0x132c1d184dd0772 0x6c02b80550072 0xe60168011022e 0x125c68c84d90069) (w 0x31540b6847902ee 0x14f40fa8a1715fa 0x17d441f890b0ff6 0x23cc5d989570176))) (q (q (w 0xd600281290ca2 0xd4c0ed8527092d 0x16ec022846105ea 0xf0c34c826f1386) (w 0x2a6c62180750016 0x1fec50b8a4f14f6 0x2ec08b80130d4a 0x1bf41f540458b62)) (q (w 0x20c447088e5107e 0xb4401a804511ea 0xe8c0168011022e 0x1400d80390252) (w 0xe6002807a806b 0x23fc01c812d0745 0x4a45d640458be6 0x45c0168035008a)))) (q (q (q (w 0x492008c01b0022 0x8ac1c984c70786 0x95405d8005059a 0x7841d182d703c2) (w 0x97412a801b05a2 0xb6002801101b6 0xb401ac43105bd 0x56c16682e90012)) (q (w 0x97412a80db0176 0x142a016c0050022 0xd409482ad1106 0x36c0ad80bb005a) (w 0xba4166825504ba 0x46002801b0022 0xb7405d82731a51 0x146ef88f3128e))) (q (q (w 0x6c28f8a2a8037 0x11740d3802f09da 0x2d2c19a401b80da 0xdc01c402d8cb2) (w 0xb401784ed0036 0x28c435e401b8022 0x60c28f80bb063a 0xb3412e80db0012)) (q (w 0xbc0d3802d0036 0x14008806d09da 0x6e00281f08023 0xb626383c30985) (w 0x71c087840b1379 0x16c42ec82150766 0xfac49540358ca2 0xe60088142806f)))))))) (q (q (q (q (q (w 0x122022c0051ae1 0x293c00a8cdd1886 0x153422d87fb142e 0x1794476896b05ba) (w 0x38a00ac335008a 0xec0c98269007e 0xed406380df001a 0xb42278af10762)) (q (w 0x2a6c4a083c30506 0x200c50b800114e2 0x137405d8b8f0ff6 0x11421285e511da) (w 0x2ec218403b89d2 0x23b44c28855125e 0x5401d80450bca 0x1401c801105a2))) (q (q (w 0x140088d70802b 0x4400a81e48073 0xee18f8592802b 0xf0c26384e908ae) (w 0x44c41d81bc807f 0x28ac26e88ec808b 0x13b401c851f0bca 0x2dd4008801500da)) (q (w 0x172435e40158022 0x1e8c3b78811053a 0x147c01f40398f52 0x2a4c20640498a36) (w 0x14a401c849080a7 0x2f46704039865a 0x14a02bc32d0a52 0x1d429480bd0072)))) (q (q (q (w 0xe613a8689009e 0x11cc1ac8d2701b5 0x97416682e90072 0x95413b82750d12) (w 0xa7201cc005002a 0x310c40887690a2a 0xb3401c832b0342 0x1400a825d04aa)) (q (w 0x36c2578c928073 0x92436a82450baa 0x7cc00e82890c9a 0x1f4c3cf808f0082) (w 0x1ec438f87330f5a 0xd8422d83ad103a 0x29c2cf82e9053e 0xb3402b815b0792))) (q (q (w 0x124670401d800a 0xb3400e83590a2a 0x29c2f4825d04aa 0xe400a8011000a) (w 0x172c24286bc803b 0x1da44e4871f1022 0x68414a876b0eca 0xe400e862f0656)) (q (w 0x167c12e8255059a 0x140088015014e 0x7600a825503fe 0x2a6a01cc2730a2d) (w 0x1b422e82cd191a 0x167c28a80050072 0x97412a801d014e 0x29c12c80150022))))) (q (q (q (w 0x125200ec0150022 0x12405d89cb1436 0x974166833501b6 0x1062e280050d12) (w 0x20443d180490929 0x36c05d83590d72 0x97412a82cd066a 0x9543448041000a)) (q (w 0xa32020c015003a 0x171c1ac86b91332 0xe441cb848b0b86 0xb3417482770082) (w 0x7400a825d04aa 0x120c3154041800a 0x120438f40498912 0x12414b8ce10eca))) (q (q (w 0x1412a82cd06b2 0x29c2cf825d0082 0x964008801d002a 0x4600a8011014e) (w 0x5400ec1ff04a9 0x115c0fd40118022 0x1cdc5978a26802b 0x153451087f9066e)) (w 0x237c231855309ae 0x20c1e1122e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,1053968765165699183),(2,253),(3,1144041311227420798),(4,15704457325),(5,1387139475112747028),(6,13825851550),(7,71335294317885145298198618),(8,212),(9,12214534149),(10,71939794170728999030186152),(11,1396181861021474871),(12,140203236065401),(13,1376380),(14,983097),(16,1387141674337476613),(17,127008023060570),(18,57494830689966074747796259325390061586),(19,520008948342187202870274350432828782837764),(20,1787965339641208836),(21,117112149319766),(22,118761685434458),(23,2089195),(24,8781690634857973506227),(25,1040456322922045591),(26,9003069580889776644186),(27,8519141926881326549292331687124996),(28,140195786039347),(29,8191345279406412791898),(30,959381083329691784),(31,120960709107802),(32,4685734325653920409692202303160372),(33,1376393),(34,129205166891098),(35,14943574136288721600516),(37,126458199326809),(42,15704498285),(44,210015244632123),(45,8191345267310241005658),(47,4686035974915774267396),(48,14497259725),(49,14353287334229588009006),(50,13691617436),(51,8634067133876034289754),(53,8781713157805590405275),(54,2089050),(55,1648378493627318303),(56,4095654622004349616158),(60,873801142919995547),(62,63476924660175675225109633277454860318),(65,73752592536779442850463906),(66,1071983718196240553),(70,17114767591),(71,115465033918149040544563231),(72,1387177408398270484),(73,1697925783156621341),(75,13020446739),(77,6510928334176216541603665642192949),(78,991289),(79,990910679572709445),(83,15436021862),(85,9003069580890380656823),(86,63475763668198435427893396),(95,14353287334229856469083),(96,10182981046451145187346),(97,959373384130732181),(100,604185469449253317021290152026),(102,140203236073635),(105,520003631430117401962648896046818329329668),(107,10256632915856673923090),(109,983064),(110,968380583385489559),(112,7748672819740178133984063173476382),(116,17114652855),(117,8781708627814798188713),(121,115463853326546462927396911),(122,139650191056948),(123,115461787683056914975645748),(124,73752592536780543167627354),(125,96725281468821115693760544),(127,69823399110542519138967730),(132,63475763690716433900347540),(133,138551887888505),(134,8191345276104454938714),(135,13020618931),(137,102814874558554),(138,873801142920011931),(140,102815008776282),(141,873801142919979098),(142,70730056225926539024695346),(143,14295916706),(148,129208120172745),(149,14130750945498612850741),(153,28110846098317550266187780),(160,1135011572252819605),(166,1071986469458370723),(169,17047027838),(173,17046683768),(180,17114521813),(181,4949487365728283173038411073364058),(182,14967038126),(183,15973843145),(184,990907379293085786),(189,1297054836638056472),(193,12483231802),(194,1693419986183692313),(195,129208119795838),(209,2170443155347193345397224215035908),(210,1058466872805679194),(211,2089147),(212,4827795387311366700611578394648666),(214,1062978720179544154),(221,1071983718196125859),(223,1040440377319170206),(225,17114587310),(228,71939794188743396600021082),(233,23576378033471526839533598),(237,1747438439814627332),(240,127008023060663),(241,314474551197998042845618143236),(242,15436677241),(247,169340495675491),(250,130857387237539),(251,1783467236833591300),(256,73753145934598053570207895),(258,1823999633479925764),(259,1805985234970443780),(260,70729171052474814881349786),(263,14463967798671845343323),(265,14499703851815465615364),(266,15772475558),(267,96725429042773705840017453),(269,126941897095514827610562564),(276,71939794188743397942329500),(280,14353287334229856444462),(283,9298212921440498843690),(285,96725281459813916304801824),(287,14020669548878780940341),(289,1515688),(292,210015244501039),(298,983092),(306,1369121227842879528),(335,14362280022),(337,351306061917151256),(342,13422755912),(343,1747423596542001192),(349,37783396461459591959871513),(350,8670897558983346995354),(353,14362673238),(354,990910679237255319),(355,28110846098317549125206020),(356,14295916634),(358,16912449656),(365,1062978720179552432),(367,12214796342),(368,127008023158991),(369,15704457322),(370,1711436583984865309),(372,983045),(373,1071983719337238697),(374,11275272232),(377,1144052856032034879),(380,127007418769566),(384,15772475431),(391,115461787683056914975801435),(396,15704850538),(397,255041944849009797557095907332),(416,130853629141101),(428,8389591101),(429,139650191523903),(433,927846539149631608),(444,990910679573102740),(445,1040449725718405215),(448,122060086517932),(449,128656552321223),(450,57491017589530227767376192838092308498),(455,1751970081485447198),(464,927846539149631646),(477,549710667370027351063374610590),(478,14362935385),(482,1396148323836420118),(485,210015244476447),(486,927844889882189994),(488,76776087245034536940830780),(491,208922913775669),(494,118211795869897),(501,126941897095547263136473092),(505,115457101723629448165965854),(506,129206375243866),(508,15704457315),(511,927853687049044059),(515,11806479191216153337904),(524,8523418197379478118575),(528,14094753694017871347743),(529,127008023060534),(530,15436415097),(536,4686035974915774119940),(538,1751961284318208030),(539,12618253041643951898694),(541,1040449724912836771),(547,127008761307337),(551,972895731106373791),(564,1040445876957683870),(567,122609976328282),(568,1058448729051619482),(570,14832803930),(571,127008090284227),(594,16040911006),(600,139651399532665),(607,1040455773166674121),(611,14967038042),(616,14966972506),(617,14966579290),(621,999920077649428570),(623,999920077649821786),(630,2089012),(632,470968576149794289298120272882238476140548),(642,208922913775708),(654,66498668621149352527937626),(670,129208119845033),(674,14832804012),(678,1693419986183716889),(698,314474552895247135107103293463),(711,1022438076189417620),(736,972894623742074901),(745,16913113277),(776,4686036004055584063548),(783,210564866211893),(788,115461787683056913834795062),(795,125736255201750653824589877),(810,16040943774),(819,309517654212945820042580606996),(854,999917878962200774),(893,229256563884124),(894,3449209),(897,3547457),(899,1720444884026613847),(910,1040453574143418569),(912,231453774987314),(917,3186967),(923,3383639),(948,3449141),(954,3449143),(968,3383643),(973,14094370921041806483550),(974,3416411),(978,130305551278274),(983,3449175),(984,229254751731762),(987,1071985919098577069),(991,2580789),(999,3449189),(1004,208915598770235),(1005,3416427),(1007,3481963),(1009,3187055),(1030,4612231013361833705528),(1043,6862945468884949237848),(1045,15237582610421116452943),(1053,15906726044),(1059,71939757254703061325463722),(1071,1071985916682657955),(1073,1099007515990450354),(1079,1720477324451766366),(1085,210015244501051),(1087,1071985916481134748),(1089,129208119910569),(1093,139649252049017),(1117,4612172439626495467540),(1125,1387177408398270500),(1233,208915598770229),(1235,3383607),(1241,1062978718233223331),(1255,11363464596172608782371),(1264,563010433742094389),(1265,1630371791967707210),(1267,1071985917487964323),(1271,11363757331797856657444),(1276,8781690634857973399710),(1282,1040449725718405270),(1287,8523368656685273522371),(1288,3383679),(1292,4686036004052966744086),(1295,210015244501047),(1296,38387859294705713016143897),(1307,140202162692246),(1319,3416445),(1331,210015244378174),(1341,3416373),(1350,11363685296194319745077),(1352,1071983720075288745),(1367,140201625723056),(1368,210015244632111),(1385,208915598639157),(1388,127008761045161),(1406,15772475590),(1407,208915598762044),(1418,963880284776161431),(1426,11363464596172608708628),(1437,11438116350465978368062),(1449,140201692618921),(1460,824256599485063327),(1483,12618144953603694714950),(1508,11275280436),(1522,3137857),(1529,1103511114074251439),(1549,13423149177),(1551,139650460467263),(1554,15704285236),(1568,1387141674135920659),(1569,208915598319661),(1576,14094276342698436444246),(1577,1071983720075288751),(1578,130857387614403),(1581,14647093112288856678418),(1586,1071983720075288739),(1590,127007486189734),(1604,117661368910023),(1607,4612172441275964235802),(1628,231452701007907),(1631,11363640238757300838436),(1633,1342104577746755623),(1635,855786745484386458),(1642,1062978718635778217),(1649,12483739699),(1660,1387139475112828948),(1667,11437553313642615029798),(1673,14020660531781639405628),(1676,8523364145386782736542),(1677,1720444882751512638),(1681,1071985917487825052),(1693,1720444883825385534),(1696,11806479191216153337888),(1701,572025879401316411),(1720,138553901154425),(1733,1135009369202589759),(1737,12483272765),(1757,900822188578897983),(1765,7896062248094149165211),(1766,1035927978377003071),(1775,138554169589859),(1799,25502392365),(1809,11806461176817845182512),(1813,1860040527677186101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2268668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4cc0f384090c19 0x293c3ed8505079a 0x1fec18883271b26 0x237c26b854d101a) (w 0x4423f81e1122e 0x24740e08c6d1072 0x24844418055184a 0x23dc4898041000a)) (q (w 0x10649185f30be2 0x12650280dd0949 0x4a448b8a2111bd 0x248c490805500a7) (w 0x17c4489804101ea 0xdec50f4057800a 0x176487892301ee 0x330c1f380291a0d))) (q (q (w 0x13c2014c60b0c12 0x524231827d04f6 0x156407d8917023a 0x19041c7864905d6) (w 0x74448e8c250052 0x20e429181f703b6 0x1adc00289210a4a 0x1f643ac876100a6)) (q (w 0x1f6c3818e0f008e 0x20843ba8a4f0f3a 0x15c02e881d1036 0x4407a85f11226) (w 0x243c49188391242 0xa60028bc90082 0x3403284d30219 0x115c16d8cd504d6)))) (q (q (q (w 0xfd40d682c908ea 0x1542d886510c2e 0x1449080110c42 0x44c43f8382808f) (w 0x16c26f84db0376 0x24442a88641080a 0x1f6450f86d5058e 0x24c5278a111c1e)) (q (w 0x20e449087fb0ff2 0x15343fd86fb000a 0x13bc48b8a0f11be 0x11fc23a802308ae) (w 0x11c00282c91242 0xa407a85f11226 0x10448789230022 0x115c01e40299792))) (q (q (w 0x194400a8618807b 0x1542d88c1b002b 0x11e310801b0083 0xf2c118838f1561) (w 0x118c2a9850880a7 0x14940bc812309c2 0x1d6c3d981db0476 0x12e404b80d680af)) (q (w 0xcdc47d843310be 0x352c50f82490c9e 0x154c3838d1b0a9a 0x1944094890108c6) (w 0x1cac3f180530632 0x172a02ec3cb0b9a 0x151465f80af013e 0x1a610681a119f2))))) (q (q (q (q (w 0x3c416184310845 0x15c027817b030a 0x1d143ad80690476 0x1e4438183cb00ba) (w 0x1da43d786fd1422 0x204440588150f9e 0x283c19289a3101a 0x306c41a845709de)) (q (w 0x11c00d85f30be2 0x54c014801108fe 0x10ec02482ea808f 0x1262778457141e) (w 0x255c47984d712e2 0x10da02ec6a50be2 0x70404282bf074a 0xcdc6c582f3050a))) (q (q (w 0x154c3838d1b0c82 0x1439b8a1108c6 0x17c4024895680e7 0x143fc807312e2) (w 0x1d626b88f280e7 0x11c008807300b9 0x924038405d800a 0x154c383882b011e)) (q (w 0x1ce39b8a1108c6 0x118c04b842f0049 0x31443cd806f0c9e 0x96369824910de) (w 0x1d040128553006d 0x220c10282070fce 0x268c2e680550c5a 0x284422b84ef141e)))) (q (q (q (w 0x249a012cc4305ca 0x24441e403787d6 0x188c4418025003e 0x344a00fc9a300aa) (w 0x211401b83251106 0x293c00885f1003e 0x14000879d14f6 0x5b406e84c2803f)) (q (w 0x2bf429e81f51a32 0xf5c012c4770ca2 0x4400f846d09c6 0x1fec3fc86fd149e) (w 0x7e02e80470052 0x185c21485d307fd 0x1ac31480710612 0x307c1a183450062))) (q (q (w 0x142d885cd066e 0xfcc079892a80d7 0x269c1e5806b1a36 0x316a035c5cd1422) (w 0xa740fb827701e2 0xb941b88021052a 0x1ac40587870eca 0x220c32882db04c2)) (q (w 0x188c317862d0b8a 0x283c23f862100aa 0x1a9419284cb0022 0x174014801f008e) (w 0x9940e9840680df 0x192432388bb0016 0x5ec4f1860d01e2 0x15c11d804f07c6)))))) (q (q (q (q (q (w 0x168402987450eb6 0x1c0c3c888130fbe 0x20443b48021102a 0x202c50883cb064a) (w 0x135c477400b9346 0xb14006402192da 0x30c05684290406 0x1e40388847023e)) (q (w 0x307c1a2803110be 0xc62d885cd066e 0xc4203823d07e5 0x20ec2a2830f0b9a) (w 0x220c328806b0c6a 0x1a41e5800b0042 0x1f3c3b48a110e06 0x268c408880b102a))) (q (q (w 0x115c507832500de 0x744014801108fe 0x132c2f8805d008e 0x1a941de801f0d4a) (w 0x1da40344021803e 0x268c00588110f9e 0x1544a983250017 0x842368049004a)) (q (w 0x744014801108fe 0x132c2f8805d008e 0x12c200fc01f0d4a 0x1c8423189730092) (w 0x1684138823f1022 0x61c003898b126e 0x11c0148011003e 0x6fc2374007800a)))) (q (q (q (w 0x1c741dc8a050066 0x10c01e401f897e 0x562d880148043 0x21ea018c6210081) (w 0x7bc47d8e2b0952 0x1da450885f30586 0x364c35c88111016 0x16d46324033904e)) (q (w 0x19c08c811b094a 0x20ea019c033007b 0x12640e389f90212 0xd410a8c53002a) (w 0x8401985b10ca2 0xb2422b84ef141e 0x15d450c403388ea 0xc9447c880d0686))) (q (q (w 0x17cc60d89010066 0xa4008801b0062 0x136c08c82f88037 0xc623a82c900b6) (w 0x1c00d80231835 0xb2401e80208037 0x424006403388ea 0x314c0e3883b0932)) (q (w 0x85400a80ab088e 0x8401985b10ca2 0xce1648457141e 0x7d42d98c890a39) (w 0x34a01aca91010a 0x13402882170f7e 0x8f421a875b04ca 0x26c711842106d6))))) (q (q (q (q (w 0x4ac02c887b14ce 0x251c6c582730626 0x32201ec00510c2 0x2a440fa868d0236) (w 0xb2423a8171094a 0x1062778457141e 0x10e00282f31675 0x269c02188830081)) (q (w 0x25c426b86a50ff2 0x7e002801f11e6 0x42a018c4770061 0x74401e8011003e) (w 0x1401480070036 0xf658a8208803f 0x1062698b690b25 0x2a44346816b0b1d))) (q (q (w 0x220c0878041094a 0x283c23a82c90382 0xea020c4ef08ae 0x15201dc4750592) (w 0x1844006862119aa 0xec2a884d309a2 0x13bc22b8041183e 0x192407882a28083)) (q (w 0x323c02c8d4114ce 0x24e46dd89531176 0x205450887030be2 0x15435c880d1016) (w 0x9627180248087 0x32023c5b10351 0x134c26886110682 0x307c01280470aa2)))) (q (q (q (w 0x10402188830ca2 0x4416480291b26 0xec2688468804b 0x11d40b884ef08ae) (w 0x3e201dc0110592 0xd454884e30d1a 0xb2423a8171094a 0x1bf42f88036806b)) (q (w 0xc2009c6a50026 0x132c1de84c705c2 0xec01a80110026 0x7c0088029004a) (w 0x222c009c01b000e 0x23d46c982ba8037 0x6c0c3803b00aa 0x4c4c8802312e6))) (q (q (w 0x4c2588005000e 0x140b48970800f 0x1fe403a86a48027 0x251c00984631c56) (w 0xbc6ef806d034e 0x1c2768011000a 0x6600c80068027 0x253200dcd930d71)) (q (w 0x1a0422b87a518aa 0x1514231826b0cf6 0x16ec24f84a10e42 0x1da445d89ef015e) (w 0x1a04135863e803f 0x24e422b816f00c2 0x1bf435284cb003e 0x47c671801b1022))))))) (q (q (q (q (q (q (w 0x33402a80e9011a 0x1b432c802f034e 0x4c2f8801909da 0x1e0028011000e) (w 0xffc6914013884a 0x218c2e98139005a 0x80c5f983070402 0x19540068471069e)) (q (w 0x138c142844f07ba 0x1c6b84019800a 0x1cc3fc401b800a 0xa7406084d70a9a) (w 0x118c3d882770b8a 0x29ec1928a8d15fe 0x18b417282070e52 0x7e5278c431346))) (q (q (w 0x171400c88cb125d 0x7c4b5802b03ca 0x29ec42a801108fe 0x25fc00089411346) (w 0x246c1928a4f15fe 0xe84497401f800e 0x10c42688695198e 0x195426d81c900ca)) (q (w 0x11400781210262 0x7c16482c702e2 0x25fc310862d0a36 0x310c4d18ad31282) (w 0x11fc527800115fe 0x246c19288550022 0x2c4bf400f800e 0x132c192847f00aa)))) (q (q (q (w 0x3734138807c8017 0x17ec0708019125e 0x44025846d0016 0x1a943b9801303a2) (w 0x246c192881b0842 0x1fec0f285f10f12 0x1c00d8985001e 0x11d401f804a8017)) (q (w 0x1fec35281e50016 0x1c0088985001e 0x1954075400b8036 0x2e2f2800a801f) (w 0x340b08a370095 0xe042cc826b155e 0x79422b8b530386 0xc94212880d0996))) (q (q (w 0x144c1802f00aa 0x4400584ed0bca 0x18bc1094007800e 0x4e00282cc8017) (w 0x50200cc00507a1 0x1411b401b800a 0xafc1e4803c800b 0x2140fa85f91b96)) (q (w 0xa142e681d10382 0x67c0d082ae803f 0x78c2108435047a 0x206c36b84070daa) (w 0x9cc000833d0f12 0x1ab422089e68047 0x3c0b683bb001a 0x138c236844f0caa))))) (q (q (q (q (w 0x1140d282bc801f 0x96164847502e2 0x8ea014c7b70451 0x1d74107817517ca) (w 0x484221800b0b26 0x20c34680290c2e 0x340a6867d04d6 0x335431781d10caa)) (q (w 0x2b2005c4570c42 0xffc4d9811f022a 0x6c1bc83990736 0x2c0408351058a) (w 0x115c01282850c42 0x9dc1c286d68017 0x1c84508879107c2 0x1904325864d0c36))) (q (q (w 0x18d40fe88111016 0x146c2a286bb0032 0x660c1815b0026 0x3420c8ad90485) (w 0xb84227836301fe 0x36142846d09c6 0x6e008803b0069 0xba4009830100bd)) (q (w 0xba418e80228053 0x3b45cb402b8026 0x1d6c18d823b0972 0x1c0c03180691882) (w 0x1da43d78cb91422 0x20541a283470f9e 0x268c30888111016 0x154c00c80db0016)))) (q (q (q (w 0x3c012829f08c6 0x60c053859f05d2 0x56c17684ef0056 0x2e009835904aa) (w 0x10b40e98275139d 0x1a421086d31a76 0x1f3c3b48a110e06 0x2784408880b102a)) (q (w 0xb8c00180051346 0xac1ac800b0012 0x17a40ad82550026 0x29c2f382ad09de) (w 0x1b52001c011000e 0x78c2e885c50c3e 0xb7c138835b00be 0x95400982e90006))) (q (q (w 0xe00380a702b6 0x1f7c14a81a313c5 0x204c05880b70ed2 0x1635e86671022) (w 0x2fc32087d7003d 0x184450883370da6 0xa7c4d185531016 0x3400d800905c6)) (q (w 0x8c0c180111106 0xba4009825506b2 0x138c31b400b800e 0x116452784ad053e) (w 0x1c844d18a190c22 0xa410d800907f2 0x56c16f835b04e2 0x422007c2e90026)))))) (q (q (q (w 0x20ec08f80210932 0x71c4fc85450106 0x85462987b7002a 0x13bc50785b10ca2) (w 0x1704013401588ae 0x28443c885cb164a 0x204440587cf0ed2 0x5400483f91346)) (q (w 0xab427780330aa6 0xa7c176819f0bea 0x60c007800d0016 0xba400883590046) (w 0x1c0ad82550026 0x1406d40038006 0x83413586810c82 0x70c2c883810a36))) (q (q (w 0xab422b84ef16a6 0x29c2f482ed0bce 0xe403682e90022 0xbc00482e304aa) (w 0x1c00983590006 0x28dc00b829e800b 0x3a416f83c5018e 0x43b981a70306)) (q (w 0xc00281a70306 0x1c12a80130022 0x404e801c8003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h58 h59 h61 h64 h76 h90 h112 h114 h120 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268668 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1043,(R Z1901 u69 69),Z2706⟩,⟨⟨(R u71 Z312 71),Z3955,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1235 57),Z2118,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,(R Z1453 u61 61),Z2285,Z3337⟩,⟨⟨Z792,Z4155,Z792,Z792⟩,(R u65 Z1676 65),Z2434,Z3595⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3886,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u1 Z379 1),Z3977,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1334,Z2167,(R (R Z2998 u90 90) u114 114)⟩,⟨⟨Z633,(R Z4061 u90 90),Z633,Z633⟩,(R u32 Z1492 32),Z2336,Z3388⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),(R u57 (R u50 Z2493 50) 57),Z3708⟩⟩,⟨⟨⟨Z164,Z3911,Z164,Z164⟩,(R u7 Z1124 7),(R u71 Z1997 71),Z2806⟩,⟨⟨Z443,Z3995,Z443,Z443⟩,Z1375,(R Z2217 u123 123),Z3201⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1540 32),(R u112 Z2366 112),Z3446⟩,⟨Z933,Z1789,(R u50 Z2551 50),Z3749⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3935,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨Z519,(R Z4017 u76 76),Z519,Z519⟩,(R u32 Z1393 32),(R Z2245 u48 48),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z717 71),Z4118,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1585 u96 96),(R u112 Z2409 112),Z3550⟩,⟨(R Z1001 u116 116),Z1852,(R (R Z2645 u116 116) u123 123),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3959,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1258 121),Z2130,(R u57 Z2928 57)⟩,⟨⟨Z607,Z4045,Z607,Z607⟩,(R Z1477 u125 125),(R Z2299 u61 61),Z3352⟩,⟨⟨(R u1 Z804 1),Z4160,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1685 65),(R u112 Z2468 112),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),Z1958,Z2761⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u59 59),Z2171,(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨(R u6 Z642 6),Z4066,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1497 32),Z2348,Z3417⟩,⟨(R (R Z897 u90 90) u114 114),Z1754,(R u57 Z2502 57),Z3715⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3917,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2821⟩,⟨⟨Z477,Z4003,Z477,Z477⟩,Z1379,(R Z2222 u123 123),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u7 Z688 7),Z4089,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1547,(R u112 Z2371 112),Z3472⟩,⟨Z942,Z1799,(R u50 Z2560 50),Z3763⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3940,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u120 Z1196 120),(R u57 Z2081 57),Z2846⟩,⟨⟨Z528,(R Z4022 u76 76),Z528,Z528⟩,(R (R (R Z1422 u76 76) u90 90) u96 96),(R u112 Z2254 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4123,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2413 112),Z3566⟩,⟨Z1008,(R Z1875 u5 5),(R u52 (R u50 Z2651 50) 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2729⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3967,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1275,(R Z2140 u58 58),(R u121 Z2934 121)⟩,⟨⟨Z613,(R Z4049 u90 90),Z613,Z613⟩,Z1481,(R Z2323 u125 125),Z3375⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u50 Z1701 50),(R (R u112 Z2482 112) u128 128),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u120 Z2781 120)⟩,⟨⟨Z424,Z3985,Z424,Z424⟩,Z1350,(R Z2191 u59 59),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R u6 Z651 6),Z4072,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1517,(R u112 Z2357 112),Z3432⟩,⟨Z909,Z1774,(R u121 Z2525 121),Z3722⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3921,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),(R u120 (R u112 Z2045 112) 120),(R u120 Z2833 120)⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,Z1383,Z2227,Z3231⟩,⟨⟨(R u7 Z697 7),Z4107,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1572,Z2382,Z3512⟩,⟨Z951,Z1832,(R u52 Z2601 52),Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3945,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1220 57),(R u121 Z2098 121),Z2858⟩,⟨⟨Z540,(R Z4029 u76 76),Z540,Z540⟩,Z1429,(R u112 Z2261 112),Z3320⟩,⟨⟨(R u71 Z732 71),Z4130,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2418 112),Z3572⟩,⟨(R Z1025 u5 5),Z1883,(R u52 (R u50 Z2661 50) 52),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3973,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1293 u58 58),Z2163,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z622,(R Z4054 u90 90),Z622,Z622⟩,(R u32 Z1485 32),(R Z2328 u125 125),Z3382⟩,⟨Z840,Z1721,(R (R u112 Z2486 112) u128 128),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3907 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u71 Z1988 71),Z2788⟩,⟨⟨Z434,Z3991,Z434,Z434⟩,(R Z1371 u123 123),(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1535 32),Z2361,Z3439⟩,⟨Z926,Z1780,(R u121 Z2532 121),Z3737⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3929,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2064,(R u120 Z2837 120)⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,(R u32 Z1388 32),Z2237,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4112,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1578,Z2398,Z3524⟩,⟨Z988,(R Z1848 u116 116),(R (R Z2641 u116 116) u123 123),Z3801⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3949,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1229 57),(R u121 Z2106 121),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z552,Z4033,Z552,Z552⟩,Z1440,Z2276,Z3328⟩,⟨⟨(R u32 Z751 32),Z4137,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1659 1),Z2422,Z3579⟩,⟨Z1035,Z1890,(R (R u52 Z2672 52) u56 56),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,(R Z1902 u69 69),Z2707⟩,⟨⟨(R u71 Z313 71),Z3956,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1237,Z2121,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R Z1454 u61 61),Z2289,Z3339⟩,⟨⟨(R u1 Z795 1),Z4156,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1679 65),(R u112 Z2462 112),Z3596⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3895,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1950 70),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z386 1),Z3978,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1336,Z2168,Z3052⟩,⟨⟨(R u6 Z635 6),(R Z4062 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1493 32),Z2337,Z3390⟩,⟨Z866,(R Z1745 u114 114),(R u57 (R u50 Z2496 50) 57),Z3710⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3912,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1126 7),(R u71 Z1999 71),Z2817⟩,⟨⟨Z454,Z3996,Z454,Z454⟩,(R u32 Z1376 32),(R Z2219 u123 123),Z3202⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1541 32),(R u112 Z2367 112),Z3467⟩,⟨Z935,Z1794,(R u52 (R u50 Z2553 50) 52),Z3754⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3936,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1168 32),(R u57 Z2076 57),Z2843⟩,⟨⟨(R Z521 u76 76),(R Z4018 u76 76),(R Z521 u76 76),(R Z521 u76 76)⟩,(R u32 Z1394 32),(R u112 Z2250 112),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1590 32),(R u112 Z2410 112),Z3555⟩,⟨(R Z1002 u116 116),Z1860,(R Z2646 u123 123),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1054 u69 69),(R u6 Z1915 6),(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3960,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1260 121),Z2132,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z609,Z4046,Z609,Z609⟩,(R Z1478 u125 125),(R Z2300 u61 61),Z3353⟩,⟨⟨(R u1 Z806 1),Z4161,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1687,(R u112 Z2472 112),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3900,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z2762⟩,⟨⟨(R u65 Z409 65),Z3982,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1347 u59 59),Z2177,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R u6 Z644 6),Z4067,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1499,(R Z2351 u48 48),Z3422⟩,⟨Z898,Z1760,(R u57 Z2503 57),Z3716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3918,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2823⟩,⟨⟨Z478,Z4004,Z478,Z478⟩,(R u32 Z1380 32),Z2223,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4102,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1552,Z2372,Z3489⟩,⟨Z945,Z1803,(R (R u50 Z2566 50) u58 58),Z3775⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3941,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1202 120),(R u57 Z2083 57),Z2847⟩,⟨⟨Z530,(R Z4023 u76 76),Z530,Z530⟩,(R (R (R Z1424 u76 76) u90 90) u96 96),(R u112 Z2255 112),Z3317⟩,⟨⟨(R u71 Z727 71),Z4126,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2414 112),Z3568⟩,⟨Z1013,(R Z1876 u5 5),(R u52 Z2655 52),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R u6 Z1925 6),Z2736⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3968,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1277,(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z616,(R Z4051 u90 90),Z616,Z616⟩,(R u32 Z1482 32),(R Z2325 u125 125),Z3376⟩,⟨(R u65 Z828 65),Z1704,(R u112 Z2483 112),Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3904 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R u120 Z2782 120)⟩,⟨⟨Z425,Z3986,Z425,Z425⟩,Z1353,(R Z2193 u59 59),Z3158⟩,⟨⟨(R u6 Z653 6),Z4074,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1528 u90 90) u96 96),(R u112 Z2358 112),Z3433⟩,⟨Z913,Z1775,(R u121 Z2528 121),Z3725⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u120 Z2049 120),(R u120 Z2834 120)⟩,⟨⟨Z490,Z4010,Z490,Z490⟩,Z1385,Z2231,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4108,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1573,Z2394,Z3517⟩,⟨(R u52 Z964 52),Z1834,Z2607,Z3786⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3946,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1223 57),(R u121 Z2100 121),(R u120 Z2888 120)⟩,⟨⟨Z548,(R Z4030 u76 76),Z548,Z548⟩,Z1433,Z2263,Z3321⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,Z1640,Z2419,Z3574⟩,⟨(R Z1027 u5 5),Z1884,(R u52 (R u50 Z2662 50) 52),Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u6 Z1073 6),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3974,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),Z2164,(R u121 Z2973 121)⟩,⟨⟨Z625,(R Z4057 u90 90),Z625,Z625⟩,Z1487,Z2329,Z3384⟩,⟨Z845,Z1730,(R (R u112 Z2487 112) u128 128),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3908 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R u71 Z1991 71),(R u120 Z2793 120)⟩,⟨⟨Z437,Z3992,Z437,Z437⟩,(R Z1372 u123 123),Z2198,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1537 32),Z2362,Z3441⟩,⟨Z928,Z1783,(R u52 (R u50 Z2545 50) 52),Z3739⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3930,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u120 Z2838 120)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,Z1389,Z2238,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1579,Z2399,Z3545⟩,⟨Z994,(R Z1849 u116 116),(R (R Z2642 u116 116) u123 123),Z3803⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3950,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1231 57),(R u121 Z2107 121),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z553,Z4034,Z553,Z553⟩,(R Z1450 u61 61),Z2277,Z3331⟩,⟨⟨(R Z761 u48 48),Z4138,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1661,Z2424,Z3589⟩,⟨Z1037,Z1892,Z2700,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z1905,Z2712⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3957,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1255 121),Z2122,(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z4042,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,Z2294,Z3341⟩,⟨⟨(R u1 Z798 1),Z4157,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1682 65),(R u112 Z2463 112),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3896,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1951 70),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z396 65),(R Z3979 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u59 59),Z2169,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1494 32),Z2339,Z3413⟩,⟨Z872,Z1746,(R u57 (R u50 Z2497 50) 57),Z3712⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3915,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1127 7),(R u71 Z2000 71),Z2818⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3997,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,Z1377,(R Z2220 u123 123),Z3203⟩,⟨⟨(R u70 Z679 70),Z4087,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1543 32),(R u112 Z2368 112),Z3469⟩,⟨Z937,Z1795,(R u52 (R u50 Z2554 50) 52),Z3756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3937,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1186 u56 56),(R u57 Z2078 57),Z2844⟩,⟨⟨(R Z522 u76 76),(R Z4020 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,Z1395,Z2251,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1601 32),(R u112 Z2411 112),Z3563⟩,⟨(R Z1003 u116 116),Z1866,(R u52 (R u50 Z2649 50) 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u6 Z1921 6),(R Z2725 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3961,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1261 121),Z2135,(R u121 Z2932 121)⟩,⟨⟨Z610,Z4047,Z610,Z610⟩,(R Z1479 u125 125),(R Z2301 u61 61),Z3372⟩,⟨⟨(R u1 Z809 1),Z4165,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1693,(R u112 Z2474 112),Z3617⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u70 Z1099 70),(R u7 Z1973 7),(R u50 Z2770 50)⟩,⟨⟨Z417,(R Z3983 u90 90),Z417,Z417⟩,(R Z1348 u59 59),Z2183,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u6 Z648 6),Z4068,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,(R Z2353 u48 48),Z3425⟩,⟨Z900,Z1763,(R u57 Z2505 57),Z3718⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3919,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z2005,Z2824⟩,⟨⟨Z481,Z4005,Z481,Z481⟩,(R u32 Z1381 32),Z2225,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z694 7),Z4103,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1553,Z2374,Z3498⟩,⟨Z947,Z1826,Z2594,Z3776⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3943 u76 76),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1210 u96 96),(R u121 Z2093 121),Z2849⟩,⟨⟨Z534,(R Z4026 u76 76),Z534,Z534⟩,(R (R (R Z1427 u76 76) u90 90) u96 96),Z2257,Z3318⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2415 112),Z3569⟩,⟨Z1019,Z1880,(R u52 Z2656 52),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2742⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3969,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z618,(R Z4052 u90 90),Z618,Z618⟩,(R u32 Z1483 32),(R Z2326 u125 125),Z3378⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R (R u112 Z2484 112) u128 128),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u7 Z1978 7),(R u120 Z2783 120)⟩,⟨⟨Z431,Z3987,Z431,Z431⟩,Z1354,(R Z2194 u59 59),Z3178⟩,⟨⟨(R u70 Z661 70),Z4075,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1533 u90 90) u96 96),(R u112 Z2359 112),Z3434⟩,⟨Z916,Z1777,(R u121 Z2529 121),Z3733⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3927,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u120 (R u112 Z2051 112) 120),(R u120 Z2835 120)⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,(R u32 Z1386 32),Z2232,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4110,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1575,Z2395,Z3519⟩,⟨Z972,(R Z1846 u116 116),(R Z2620 u59 59),Z3789⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3947 u90 90),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1225 57),(R u121 Z2102 121),(R u120 Z2895 120)⟩,⟨⟨Z550,(R Z4031 u76 76),Z550,Z550⟩,Z1434,(R u112 Z2266 112),Z3323⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,(R u1 Z1644 1),Z2420,Z3575⟩,⟨Z1032,Z1886,(R u52 (R u50 Z2663 50) 52),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3883,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3975,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1295 u58 58),Z2165,(R u121 Z2975 121)⟩,⟨⟨(R Z627 u69 69),(R Z4058 u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2334,Z3385⟩,⟨(R u50 Z854 50),(R Z1742 u114 114),Z2488,Z3682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R u71 Z1993 71),(R u120 Z2794 120)⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,(R Z1373 u123 123),Z2209,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4080,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1538 32),Z2363,Z3443⟩,⟨Z929,Z1784,(R u50 Z2547 50),Z3741⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3933,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨Z513,(R Z4015 u76 76),Z513,Z513⟩,Z1391,Z2239,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z709,Z4114,Z709,Z709⟩,(R Z1581 u96 96),Z2401,Z3546⟩,⟨(R Z999 u116 116),(R Z1850 u116 116),(R Z2643 u116 116),Z3805⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3951,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1232 57),(R u121 Z2109 121),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z580,Z4036,Z580,Z580⟩,(R Z1451 u61 61),Z2280,Z3333⟩,⟨⟨(R u112 Z769 112),Z4139,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u65 Z1670 65),Z2425,Z3591⟩,⟨Z1039,Z1895,Z2703,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),(R u6 Z1912 6),Z2716⟩,⟨⟨Z315,Z3958,Z315,Z315⟩,(R u121 Z1257 121),Z2124,(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4043,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1476 u125 125),(R Z2297 u61 61),Z3351⟩,⟨⟨(R u1 Z800 1),Z4159,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1684 65),(R u112 Z2466 112),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),Z1952,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z399 65),(R Z3980 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u59 59),Z2170,Z3094⟩,⟨⟨(R u6 Z641 6),Z4065,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1496 32),Z2346,Z3415⟩,⟨(R (R Z896 u90 90) u114 114),Z1748,(R u57 Z2499 57),Z3713⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3916,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2820⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1378,(R Z2221 u123 123),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,(R u32 Z1544 32),(R u112 Z2369 112),Z3470⟩,⟨Z939,Z1798,(R u52 (R u50 Z2557 50) 52),Z3757⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3938,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u120 Z1193 120),(R u57 Z2080 57),Z2845⟩,⟨⟨(R Z524 u76 76),(R Z4021 u76 76),(R Z524 u76 76),(R Z524 u76 76)⟩,Z1410,Z2252,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z723 71),Z4122,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1608 32),(R u112 Z2412 112),Z3564⟩,⟨Z1004,Z1869,(R u52 (R u50 Z2650 50) 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u6 Z1923 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3962,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1263 u90 90),(R Z2138 u58 58),(R u121 Z2933 121)⟩,⟨⟨Z612,(R Z4048 u90 90),Z612,Z612⟩,(R Z1480 u125 125),(R Z2302 u61 61),Z3373⟩,⟨⟨(R u1 Z811 1),Z4166,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1695,(R u112 Z2479 112),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u7 Z1974 7),(R u50 Z2771 50)⟩,⟨⟨Z421,(R Z3984 u90 90),Z421,Z421⟩,Z1349,Z2188,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,(R u112 Z2356 112),Z3427⟩,⟨Z907,Z1769,(R u57 Z2506 57),Z3719⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3920,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),(R u120 Z2043 120),(R Z2829 u56 56)⟩,⟨⟨Z484,Z4006,Z484,Z484⟩,(R u32 Z1382 32),Z2226,Z3211⟩,⟨⟨(R u7 Z695 7),Z4104,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1571,Z2380,Z3501⟩,⟨Z950,Z1829,(R u52 Z2595 52),Z3778⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3944 u76 76),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1216,(R u121 Z2096 121),Z2850⟩,⟨⟨Z537,(R Z4027 u76 76),Z537,Z537⟩,Z1428,(R u112 Z2260 112),Z3319⟩,⟨⟨(R u71 Z730 71),Z4129,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2416 112),Z3570⟩,⟨Z1022,Z1881,(R u52 Z2657 52),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨Z368,Z3970,Z368,Z368⟩,(R Z1292 u58 58),(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z619,(R Z4053 u90 90),Z619,Z619⟩,(R u32 Z1484 32),(R Z2327 u125 125),Z3380⟩,⟨(R u65 Z832 65),(R u50 Z1710 50),(R (R u112 Z2485 112) u128 128),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),Z1979,Z2787⟩,⟨⟨Z433,Z3988,Z433,Z433⟩,(R Z1370 u123 123),(R Z2195 u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4076,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2360,Z3437⟩,⟨Z921,Z1778,(R u121 Z2531 121),Z3735⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3928,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u120 (R u112 Z2054 112) 120),(R u120 Z2836 120)⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,(R u32 Z1387 32),Z2233,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4111,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1576,Z2396,Z3522⟩,⟨Z982,Z1847,Z2639,Z3793⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3948 u90 90),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1226 57),(R u121 Z2104 121),(R u120 Z2901 120)⟩,⟨⟨Z551,(R Z4032 u90 90),Z551,Z551⟩,Z1439,(R Z2273 u76 76),Z3327⟩,⟨⟨(R u32 Z745 32),Z4135,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1653 1),Z2421,Z3578⟩,⟨Z1034,Z1889,(R u52 Z2667 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3885,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3976,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1322,Z2166,(R u121 Z2978 121)⟩,⟨⟨(R Z628 u69 69),(R Z4060 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1490,Z2335,Z3386⟩,⟨(R u50 Z860 50),(R Z1743 u114 114),(R u57 (R u50 Z2490 50) 57),Z3707⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u7 Z1122 7),(R u71 Z1994 71),(R Z2804 u114 114)⟩,⟨⟨Z442,Z3994,Z442,Z442⟩,(R Z1374 u123 123),Z2214,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4081,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1539 32),Z2365,Z3445⟩,⟨Z931,Z1786,(R u50 Z2548 50),Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3934,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u57 Z2072 57),(R u120 Z2840 120)⟩,⟨⟨Z516,(R (R Z4016 u76 76) u90 90),Z516,Z516⟩,(R u32 Z1392 32),Z2243,Z3257⟩,⟨⟨(R u71 Z714 71),Z4117,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1584 u96 96),(R Z2404 u48 48),Z3548⟩,⟨(R Z1000 u116 116),(R Z1851 u116 116),(R (R Z2644 u116 116) u123 123),Z3806⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3952,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1234 57),Z2117,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z590,Z4037,Z590,Z590⟩,(R Z1452 u61 61),Z2283,Z3335⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4153,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u65 Z1673 65),Z2427,Z3593⟩,⟨Z1041,(R Z1900 u69 69),Z2704,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
