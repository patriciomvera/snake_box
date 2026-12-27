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
private def s2457643 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963377180726) (lf 155653) (lf 155653)) (lf 1433647) (lf 14295916739) (lf 139104597278908)) (node (lf 1187857) (lf 105015642841239) (lf 12765561280206010400794) (lf 3309873)) (node (lf 120409073901723) (lf 140200551866551) (lf 122060556337312) (lf 3539321)) (node (lf 11611185315) (lf 972888033719779464) (lf 139104127639725) (lf 14362001415))) (node (node (node (lf 565253) (lf 138550948364346) (lf 565253) (lf 565253)) (lf 16040583343) (lf 121510330671253) (lf 3195139)) (node (lf 14161207443) (lf 8120639513) (lf 14832853197) (lf 3547567)) (node (lf 14832345243) (lf 5033730115) (lf 15772442787) (lf 57349)) (node (lf 127005875364007) (lf 1679437) (lf 16040911055) (lf 11274616849))) (node (node (node (lf 756683911430455428) (lf 139652204838996) (lf 756683911430455428) (lf 756683911430455428)) (lf 11289668611578869858322) (lf 999917878962176150) (lf 3195149)) (node (lf 47832446984211) (lf 846779546229620890) (lf 52232909938767) (lf 3359067)) (node (lf 6375596055) (lf 5704851525) (lf 1071983720075411622) (lf 13422362629)) (node (lf 58827831877675) (lf 5302214727) (lf 130857723101360) (lf 15704342545))) (node (node (node (lf 253969) (lf 136355146301546) (lf 253969) (lf 253969)) (lf 1098981675520901284) (lf 119311441764553) (lf 3490073)) (node (lf 84626873552489231146975240) (lf 1135011022429847708) (lf 17114587295) (lf 3457387)) (node (lf 10625473221738958618640) (lf 118211393167559) (lf 1071986469458690250) (lf 17046683653)) (node (lf 4094042157) (lf 1712209) (lf 2040053) (lf 15704342552)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 14430134419) (lf 69826438225983)) (node (lf 1187977) (lf 828762948696850582) (lf 990912328639266970) (lf 3424567)) (node (lf 2214830107) (lf 140200551833759) (lf 843875) (lf 3391869)) (node (lf 56628540153895) (lf 58829979623499) (lf 1957999) (lf 15435874311))) (node (node (node (lf 1613957) (lf 119860189937736) (lf 1613957) (lf 1613957)) (lf 3288703017) (lf 9002984002601856041108) (lf 3260675)) (node (lf 46731190542357) (lf 136901614297257) (lf 121510733455517) (lf 3457353)) (node (lf 12684861589) (lf 13624713411) (lf 565285) (lf 139269)) (node (lf 3288670247) (lf 7315497029) (lf 140203773485287) (lf 12482723857))) (node (node (node (lf 630801) (lf 136353804124246) (lf 630801) (lf 630801)) (lf 1466515) (lf 1777753) (lf 3326221)) (node (lf 118208171532435) (lf 4094124061) (lf 69825364451359) (lf 3162463)) (node (lf 12819112095) (lf 117111747289283) (lf 8121016393) (lf 14362001413)) (node (lf 129205167038635) (lf 7449731143) (lf 811059) (lf 16912449553))) (node (node (node (lf 647199) (lf 139654620758136) (lf 647199) (lf 647199)) (lf 1098981675520786580) (lf 14564368585) (lf 3277083)) (node (lf 1269787) (lf 4228309039) (lf 140202699612367) (lf 3359091)) (node (lf 2886000675) (lf 127007486173379) (lf 1071985919098699946) (lf 196615)) (node (lf 90673421238059478307651620) (lf 1712333) (lf 2039929) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 1744981) (lf 1720444884026638398)) (node (lf 1812111379) (lf 3825655849) (lf 68725718605909) (lf 3391803)) (node (lf 2214830101) (lf 1144019321196232862) (lf 7181492323) (lf 3539325)) (node (lf 96218610196643) (lf 120410282221763) (lf 69826438291535) (lf 16643981319))) (node (node (node (lf 319495) (lf 138551887888456) (lf 319495) (lf 319495)) (lf 11879686313) (lf 52232775720983) (lf 3449251)) (node (lf 14295408787) (lf 33539064487963) (lf 16980353237) (lf 3375445)) (node (lf 2214846491) (lf 15235342531) (lf 13208364209366475784230) (lf 196613)) (node (lf 101716168335497) (lf 14832738507) (lf 140203773485231) (lf 14227767313))) (node (node (node (lf 1679505) (lf 128657491050586) (lf 1679505) (lf 1679505)) (lf 12550824099) (lf 66526426882121) (lf 3260687)) (node (lf 963857191810515078) (lf 8389107741) (lf 14967070935) (lf 3514795)) (node (lf 14966579355) (lf 1630279) (lf 991273) (lf 15435874309)) (node (lf 129205167022243) (lf 16040730831) (lf 2007251) (lf 11274616856))) (node (node (lf 1695889) (lf 11437260579666835947542) (lf 1117012018962530504) (lf 3277089)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 9371950412022486253726) (lf 3539315)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 68726792478797) (lf 12214255623)) (node (lf 15906218155) (lf 6107603027) (lf 2072701) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 119859250413626) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 12544200348022960848916) (lf 140203706269886)) (node (lf 10134659219) (lf 66524279136297) (lf 68725718556749) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 1441185969646010400) (lf 15772475619) (lf 3441023)) (node (lf 127005338443943) (lf 129207314768067) (lf 17114718443) (lf 17046683655))) (node (node (node (lf 1368199) (lf 126458065109076) (lf 1368199) (lf 1368199)) (lf 3691405347) (lf 12617996333166656798742) (lf 3383707)) (node (lf 47830433718291) (lf 11584825526706189451290) (lf 139103053717709) (lf 3408215)) (node (lf 2080595991) (lf 1613893) (lf 130857387704486) (lf 12214255621)) (node (lf 828755251310133384) (lf 14832738501) (lf 16040730801) (lf 14630469649))) (node (node (node (lf 1417373) (lf 128658296356966) (lf 1417373) (lf 1417373)) (lf 12685090981) (lf 48933972287513) (lf 3277077)) (node (lf 48929945346069) (lf 139100906021037) (lf 14967038159) (lf 3408231)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 59930565173323) (lf 16643981317)) (node (lf 3288703019) (lf 14966972615) (lf 1728691) (lf 14227767320))) (node (node (lf 1433759) (lf 101717107957927) (lf 51133398278171) (lf 3309863)) (node (lf 120407060603027) (lf 69823216672815) (lf 14832836769) (lf 3424633)) (node (lf 3020234789) (lf 114912455614601) (lf 16980484331) (lf 13422362631)) (node (lf 12684992677) (lf 5839151171) (lf 208915598639164) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 14295916691) (lf 139104060407996)) (node (lf 139273) (lf 105015642742935) (lf 999920078253867210) (lf 3162419)) (node (lf 120409073868947) (lf 140200551866543) (lf 122060287901856) (lf 3187075)) (node (lf 11611218085) (lf 972891882211819656) (lf 16980484301) (lf 14362402902))) (node (node (node (lf 1122437) (lf 139650460008506) (lf 1122437) (lf 1122437)) (lf 8781505959783715651750) (lf 9003002018649834406084) (lf 3219847)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 16980353243) (lf 3391811)) (node (lf 10805813397) (lf 5033746499) (lf 893027) (lf 1105925)) (node (lf 6715398561535624495238) (lf 5167996997) (lf 16040911023) (lf 11275477032))) (node (node (node (lf 900799099506311300) (lf 119861129461846) (lf 900799099506311300) (lf 900799099506311300)) (lf 1499315) (lf 972895731106496662) (lf 3244301)) (node (lf 47832447049751) (lf 855786745484361882) (lf 69825364451415) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 5704884293) (lf 991335) (lf 13422862408)) (node (lf 10994736874783114616866) (lf 6375989323) (lf 130857723101360) (lf 15704662122))) (node (node (node (lf 385041) (lf 138554169589866) (lf 385041) (lf 385041)) (lf 1098981675520901268) (lf 14564384969) (lf 3162395)) (node (lf 84628054252196339615170568) (lf 1564735) (lf 122610245099727) (lf 3285391)) (node (lf 10805829789) (lf 127007486189767) (lf 1071986469458690218) (lf 17046741118)) (node (lf 7315267629) (lf 14027448521) (lf 16980549845) (lf 16643981336)))) (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 14698569923) (lf 210015244632158)) (node (lf 1319057) (lf 855785096552431766) (lf 999919527894007962) (lf 3506487)) (node (lf 1946378261) (lf 860289795624386718) (lf 876643) (lf 3416479)) (node (lf 56628540137507) (lf 58829979607107) (lf 69826438324327) (lf 15436144742))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 9003002017000365523092) (lf 3326211)) (node (lf 10182728842672787832836) (lf 16711622825) (lf 139103053766861) (lf 3162443)) (node (lf 14832345237) (lf 15235326147) (lf 1603340847549022244) (lf 1187845)) (node (lf 97318121824421) (lf 7315628109) (lf 131407411994831) (lf 12483436602))) (node (node (node (lf 9887797121271134814212) (lf 138552827412566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550856883) (lf 48934106603593) (lf 3162383)) (node (lf 118209782145171) (lf 8389107771) (lf 69825364418639) (lf 3277151)) (node (lf 14966595743) (lf 117111747322053) (lf 8121016361) (lf 14362386518)) (node (lf 102816082649251) (lf 7449862223) (lf 679987) (lf 16912621692))) (node (node (node (lf 9961593105864873607174) (lf 139654889193596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 16711885013) (lf 3522845)) (node (lf 50031738724379) (lf 4228309023) (lf 140202699612319) (lf 3391859)) (node (lf 3422904355) (lf 127008023044291) (lf 1941613) (lf 1105944)) (node (lf 11879686315) (lf 1712329) (lf 206716306915384) (lf 102265856147496)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 12544200349672429731908) (lf 17114710238)) (node (lf 3422724115) (lf 3825655833) (lf 51133398294557) (lf 3522875)) (node (lf 6241394717) (lf 1144019320927797406) (lf 6913024067) (lf 3359103)) (node (lf 100616656707747) (lf 129207314784459) (lf 69826438291503) (lf 16644104312))) (node (node (node (lf 581639) (lf 139651399532616) (lf 581639) (lf 581639)) (lf 797232803100295312) (lf 12617996333166656897094) (lf 3482023)) (node (lf 14295474325) (lf 34638576115739) (lf 14832803997) (lf 3391829)) (node (lf 2214846487) (lf 14161633475) (lf 131407143526599) (lf 1089560)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 140203773452495) (lf 14228267092))) (node (node (node (lf 1286277) (lf 136354072559706) (lf 1286277) (lf 1286277)) (lf 12550824083) (lf 48934106505241) (lf 3293455)) (node (lf 963870385950048390) (lf 12685107373) (lf 14967070927) (lf 3375461)) (node (lf 12819095703) (lf 47833655337027) (lf 598057) (lf 15436128358)) (node (lf 837765199746654370) (lf 13893198023) (lf 2007219) (lf 12214255640))) (node (node (lf 1302663) (lf 11437233557518980268054) (lf 1794139) (lf 3227941)) (node (lf 87421711769747) (lf 69823216705591) (lf 14967087321) (lf 3252619)) (node (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 68726792478765) (lf 12214919222)) (node (lf 11879686309) (lf 5704933443) (lf 68726792364093) (lf 119858042454056)))) (node (node (node (node (lf 73733) (lf 126456320278586) (lf 73733) (lf 73733)) (lf 16040452267) (lf 12544200349672429617172) (lf 140203706269886)) (node (lf 10403094675) (lf 66524279136281) (lf 68725718556701) (lf 3440961)) (node (lf 10805813403) (lf 1441185969377509408) (lf 15504007363) (lf 3473791)) (node (lf 127005875314855) (lf 981897982156300482) (lf 16040943823) (lf 17046757502))) (node (node (node (lf 1630343) (lf 128657088397396) (lf 1630343) (lf 1630343)) (lf 3691405331) (lf 12617996332616565440534) (lf 3178761)) (node (lf 30238650343447) (lf 855787295844221098) (lf 139103053717661) (lf 3424599)) (node (lf 4228112411) (lf 46734412128323) (lf 1071983720075411622) (lf 12214902838)) (node (lf 828759099802173576) (lf 15906480325) (lf 15906513073) (lf 14630920282))) (node (node (node (lf 1679517) (lf 136354877866086) (lf 1679517) (lf 1679517)) (lf 12685090965) (lf 66526426865689) (lf 3227927)) (node (lf 48930482233367) (lf 139100906021021) (lf 17114587351) (lf 3457383)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 61030076801099) (lf 16644087928)) (node (lf 3020251173) (lf 16040714439) (lf 134155586912434) (lf 14362001432))) (node (node (lf 1695903) (lf 105015777091751) (lf 52232909905947) (lf 3162411)) (node (lf 120409073885339) (lf 69823216672799) (lf 122060556402896) (lf 3449251)) (node (lf 10773096719422698307588) (lf 972891882211819716) (lf 15906726093) (lf 13422878792)) (node (lf 15906218149) (lf 6107586627) (lf 1711436585126035516) (lf 138549740404776))))) (node (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 4228243499) (lf 14698602707) (lf 1139544861982818492)) (node (lf 270353) (lf 855785096552530086) (lf 999920078253867162) (lf 3359031)) (node (lf 837756402579759250) (lf 140200551866527) (lf 120960776274080) (lf 3219847)) (node (lf 774711505958748292) (lf 972891882211803272) (lf 16980484269) (lf 14630469639))) (node (node (node (lf 1220741) (lf 116561655005256) (lf 1220741) (lf 1220741)) (lf 1450033) (lf 8117540287063797563540) (lf 3227907)) (node (lf 1220629) (lf 12416639145) (lf 14832853149) (lf 3342661)) (node (lf 12684894365) (lf 97322144410151951708749891) (lf 7315677253) (lf 1089543)) (node (lf 1384489) (lf 6241755211) (lf 17114718415) (lf 12214255633))) (node (node (node (lf 237585) (lf 126458199326806) (lf 237585) (lf 237585)) (lf 1532083) (lf 999917878962077846) (lf 3260685)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 52232909938719) (lf 3490139)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 843849) (lf 14227767301)) (node (lf 129204361732267) (lf 7449731147) (lf 15973613744) (lf 16643981329))) (node (node (node (lf 647185) (lf 139653681234026) (lf 647185) (lf 647185)) (lf 1098979476094877844) (lf 16711885015) (lf 3195163)) (node (lf 84628054252200188107210760) (lf 4228341815) (lf 140202699612375) (lf 3309935)) (node (lf 88521290514576) (lf 127008023060679) (lf 1071986469458493610) (lf 1187847)) (node (lf 4094009381) (lf 1712335) (lf 2072821) (lf 16912449560)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 14698569875) (lf 210015244632126)) (node (lf 1450129) (lf 855784546461073558) (lf 1810525) (lf 3522871)) (node (lf 4093878299) (lf 1144019321196298414) (lf 811075) (lf 3441021)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 69826438324303) (lf 15704342535))) (node (node (node (lf 73735) (lf 128656283091016) (lf 73735) (lf 73735)) (lf 11879702701) (lf 9003002018649834291348) (lf 3350935)) (node (lf 10537312403) (lf 136351858475176) (lf 139103053766813) (lf 3195211)) (node (lf 14832607389) (lf 13624729795) (lf 1892455) (lf 1089553)) (node (lf 92919941079177) (lf 14027432139) (lf 131407411994799) (lf 13422362641))) (node (node (node (lf 1286289) (lf 139652339056726) (lf 1286289) (lf 1286289)) (lf 12282388643) (lf 66526426882133) (lf 3211535)) (node (lf 118209782210711) (lf 68723570860077) (lf 69825364418591) (lf 3318163)) (node (lf 10671579287) (lf 918844288368394372) (lf 6912811049) (lf 14630469637)) (node (lf 129204361715875) (lf 14027448523) (lf 203416228479026) (lf 17046683665))) (node (node (lf 1302673) (lf 30239992635415) (lf 136903762026697) (lf 3490079)) (node (lf 50031738707987) (lf 8523341879) (lf 140202699579599) (lf 3424627)) (node (lf 11208532131) (lf 127008023109831) (lf 8389501035) (lf 11274616839)) (node (lf 11611234469) (lf 1728595) (lf 16712106200) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 12544200349672429731860) (lf 17114710206)) (node (lf 1812127763) (lf 8120639543) (lf 68725718605901) (lf 3350935)) (node (lf 4093878293) (lf 11806195463340117327904) (lf 6913024035) (lf 3383707)) (node (lf 127004935774371) (lf 120410416439491) (lf 13503516619794991923246) (lf 16912449543))) (node (node (node (lf 1122439) (lf 117661971955796) (lf 1122439) (lf 1122439)) (lf 1466419) (lf 12617996333166656897046) (lf 3514795)) (node (lf 954848892909928580) (lf 11584834534455804051498) (lf 16980353229) (lf 3424597)) (node (lf 4228128799) (lf 15235375299) (lf 131407143297191) (lf 11274616837)) (node (lf 828759099802173604) (lf 14027432133) (lf 140203773452463) (lf 14362001425))) (node (node (node (lf 1417349) (lf 138553095848026) (lf 1417349) (lf 1417349)) (lf 12685090995) (lf 66526426882073) (lf 3326223)) (node (lf 18143619768341) (lf 12685107357) (lf 17114587355) (lf 3391845)) (node (lf 14966579351) (lf 56630687899719) (lf 8120770601) (lf 15704342533)) (node (lf 1053937981860438178) (lf 14966972619) (lf 1859795) (lf 12482723864))) (node (node (lf 1433735) (lf 11437260579666835849238) (lf 52233044189259) (lf 3309861)) (node (lf 102815008792731) (lf 69823216705583) (lf 14967054545) (lf 3375481)) (node (lf 1351717) (lf 1646665) (lf 8389501005) (lf 12482723847)) (node (lf 12685025453) (lf 5704933395) (lf 208915598770268) (lf 126455112319016)))) (node (node (node (node (lf 172037) (lf 128655343566906) (lf 172037) (lf 172037)) (lf 12819226791) (lf 121510330785989) (lf 3162371)) (node (lf 14161191059) (lf 3825541145) (lf 12839352759550854397980) (lf 3506497)) (node (lf 10537361557) (lf 1597507) (lf 15504007331) (lf 3506559)) (node (lf 127005338427555) (lf 1053955576194228418) (lf 16040943791) (lf 196625))) (node (node (node (lf 40134926082057) (lf 136353669906516) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 122609976533143) (lf 3227913)) (node (lf 47830836387863) (lf 855787295844221082) (lf 9298154428528259072156) (lf 3490135)) (node (lf 6375596059) (lf 5704818755) (lf 127008761233574) (lf 12482723845)) (node (lf 828759099802157192) (lf 15906611405) (lf 15973843152) (lf 15435874321))) (node (node (node (lf 1679533) (lf 138553901154406) (lf 1679533) (lf 1679533)) (lf 12416491669) (lf 66526426767385) (lf 3408153)) (node (lf 48930482233365) (lf 16980091053) (lf 14967038111) (lf 3359083)) (node (lf 2214846489) (lf 118210990497987) (lf 13355938164705535475786) (lf 16912449541)) (node (lf 7315234859) (lf 16040845519) (lf 16980582645) (lf 14630469656))) (node (node (lf 1695919) (lf 105015777091735) (lf 12765570287955625001034) (lf 3457325)) (node (lf 102815008776339) (lf 105015911309487) (lf 999920078052524192) (lf 3473785)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 15906726061) (lf 14227767303)) (node (lf 15906349229) (lf 14430150867) (lf 139104597410012) (lf 139649252048936))))) (node (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 14430134467) (lf 2089087)) (node (lf 401425) (lf 855785096552530070) (lf 999920078253801626) (lf 3408183)) (node (lf 981871590655615122) (lf 140200551833775) (lf 1859683) (lf 3375485)) (node (lf 1368103) (lf 1663051) (lf 1135037413930401964) (lf 14630838362))) (node (node (node (lf 1351813) (lf 117661166649416) (lf 1351813) (lf 1351813)) (lf 3288719401) (lf 9003002018649834406036) (lf 3252619)) (node (lf 46730922074131) (lf 16711622839) (lf 121510733455565) (lf 3342663)) (node (lf 14832378013) (lf 13356277955) (lf 892997) (lf 1106053)) (node (lf 2751782949) (lf 7315497035) (lf 17114718383) (lf 12215001142))) (node (node (node (lf 368657) (lf 128657222615126) (lf 368657) (lf 368657)) (lf 1466531) (lf 999917328870719638) (lf 3293453)) (node (lf 100615985488019) (lf 4094124077) (lf 69825364451407) (lf 3277149)) (node (lf 10805829783) (lf 117111478853827) (lf 843817) (lf 14228168788)) (node (lf 102815948431523) (lf 6375989319) (lf 15839396016) (lf 16644186232))) (node (node (node (lf 385055) (lf 138555109113976) (lf 385055) (lf 385055)) (lf 1098981675118133396) (lf 136903762043081) (lf 3244315)) (node (lf 84628054252200188107194376) (lf 8523341883) (lf 122610245099679) (lf 3482023)) (node (lf 1335331) (lf 118211393151171) (lf 1062978719843958954) (lf 1105937)) (node (lf 7315365933) (lf 14027432137) (lf 2007253) (lf 17046683672)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 8043744303020015894674) (lf 210015244501054)) (node (lf 1712273) (lf 1515577) (lf 51133398294605) (lf 3359035)) (node (lf 6241361947) (lf 1144019321196298398) (lf 811043) (lf 3473789)) (node (lf 88859811084653856798556166) (lf 12175328513094859710530) (lf 69826438324271) (lf 15704580202))) (node (node (node (lf 188423) (lf 136352864600136) (lf 188423) (lf 188423)) (lf 11879702697) (lf 1761367) (lf 3416479)) (node (lf 117108525670547) (lf 1531963) (lf 14832804045) (lf 3244363)) (node (lf 1302559) (lf 14161600707) (lf 7449927751) (lf 1187973)) (node (lf 101716705222823) (lf 13758980293) (lf 140203773485263) (lf 13422960712))) (node (node (node (lf 1417361) (lf 126458467762266) (lf 1417361) (lf 1417361)) (lf 12282388627) (lf 48934106603545) (lf 3244303)) (node (lf 819742003734659206) (lf 8389107757) (lf 12913148743045081579550) (lf 3342687)) (node (lf 12819095707) (lf 954875284410613892) (lf 991305) (lf 14630821978)) (node (lf 129205167055019) (lf 14027448519) (lf 2007267) (lf 17046839422))) (node (node (lf 1433745) (lf 11437260579666835947558) (lf 16711885001) (lf 3211553)) (node (lf 10404224882845128286226) (lf 8523341871) (lf 140202699579551) (lf 3506547)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 7315742765) (lf 11275395112)) (node (lf 12684992683) (lf 5839167571) (lf 16712106168) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 117660227125306) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 12544182333624451366932) (lf 17114579134)) (node (lf 3422773267) (lf 31339772715033) (lf 68725718605853) (lf 3375425)) (node (lf 6241624093) (lf 1441185969646010416) (lf 7181459491) (lf 3408255)) (node (lf 100617059377319) (lf 129207314800843) (lf 16040943847) (lf 16912539772))) (node (node (node (lf 1237127) (lf 119860995244116) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 12617969311018801217558) (lf 3547567)) (node (lf 1237015) (lf 11584834534455804051482) (lf 16980353181) (lf 3359063)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 130857387704518) (lf 11275378728)) (node (lf 792726454291169416) (lf 15906513101) (lf 16040960209) (lf 14362484822))) (node (node (node (lf 1679493) (lf 139652607492186) (lf 1679493) (lf 1679493)) (lf 12416606373) (lf 66526426865737) (lf 3227925)) (node (lf 31337759301653) (lf 16980091067) (lf 14967070879) (lf 3424613)) (node (lf 14966841503) (lf 56630687883331) (lf 1925227) (lf 15704563818)) (node (lf 1417261) (lf 16040714443) (lf 1859763) (lf 13422362648))) (node (node (lf 1695879) (lf 105015777091763) (lf 51133398278219) (lf 3162407)) (node (lf 120407194837147) (lf 69823216705567) (lf 14832836817) (lf 3408249)) (node (lf 2751766563) (lf 99135164195684672269221896) (lf 8389500973) (lf 12483354682)) (node (lf 15906250925) (lf 6107619411) (lf 208915598770236) (lf 128654135607336)))) (node (node (node (node (lf 303109) (lf 136351925076026) (lf 303109) (lf 303109)) (lf 16040452263) (lf 117112149942421) (lf 3187075)) (node (lf 10403111059) (lf 8120639529) (lf 14832853205) (lf 3522881)) (node (lf 12684861595) (lf 4765294659) (lf 15772442819) (lf 3539327)) (node (lf 127005875298467) (lf 1053962173398221003) (lf 17114718439) (lf 1187864))) (node (node (node (lf 79791760605864921497911300) (lf 138552693194836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959840787) (lf 999917878962176198) (lf 3178765)) (node (lf 47832447000599) (lf 855787295844155546) (lf 1826911) (lf 3539287)) (node (lf 4228112407) (lf 46734412161093) (lf 130857387475110) (lf 12483338298)) (node (lf 1400875) (lf 1695823) (lf 15973843120) (lf 15436226662))) (node (node (node (lf 918828892453732484) (lf 139653412798566) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777896962130068) (lf 14564384981) (lf 3424537)) (node (lf 48932092846101) (lf 16980091037) (lf 17114587343) (lf 3391851)) (node (lf 2214830105) (lf 127007083520195) (lf 13355938164705535475754) (lf 16912523388)) (node (lf 3288703013) (lf 8781650092566125297862) (lf 16712114389) (lf 15435874328))) (node (node (lf 927837191354318982) (lf 101717107859607) (lf 12765570287955625000986) (lf 3211569)) (node (lf 120407194820755) (lf 105015911309471) (lf 122060556402848) (lf 3506553)) (node (lf 11342749859) (lf 936859236700815496) (lf 139104127639757) (lf 14228185172)) (node (lf 8707709976289488486564) (lf 14698586323) (lf 139104597409980) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14f2436c29f0fd1 0x65429e486f8336 0x101c204801690e3 0x21d6318870c90e7) (w 0x193243bc64d00d5 0xc03586210e0a 0x21ee0c5818d10f3 0x21ba43ec365087d)) (q (w 0x15fc02f486f8bae 0x161402f457f8b02 0x21fe38a86848b03 0x12c30e87030c7d) (w 0x187400148818006 0x12c31186409107 0x17a442c64d0c83 0x158c2b481fd0766))) (q (q (w 0x2226255805e910f 0x176a445c5990c29 0x2fc138488d8a32 0x22460818484911f) (w 0x1b6a449c4030bb5 0x30443d46db8dce 0x169430948958186 0x22661d985fc912f)) (q (w 0x226e19a851d002d 0x1b7244ec22100fd 0x157236ec7070e2a 0x176a44fc50b0ada) (w 0x7442b448a18bc2 0x16d41ed807e9147 0x22761ed889c914b 0x188c310850d0005)))) (q (q (q (w 0x22661d888988c47 0x119c29e85d50885 0x11942f648a786ca 0x22ae2cf85c49153) (w 0x22b61fe84610885 0x10ca457c3f1082d 0x22c61fb84c106b2 0x1c62459c3650a79)) (q (w 0x22de35d88b58df6 0x1a3a45cc3651159 0x11ac2f6468f8c72 0x22f627284469177) (w 0x1bd445fc7150e25 0x1aca461c60d1183 0xa9414448c58e16 0x183c3b048c78486))) (q (q (w 0x232e46085ea9193 0x18bc466c6f70bd5 0x150c3a848cf8d66 0x234e2c9806a91a3) (w 0xffc46ac49f0909 0x18e437a85ea91af 0x136c46448d98d0a 0xff422f8441097e)) (q (w 0x1c4c35984170e8a 0x1bd437b86390c5e 0x234a464c021003a 0x1c4c307860d0796) (w 0x1c842f586f50c72 0x154439a48d38e52 0x23762a5873491b7 0xff422f84db0881))))) (q (q (q (q (w 0x238625f844091bf 0x238e1fe860f08be 0x1102472c5d30bdd 0x22ba439c87309ba) (w 0x17b2457c021003a 0x1c2c38448e78bbe 0x1d62475c6f711d3 0x167c30a48ed8a86)) (q (w 0xd261a4842291df 0xa1a478c2cb0bf1 0x105a479c243054e 0x137c44b48f587de) (w 0x8400e88f491ef 0x23e62f085ee91eb 0x177c45d48fb854e 0x23f616b82bc9177))) (q (q (w 0x90c14382a511b5 0x10cc1e4860a91b7 0x2406382866491ff 0x1832481c2450579) (w 0xc4a482c60f0796 0x17742f6490782ae 0x242e2f085ec9213 0x243637c86fb0d35)) (q (w 0x1be2331c7030cc5 0xd9446846318c62 0x1c5434b48ad915a 0xd2c211490f8d0a) (w 0x1d1445687409223 0x14c2456c45b08ba 0xd9422249138b16 0x22d645a860c922b)))) (q (q (q (w 0x1b5248bc6d10cc1 0x134422046d58e16 0x22bc1f6874d1233 0x1bfc2f5491b882e) (w 0x1fa48ec6610c6a 0x66c463491f843a 0x231c0cd88d09243 0x14da39ac2a30e6a)) (q (w 0x16cc30948d186ca 0x239c3a2492389da 0x112422a844f0eb2 0x92c18082bc91cf) (w 0x249e0cd8538924b 0x1602494c8750d69 0x11242f645818b06 0x21cc03f492b8bc2))) (q (q (w 0x24b645f86d290e7 0x640d0819f10e5 0x182a439c72b0e46 0x2dc456492f8b22) (w 0x22b649587590e92 0x182c495c5890b89 0x24ce31c87131263 0x22b249ac1030585)) (q (w 0x7448d48ad91ce 0x119448548e78042 0x101448c491b8e92 0x2fc47d87389233) (w 0x239c3a2491b9236 0x18b432a493791be 0x82c316c6cf00d6 0x183c13783cb099e)))))) (q (q (q (q (q (w 0x1ca439082ed0c1a 0x238c2e58745115e 0x1a143a482ed1192 0x1acc37a86390e26) (w 0xa6c2f586f70c5e 0xd441f083768cab 0x12341bbc4470a02 0x105c20d874107da)) (q (w 0x24dc3a283e188c6 0x19543b084db11be 0x1aa433080e702b6 0x18bc31986350d66) (w 0x17ac37b86fd0dfe 0x1d24010801d0036 0x1c0c36446558536 0x1aa41f089368d93))) (q (q (w 0x1bf431786330d66 0x8400e801b0dee 0x17ac46f874509b6 0x1d6405d865487c3) (w 0x195605b88ad1236 0xb8c14382a511b9 0x21ca394c24311a6 0xb8c220828d09b2)) (q (w 0x21ce1fe88e308be 0x1d343a084d106ed 0x22bc246846307da 0x1d1420d88e7082e) (w 0x193c394875110e6 0x4cc062865b0c4e 0x1aa433080e702b6 0x18cc31a87130d66)))) (q (q (q (w 0x1bf437f86390c5e 0x1c842f586f50dee 0x8400e801b0002 0x90c3a488ad016e) (w 0x1d6415086550e72 0x56c1f040019236 0x43b0891d01ce 0x22b405b801d0036)) (q (w 0x246c3ac82a10e92 0x31648d88ec8003 0x153c21384690e81 0x176c241889b0162) (w 0x130c3a683ff093e 0x236c171860f097e 0x90c2f380c50ea2 0x1ce405b87230032))) (q (q (w 0x1bd431c8713017e 0x18bc35988f50e8a 0x1d6400085eb0dee 0x1d72062c8ad1236) (w 0x140424684b111e2 0x1fc26f861307a2 0xc2418083070e7a 0x56c46d872b0e46)) (q (w 0x198447a80e70e8a 0x18bc31a86b30e12 0x6c2f586f70dfe 0x2dc0628761003a) (w 0x1ce448d8759115a 0x1ce439a8001017e 0x246c3ac8001017e 0x1c5435b4001816e))))) (q (q (q (q (w 0x39e37d86ba818b 0x183a1bbc8b70865 0x24b429543d185da 0x106e2cc861287c3) (w 0x17d4313c8bf0e0d 0x18e435b84328c67 0x195628c85368c6b 0x196e28381870a71)) (q (w 0x1bda330c2ed0c19 0x15b43aa46a9918a 0x1c862cf85388d77 0x1112394c5a10a6d) (w 0x17aa39ac4d906c2 0x8542de4739852a 0x113447a473d8b8e 0x1d761b185368e83))) (q (q (w 0x1fb23b0c4ad1111 0x1fd2439c5450a8e 0x2226439882b0aa6 0x1eba44dc5530e85) (w 0x161c2e348ad8aa6 0x13e0278051011e 0x23c3db84650a05 0x168c2e248c98116)) (q (w 0x236e1dc834e91a7 0xef402f84b70b0d 0x1ca61b6872891bb 0x238e2d1819d0a71) (w 0x18042ff84bb0b01 0xffc24248e78bc6 0xca41d7834e91db 0x246e38186aa91eb)))) (q (q (q (w 0x165432986cd0dc9 0x234027491d80d6 0x24de2b685f4925b 0x220a49cc3550865) (w 0xce41bf461f8c3e 0x24ee2a787ae9107 0x66c3d3493d88c6 0x15ac2e3493f8376)) (q (w 0x23c04685c69283 0x251631f804a9287 0x22ae047808d1155 0x24b24a3c5430f7d) (w 0xaac3e349498bca 0x2242a1894b837a 0x10da4a6c175011a 0x2214035494f86a2))) (q (q (w 0x18863828620910b 0x1c4c176892b0c19 0x2342f586f50c72 0xa3c3d38449011e) (w 0x66c0de88ab0f9e 0x5d40468089036e 0x1a22495c94d0f7e 0x252a45ac26f116a)) (q (w 0x5d404680891256 0x252e11a85cc9257 0x22024a6c2370b99 0x1cac04080a70152) (w 0x15b42fb40a78eca 0x1eac16b87cb12a3 0x29413382c5129a 0x252422484171296))))))) (q (q (q (q (q (q (w 0x1edc1f787c30a16 0x1ebc23684670f66 0x253615387a70aa6 0x252c20b80a504c9) (w 0x22b24a5c50b07de 0x1f0c4a587b308da 0x22b2236c9490892 0x11b43db846788ce)) (q (w 0x1acc0ba8529129a 0x24ac3d187090dd6 0x11b42a887c688db 0x9c2236c92b0f46) (w 0x17aa294c0bf05ca 0x1e8c0de88ad851e 0x5d404680890aa2 0x1124236862f0dee))) (q (q (w 0x21d643a86d6837b 0x1e8a495c23704e1 0x6f43e382ab08ce 0x23416b804e88cf) (w 0xf423787ae809f 0x99a01ec44901c6 0x2fc01e80a5009e 0x252412284670f6e)) (q (w 0x1e8c147865d02ea 0x1e7c15387a70556 0x6f43e3846d0c5e 0x8dc0d3826e807b) (w 0x1e9c01e87ab05ca 0xa3c15582a70f46 0x1f1c236862f0d0e 0x11943db403d837a)))) (q (q (q (w 0x69e2c485c2809f 0x6f43e3803d0bdd 0x18dc34f403d9292 0x122a233c319037b) (w 0xa842f5446d873a 0x19761a8837e8c6f 0x1f1a34fc4a30c01 0x67c29e493b9276)) (q (w 0x25360cf85409297 0x24fa4a9c5890c15 0x234044828f0536 0x25561f78414927f) (w 0xa224abc2ab0bdd 0xfbc20949598552 0x25761a0841292b7 0x1bd24afc0bf0869))) (q (q (w 0xd043d74961818a 0x1e8c49f894692c7 0xa843cf42a38546 0xce41be8962927f) (w 0x1acc219841306a2 0x1bdc31c862f0d6e 0x113449f85eb0dea 0x224279890b0f8e)) (q (w 0xfbc25f848d011e 0x1e8a4b1c7b30f6e 0x1e8e2a385ef0556 0x259635e86d10d15) (w 0x14402684d10979 0x23f43d5496792c6 0xb8c121860f05ce 0x1c4c23f860f01d2))))) (q (q (q (q (w 0x116c3cf49698d82 0x116c31b496b8bd6 0x1bd44b6c79f0c6f 0x25a61f889690c72) (w 0xf424b5c6f512d5 0x25ac31cc6390e26 0x25a43d38295097e 0x259c24687cf097e)) (q (w 0x258c26887bb0f66 0x233e467841492d3 0x1f1a344c6fb0d11 0x259c27989691212) (w 0x18bc359895c9213 0x23c04685c48c5f 0x258c26d890892bb 0x258e45589469213))) (q (q (w 0x12c448449678f8e 0x25a6313860a9213 0x17142b585890bea 0x25ae047808d0b8e) (w 0x1f2c3e784bf091a 0x189c2fc496f9212 0x17142cc892c92e3 0x25bc484808f011a)) (q (w 0x25be1fb895e9213 0x11b236ec6dd0abd 0x21f2236c0130206 0x2364138497387fa) (w 0x25d62a287be91b3 0xc1c785170b99 0x1eac30e86ab0562 0x1e9c31f89250e06)))) (q (q (q (w 0x3a404a895f0096 0x4340f383c10646 0x11fc3cf83a7058a 0x1f2c2fa85f908fa) (w 0x1d94040872b091a 0x1c2c37586c30e12 0x1adc21a84330dee 0xfdc22486f50e2a)) (q (w 0xdfc238410d8f76 0x17a4217808f0112 0x1c5435b843306a2 0x104c19c84490dea) (w 0x1acc08684b10f66 0x12342f586f70e16 0x24fc3dd83f70892 0xacc2ad85cc821b))) (q (q (w 0x42c1d180ef071e 0x1f2a158c9550826 0xac43d984b112d6 0x193438286650d5a) (w 0x4fc191809500d6 0x10cc21a820d0792 0x11f423f860b0c1e 0x1b0c37587190d6e)) (q (w 0x1c2c37d87150d66 0x17ac37b86f90dea 0x123408687cf127e 0xfdc22487650102) (w 0x193c035410d8f76 0x9c444a826e8563 0x130c4b187ce8567 0x9c2086c7bb021a)))))) (q (q (q (q (q (w 0x1e8c3df43c992ca 0x156e2ee86130b3e 0x1f3c261895312b9 0x1ac438a87130ab6) (w 0x12f43d783410826 0x1f1c235846f0f66 0x14424683f7021a 0x11243dd8909009a)) (q (w 0x146173860c809b 0x1edc46484631275 0x10fa026c909009a 0x1aa4209410d87fa) (w 0x156e0ca8538897b 0x15b42e085970f85 0x1876047808d0ad6 0x13431fc08b0a05))) (q (q (w 0x184a026c909011e 0x1a84346464d8b3e 0x1996251804c8c9f 0x17d2346c0b104c5) (w 0x1bdc38587090c3a 0x18763e58947091a 0x1e7c22d849f0f65 0x18742f5404d809a)) (q (w 0x11844b9404d809a 0x199449f804c8c3b 0x18fe047863e809b 0x13c3e346a99212) (w 0x197a026c6a9009a 0x15143d7404f8df6 0x1b4438e860a8cbf 0x1bec36b46a98d7a)))) (q (q (q (w 0x1ace332892c8d57 0x184a36bc24b0bb5 0x1bec35a46f98b52 0x2342cb85c48d6b) (w 0x14da359c6b3011e 0x11bc32f47138b2e 0x2424047808b0a06 0xa3232fc6b30f7e)) (q (w 0xca41ce46b38602 0x192e381864a8f47 0x2256284850b10b1 0x121424383330739) (w 0x232626d86128667 0x10a2496c3090c2d 0x17124a3c0250052 0x18524a9c22f0b4e))) (q (q (w 0x247a4aec5a70606 0x1bac2e6491f8072 0x8dc172826e8dd7 0x2072148c29112c7) (w 0x4a405a49658596 0x17a4b5c26504c2 0x17a4b9c4b5096e 0x10da25cc4bb0972)) (q (w 0x252a25dc0bf08a6 0x1334307494b8a3a 0xc324bcc2fb12ef 0xa32186c30f00f2) (w 0xbcc15b430f833e 0x66c142497b846e 0xaec08f888692fb 0x150c41c411f8586))))) (q (q (q (q (w 0x26061fb883692ff 0x260e41a84550fb1 0x182a4c2c4e50c35 0x1c242fb49878b16) (w 0x2fc3ec47098e16 0x262e0ea82ba9313 0xa4c6c2c50575 0xedc2e246218c42)) (q (w 0xfdc219498f8b7e 0x1b3432349918986 0x82c13746478096 0x136c30b4993841a) (w 0x265e0f881d4932b 0x17fa325c64b00d5 0x15f402f49998bca 0x54415e499b8af6))) (q (q (w 0x267e38486f6933b 0x1b7a4d0c54f1049 0x18c42f546df8e16 0x267c2f549a38e1a) (w 0xd94231837a933f 0x1b8637386e0934b 0x14fa4d3c5190a81 0x61c2e5894f929e)) (q (w 0x1a1435b827504e2 0x2fc2f586f50e2a 0xa447a468588aa 0x1e8e1d787a28d6f) (w 0xd320c2c0270309 0xa41a7434d8052 0x68e01c81a2869f 0x342069c03701a5)))) (q (q (q (w 0xdc06740d1806e 0x227601d889c819f 0x102021c0350085 0x22c0b24041806a) (w 0x8ce046823282cb 0xdc205ac0250169 0xec1b743718076 0xdce01d837286df)) (q (w 0x2aa46dc02911b5 0x6c01f40ab803a 0xd160108344807f 0x63a1adc03306b5) (w 0x7c0bd418f8062 0x586042816082f7 0x2292115c0870455 0x147447148a58076))) (q (q (w 0x23d62f0895691c7 0xc3a47ec24511f9 0x1444489430f849a 0x11b6206846c9227) (w 0x1a1243dc03110f5 0x148445146858536 0x189631280029147 0xa314c6290005)) (q (w 0x191402540038c56 0x190e321804a8c57 0x1aa025c6490095 0x194c03546458ca2) (w 0x466335811880d7 0x7a20a1c66d0285 0x1a0c12041e98cfa 0xc9635183248483)))))))) (q (q (q (q (q (q (q (w 0x1732324c6e90b99 0x1bbc2e646518dda 0x173637885cc8ca7 0x1af20f4c6e703d1) (w 0x1b44362466b8da2 0x50e36881428cdb 0x46233ec6a10d25 0x1c5436041198d42)) (q (w 0x192638a86488d07 0x1b0a348c70b0d21 0x1c2c19246938e16 0x1a8638586ea864b) (w 0x19da328c6fb0ca1 0x1c0c33d46778e06 0x90638182408cf7 0x18f2351c7050d59))) (q (q (w 0x1bcc32b463d8de6 0x19ce37986728caf 0x18a2312c6f30c49 0x1b8c31546298dc6) (w 0x191637186448c57 0xa035c6cd00d5 0x1a5402540038d2a 0xde01b80168097)) (q (w 0x5a03bc077002d 0xac00b46958e46 0xd601a80168057 0x5a01cc039002d) (w 0x1cc00b403b8076 0x1d603a801680e7 0x5a356c767002d 0x1ddc00b46bd8f0e)))) (q (q (q (w 0x1b0e3b780168d83 0x5a362c78b002d 0x1dec00b46cd8ed6 0x1b8e3c780168da3) (w 0x5a373c79b002d 0x1e5c00b46e98f26 0x1bb63b980168dd7 0x5a377c77f002d)) (q (w 0x2c03f40178f06 0x36006807e8017 0x1fa007c00f00fd 0xb401f407f8e4e) (w 0x8c021403f8106 0x10601180408087 0xaa34ac0190d29 0x8c01a402b8e4a))) (q (q (w 0x1ab639686ac806b 0x1af203fc72f00fd 0x1cfc36046bd8e9e 0x1b0e39b86c28d83) (w 0x1b32362c7530d89 0x1d0c36846cd8e66 0x1b8e3ab86e28da3 0x1ba2373c7630dcd)) (q (w 0x1d7c37546e98eb6 0x1bb639d86ec8dd7 0x5a377c7470ddd 0x7c42b440178e96) (w 0x7e40c246f18ac2 0x1502379c26504c6 0x9a237dc03b0072 0xa1a381c027004a))))) (q (q (q (q (w 0x92444947058196 0x10a409584228e17 0x1f7405f88068e2b 0x1c9e28d85368e47) (w 0x1cbe200851f0bb5 0x1d3e29082470bb5 0x1d7e013802504c9 0x1ffa3b3c2f30c1d)) (q (w 0xb2c4a8476b87a2 0x1dce2b688648edf 0x1dac3bbc2e70c1d 0xec01b84428ed7) (w 0x15a437881d28ef7 0x1e0e4cd85608eff 0x1e1e0e8899b0ac5 0x1ff23c5c19d0a81))) (q (q (w 0x544083478f8aa2 0x1e5e2b6880a8f27 0x21b414d82990fa1 0x1e6e05f84388533) (w 0x47a436c5431089 0xb2c18b411f83a2 0xcc4221489385ca 0x8dc13743318ef6)) (q (w 0x1bd445f877692af 0x15443f549a98bd6 0x1e3e3c788689357 0x1fc24d6c5510fe5) (w 0x151c42d49af8aa2 0x26ce1a184129363 0xf041ad80030d4d 0x1a8438b40038066)))) (q (q (q (w 0x7a21e0c76706b7 0x154442941e98ade 0x1a9e2a887f48adf 0x3c005800d0d79) (w 0x15e42fe47678f76 0x3b607688808f77 0xb1c11481c103d1 0xbd444241c182f2)) (q (w 0xf6c1b741e985ee 0x1a8438b860a858f 0x9c217ac5110b16 0x6f438f42f785e6) (w 0x18d631a86f48feb 0x22121fdc3fb0d41 0x20a24dac7bd0f12 0x1ad420949b78aa6))) (q (q (w 0xf543d149b98682 0x15fe2bf85fe9377 0x219a3f7c5510fdd 0x16524dec7fb0aa2) (w 0x2c01c45958dca 0xfbc32846e5801e 0x27061f78434937f 0xcee1f9833b0825)) (q (w 0x21821f9c0e90909 0x153c3f649c38a16 0x93412786e68fdb 0x271e1728810938b) (w 0x23824e4c3ef1099 0x1c5c138860f016e 0x5c40e948e18d0e 0x188e28786229397)))))) (q (q (q (q (q (w 0x21dc4a2833b0c41 0xddc497433b8c96 0x132c47f43778996 0x23fe33189448c43) (w 0x1e42497c5771289 0x15443e249cd8aa2 0x6c00080e2939f 0x162c42d49d1803a)) (q (w 0x21d643a85f693a7 0x1b0a4eac00d0dd1 0x18ac36349d7801a 0x254078449d893a) (w 0x8dc17b40f18272 0x17dc0ee82b485ef 0x6842a041dd859a 0x1b1e3228670859b))) (q (q (w 0x176a4ecc36b0e4d 0xbcc44749db8a42 0x277e1f7843293bb 0x5821fcc3f90865) (w 0x118421146c78d8e 0xd4c1fc49e187fa 0xfe61f8841286a7 0xd3231ec63d0c85)) (q (w 0x108c194c329075e 0x21f6231887c93c7 0xcfc4f2c48f0825 0x1b2c26783f10c82) (w 0x1a82365c64510ee 0xbc21b49e78a22 0x174421f49e98066 0x27b6285864893d7)))) (q (q (q (w 0x14124f7c3fd084d 0x18fc045808f1212 0x137426c86e48c7f 0x27c623785ec9213) (w 0x27ce19683d306dd 0x109a316c62d099d 0x1c424fac3ff093e 0x39c21b49f78cfa)) (q (w 0x27ee4b085ea93f3 0x11fa4fec44d1381 0x131c30549ff87e2 0x117422988489403) (w 0x94014842c9407 0x28162cb8538885b 0x281e006800f006d 0x1dfa4f0c34b13c1))) (q (q (w 0x824139477f8bae 0x1474371420984e2 0x5340674a098a36 0x1c4e28c87129417) (w 0xb0a506c14b02c9 0x1a1a507c2bd03de 0xfac1c14a118d42 0x285650882709427)) (q (w 0x285e16e82df00bd 0x28661ab835910f1 0x286e02d80590b0d 0x1c1a4f7c45f13dd) (w 0xcf44404a1d8c92 0x87429c4a1f8686 0x175c13c853c9443 0x10cc376875306a2))))) (q (q (q (q (w 0x1c002895f1272 0x1cea13cc4490012 0x185c1718277111e 0x1b3413c84c30ec6) (w 0x21fc06285ed09e6 0x112c1a084130d62 0xfbc24682350ba6 0x128c35e88e5051e)) (q (w 0x1d2c0028009000e 0x1b4213bc4b10e8e 0x1c002827713e2 0xf4213bc5d30012) (w 0x95430042798986 0x174c2f785d304ee 0x914170870284ab 0x174c02a8053051e))) (q (q (w 0x16b40d1425584aa 0x1d4c37185370a7a 0x11bc3a1854d0a16 0x1c00286c30bae) (w 0x10dc1a885ed0012 0x174c1f7844f0b9a 0x1a2c335864f0556 0x1cfc47282e504e2)) (q (w 0x1cec05f8255048a 0x95611a874b0486 0x17642e9846b128d 0x9dc12a874684ef) (w 0x174c45442558e66 0x168c0d1425584aa 0x226a13bc5370a7a 0x138403f44f3914e)))) (q (q (q (w 0x185430b85a70b4a 0x1cfc17182f30ec6 0x1536121873b048a 0x2fc14d845511b1) (w 0x1412a86e9046a 0x1cec3998009000e 0x1a2e3a5854d0486 0x229e2cf85430d89)) (q (w 0x1412a86e90c26 0x236626d8009000e 0x6a4361468b8d16 0xc5c0c382250366) (w 0x1c7c34481bd12ae 0x9c14a876b0e32 0x1ba439d873f0046 0x24003800504aa))) (q (q (w 0x94258842a91cb 0x288e2ec85d30052 0xcec480848f01e1 0x4240ec88770c82) (w 0x4f41038169012a 0x255c1388319062e 0x25ec15a860d120a 0x1a4445f887f037a)) (q (w 0x1bdc37a8701118a 0x1cb439280190bd6 0x9543748295046a 0x2560048007000a) (w 0x2540b4c45b0e65 0xb844728a230e8e 0xb142a6868b0ec6 0x90c381873f0e76))))))) (q (q (q (q (q (q (w 0x174c02a8053048a 0x1c00282550dd2 0x54415f40558012 0x7661f58384812b) (w 0x1ba215fc54f0e85 0x1c00282550bd6 0x1494209433b8012 0x2342247c8c50d42)) (q (w 0x1544361454d8b2e 0x23a424785f48d17 0x1d1c22b8742891f 0x8c2248429070a) (w 0x17642e98029004a 0x1c00282550dd2 0x229c37447038012 0x24003800504aa))) (q (q (w 0x92c330873a8e7f 0x1bd445f80510d82 0x1439f87630b12 0x1b4239fc009000e) (w 0xcec381854f07d6 0x1412a86e90e7e 0x1541478009000e 0x1b4446880168e07)) (q (w 0x150c2a7844d0ea6 0xcec22484290e8e 0x174c2eb8029004a 0x1412a86e90bb2) (w 0x1541478009000e 0xbb4137433b8e06 0x14e449381870e76 0x150c2a887530e6e)))) (q (q (q (w 0x95437482350bae 0x9560048007000a 0x95239fc0db0e65 0x1c0c19d86f510fe) (w 0x1d5a02ac055051e 0x8642b486a10a16 0x1af403f839b07ee 0x23643a584d509be)) (q (w 0x1c02b80050dee 0x55c11a85d70012 0x1543b186150c26 0x183202ac33b0e06) (w 0x1cda02bc2f91326 0x4544aa4255836e 0x4444aa433b822e 0x44619d83190226))) (q (q (w 0x257a19dc6490de9 0xe321e4c0bf0792 0x1744212438d8642 0xff44a34425885a) (w 0x1c0e22685ea885b 0xa401181d91135 0x1d5e1ff842a8e87 0x229e2f58961086d)) (q (w 0x24407748d988aa 0x9c40a0860e91cb 0x163432542fb85f6 0x1fc10d82c29203) (w 0x245c34e47938f26 0x183c482862c8d3b 0x255619e8624928f 0x109601480250849))))) (q (q (q (q (w 0x1b44014802303b1 0x17ac486831883b3 0x9c0d48254921b 0x6a611281870046) (w 0x137c27084d50f25 0xb9430b86150d82 0x24003800505c6 0x95639d805500a6)) (q (w 0x17aa3c9c2210625 0x6a418d4a2388ae 0x28561728a14944b 0x14fa0d4c1a9062d) (w 0x77c18b4a278332 0xfc4248841483bf 0x28ae48c86bc9453 0x6a2516c0171452))) (q (q (w 0x940138267058a 0x6a639d826f00aa 0x2fc06a88c51459 0x1cfc2f586cd0dee) (w 0x2dc0048007000a 0x12440b4848e81ab 0x354512416987e2 0x1bac39d827104de)) (q (w 0x1400380090bca 0x3560d485e70e8e 0x3540d4c90b0eb5 0x1cfe24885f881ab) (w 0x2fc3a984f3002d 0xaac36186cd0312 0x1401385e104ca 0x1540128009000e)))) (q (q (q (w 0x9bc0c38271016e 0x10b437744f38e76 0x2fc216c637002e 0x1cec0048007000a) (w 0x28ac00b47338e66 0x1bac3a3844d02d2 0x1ccc2f285e70bd6 0x1a6431884f30dd2)) (q (w 0x9c405b80d50d36 0x1cec0048007000a 0x1d1c22b81d881ab 0x1c00285e70bd6) (w 0x115421641698012 0x1c00285eb0d9a 0x1b0a0b4c1690012 0x9940ecc2ab0e86))) (q (q (w 0x1c040b4875b0bc2 0x1401380d50c9e 0x1540128009000e 0x1d7c2f0875a81ab) (w 0x1cec02a828f052a 0x13ce227895e885b 0x1d8a06ac42d01a9 0x95639d82ed04aa)) (q (w 0xcf420940d581aa 0x18c40b481a88e67 0x1fa0d4c42d0e1a 0x1854309830509be) (w 0x15b4371895d0b32 0x8dc36081a90bea 0x24003873b01aa 0x2fc13a407f800a)))))) (q (q (q (q (q (w 0x99a3a1c6cd0353 0x9401385e505ae 0xc140b2475f80aa 0x1af426a861709fe) (w 0x123421287470922 0x1d7c375805300fe 0x1cec06a82370d82 0x14e00280070012)) (q (w 0x80c09b81e31109 0x24143078319062e 0x22fc0de85f70c1a 0x1bdc37a870111d2) (w 0x1cb4392801902d2 0x14c3b182ed085a 0x10943a384990936 0x1b043af86eb091a))) (q (q (w 0x2439d80d5046e 0x1d6a03fc005000e 0x1c004807f03b2 0x99c1628265000a) (w 0x76602a8025004e 0x18c40b485ed0eb5 0x10b40ec85f90e1a 0x8dc360875f0dd6)) (q (w 0x14003800901aa 0x9c13382c50e76 0xc920ecc055004a 0x18941a88387067a) (w 0x190c1f5837d0906 0x124424c86d10d7a 0x142fa854f091a 0x8c00480070032)))) (q (q (q (w 0x23a439687250052 0x106422d80aa864b 0x195c312833d0826 0xc942f985750c86) (w 0x1c9400c82d1059e 0x8ec2e585c90e5a 0x1b043af86eb0472 0x1c004873b046e)) (q (w 0x17e200cc8c5000a 0x183c25f801900fe 0x1bdc37a88e9117e 0x179c374874702d2) (w 0x10b40ec85d10bc2 0x8dc360875f0dd6 0x14003800901aa 0x1cec029876305da))) (q (q (w 0x14e26f86128033 0x1b0c00c846f1135 0x9c2f082650556 0x140038055004a) (w 0x153c374407f8012 0x14003800900fe 0x2fc32e88a681ab 0xfac3a586cd07de)) (q (w 0x10b4014802308c6 0x1fc37480190892 0x1400380090e76 0x9c13385e70e8e) (w 0x1ba415f8055004a 0x1c00482c500fe 0x9c0db4029800a 0xfd435041698046))))) (q (q (q (q (w 0x118c00c41d98476 0xc9634586e8857f 0x24003800500fe 0x5a40c3874286fb) (w 0x1b4415f874b06fa 0xa418b822501aa 0x1bd4380887f037a 0x64224842d0bd6)) (q (w 0x1fc37482550e76 0x660048007000a 0x183a014c8e90d31 0x10da03fc135026e) (w 0x66c0dc40d587de 0x150c3a985510e6e 0x8e00c8023004e 0x9401385e104c9))) (q (q (w 0x8c374402580aa 0x9e261860e8047 0x10d202ac2f11109 0x9401141358986) (w 0x8e00380050012 0x4d2012c58b0c19 0x334146413587ee 0x57c0548118826f)) (q (w 0x2f426289c08153 0x5a62db85008233 0x185212ac14d01a1 0xa9419242bf8b52) (w 0x240038005054e 0x2202002c0190046 0x1402003c17902ee 0xf1c21a400982b6)))) (q (q (q (w 0xfac1bf4019886e 0x14642cb853a8047 0xec2a186c5054f 0x41a192c0050072) (w 0x7b40e9437d8242 0xfd625885fc83a7 0xd32212c4c30c15 0x14443442d8776)) (q (w 0x17e002805e8a77 0x16022dbc0050ec1 0x1446e4581800a 0x197600288e68caf) (w 0x266a345c00512d5 0x144b946c3800a 0x12e600284b88d9b 0x1bea198c0050661))) (q (q (w 0x1401d46fb800a 0x1c96002877a8077 0x1da01cc0050071 0x1401b4077800a) (w 0x1ce0028072806f 0x1d2396c0050f05 0x1408f4075800a 0x1cde0028786823f)) (q (w 0x15fa372c0050dc9 0x14503457f800a 0x1d0e00289088e77 0x1a2a002c005142d) (w 0x34204ec265013a 0x1764142828902a6 0x2c405981068e8f 0x76411c86248e97))))))))) (q (q (q (q (q (q (q (q (w 0x9a42e9825e8ea7 0x1dfc196853684bf 0x146412386fb048a 0x80c43b42698492) (w 0x1d6e306890500fe 0x34005800f0dd9 0x66429c475f8f4e 0xfac23484fa8ec3)) (q (w 0x17f416d85808ec7 0xb642ff477b8c02 0x1dec25b86cd0b02 0x3bc11e86a08eff) (w 0x21dc33486250c46 0x42c10686450562 0x183c1e2813b0122 0x4ee349847d13fe))) (q (q (w 0x10fc29e85a30e85 0x54203832b0e4e 0x1d7c11688d2878b 0x187402f815509b2) (w 0xee446d84b31172 0x118c1f589a5078a 0x109a311c7a706ca 0x234437685cf0132)) (q (w 0x13643af85a311c6 0xff445c861d02aa 0xfac4d283c50c46 0x19163d3836508c6) (w 0x1d0e29f82110b81 0x13641ef47838b46 0x51c22243df8b42 0xf7c3af84dd09fa)))) (q (q (q (w 0xd3c35b83bb0f06 0x269431183c50c8a 0xfac3d3836508c6 0xf1608d81068777) (w 0xef61de812d00bd 0x1bb21efc04106fd 0x17a311c25104a6 0xb5402f464583fa)) (q (w 0x914130878385a6 0x98409486448f0f 0x7442b3412984ca 0x220615485ee8c8b) (w 0x9a443c2cb0ffd 0x223a1adc3f706b6 0x18fa44dc6a10d0e 0xcac21648dd88ca))) (q (q (w 0x2426195834c91cf 0xd3a4b5c5cf0bd9 0xa418c432b8656 0x124426a876692e7) (w 0x266e037806d00e2 0x1c0a4e0c8f10f55 0x40c1604a0792c2 0x78e0f18316942f)) (q (w 0x1a2e13280990d15 0x142c29589330da5 0x23c04687c3007a 0xf61a087cf0ad6) (w 0x199428084bf0af2 0x1ebc4a1808f0116 0x18fc23587b308de 0x1b4c45589748da7))))) (q (q (q (q (w 0x1b4e31f846f0f5e 0x15e44a447c392ce 0x26a43d548ab9286 0x12fc31f844905ae) (w 0x180436987c70f9e 0x199428087c31156 0x1f1c49f808f0116 0xbb444746658da6)) (q (w 0x1f0e16783168da7 0x17da455c0b504cd 0x24f427e49338596 0x1343db808f0116) (w 0x182c19e813a809b 0x1bd446288bf0826 0xfc42f588cf0dee 0x13443e787670922))) (q (q (w 0x1c402684bf09b6 0x204037806d0e56 0x1edc33287cb0eca 0x1363cf82a308b6) (w 0x1edc02688dd0f8d 0x2062068890809b 0xa8e06288bf0c41 0x188605e84cd0869)) (q (w 0x1bdc47489410be9 0x1cae246808f011a 0x1f2c395896d0f8d 0x105a395c65f0cca) (w 0x11c42f580d71106 0x104404780890f8e 0xfbc3cf844f085e 0x171c389803c8113)))) (q (q (q (w 0x11bc3d789390f7e 0x10d421983510112 0x1c6435a80e70c62 0xfbc3cf844f011a) (w 0x1cac28084bf0c7e 0x134303808f0116 0x1cac28084bf1262 0xf6047808d0116)) (q (w 0x3a416289251381 0x266c3b389ff0e7e 0x1bc036807109aa 0xf43e786650f96) (w 0x2702036c69311d2 0x1234037c6170602 0x257c3d3806d0a02 0x19943e5808f0116))) (q (q (w 0x1341f7879f089e 0x1bdc474803d0f9e 0x1e9a036c6f5018a 0x123a038c0bf00de) (w 0xea40f380a70472 0xc7c20a85f90bea 0x1bd40628071086e 0x23143cf844f0826)) (q (w 0x1bc3d3804d07de 0x23c0458501091a 0x1bdc474806d097e 0x19943e5803d0f9e) (w 0xfbc227862e80db 0x1eac18088f280df 0x26e4386407191e2 0x10d43d380b700e2)))))) (q (q (q (q (q (w 0x266c03786b912be 0x11bc28087af097e 0x1f2c047808b0cbe 0xfbc3cf844f0cca) (w 0xf43e7863f009a 0xf431b87c6807b 0x158201ec79f00da 0x11f42fa83870ad6)) (q (w 0x1b614a8274809b 0x1be24c833f0825 0x1c6168849b0bf1 0x226307813f0869) (w 0x18fc23584691275 0x24e201ec03d0f66 0xc62045c3f70986 0xcb41b8408d8226))) (q (q (w 0x29e0b68184811f 0x183206bc1e10455 0x2ec072413f92e2 0xc7e172892a83c3) (w 0x22f219fc1930509 0x7442b14371880a 0x179416b8604886b 0x18160b7818485af)) (q (w 0x1b920b6c16d0a79 0xf448f462f801a 0x197e0aa828c8c7f 0x2c007800d0df5) (w 0x27c12a4665807a 0x1b963ae866484ab 0x34005800f0d89 0x146450446c5807a)))) (q (q (q (w 0x1d9604f8a0a8e57 0x23a0b7c16f03a5 0x85c4e5408f87a6 0x1e7e2d489a683a7) (w 0x1c2a322c5210c89 0x14743c5470b8bce 0x1e9e2d187608f17 0xa198c5d50661)) (q (w 0x113c08c40038646 0x1eae3a889b48233 0x1a3d7c0331431 0x17243a94007803e) (w 0x1c1612787048ea7 0x211a369c2930da5 0x18ba3d9c56d0b32 0x334220462f807a))) (q (q (w 0x87e10f862e8f6f 0xd3a3dfc1531139 0xe061c08383076a 0x34007800b0dd5) (w 0xd844f547c7807a 0x16c62d886148f97 0x16c22d7c5af0c25 0x65c14245b1860e)) (q (w 0xf4005873a8f9f 0x185c3df86128e77 0x27c0824883807a 0x120c09081049123) (w 0x28742fa48bd8916 0x23ce1d8839c91bb 0x24cc48fc6270eed 0x14dc1ec863e924b))))) (q (q (q (q (w 0x24ae0ab85cf0a72 0x24da498c387113d 0x22fc028493992d2 0x14431389329277) (w 0x24fe04b80ee927b 0x8ca4a0c6390e0d 0x25042fa494383d6 0x252625284849283)) (q (w 0x25224afc9290be9 0x32403940f781ee 0x11f409e88e48193 0x53c24248e58902) (w 0xd8421f494982ae 0x25a62c4860c92cf 0x17d246ac5d111a9 0xf4c29b496d8922))) (q (q (w 0x22460a6889092eb 0x3424cdc5b50c35 0x26a61b789a78026 0x17a4dac0cb0519) (w 0x3de01e839301ee 0x26e61e9832d0735 0x34005800f0d81 0x12cc02f49c1807a)) (q (w 0x26724e5c03d095e 0x264067499d82ae 0x2826090889093d7 0xa2429e87bf0a71) (w 0x3c4eb47bf807a 0xf41ef49d7807a 0xa6014893287bf 0x282e0fe81fb04bd)))) (q (q (q (w 0x4b60fc812d05c1 0x232a0fcc03d0f05 0x27523c1c02708aa 0x99a465c03d001e) (w 0x129c02f49d583f6 0x14fa50cc03d0952 0x2c007800d0076 0x14fa512c03d0c5e)) (q (w 0x28b62d08a2b86c6 0xcee1f7833b0e05 0xb0415d814f06f9 0x14ee01e853a86fb) (w 0x227202fc03d00bd 0xf4021489d807a 0x10601e80408087 0x16da452c03d1149))) (q (q (w 0xf42c045b7807a 0x195e01e86568b03 0x1b0a32ec03d0cb9 0xf436646c3807a) (w 0x12e601e84b88d9b 0x2a007c03d001d 0xf4006400b807a 0x1cb601e872c801b)) (q (w 0x1cda08fc03d023d 0xf42bf4737807a 0x1601e80048aff 0x1dfa3bdc03d0ef5) (w 0xf43c3477f807a 0x4a601e81288f0f 0x1a9a01ec03d0779 0x175443e43bd8a86))))))) (q (q (q (q (q (q (w 0x77e0f281de8d4f 0x24720f1c1e703c5 0x1f6a0f2c60d120a 0xa7c3f8491d8536) (w 0x100400b87470326 0x1d1e14783fd0806 0xff43a3891d1009 0x24764e584fc8e8f)) (q (w 0xb5a517c17f135d 0x15ac2b6884b0972 0x211c1fe850b0abe 0x5cc0df81d1038e) (w 0x183438b86df145e 0x162444e8305109a 0x17642ea85390a7a 0x21142018401002e))) (q (q (w 0x28c617183fd0a86 0x100400b8195135d 0xff42a188450806 0x25442b686dc935f) (w 0x12e42fe46dd8a16 0x1b7442582db0b02 0xff42c485d1058a 0x17c1f3891c9467)) (q (w 0xaf44ce80f5028a 0x5cc0df81c71466 0x165c006884702fe 0xdbc2a887f10f4e) (w 0x14e429e8a3107b6 0x21142f58449135e 0x5c2ec85d50a86 0x1d1c1fe84030802)))) (q (q (q (w 0x15b43bf884a81eb 0x142c0df85d10abe 0x100400b81d1108e 0x21121edc3fd0806) (w 0xf6c2c4858b0a72 0x3d437b86df0baa 0x5c0e8884702e2 0xf6e1fe84030802)) (q (w 0x1dea3a3c2ad04c1 0x5c0e385d10972 0x24761fe84030802 0x184c18284df0019) (w 0x15b42af85890c2a 0xf6c426891d1096 0x72c0e888470a16 0x100c2008017037e))) (q (q (w 0x3d437b86df07fa 0xc0c029800c87b7 0xb1416082bb029e 0xf54309405392a2) (w 0x158c2bd88a30736 0x17642ea8053108e 0x17dc182898c80a7 0x16942d387b3001a)) (q (w 0x5c1ff85d900a6 0x23a41fe84030802 0x14e1ed80f50dee 0x1dec32e82d90971) (w 0xff42e880531096 0x12e62e8877e80a7 0x15ac2b1859710d9 0x1ece4a885f7108e))))) (q (q (q (q (w 0x11a448ec54f104d 0x183c25f83fd09fe 0xaec0a782e3078a 0x1ecc162837d0582) (w 0x17642ea84b91096 0x22fc37b88e90806 0xffc1ed80f50dea 0x14e1fe8053109a)) (q (w 0x3d616d82d900bd 0x17642e880b304cd 0xf1615087da86fb 0xf6e25885d10bf9) (w 0x16040028a2f06f9 0x100400b83db0b06 0x321bec3fd0806 0x1c8442241cd839a))) (q (q (w 0xff42ea8543135e 0x14c3b7881687b7 0x26bc29c8597108e 0x212c2a188450baa) (w 0x1c1a1bec3fd06fa 0x16241be84b99276 0x150c4d788450a72 0x213402988170baa)) (q (w 0x1d6a029c3fd07b6 0x125424b81e30c82 0x23c44998319062e 0x14f21bec2cb05ce) (w 0x12163c539058e 0x18042fe83db8b06 0x178c1ed83f48edf 0x283427d43db8cba)))) (q (q (q (w 0xa543e943f58a0a 0x90c094465d8542 0x1bc40e947b3854a 0x17a3e9c5d50ad2) (w 0x121424180fb0726 0x26360cd82889277 0x3da480c58f1201 0xc0430d40f789ae)) (q (w 0x16cc2da873a935f 0x6841838284941b 0xf3e1e7836e945f 0x1b9629c81a10dc9) (w 0x28c628e851b006d 0x28ce12182a50f9d 0xfca51ac0410705 0xfce47882b7091a))) (q (q (w 0x3c005800d002d 0x4960928164802f 0xdac1b6800b0075 0x90c152897c946f) (w 0x28ee33986429473 0x17142de81f70465 0x2c00786e6947b 0x22e40658a30947f)) (q (w 0x290e1b585409483 0x4da522c21f0a79 0x115c3eb41378612 0x290c01b4a4788b6) (w 0xa344da8a0d1462 0x3345064137826e 0x29261b5803a941b 0x21ba515c5b31455)))))) (q (q (q (q (q (w 0xc24007486f86be 0x11844b34a4b860e 0x29362d3861492cf 0x26d24fbc9f7056d) (w 0x26d6127800b0342 0xa3409b843d0f15 0x29242a041378342 0x68409b85d7049a)) (q (w 0x4de27784ed136a 0x186a3f6c5510fd9 0x1bb24dac30909c2 0x14fa524c51d0a36) (w 0x3ac0764a4f86ca 0x173c2eb826481db 0x104c1f8884294a3 0x16144cc4a5392b6))) (q (q (w 0xee4282458585ba 0x3451f43b5876a 0x17c1c9872c9333 0x28fe28e85da8e5b) (w 0x9824e9c9d310c1 0xfbc40a4a558bce 0x4740824a57902e 0xc24183800c94b3)) (q (w 0x55c0a7848694b7 0x88410c856294bb 0xc0c182800c94bf 0x72e0e5817294c3) (w 0x298e02d805d05c1 0x1da52cc09b14b1 0x13a4241840b081a 0x32c1b3803a94cb)))) (q (q (q (w 0xd9e220810d0e76 0x90c1324a6788be 0x29ae03e830a94d3 0x2092398c9d10e61) (w 0x99a4e8c451089a 0xb2c41f4a6d83f2 0x116c22687da94df 0x205c05f87d494e3)) (q (w 0x29a61528a6894e7 0x29d641f83ef1095 0x1cea53bc4a500bd 0x9145364a7982a6) (w 0x94c128872494db 0x24dc4b24a7b8bb6 0xb9c4104a7d8bf2 0x246622f891894ff))) (q (q (w 0x2a0641785530ff1 0x2a0e3ed84510fad 0x14840e6c1cd0ac5 0x110c04c8724950b) (w 0x2a1e17687fe8e4b 0x432544c1ef04cd 0x150c42e4a8b89a2 0x3fe07f8072951b)) (q (w 0x1b12547c17d02e5 0x6440b94a918a86 0x2a5615686f29527 0x1bea54bc099006d) (w 0x203237dc6650f16 0xb94401478b846e 0x28ee51d817a9533 0xae415b82050385))))) (q (q (q (q (w 0x81653889828387 0x212441e844f0fc5 0x272442042b9840a 0x5540a684869307) (w 0x29c6173881a9393 0xda4e3c9c71045 0x1cec1454a9b813e 0x11544134a9d8c5e)) (q (w 0xa42541ca831406 0x12e447841898312 0x12e648f88f08523 0x211248fc2e51011) (w 0x3254fc82b08a2 0x135c24341cb8396 0x15443fb4aa18202 0xbb44044aa390c2))) (q (q (w 0x2a9e0e38172954b 0x14740e5819d0019 0xbb4405419d84a2 0x2aa61e8880a8397) (w 0x2aae417854510b5 0x2032556c1970445 0x7e415d4aaf85da 0x2ace2b6881c9563)) (q (w 0x2aa2431c50b10c5 0x1f5a2c5c60b0b16 0x1fea227c44b089e 0x176a554c8310aa6) (w 0x9144554ab58486 0xb9c4e34ab783f2 0x3c080848a9573 0x8640ea4abb8816)))) (q (q (q (w 0x1da55ec9030582 0x128453b4abf872a 0x188e125862294ef 0x1b42560c28d0dd9) (w 0x3c005801708a2 0x2c4654ac3801a 0x2045078a769197 0xe4402f4ac58206)) (q (w 0x102c242848301f6 0x18ce319860c958f 0x3250bc253142d 0x16da564c2ff05fa) (w 0x13a444b42d985b2 0x299655f8a648b6f 0x21a255fca1911d9 0x1b8438d4aaf955e))) (q (q (w 0x1ec26b83328e37 0xa7c15087d08667 0x1f6422e88248fa3 0x24c42414825948e) (w 0x1b7c4748937091a 0x24de24f87629263 0x46e0a2811b02c9 0x1520a2c3c30719)) (q (w 0x7b4302405580e2 0x8a611487c28c0b 0x23a4168808d0bf1 0x23638081bd0dee) (w 0x17da3e1c1c900bd 0x2b2e2bb8a47859e 0xaf415d80fb0f85 0x2b3600589d68f87)))))))) (q (q (q (q (q (q (q (w 0x2b3e04280870635 0x1f0e12281f90f85 0x2b4617f82fd1195 0x2b1202ac2ef00a9) (w 0x94408f4ac584a6 0x283c55f411f8a42 0x60c0ff4abf8202 0x7fe16982310392)) (q (w 0x17c0fc812b04bd 0x342ce8a8484bf 0x60c122826095a7 0x7fa130c5e705a6) (w 0x15d42fa41ff8afa 0xcfe126833e95ab 0xaf256bc64f04e9 0x9441604ad98432))) (q (q (w 0x2a9e1288aa695b7 0x5ca56ec52102e5 0xbac1594adf83a2 0x4cc0b042b3852a) (w 0x2b8647886c08267 0x275a571c4e50c25 0x18524ebc00b0aa2 0x8dc15b4ae5860e)) (q (w 0x1d5c0a78a5895cf 0xec4245475791da 0x23b6172875e8763 0x29aa078c8ff01e1) (w 0xa5440548ff80f6 0x211c44787e094b3 0x2ba61eb839c94d7 0x27da4dfc9bf1091)))) (q (q (q (w 0x8dc165893305ca 0x120c504848a93ef 0x2bae00980ce9413 0x15b449e4aed82a6) (w 0xa5c56b86be95df 0x99a35fc4bb017e 0x1bca56bc1f303ea 0x11ac2114af1952e)) (q (w 0x204a579c3ff093e 0x154c3fe4af58a8a 0x47405a47fd9066 0x1a1c369409b8136) (w 0x20ea08ec2370d42 0x28440c44af7913e 0x2bd440d4189846e 0x4761f7811c95eb))) (q (q (w 0x23e423782ab10e5 0x154c40948739216 0xa4c29448f98fd6 0x262441a4529846e) (w 0x225644a86a09217 0xf24c4c54310bd 0xe8c1c6403d83fa 0x17a62f48a82871b)) (q (w 0x2bca0a2c3a30289 0xabc55c43a38bbe 0x1cde29087368bbf 0x25324b3c3fd12cd) (w 0x117c545494d8a3a 0x4de2da81369507 0xd9a533c3fd14cd 0x1784455436787fa))))) (q (q (q (q (w 0x2a2e1228abc9157 0x1d1a1acc35906ed 0x21c3ad43778bce 0x7600e813a8e8f) (w 0x15a452f83b31371 0x18fc2a086650432 0x1614366876e8277 0x13bc09d45858bca)) (q (w 0x146415f89230c26 0x4da09dc5a915c6 0xfc400e4137860e 0x3c00686d0803b) (w 0x8bc2df42bf8016 0x19961f5873c8b53 0x14241e0c2370781 0xb8c2c4811e8da3))) (q (q (w 0x17fa08fc60f0c16 0x12ac25680f50b02 0xb642ff44ab8ef6 0x92c4ac42d98bfa) (w 0x13ac1828616895b 0x75650781d48b03 0x1cec3af86230d65 0x18922fec62f001e)) (q (w 0x8e44aa45ff8476 0x1ad432884130476 0xdc01c82888d67 0x92c17e87ce8e7b) (w 0x122c47984848eb7 0x162c552860e8edf 0x1dee12889da8b17 0x8ca3e7c22f0375)))) (q (q (q (w 0x23ce2e385bd042a 0x6ea491cad90581 0x2a724aac22f032e 0xdc22349598622) (w 0x1f0444249db8076 0x2b32442c7550f1a 0x2a7615f8a0f8aa6 0x22642808aa102c9)) (q (w 0xb6416d80f5076e 0x24ea16cc4a30d3e 0x18fc14342db94ee 0xede12582a9095a) (w 0xcca34fc2130b89 0x2b1a49dc3e909ee 0x13d42f64aa194ee 0x2a962b681ca89eb))) (q (q (w 0x17da444c8f51111 0x22aa55cc60f0c4e 0xaec07d81030c0a 0x2a7255ec2451206) (w 0x88a54ec4d309ae 0x94c49a4223837e 0x13ce1f784f2926b 0x285a1b9c37306f5)) (q (w 0x1a7c1894a1783e2 0x27c4444469f8f26 0x2b1e154875a9113 0xede563873b076d) (w 0x1b12444c5e11111 0xf5c4ba4ac78a8a 0x14f410f853692eb 0x1bee52286fa95b3)))))) (q (q (q (q (q (w 0x291610b821b0a71 0x2b8e007800d13b5 0x2bce01c803b0a79 0x12aa57cc2451141) (w 0x1c6c30644ab8bba 0x227429c471b8aba 0x2bca44ecad90c7e 0x11b2579c40b081a)) (q (w 0x71c16043b18762 0xf5c1e9894c88db 0x40c1d8808087af 0xb662ee82d88763) (w 0xdba2eec2c51579 0x158a55ec5ed08de 0x2af257dc1c90afa 0xb6c55085d1080a))) (q (q (w 0x2a862cb871315f6 0x2af64448af315f1 0x52428084a103f1 0x14f40b882c10586) (w 0x17b4237893b06de 0x4043b785d1080a 0x5412888e3001a 0x5c64448aa1157a)) (q (w 0x121a227c44f12b5 0x7dc53b85010236 0xf944ba85c50b7a 0x5c644481710b42) (w 0xc4c13d827d0959 0x16841f28ac5147a 0x9ee03d807d00ee 0x183417182ed1581)))) (q (q (q (w 0x14fc2c489310e2e 0x1cac01c86eb0dce 0x9ec1d8836f1462 0x147428d85d70baa) (w 0x11942f782d90a32 0x5c42e785ed08de 0xf7429b40399112 0x84429c417187b2)) (q (w 0x7541614215842a 0x9ee176880e83ab 0x2af447184d70019 0xb6601c888902e2) (w 0x321d8c9710c15 0x94c0ea446591c6 0x27c2256c07900e6 0x752498c2d90b9e))) (q (q (w 0xaac2ee493b8626 0x1bac176856d1572 0x12fc3958a490dce 0x17bc255851d0a36) (w 0xb642e784f50d3e 0x234a155c8890072 0xaac0058935041e 0x173c27a84d30d3e)) (q (w 0x83e444803905b2 0xdbc2d181a10a7d 0x134c1db8931153a 0xb6428d803909a2) (w 0x12b2107c20f1112 0x1464107810102ae 0xe416c851b0a3a 0xda429b420f9112))))) (q (q (q (q (w 0xc0c4cd42ab8b66 0x16dc2cf8a24876f 0x1604107888912ba 0x16b42b4420f841e) (w 0x25d41968ad88957 0xaa43df897c895b 0x16b43b042a98336 0x13543d184828b5b)) (q (w 0x16dc1ff849f0746 0xca447385688747 0xe8c26a841a8bbb 0xca42ee85648747) (w 0xb2c38486868bbb 0x1b9e47689c08d3f 0xdba384c3070c35 0x7b4160472b8a36))) (q (q (w 0x7b61228a6d05a6 0xe743b7805b1121 0x15b443347619412 0x1474532489190c2) (w 0x2afc2fe48e792ea 0x26bc180824b0b66 0xaaa180c3b704d6 0x7f450b42ab8a36)) (q (w 0x14fc0d182310b82 0x40c24583cd07a6 0x1fb454043cd80ee 0x147429c819511db) (w 0x28941ff8a19079a 0x120c04088e6879b 0xc1451282ab079a 0xedc180859f0c36)))) (q (q (q (w 0x2061d183ff09aa 0x66429c872b0a7d 0x24cc4d542ab8b6a 0x289415588ec8603) (w 0x167c1d184eb09d2 0xede4a8881c8557 0x1d5c0a785cf1139 0x25d21e6c3ff090a)) (q (w 0x120c3ab83cd0b9e 0x19742f543cd87fe 0xca41e6861689d3 0x2041ff849f0906) (w 0x29844c240818556 0xdac452803b0ec2 0x2a0c04f814d06da 0x13941ff891911ae))) (q (q (w 0x206040813b0102 0x27e2a1854f1055 0x2041d18aab0102 0x4ee2a2882e8103) (w 0x2a220a6c183036d 0x1cc082416f82de 0x1dba082c05b0722 0x15a2155c3d3065a)) (q (w 0xf44ea43a3948a 0x13961178aac879b 0x1fe22dac5290fc5 0x6d230dc3bd1362) (w 0x646116819102fa 0x28aa116c2ab0915 0x64c14642ab8336 0x1cae2a58acc8917))))))) (q (q (q (q (q (q (w 0x20604084d5126d 0x88a3abc3510a7d 0x153c4094223844a 0x20ae49988148ec3) (w 0x2b322d6c5190b59 0x1a1c2da48a5918e 0x225246bc6a10b6b 0x3c41384895846e)) (q (w 0x21fc2b88573056e 0x1bd4046899f0d22 0x1ce411b82950dee 0x205441d88030596) (w 0x3c63a287b1107e 0x23a434882cb07e5 0xfce1a0882e84e3 0x192c30f80c10031))) (q (q (w 0xbc06a87808033 0xd5c3a940d58066 0x3c2298c53104de 0x1bca078c8151532) (w 0x1cf2379c5cf0a3a 0x1cf61848a4b0016 0x822149c2930fc5 0x251431280190182)) (q (w 0x2c57140198c86 0x53c11683708183 0x1c82104c40502a6 0x44067422d832a) (w 0x2c082839c819f 0x416005876f117a 0x2b921b8c32d06dd 0x13ac49646258b4e)))) (q (q (q (w 0x6403482b289d7 0x113419d85130a2a 0x169c309406987de 0x196c13742b389aa) (w 0x1354326426f8d42 0x174444c83328677 0x128c4a4814f14ba 0x2a42199c4d50c2e)) (q (w 0xccc159833b11ee 0xccc19d8a8c8667 0x128e0b0831a8667 0x3c005800d0dc5) (w 0xd5c13688a68a2b 0x11341f787530a62 0x15c42b9864284db 0xb3c24c86428a63))) (q (q (w 0x1c4298899f0bea 0x160419d8a908a63 0x3c232dc5b70566 0x150c40440f1840a) (w 0x1b8e26a8612840b 0x279a390c8951035 0x14c4390851104da 0x6f43a089e9159e)) (q (w 0x23a436d887f018a 0x1bf437a8701118a 0xfbc14a87390dee 0x16241718205089a) (w 0x17c423980f10dc6 0x3c626a86170102 0x1f6a102c4d504e1 0x812136c6f70c6e))))) (q (q (q (q (w 0xb9413689e707da 0x205c4228805046e 0x3c604080f1106a 0x176414482a50e55) (w 0x1cec00686c5020a 0x3c4275800f0c5e 0x196c15984d50676 0x167c42c40f18666)) (q (w 0x774309849900d2 0x1a4443f80c511e2 0x23437b86f511d2 0x135452c82e50e72) (w 0x11343e0878d0eaa 0x202c11b80811076 0x211c28a881d09d6 0xccc32d82b301e2))) (q (q (w 0x265410480c080d3 0xacc26a8069080a 0x279c2da40698b6e 0xfbc430833b10b6) (w 0x8dc040883d1092 0x160440f84eb101a 0x20603482b31196 0x232c04082091329)) (q (w 0x1a603482b309aa 0x20609881090d8d 0x2292034c5b700d1 0x1a2060c73b0c5e) (w 0x2222034c4d50836 0x1a603484d50c9a 0x13f2078c3f31079 0xfbc421410591b6)))) (q (q (q (w 0x25844fe410987e2 0x8164ba839c8263 0x8262e985cf0551 0x21a2136c5170d41) (w 0x94423642718a9e 0x144543860c8553 0xace10a88d280a3 0x12ea199c5df12ad)) (q (w 0x1f54409881714ae 0xcee34480e70666 0x205c3f58a570d7d 0x26021cec7d51026) (w 0xcec38643f38212 0x11b62d08a3c8837 0x2bda25dc2ed100d 0x294a23ac49108ea))) (q (q (w 0x11d441a88270682 0x183430584bb0986 0x1c1c35a86e1117e 0x2aa42fb870d0e1e) (w 0x7f417082d90ffa 0x4450d88ab058a 0xb662b5851d048e 0x11d63f485531001)) (q (w 0x23ec454858505b1 0x11ac237844911ea 0x167c2c485e10bda 0x2d4095860285b3) (w 0xfa4479425b84b6 0x99c16e800509ab 0xb4c26a400584b6 0x1fca12dc26714da)))))) (q (q (q (q (q (w 0x242c13a42dd936e 0xd0441844d59006 0x210a275ca29082e 0x15b442845178e46) (w 0x1dcc435453190aa 0x22a42078a3e8b03 0x17b42358011048e 0x48c0ac440f8bc2)) (q (w 0x9d205ac09b016a 0x203a091c95714e6 0x13e40ac45b58f2e 0x1422dbc4d7090e) (w 0x16d409186890e32 0xedc410465b8b02 0x23a43488ae7076f 0x1ffa35fc1230d0e))) (q (q (w 0x1afc408880f127a 0x177c543465b8cb6 0x3a432d85df938e 0xb1453182050b6e) (w 0xe418680b504ce 0xb64002840f09ae 0x167c2d0821f030e 0x34c29b853d0b12)) (q (w 0x22a400882470a3a 0x17b423588f511f6 0x1c4c2f085ef051e 0x1a444bd83b6800b) (w 0x1c5c028403991d2 0x16243fe80398072 0x177c35f81870a7e 0x162402840b588ea)))) (q (q (q (w 0x1c6409181870a7e 0x8dc2e686510c9e 0x135c3b742058bbe 0x87e1f78109002e) (w 0x87c41f8aef1075 0x87e2c485a10b46 0xb661f981091069 0x84446984f50ede)) (q (w 0x87c29f81a300fa 0x9dc2ea8507040a 0x17bc14780b501d2 0x1c4c47d84750ffa) (w 0x23d42f6846f08d6 0x23d447c85e11152 0x2d62f085ed08de 0x21ac42583ef0409))) (q (q (w 0x29bc102c2cb101e 0x11bc45480b511f2 0x17bc14785ed08d6 0x1413b85070bc2) (w 0xc2a10fc8fb11ea 0x185429f84e1043a 0x161410f859f0c26 0x68c29f421f91f6)) (q (w 0x2ac21f9c59f12ba 0x84410e8217131e 0x13c210bc53f0346 0x96c01e816902a2) (w 0xf604d811b04ce 0x20dc09a88b70c19 0x200c41a88411216 0x22fc30687fc82d3))))) (q (q (q (q (w 0x5a416e84eb0d62 0x54c03980a3014a 0xf40ea893b05c6 0x85c2c485a10b46) (w 0x87c10782d907e6 0x9dc2ea85d70b0a 0x23ec4548713000a 0x11ac237844911ea)) (q (w 0x11b2002c5e10bda 0xf61b783cf00fa 0x29c10881fb0b7d 0x14dc29f851d0346) (w 0xb8c15d85de814f 0xaec0a787928423 0x81447c42178582 0x84410b80b502d2))) (q (q (w 0x161427a84f70906 0x141c2ea8ae90b8e 0x9dc02e8ad703f6 0xa3c2358449030a) (w 0x95c12c86050e26 0x167c2c485ef04ba 0x11bc01e8005014e 0x23d42f088a90bda)) (q (w 0x14740b640a791f6 0x22a401e8005014e 0x17842f6846f11ea 0xf6443880e800b) (w 0x72a053c2cb11f1 0x142c53540b58a16 0x2d430687190d12 0x142c40540b58b92)))) (q (q (q (w 0xbb40b440b5816a 0x17bc12b88a082d3 0x146c13b832f0bc2 0x1447d88f5002a) (w 0x14c4003852a82db 0x12443c287b90fe6 0x7640378a530936 0x1e1a086d5118a)) (q (w 0x1e00387170cc1 0xbb4248856d0c65 0x5a40038829105a 0x112416c8aa90c0e) (w 0x8d45088122800f 0x7f455b88ab0bbe 0x263c2df85871436 0x14e40c381a3042a))) (q (q (w 0xa3c23a80070b12 0x5b418e80130bde 0x5428d82d90c0e 0x17b4237846b000a) (w 0x178445488fb11ea 0x11d420d85f6800f 0x15ac50d8ab7014e 0x68c10a898f0b7e)) (q (w 0x2d42c48539030e 0xa3c2378aa9000e 0x9dc1a880130bde 0x23d400280150a36) (w 0x181c2f6846b02da 0x1e2f088a911f6 0xb2c2df856b0bed 0xcec1ce82150e1a)))))))))) (q (q (q (q (w 0xd4429c81870346 0x1be30385df04ee 0x16dc07480a70071 0x1bc2c485a3001e) (w 0x4c06985ef051e 0x181c1868369065a 0x83c454846f1552 0x5428d8277000e)) (q (w 0x11ac47d88f5000a 0x23ec23a85e10bda 0x17842f6846f11ea 0x260c03482d8800f) (w 0xacc27a86188073 0x167c29c81a3043a 0x11bc00387fc80df 0x5428d806f0bda))) (q (q (w 0x178447d88f5000a 0x14e41d181a2800f 0x9dc19680070b2e 0x23d400280150a36) (w 0x28fa002c58511f6 0x24c2474007848e 0xea431586590156 0x17d420981e7022a)) (q (w 0x23a446283f10e7e 0x29e029842680df 0x182a014c0291125 0x554221401d803a) (w 0x2b6205ac17115b2 0x2452069c43d02aa 0x4c4381411588c6 0x5a62a188ca8263)))) (w 0x34007800b0649 0x16d8a2a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,30830375736082308503060484),(2,2040039),(3,134155922456739),(4,122060556337185),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963883581633183830),(12,140706207402770414577313733230421839910680591713272024777334243332),(14,567654461237022866989639338716439488102406),(17,110514207752328),(18,1720444883825385534),(19,1720444882751512638),(20,4612172439626495483952),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,117661972283475),(29,109414427410578),(30,1135009372893061174),(31,145140367032329),(32,1376393),(33,1638537),(37,15089778950057228369924),(38,63145348102836858871132214381618356306),(39,3449113),(40,1720477324451766382),(41,117112149319766),(42,517250301749771223843806740208948506312708),(43,115463853326510728799469615),(47,13691617436),(52,2089179),(53,14942214005766452543494),(54,11437526295343385591830),(55,69288544809297669871829915955443662852),(56,208915598581789),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,210015244001311),(64,23575750731573682906464262),(68,945889557857503962288917987359),(69,103367843513966311968006217),(70,1697925783156621341),(71,126457461932231),(74,8228103644170304176287),(77,14228349077),(78,9002965987102089953444),(79,15436677241),(83,73752592536779439293276246),(84,130869614557032126341136409),(85,1243008891927830546),(90,69823805015487630146158790),(96,927842140230500392),(98,3383639),(100,968380583385489559),(103,100066498166935),(104,117658348609682),(105,8523413698179575169175),(106,1540348726211158023),(107,1369127825113989160),(115,3449175),(118,15121510078609214046209153087049875460),(120,1117009269243183173),(122,139101912670395),(123,8670956118424228823199),(127,986394981894971547),(130,67103352936929245156360352),(132,119861129420883),(134,999917878962200774),(136,841895944026646574139248672797),(138,1040453574143320214),(140,12617982821817884336153),(141,1319067),(142,38387010726462824154325017),(143,14094370921041806483550),(145,93699647064300928037740582),(146,12684894366),(148,9003078573244483518628),(150,1135028614817333413),(152,4464535452037144838166),(153,1297054836503805975),(154,12618144953603694714902),(155,9408879931715770310831),(157,136352864600167),(159,4686036005154961473596),(161,129660762420795607546544150),(162,1486240109874995269),(166,792728653515767944),(176,1297054836638056472),(178,10805821596),(180,1117005968963780711),(182,927837191354130538),(183,73751337987024202405077140),(184,127008761438415),(189,1315075283132653602),(196,3800470677031586553897),(199,10847144907794660253730),(200,828758550314819747),(206,8523323606392395554974),(211,129756332163183),(212,93694961032856553415557145),(222,3547457),(224,1914088669464338473),(225,6369414459848786694579663816376346),(230,71939794188743397875146910),(233,102266125508775),(234,70729171052474814881349786),(236,1878054926387961875),(238,114859537981652103437107245),(239,1441185969377484837),(240,693273020434127527614594883592),(241,1441211808303480877),(242,7748194937405214223364851924860934),(244,21103076649220553042591711637287256068),(246,9002929945110193062036),(252,13691756731),(255,129205167038633),(260,1121531012893302953),(267,76775607935975732257636522),(273,8781505959233354866731),(276,11806479191216153272361),(277,1369121227842879528),(278,1148544913740472483),(281,97318457409704),(288,14351828127814655426578),(298,14362566807),(303,8154379717720292032676),(304,959369537316561065),(308,1071985919434055854),(310,1878059873988919331),(311,8458532399486712534718189014540338),(312,139654620758089),(316,1720444882751512631),(317,1135007170179334207),(328,572025879535517755),(329,136347495374903),(332,100066833408057),(337,15237582610421116452943),(339,129208120033446),(340,846779545894019226),(341,9408879922918737764521),(344,14610172612439680614406),(348,136353804877913),(351,927851486079336520),(355,8523413693230766112934),(358,8781690634857772146863),(363,139104060407995),(365,8670969634171383144620),(378,4685954936513512489010),(379,11437553315291949621270),(381,115463853326510728799469599),(384,14020363257917316472940),(390,139650796044470),(391,1040435979809480854),(399,1396148323836420118),(404,13624737989),(405,124808798503109),(408,8375794705192021311634),(409,93701122785810777024946214),(415,855785096552456355),(418,11953868503918762827842),(420,73752592536779443454714051),(422,112163609419970),(423,116561924366530),(425,12617996333166656823363),(428,4685936913868196036687),(429,4685914397519326462002),(435,549710667370027351063374610590),(440,963883583579685063),(441,569517707961677441962400579778),(443,74961259975859206551306404),(446,520014601475679303396801789365792194740228),(448,7969948313477736579208),(454,1486237360290619461),(472,4686036005155095937084),(474,118761014730912),(475,14020660531780699783226),(477,1040449724912943158),(478,15436415097),(480,4685914399168258334775),(482,117655865049145),(484,1906764406487333368679663697018905),(486,9003078582589929660564),(487,963885232645791938),(488,210015244501047),(491,1040445327000658083),(493,2072789),(495,936859236700815528),(496,1724938037488025636),(506,120960776274076),(508,12544200351321898524740),(509,1878054926790713394),(530,1720444884026613847),(534,130305551278274),(538,8781713157805590405283),(551,12544686740631343243332),(562,127007418769566),(563,1950092727538876448),(581,7010587004609316020374),(590,230284051237417362433687814148),(593,792368670089304122345428058136),(597,8671010170415783207082),(598,1040455772361220254),(604,572025878461775931),(605,981884782848458815),(606,13909259411126936551492),(618,767587509710524341666984689702),(626,8781505963632006348969),(628,206720400826456),(633,12617996332616766644249),(650,1053955574180593770),(651,981902378725490711),(660,1396163717200535577),(664,1135035763588440154),(669,8781708649255677542556),(678,1058472921193439433),(685,1071983720075174051),(695,136354072313897),(703,1139544861915447452),(704,1144052859521712237),(706,253),(709,14094366441082954178654),(714,14905469169396917846062),(724,130857722831017),(726,129208119845033),(727,140203504943311),(728,140203504623791),(730,1135035761172521014),(742,237501088940082),(750,1071985917353828522),(751,139650460467263),(756,117661166936153),(766,9408767321931125080118),(767,119988322814695694584037380),(770,11476992165),(781,16644882600),(782,1040453574143418569),(783,14351864145614343290884),(784,103367843446410118131081241),(785,106665178718262),(786,17114259631),(787,3137917),(788,14794586003383372529668),(789,14794631044877875544068),(790,235235811468354868127023104006),(791,113261375971486),(792,3449209),(793,4686036005156035461182),(794,13909268418326325510214),(795,206716306890777),(796,227057674731575),(798,9777116656828877504516),(799,113262516822174),(800,14499483139698522718212),(801,14610163604140780027908),(802,1062978718233223331),(803,14942204997467551956996),(804,227055728476210),(805,14351918195407746891782),(806,17114652894),(807,3547447),(808,231453774987314),(809,235302065684530),(810,130857656180934),(811,130307833176236),(814,12214804537),(815,8228103641420921094303),(817,3186971),(818,15839338671),(821,3514711),(822,3514715),(825,3252517),(827,3186983),(829,3186987),(830,3547451),(833,3383643),(834,71939609207815877536702489),(836,3449143),(837,9002965972258280210583),(838,9002970478057333604499),(839,3383611),(840,3416379),(841,3416411),(842,106663500726277),(846,2629913),(847,170982447611963),(848,229254751731762),(849,3219787),(851,1040456323392266441),(852,188574767890526),(853,3449189),(854,106663500726289),(857,69958675637457903765516631982135623684),(858,3449173),(859,14228742341),(861,128651249950725),(862,981891382267494490),(864,873800593164091450),(865,15906726044),(866,1035941175671111782),(868,3187039),(869,254426883673885092231172175033913791789326520067080196),(870,16980353196),(872,4685936917166395187255),(873,11437553330685045260313),(874,3416421),(875,1099002567986733239),(878,563010433741979690),(879,3416427),(880,3481963),(882,8781690634857973473438),(883,7600896327966262542399),(884,1116999371088609400),(885,1135013769598091388),(886,873798394140835894),(887,954869784503271508),(888,1071985919098699949),(889,8523418180336242458772),(892,140203505017054),(893,69823804938916539466498194),(897,1693419986183954488),(898,968378385838825619),(900,1148548761762848943),(901,15168348307),(905,15772475590),(906,9002984002601856041117),(909,38387453542908282603651134),(913,981884780365406231),(914,65289927305006456960729237),(915,130857387475139),(916,127008761372879),(918,8781708649257690824860),(919,1099007515990450354),(920,153937533927429),(921,12544200349672429731907),(922,972895730905194646),(923,1071985916481134748),(924,206716306915383),(925,113261375897751),(926,631411686762739092706796355746),(927,1711436583985127484),(928,1531290399598616581),(929,8781713155605359280303),(931,118488824206697214043758598),(933,981901827359596693),(935,134156190892195),(937,1032561981787847661557481783300),(939,130857387212871),(941,842274297670394025),(942,1071983720075485385),(943,927841590474686518),(944,109963646017594),(945,122060556378313),(946,12215083159),(947,981897980142665818),(949,1720477324451766366),(955,210015244501051),(957,1099007515789058211),(959,16980541627),(961,38387859294705713016143897),(963,1098990471815299236),(965,1116992771199557683),(967,139654621102206),(969,1144045709810909342),(973,103366625961301252495564825),(975,1148547113099509926),(977,128656686538949),(979,127008761045161),(981,569483248557709473859642834972),(983,2089303612203088261587729672962052),(985,9003078573244416336036),(987,8191327264458147291295),(989,139104597401820),(991,69823804871354847736512678),(993,1058466322647072955),(995,1135020367473262716),(997,9039904513996642443465),(999,828758550046359688),(1000,11275280441),(1001,8781708641010212880551),(1014,13423149177),(1015,116559507824724),(1018,3137857),(1022,139651399876734),(1042,116561655308377),(1045,14020480361403232649300),(1073,138554169589859),(1078,126458199482454),(1079,8523301092793580413097),(1080,1040455772025462947),(1081,2039911),(1082,196271215050812),(1083,14462598659850004201478),(1084,1582191371073917402547305542893572),(1085,2089281327771555914135819929124868),(1086,1040453574143393993),(1087,3383607),(1088,136905573720233),(1089,140202632339607),(1090,579387977797812130688010534940),(1092,2040038),(1093,17114685630),(1094,1099007517198532786),(1095,93694961032856553415655449),(1096,1135043461243666541),(1097,11806479189566885912624),(1099,17114579151),(1101,242662544862056434120058617881),(1102,1040455772562514078),(1103,1630371791967707210),(1105,1071985917487964323),(1107,36573253062157757671997462),(1110,206720602153048),(1111,1531273906991308805),(1112,12618036867212637823055),(1113,1040455773166575782),(1114,38387453335714659312222246),(1115,3137879),(1116,1040449725718405270),(1117,2040021),(1119,3383679),(1120,3137913),(1121,207266465562686),(1122,3416405),(1123,100616656699542),(1124,17114710231),(1125,1117005968963780728),(1126,228706539470904),(1127,36573400640615597048528916),(1128,1071983720075550921),(1129,127007553093807),(1130,1103503969195040922),(1131,614054530876090751923796762674),(1132,36573216146145014106497046),(1133,121510263562434),(1134,4612172461069388365874),(1135,140202162692246),(1136,8438017250203577189429330403844146),(1137,15503581347),(1138,7018411948854286449054533474811925),(1140,3416445),(1141,3121529),(1143,17114652862),(1144,208915598639163),(1146,2039977),(1147,2089167),(1150,139100973129882),(1151,113812272791734),(1152,117572721930475793989894150),(1153,104466222637210),(1154,210015244378174),(1155,1144036913717887150),(1156,124808261599429),(1158,4464508416693807546400),(1159,2629943),(1160,73752592536779443454714057),(1161,13208440772759499882534),(1163,3514649),(1165,3187019),(1166,117661166936150),(1167,1035927976698961979),(1168,127005875314838),(1169,846779546229661850),(1170,572025879401316411),(1171,1071983720075288745),(1172,3121493),(1173,1103512766093451455),(1175,117270416679571600038821892),(1177,208915598770235),(1180,4686036005155968368732),(1182,572025879535648827),(1183,10404224894390134603803),(1184,4686036004055584309303),(1185,97318457401512),(1186,14315015698961427202052),(1187,7748194932568920649095976520384518),(1189,127006882062499),(1190,1071983718196240547),(1191,846822926480610586443203100694),(1192,208915598762044),(1193,140201692618921),(1194,828762948495548552),(1196,76774390441858018972123294),(1197,12544200349672563974212),(1198,17114292399),(1199,187475122028636),(1201,1396148323836420134),(1202,1053944575775555645),(1203,999917329072120009),(1204,210022760964158),(1205,16711966936),(1206,1711436585126027349),(1207,103366625974812602274340889),(1209,1715905546915610656),(1210,127008761307339),(1211,1720444882482872351),(1212,1720444882482815007),(1213,11585127268431583174682),(1214,8523251547150365376681),(1215,126458065264724),(1219,1720444883825385566),(1220,139653412798585),(1221,579413369298807706251911594146),(1222,8523224525002509721750),(1224,12618144953603694714950),(1225,11437481256048577101871),(1226,17114521790),(1227,1067481766225600674),(1228,1144027566728003710),(1230,1004406083547447455),(1231,4612231013361833705528),(1232,116561655308372),(1233,209465085984824),(1234,1040449725382860996),(1235,117660831694999),(1236,7896134315035445149847),(1238,119858042708058),(1241,12544200349672429731917),(1242,140203705950367),(1244,119860459299015),(1245,128657827389637),(1246,138555109474428),(1247,127248593063336578107744306),(1249,136355146301539),(1250,1144020970262388862),(1252,990912328102043799),(1253,14832804012),(1254,16643334151),(1255,16643334161),(1256,954873080286224471),(1257,9150639029325103300719),(1259,927837192025522297),(1260,130857387614403),(1261,8191322758108666937490),(1262,767561210961707746907247755289),(1263,12617996333166656921670),(1264,9003002018100078551241),(1265,73752592536779443454697672),(1266,102762052371028396944760900),(1268,1540279456911474695),(1269,100066162565269),(1270,227056332455986),(1271,1098999269787607188),(1272,16712106185),(1273,117661368910023),(1274,1098998720098902164),(1275,563009331009085466),(1276,15532554874664910372886),(1277,188574365057080),(1279,12765570287955625025562),(1280,1720444884026613839),(1281,1117010361305341977),(1282,129208120262822),(1283,1544801198480728120),(1285,130304477339796),(1286,9408915964910835785879),(1287,927837192025522249),(1289,118760746303624),(1290,29621708112329671178600470),(1293,138554371817629),(1294,209463542431794),(1295,1724175665335251888982071854546948),(1296,1071983720075354287),(1297,1693419986049638456),(1299,1071983718196175017),(1300,12544348970109601751060),(1302,127007486189734),(1303,9408879910273146044591),(1304,127008827957394),(1305,104465886994601),(1306,972891882211819688),(1307,8523364145386782736542),(1308,127006345191593),(1309,188180185631299740482142339076),(1310,130855843774632),(1312,8523418197381021769911),(1313,8781690634858913095846),(1314,127008761045163),(1315,208915598770221),(1318,17114316975),(1319,1071983719337238694),(1320,124806919127188),(1322,959370087072415908),(1325,1148531167496429731),(1327,1062978719843868847),(1329,138552223965370),(1331,67103316047930951925514398),(1332,1098978925735084180),(1334,1098990471815135380),(1336,1035930177400258623),(1338,1135024768069632083),(1340,113262516879511),(1341,73752813897709427480871099),(1342,1711496513744511068),(1343,1135009369202589759),(1346,8781713157804248031390),(1349,8633923006041897058458),(1350,138553901154425),(1351,68310876628332994337489059),(1352,1035941175671111801),(1353,68310876637340193592213667),(1354,74962403646967979084890260),(1355,106663500767381),(1357,106663500800151),(1359,8486466154185934815321),(1361,136355146694762),(1362,8633895951455629451327),(1363,8338770589565932830883),(1367,1144050657008746559),(1369,1053944575775580218),(1370,134155586912439),(1372,4686036004055584063548),(1373,67103463590368790980288686),(1377,64685132308756622771953753),(1379,1035941175671111753),(1380,927846539149631651),(1381,25502392365),(1383,175926021652497),(1384,9150512907099087233144),(1385,1062978718501462174),(1386,208915598639181),(1387,1098976177492959380),(1388,1040455772562571422),(1389,846779545692692634),(1390,8670771448846790983843),(1391,71032730672951778725888163),(1392,114855111037848971834794076),(1397,107214598815895),(1398,107215202992279),(1400,73751633161953178209763479),(1401,1040455773435093154),(1402,126457260490810),(1405,1071985919098577069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457643,get4 s2457643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb20c2c5890a7d 0x1ce414f81a38182 0x3c006800b0bd6 0xd45098ac28397) (w 0x34007800b0076 0x7ec198853c83f7 0x1cec007803b0892 0x7ee005862f001a)) (q (w 0x7ec374896b0df5 0x34007800b0076 0x284a0fdcac70892 0x3c005803b006a) (w 0x7ec15f8449001a 0x178c258842683f7 0x8162378a1283fb 0x23d4507420f857e))) (q (q (w 0x2c01d8035041e 0x1aa2107c00d001e 0x1452108c1350986 0xec317879f0a16) (w 0x856006800f0016 0xec01a84631425 0x87e006800f0016 0x232c0fd88c30395)) (q (w 0x83c0b44257841e 0x1bb4311828c82d3 0x232c0fd88ac84b7 0x26345484277841e) (w 0x1bb413b89590c46 0x1cec007800d0016 0x9de10788cb0c0e 0x17aa0f5c1eb036d)))) (q (q (q (w 0xa5410788cb03f6 0x9de10788cb04ee 0xec31789690a7d 0x22fc006800f0016) (w 0x1b02159c2770dea 0xb8c17382ed04b6 0x2c39d862f04b7 0x1b1216cc00f001a)) (q (w 0x22fc16c80250566 0xa2a16cc2770dea 0xb7639d862f054a 0x1cfc26481e70d95) (w 0x1014377876712da 0x11144ed82bf08be 0xac39d8017043e 0x2c01d86ad0d2a))) (q (q (w 0x23140fd800d001e 0x12fc48286f711d2 0x9dc37a88bf0c1e 0x10da10fc5850f8e) (w 0x172c11d82390f5e 0x31443f888f017e 0x175402d872c863b 0x9c35e82db0f86)) (q (w 0xb6428a81ff043e 0x22fc30784bf0b12 0xacc36285930dea 0x1d7c14a808d04ae) (w 0x2c2c287c705ba 0x232c13b800f001a 0xc74040421f841e 0xbec18c82b70c5a))))) (q (q (q (q (w 0x1b0411b82cb06fa 0xb743af8295043e 0x2c35686950056 0x23a40fd800f001a) (w 0x6f443f86f70d22 0x22fc482860f0e02 0x1b142c982770dea 0x16143e382570566)) (q (w 0xc4a040c20f1196 0x181c0d280810182 0x2c39d862f04b6 0x24ba040c00f001a) (w 0x17e44cf8497092a 0x1bdc47486ad0d2a 0x1a43b381fb0396 0x83c46580811332))) (q (q (w 0x87e005800d001e 0x125424083a70be9 0xb44481894501d2 0x192c10f82c5059e) (w 0x18bc3cf86c51162 0xec35686950056 0xfdc006800f0016 0x1a4c47480690ece)) (q (w 0x72c37a80c50dee 0x26642fe829503f6 0x87e10788cb0102 0x41c02c82d51315) (w 0x34005824503aa 0xba4175821f00b3 0x266403482e30bfa 0x142436241d58102)))) (q (q (q (w 0x304373421f842a 0x7560d281d50183 0x1b1410a86a11199 0x41c09082d6842b) (w 0x2c02c88fd0af2 0x2c0ea86eb0182 0x1a40d2800f001a 0x16617180811332)) (q (w 0x16400b82e31329 0x1a8202cc0811332 0xf0c3a9838f0ab2 0x198c48d88e50642) (w 0x79c1d489450c86 0x23c42fa85f90bfa 0x28a4209807115c2 0x1bdc46288e90d26))) (q (q (w 0x1ab434a802b0396 0x7ec007800d0016 0x1d9c1f8820f1196 0x306040899900d2) (w 0x3040eac5850dd5 0x306006800f0016 0xfc40fd81690429 0x2044cc80690ece)) (q (w 0x5a610788cb052a 0xfc0ae813901c9 0x196431d80ef0156 0x1d4c314861f0cce) (w 0x11f408583210682 0x1a4c48b841308fe 0x17ac37b86ff118a 0x5a411d8239119e)))))) (q (q (q (q (q (w 0x2c34a802b055e 0x6940fd800f001a 0x2664034876707e2 0x232c14a80c10102) (w 0x8dc0b4402b841e 0x2c006802b0d82 0x3400581a3001e 0x752015c1a5001e)) (q (w 0x1a43b3802b0922 0x2664006800f0016 0xf6c377402b8102 0x34007800b0056) (w 0x1f1c2b6816c8157 0x30610788cb0156 0x14ac15f83390045 0x1a8411c817b0a9e))) (q (q (w 0x1b540d2803b006a 0x19cc49986c10bfa 0x1ab42fa84950c86 0x267c1678059011a) (w 0x237c00b83f70d2a 0x72c37b88e90182 0x1f1c10788cb03f6 0x2c01586ef0156)) (q (w 0x1d9c39d800d001e 0x5e040899900d2 0xae040821f1331 0xac00b82950345) (w 0x232c007800d0016 0x284a005c1a5041e 0x2ec13a400d88d2 0x232c00589d6801f)))) (q (q (q (w 0x15c42fa400b841e 0xcbc29e40178932 0xf7430b402b858e 0xe6a01ac8ff0c2a) (w 0x14ec2e1833507ca 0x12dc2bf403b8aca 0xc2400540598c02 0x2ae22a85ea8103)) (q (w 0x2ee40884251009 0x2c060c4df0b5d 0x182c106860e8273 0xc24155800a82d3) (w 0x22dc09a416d860e 0xfc446e4135804e 0x72e26d86188347 0x75640b82371009))) (q (q (w 0x2a0f3c45512dd 0x13b42778365144e 0x8361f5895283f7 0x11c2107c5191409) (w 0x85628084ff07d6 0x87e2d185a10015 0x83a12bc19b041d 0x3dc4dc425b83a6)) (q (w 0x3de28c89b915e6 0xfac13bc54f1065 0xace2cb88690b8a 0xafe449890f0665) (w 0x16f41d680f70e25 0x3de2cb85190ac2 0x9a412f899d0a01 0x1b0c2dd816305aa))))) (q (q (q (q (w 0xafc41180f70af6 0xa540c3859710d6 0x3de43482251022 0x180c0e983ad01e9) (w 0x1b342b185610b7a 0x6bc0d580f70af2 0x8c42cb8519032a 0x3de12b82b3045e)) (q (w 0x6ae2bd83e90b79 0x112442089cb0a09 0x17d20d7c5eb0e06 0x3dc29c425f891a) (w 0x6ba07bc5970a32 0x21ac093825f11d6 0x49408d8902824f 0x4940b88500824b))) (q (q (w 0x21ac0148823024e 0x21342de856b0af2 0x2c189872907ca 0xa540d5805f01ee) (w 0xacc1128231045e 0x20442cb851910d2 0x61c10740f784ae 0x1dc03a800a824b)) (q (w 0x9c391843680eb 0x1d203bc0c5117e 0x1034205807380e6 0x49e0ca817280eb) (w 0x1f8c41e8459105d 0xae41b281ab904a 0x17442ec809c835f 0x97e0b88ad8813b)))) (q (q (q (w 0x1040d881ad14a1 0x87c12f83810a7e 0x110c0aa80130132 0x6bc15c81ab087e) (w 0x28c412f40138892 0x110c21f81550026 0x4e15c81af0892 0xe0429e81950081)) (q (w 0x102420380730baa 0xae40d781ab0026 0x12cc21340138892 0x13f20d6c5e70166) (w 0x114c41741af828e 0x6c62f488490fc6 0x146c1b580b5087d 0x21a4148881e816b))) (q (q (w 0xd1c1bd425f90ce 0x2a3a148c35f04d3 0xfea0bec17d03d6 0x74456d41eb8a26) (w 0x2be05780728567 0x2a15fc4ef0015 0xc4a16bc3050606 0xb6616082bb029e)) (q (w 0xb6e03d807d0621 0x257416ec1570015 0x1ca175c6130c2a 0xe6a181c409080e) (w 0xc1e2b185690766 0xa3218ec2450581 0x1dfa190c149028e 0x167400543258bc6))))))) (q (q (q (q (q (q (w 0x1474163432f8b36 0x82444042c7802a 0xd7c41982710413 0x9c60cd851b0a7a) (w 0x16144358581133d 0x98c16284550542 0x32c04c884d0fce 0x1efc43485cf1462)) (q (w 0xa944908a39000a 0x9c44e2819b04ae 0xf640aa800a8133 0x94e129807284e3) (w 0xcc626f84e10015 0x1ca056c0ad00e5 0x1dda123c2470492 0x15b43fb42498986))) (q (q (w 0xde06380368667 0x31e42785451051 0xcd630a81570c25 0x293419dc3310c2d) (w 0x28e05180728683 0x12b21b4c2e71031 0x1894040436f8a36 0xdee47b83410103)) (q (w 0xee0f781f50075 0x22ca0f7ca5b0e79 0xdb44a6437d832a 0x13b444b438194b6) (w 0xc16182800a873b 0xe8e28d851d00e5 0xe0a1d3c0051111 0x87c29f438387c6)))) (q (q (q (w 0x175c34683a2875b 0xece0ab889c8747 0x94a1e1c4630e69 0x12f4381425384a2) (w 0xa8a1edc44d07de 0x1c0a1f9c3ef089a 0xfee1f7844d0c6a 0x1ca07cc0f900e5)) (q (w 0x1ca204c705067e 0x4e2205c70b0e5e 0x21aa09cc5b10612 0x44068427b84f6) (w 0x46008810681a3 0x1ca050c0a100e5 0x100c0394107849e 0x40e0818072849f))) (q (q (w 0x1ca065c0cb00e5 0x3cc03940fd81fa 0x1ce058807281e7 0x93a058c24d020d) (w 0x21bc05841078802 0xc262588762849f 0x1c9205ac4070169 0x8dc4ee44018606)) (q (w 0x101e1238af08807 0x3ce01b80f30145 0x103628d851d152d 0xf3a207c679031d) (w 0x254c28d853f07d6 0x136c19883b30c7e 0x167c4778035066a 0x16c419d40358c9a))))) (q (q (q (q (w 0x150c40d433b8272 0x23140378a28879f 0x106e177860c80df 0x183221ec2f112ed) (w 0x5c4a280551202 0xea42fa444580e2 0x1bdc474849907b6 0x80c32543a98e06)) (q (w 0xcd418544598796 0x1eec44585cf14be 0xc2a235c5990af2 0x158c1a08335038a) (w 0x1b342cc85790b9e 0x1620e2c37b08d6 0x1b3425a81c50076 0xdec2cc846b096e))) (q (q (w 0x2bd201dc0690af2 0x16600285e113e2 0x3420e2c74f00e5 0xbc430740d182a6) (w 0x230401343358992 0x11ae3df82848683 0x10fa1a6c3b90699 0x1862236c45f06da)) (q (w 0x15b43f044718662 0x1fec14e87e488eb 0xccc14e847488ff 0x15b4416447f88fe) (w 0x12b62b6883a891f 0x22225ac56d108d 0x15dc4424089899a 0x87c2e044b78ada)))) (q (q (q (w 0x17544388302897b 0x9b2270c44309bf 0x2764065426d8472 0x124403744eb843e) (w 0x13be2b6885880df 0x170227ac54f091d 0x84c4aa8a2706f2 0x26340a9800b043e)) (q (w 0x66c516824f12fa 0xde62b582a5049f 0x252c18184630885 0x33427544f786ca) (w 0x13ae1b2894b09ee 0x8cc02e800d0655 0x1041f1837f0b82 0x14dc29f81a10016))) (q (q (w 0x8ce1bc856b043e 0x84424689c90a61 0x12b435b833907b6 0x3401188910572) (w 0x160405b84b5040a 0x1c9c2c4859f0be2 0x252c11980370082 0x13ac2f8837908fe)) (q (w 0x8ce46a89f48423 0x51c2328a9b152e 0x14c4234849f09fa 0x17c41f783f7095a) (w 0x31421c84bf07d6 0x115405588a70dea 0x236c27d432b816e 0x22ec138837f870a)))))) (q (q (q (q (q (w 0x2244332846f07d6 0xd7c23a80410656 0x15ac108835106c6 0x12d42f8837908fe) (w 0x22ec1bf421189d6 0x2aa195c3eb08de 0x160414682e31186 0x11fc2c4859f0a6a)) (q (w 0x13ac25a85f106f2 0x2244108c5bd0422 0x2c42f8856b0656 0xfac1bc804108ea) (w 0xfac2b582108657 0x52c1da834e8423 0x11bc45d800b070a 0xcac10888910cca))) (q (q (w 0x2c42b585f107d6 0x52e1bc804108ea 0x123a108c5511121 0x1544199414b8296) (w 0x87c31f853e8657 0xc5c11384b686ff 0x1ddc17384cb011a 0x1bd445f85f1076e)) (q (w 0xeac2f98701037a 0x89e37b88e914fa 0x89c2c0859f1369 0x17c41bc847f0666) (w 0x89e09784eb096a 0xed605588c10849 0x17c419982050421 0x123c0a583790082)))) (q (q (q (w 0x1e8c55d82268297 0x22fc30584bf0046 0x2ac02085310dea 0x2b641bc847f076a) (w 0x12d42d185890a36 0x167c2c0889109d6 0x11d42f8835f0e4e 0x84602082048047)) (q (w 0xde40a5835f0046 0xde41084023891e 0x8e011848f06c6 0xde4011832b1121) (w 0xcca011c5f1091e 0x153c448414b8aa6 0x52a108c5f10046 0x8e10880230412))) (q (q (w 0x2a0a5c19b0a7d 0x1502104c4d909ba 0x253406582830a36 0x89e22e84748423) (w 0x251433b8555031d 0x63c43e848e831f 0x14c40368239080a 0x13240a082fb096a)) (q (w 0x1aec2ba84b7087a 0x2a9448282950a5a 0x1bd443f83d1097e 0x17c401185b50e72) (w 0x12d408a84f48283 0xc6c05b8161017e 0x19c105820300da 0x1c0443f81bd0282))))) (q (q (q (q (w 0x183414a87390dea 0x16d41e884bf154a 0x190433785f10046 0x23420a0c5750d76) (w 0x115423a41618d4e 0x89c2478161096a 0x17c42da83d1097e 0x8c552860d0b12)) (q (w 0x1c040de81e2831f 0xa540c787390282 0x8c55285f10b6a 0x18403184b68283) (w 0x2a942ba89050282 0x8ac18d41418046 0x87c0a38104831f 0xfac0b081150c3a))) (q (q (w 0x87c3a1800a820b 0xd944d2810509ba 0x1872082c3eb016a 0x12d4256810509b2) (w 0x11d4082c0ab0c6e 0x1ce4224854f091e 0x15ac0a087190c62 0x8c2f885b5052a)) (q (w 0x11242b581048283 0x2342a7848f0e72 0x17c42da82950282 0x119a082c023154a) (w 0x183409f871f0226 0x41423a411385a2 0x224c1758ab2820b 0x16fc2de822507ca)))) (q (q (q (w 0xcc4309413f8ad6 0x4fa0a3c95d0283 0x11e4137413f852a 0x23a43488a7d056e) (w 0x4fc34d86990d12 0x8dc0348531052a 0x2acc16580230b6a 0x4142c0859f028e)) (q (w 0x51c55982e50be2 0x16d408285810b3e 0x2242011c5f10046 0x13bc2f88023000a) (w 0x4161f585c68047 0x8a09fc9cb0ec5 0x13b415f42278a86 0x8e2a280228457))) (q (q (w 0x16c1f483b907e9 0xafe4b985f884df 0x259a175c4dd0f6d 0xd74134432b89b2) (w 0x63e03f818e84d3 0x8c24785e113e1 0x8e2f882271122 0x32a182c3050c2d)) (q (w 0x24ac30943338a36 0xfdc44d43798c2a 0xede1108a78876b 0x29ea1dcc5a70661) (w 0xc121edc0b50a32 0x250c2e043e38662 0x114c3cd43e5948a 0x1314158435586aa)))))))) (q (q (q (q (q (q (q (w 0x240450044538982 0x28a233c3350c96 0xb8c09a40ad815a 0xd444c84475816e) (w 0x146c28e807288ff 0x10f445b8620891f 0x12d60fd861c895b 0x1bca1a6c34d0851)) (q (w 0x175c28e851b00e6 0x5b60b68a38896f 0x2e605e80b910f1 0xc9c13788bb069d) (w 0x11bc0208205070a 0x1e4278420587d6 0xbf4005426f80fa 0xb621a7c2bb05fe))) (q (q (w 0x85e15d82171442 0xaee24884c30761 0x1ff21d8c4af07e9 0xfa41d8446f840a) (w 0x130648789628763 0x36613a80d90831 0x33a262c62712d9 0x13b630e88b902aa)) (q (w 0x1eb2277c5430f55 0x11e435044f58a9e 0x5c60b883b288f3 0xece3c8875910f1) (w 0x10fa27bc5070d41 0x136c22f88df1106 0x11be47a846e89ff 0x140602f89cb1221)))) (q (q (q (w 0x17d416885750c8d 0x125432345138bf2 0xb02289c513092e 0x14642a642c18392) (w 0x14d6237878e8a2b 0x21c04282e50629 0x14e600289ce862b 0x1eaa29ec3470845)) (q (w 0x11402485390a8e 0x184031804700ca 0x1506150879c8a73 0x7f4132812d04c5) (w 0x13c07080a5014e 0x231c05b8acf0d36 0x1d6c519819705c6 0x14c175832b0016))) (q (q (w 0x1ec43d687b50bce 0x1e7422d845d08aa 0x150404180850892 0x90c29c87a1054a) (w 0x2b3c34e80e4809f 0x65c17188c7016e 0x20c042800b1466 0x13c2a085390f42)) (q (w 0x10fc0bf8302809f 0x28b402740838d16 0x66c51c892102a6 0x13bc3ce85390f42) (w 0x1840248045008e 0x11627a806500c6 0x51c4ae85a507c5 0x167c4a98140808f))))) (q (q (q (q (w 0x1a143ce404987d6 0x1e9452787b505da 0x1ef402487cd008a 0x13e29c87a10a86) (w 0xbb456787f50c19 0x18602287a50a82 0x1243e6804f0b12 0x14e43d085430f7a)) (q (w 0x13e03087cc8093 0xaa024c04909e9 0xbb418d402b8baa 0x1e942a08087010a) (w 0x130418a4061808a 0x167c02740638f52 0x13e2a187bd0b12 0x150416280f500c5))) (q (q (w 0x1240c380450f4a 0x1a2434d806080c7 0x1ea401a89630f9a 0x61c02287a50a82) (w 0x1e842a187bd0092 0xde410b40358a72 0xd43bf85cf0ba6 0x15e42c1899700c6)) (q (w 0x664022804f0b7a 0x1e842a187bd032a 0x1eb41f580490a72 0x4543da40358a9e) (w 0xf4405b84bf0862 0x18c445f82750bd6 0xbb434d86970d12 0x1143d2854100c2)))) (q (q (q (w 0x153c3d68049030e 0xa2024c5430f7a 0x11c2de87a90ad6 0x21c02780490f9a) (w 0xfac02287a50a82 0xd43e4854f0f5a 0xd400287c4806b 0xd601a87c51112)) (q (w 0xd400d863d007d 0xfe24c89b28037 0x1e403d834f05b1 0x209c22b8834808b) (w 0x1034131404993a2 0x28e415289210f7e 0x23ba027c2430336 0x17fa030c8d30426))) (q (q (w 0x150c3c840638472 0x143c4406590e6 0x153c3c8400580ca 0xaac0f74079800a) (w 0x90c51c8779145e 0x1e2414f876d00f2 0xa3c002879100ca 0x35433586ff0e06)) (q (w 0x1df40028791089a 0x281c06a407b885e 0x10bc0028791089a 0x21414d8768810b) (w 0x143c8807b0ee2 0x153c3bc407b8efa 0x21e0028791010b 0xd9426f84db10f9)))))) (q (q (q (q (q (w 0x1e040328789010e 0x137c43e407b80f6 0x144e6408786ca 0x1ec072c76d01c3) (w 0x3d610f86e480f7 0x1e443c0844d01a9 0xbb403640d5800a 0x4b64a58332822b)) (q (w 0x21fc018802f0229 0x116c15085eb0dea 0x1ec3cc877d0ed2 0x293a03dc0050f22) (w 0x33403c8779043e 0x1ec3b8819b1242 0x17ac37a80c501aa 0x1db43b4845b0542))) (q (q (w 0x1943c4877d01c2 0x22ca03cc0050f22 0x1e445c8365025a 0x1ee03287890336) (w 0x35603289210f11 0x12fc3c280a50465 0x245c21c899101c6 0x11a437a86ff018a)) (q (w 0xa8422a82550bd6 0x1e4016802f0066 0x1da43c080050f22 0x1e44042807b01aa) (w 0x2a016c0e5000a 0x11b450680cd0e12 0x1e2403c84db11be 0x1ee016879900ca)))) (q (q (q (w 0x1154042c9fb13d1 0xfdc00287910542 0x1a43c2807b0f02 0xb63b4802d0f32) (w 0x1e4402983ed0109 0x1ee03c802d000a 0x14c03d84550ed1 0x1e401680050f22)) (q (w 0xb41508768805b 0x89a016c0050f22 0x1dd4224878107b6 0x23c42fa85eb0156) (w 0x1a1c32788e90e02 0xa543b480650f12 0x143c8802d0ee2 0x1d2a03dc0790bce))) (q (q (w 0x240c28d851d01fa 0x1dd40fc8a6d0bb6 0x9cc18f82e3046a 0x272c0c1807b00da) (w 0xc4017848d095e 0x1dc414a80650f12 0x11cc0028791005a 0x1e6203dc0790bce)) (q (w 0xc7c1768775008e 0xa54018802f00da 0x143c8802d0ee2 0xd9405a8400810b) (w 0x109c052c77909da 0x2ac224845d0f02 0x21432787010bd6 0x1da4032878900f6))))) (q (q (q (q (w 0x1e440168771052a 0x1ee03c85e7000a 0xcc1f688d900a5 0x1e40028791005e) (w 0xa543b6876900f6 0x143c8802d0ee2 0x1e0404387788067 0x17ac05584bf08ba)) (q (w 0x193c38c870107a2 0x1e64176806d0d12 0xbc019878500d2 0xa5403287890062) (w 0x143c8802d0ee2 0x1e02018c76d0ed2 0x115422e80a7014a 0x1943c485eb0892))) (q (q (w 0xa543b484b10bc6 0x143c8802d0ee2 0xce03c80310f2a 0xbc18f83250ee9) (w 0xa54018879500f2 0x143c8802d0ee2 0x193c3808032800b 0x1592002c0e1000a)) (q (w 0x2032016c56b070e 0x21a440f885b0da2 0xc63c5881e805f 0x207c3fc81891019) (w 0xa2406882848067 0xce019885a80cb 0x21ea03cc54f1061 0xd44a2407b806a)))) (q (q (q (w 0x29601a8640810b 0x12a053c0350c85 0xd4315404b806a 0x1401a806a81a3) (w 0xd4002864a80d7 0x1401a82b081ab 0x1401a887681c3 0x396002861e81c7)) (q (w 0x7a207ec0350939 0x1d1a08ac035000a 0xd4480412d800a 0xd40764141800a) (w 0x140f240ed800a 0xd402a4147806a 0x143164055800a 0x143594189806a))) (q (q (w 0x1401a801883cb 0x7a601a8a3a8033 0x7be0028035143d 0x7600280350039) (w 0x7f600280350889 0x85e01a800508b1 0x89e002803508cd 0x8ce0028035128d)) (q (w 0x2e600280350171 0x114a037c03500dd 0xeca11ac005006a 0xd42894265806a) (w 0x160028062806b 0x212031c0d50109 0x15c4042427381ca 0xc432442ab8ae6))))))) (q (q (q (q (q (q (w 0xc560e88adc8563 0x3f218fc0230be9 0x5343f64333822e 0xde60fc8922829b) (w 0xece3ef84551089 0x9fe058827f0145 0x41c163c195058d 0x14642d5856887b7)) (q (w 0xfb6039842687c7 0x192134c46104d1 0x16840694065849a 0x34e468861d1172) (w 0x20a2126c543109d 0x23d43f98553040a 0x1fcc200c56f040b 0x167c0308a3c8863))) (q (q (w 0x6e40f981ba8873 0x6ee1b183828373 0x7ce2e785d5084d 0x27dc386847b0ca1) (w 0x50404243839266 0xc560c98314888b 0x114e19a816901c5 0x256c20a833d0039)) (q (w 0x1ae407388c50e32 0x115e26c87ca803b 0x246048810b01dd 0xdb41818211088d) (w 0x4dc115410b8702 0xe741158304826f 0x25d41b8421192ba 0xc1617688028457)))) (q (q (q (w 0x183410b866f0945 0x23a402a8085014a 0x6f437a88bf0dee 0x153c42942178e02) (w 0x12640524371840a 0x2921c0c74d106e 0xe0424a84910e8a 0x17ec0df802c8703)) (q (w 0x19b438682b508fa 0x173432986510cfa 0xe76121888c805b 0x11662f382470815) (w 0xfb608385e707d9 0x109c1a580af00bd 0x6ba057c1070846 0x165c2e0415582aa))) (q (q (w 0xa0e14187be835f 0x18a22ec25115bd 0x17ac37a82a30752 0x119e24c8ad480c7) (w 0x1c3431886370fb9 0x119e102885308ce 0x11ee102854310a5 0x95c427449d909e)) (q (w 0x214c2a885430fe6 0x225c04044a3840a 0x11543ee44b18c2e 0x20a226fc5eb0983) (w 0x152c42744ef8a9e 0x102a27ac0610fe6 0xa6c3ee440b8bce 0xb8214dc20510a6))))) (q (q (q (q (w 0x2c1318a0b0eb6 0xa0c51685cf081a 0x24840cd8a1b02a6 0x90c251824f1472) (w 0x20a4427829b100e 0x814429854f0a86 0x214c4d6828f0be2 0xd241f6428f840a)) (q (w 0x19c214dc5e7020e 0x13744f5434981a2 0x179c30e88b913de 0x14e62ba80a48a27) (w 0xb721dcc3b910ad 0x197c10f42218442 0x214c125824d0336 0x17943bf42dd840a))) (q (q (w 0xb140df80948a83 0x2544285855f043e 0x12742a088550a62 0x1c5c36f88e910a2) (w 0x12fc2c484bb0c22 0x165c126409585ba 0x2561028853012a 0x3f451181051051)) (q (w 0x15ac0f183ab044a 0xb2c478893d062e 0x161442a828f0226 0x1c7c31888e9037a) (w 0x182c1b487190e2e 0x12fc3a680951032 0x10c410288530b12 0x2561ee82210772)))) (q (q (q (w 0x150c3f9814b109d 0x44e10288530aa2 0xcc43b3831307b2 0x20a2110c157012a) (w 0x150c2a7884f149e 0x13c4112c20510a6 0x87403e8157012a 0x254c27a407d8442)) (q (w 0xdc4414821d87d6 0x884102885300fa 0x8940cb843080fb 0x10c2110c209012a) (w 0x61c11142259466 0xb2c4b18893056a 0x144c1264223846e 0x81442985f5091a))) (q (q (w 0x15ac2df42dd906e 0x10043f982dd045e 0xdc441487dd0c6e 0x1c6438b863111d2) (w 0x12fc110880707a2 0x136c42b8209012a 0x161442a820510a6 0x201c51c87f28443)) (q (w 0x8144298295053e 0xb760118932853f 0x896198807d0449 0x1bdc34882e50445) (w 0x1c040de86f510fe 0xda602388188447 0x814429821d0661 0x213c1aa87dc843b)))))) (q (q (q (q (q (w 0x201c03e84bf11de 0x210c10e8829044a 0x17ac37a80c50442 0xa5410e882908a2) (w 0x8144298225100e 0x214a10ec2211086 0x1bd2112c2050bd6 0xa5425f82250c72)) (q (w 0x87442b820510a6 0x214c11088430982 0x13044214355840a 0xdc610288530442) (w 0x20dc1fd83510225 0x22fc3bb8819064a 0x25425f82250dea 0x87442b82211086))) (q (q (w 0x201c42a820510a6 0x932112c37106aa 0x214c03e8225053e 0x15543f94225840a) (w 0x201c03e80c71472 0x17ac37a88bf07a2 0x884421882908a2 0x8144298225051e)) (q (w 0x31e10e8857097e 0x41c2f3853d07d9 0x11340388062853f 0x214c421874d0212) (w 0x9fa031c28f040a 0xa1c0a88073020e 0x9c4005830f051a 0x11a4148811307b2)))) (q (q (q (w 0x201c1258063106e 0xf4421e81691032 0x23a445f8acb0eee 0x210c03e86f70dea) (w 0x11ec42783eb04de 0x87442b8225018e 0x137c25f80950442 0x8844218225051e)) (q (w 0x137a03ec20510a6 0x137c42140958c62 0x214c14a807d0c3a 0x1d5c03b40c7840a) (w 0x1b4c03685cb030e 0x16243ee851708aa 0x1bd445f887f0c1a 0x210c42984bb018e))) (q (q (w 0x201c102807d0c3a 0x31e1f5843880ef 0x16f409f81f70b89 0xfac03b88570b3e) (w 0x13a03bc83700fa 0x4264a882c50bce 0x214408480950e19 0x2154147843104ae)) (q (w 0x187442180770612 0x20dc03e820510a6 0x1de1028853049a 0x256083853d015d) (w 0x814429807709dd 0x214c22d87dc80ef 0x22057c077040a 0x23c41728319091a))))) (q (q (q (q (w 0x1f41f583690596 0x1c040de86f711d2 0x214c14a80af0bd6 0x215c2c28855040a) (w 0x1524326884e8013 0x20a4102885300fa 0x4b2004c8570012 0xc5c2fc81e30702)) (q (w 0x63a084c3190bee 0x1b2433f84cf00ce 0x10042338085014a 0xb3c48283d10e9a) (w 0x2417680710212 0x1bd445f8701037a 0x2bc2f586f711d2 0x214c03b8411052a))) (q (q (w 0x82c0d44113840a 0xea4031821702a3 0xb3c089842f12f2 0x18341e889050212) (w 0x23a4208874d00e2 0x1bd443f88bf0dee 0x2bc2f58701037a 0x814429829500ee)) (q (w 0x2152004c00905da 0x2600480638b0a 0x11ec42784eb09dd 0x214c00488071086) (w 0x4e430b4109840a 0x44c16e88188227 0x1bdc474807d008e 0x18c14780af0bd6)))) (q (q (q (w 0x8144298009100e 0x7f4251885080fb 0x215c56583f3087a 0x23a445f810900fa) (w 0x2bc2f586f70dea 0x201c42980770e9a 0x18c14782050012 0x18e1a481328013)) (q (w 0xeb203bc057028d 0x1474116407d86da 0x4262908434815f 0x44e1c5838904e5) (w 0x207a099c46f10d1 0x148422e405980b2 0x63e03480088273 0x28520f1c9e30ac9))) (q (q (w 0xbf42724205846e 0xe9c4de41cf839e 0x219c36e8860842f 0xe9c09d421d874e) (w 0x2032110c5430277 0x8961d3865d0526 0xb2c18c81dd00c5 0xfdc28488d680c7)) (q (w 0x20340188849103e 0x2406082d70a86 0x1664464833b00d2 0xcb418340c1874e) (w 0x18fc10c879f0956 0x146437c81570662 0xecc4cf415780d2 0x216c42e8a5f0ad6))))))))) (q (q (q (q (q (q (q (q (w 0xe9c06085991192 0x125c24a806283bb 0x226c34c867d0e0e 0x1734324802d040a) (w 0xb8c0ee850709ee 0x21141fb82370ea2 0xb2c03480091192 0x202414a881b10ba)) (q (w 0xcec47f815710b6 0xb61d380c10b32 0x166401684bf0c25 0xe9c1d9885a805b) (w 0x1434287801880c7 0x15d443f80c50d42 0x1bdc37a808d0aee 0x4bc0318739133e))) (q (q (w 0xb2c14a802d0016 0x216c42e875105c6 0xfdc40d8809046e 0xcec47f8157108a) (w 0x2406085991192 0x6602383a700d2 0x2a7a016c0470075 0x88c1de8739041a)) (q (w 0x2174404881b052a 0xee1d3847110b6 0x6402388ef0a86 0x166419d88c9005a) (w 0x88410680328183 0x2442483f70a12 0x23bc01d847100d2 0x23240168019008e)))) (q (q (q (w 0x3041d385990676 0xb62a187de8033 0xfb2019c22b0a6d 0x41c03985e7069a) (w 0x1a61c784808077 0x1ee03d82e904e9 0x11f4240813d127d 0x55e1d3861a8183)) (q (w 0x216a0eec17f1525 0xe9c3f1420d874e 0x88e1d3883c8433 0x20ba115c3a71091) (w 0xe9c433422d874e 0x9be1d3880c849b 0x1d62138c3a710c1 0xe9c3fc4273874e))) (q (q (w 0xa1e1d382ac84ff 0xdda146c3a71405 0xe9c551428f874e 0xa561d382b88527) (w 0x26fa156c3a7155d 0xe9c56842b9874e 0xba61d3889085af 0x6aa078c3a701e1)) (q (w 0xe9c00941ab874e 0x6c61d381b08027 0x85207bc3a701ed 0xe9c12f4215874e) (w 0xc1e1d389c284bf 0x992017c3a7005d 0xe9c0184265874e 0xc261d38a948063))))) (q (q (q (q (w 0x274a158c3a70561 0x64c1454325874e 0xcb624380088517 0x3da19dc74104e5) (w 0x14741be40f78032 0xd3623184568693 0x1d721aac4eb0775 0x173c1d143698b42)) (q (w 0xdc61fe846c86db 0x290a1a7c24b069d 0xff41ed43778a36 0x946128831486fb) (w 0x7b218ac20914cd 0x7c0f441ed80ba 0x8601081ee803f 0x3ca000c0010171))) (q (q (w 0xa0414140b18162 0x3ce23485008173 0x7120f4c05b0761 0xfdc00e41c58bce) (w 0x7be1ff8008803b 0x22140c4050011 0xe4c004407580ea 0xe061cc80088507)) (q (w 0x221c4c4e30011 0x127c004438f872e 0xe5e25080088727 0x221ccc4a50011) (w 0x134c00443a389a2 0xea626b8008874f 0x221d5c4e70011 0x40400443918722)))) (q (q (q (w 0x3ee07d80088203 0x221d8c4a90011 0xe5400443b3894e 0x3e607c8008872b) (w 0x22081c1030011 0x121400440ff81fe 0xeee24180088773 0xe6a004c4890011)) (q (w 0x11cc1cf439b88e6 0x462398010873f 0xdc21edc47309e1 0x9f405c437189b2) (w 0x3062e580c08173 0x20a00ec4c30039 0x8240058361069a 0x66c03e408388c6))) (q (q (w 0x161c16f804e80fb 0x2e450585cf00be 0xa9451c8257049e 0x14740cf846a84fb) (w 0x9f42c18a6285bf 0x101c13182fd049e 0x173c28d840d0016 0xa1451680b902a6)) (q (w 0x2e612182df0512 0x93e1f88a1d0e7d 0xfc447486930099 0x284144404d8922) (w 0x4dc08540a180ca 0x9fa040c0810b66 0x1514106410b8a8e 0x9f62a9827e826f)))))) (q (q (q (q (q (w 0x9fc16fc5530459 0xeac1c4800a85fb 0x11941bb80ca869b 0x66c16d80cd076e) (w 0x18321bbca391242 0xe1c1dd43898282 0xede08180088757 0x932174c58505d1)) (q (w 0x17641dc43dd8b0a 0xfb608083a9057a 0xe5e1cb839900bd 0x146c1b58303066d) (w 0x87c1664337802a 0xfac2de42cd8016 0xffe08183b887f7 0xeea1abc35701c9))) (q (q (w 0xe3e1c78401874e 0x1bc403a83970775 0x156a019c033058e 0x147c2b042c78a3a) (w 0x1cdc08144058702 0x68a203c0fb080a 0xa0c2b341a38922 0x228c02d839a8863)) (q (w 0x19200ac0150e6e 0x84c188405b833e 0xcfc14481b302a6 0x64c03242138326) (w 0xb2032c3fd020e 0xa843eb402d8542 0x90c0bf8212867f 0xcfe2a7833e8427)))) (q (q (q (w 0x71639781c504cd 0x99c131817f050d 0x10e614d805e886b 0x1c9a1cac3950801) (w 0xf540864401843e 0xcde19b836b073e 0xee21cfc48f01a5 0x41a1eac0091376)) (q (w 0xf8a21ac5d9086a 0x14a442643e387ae 0x123c2ed44519046 0x1f9c228881088af) (w 0x1f6c01387e688a3 0x1f5412487e688bb 0x80c0c442498fb6 0xf561ea842a8407))) (q (q (w 0xe8c0f789e30775 0xca4484856688cf 0x11b61fe84fe88d7 0xca621583290011) (w 0xcba237c1950a7d 0x24203c4070202 0x1ac2ca44738506 0xffe03a83fe88f7)) (q (w 0xcb2240c6210431 0xaf456483a707ae 0xf5e14083ba857b 0x30e26680c30261) (w 0x4c606181d505f5 0x7561f8834313c9 0xb0a241c3a90015 0x2a6c065821b0f26))))) (q (q (q (q (w 0x2d42708a2704a6 0x21c1a484dd0412 0x21a10dc36508c6 0x94e1b28a270412) (w 0x1c0a161c28110f9 0xa5424043418682 0x1206111822b07de 0x35e18d80d70631)) (q (w 0xc6e14083a3087d 0x121608083a90771 0x1da243c11b0771 0x1de45f887f066a) (w 0x1d22244c2ad0c19 0x1ccc002433b8676 0x244034449d8b96 0x8dc24e86670d5e))) (q (q (w 0x22bc0ea86930d42 0x2314209833d082a 0x7b4545406987e2 0x612048c765152e) (w 0x7ca0c2c351030e 0xff422b41d5881a 0x1036234838483e7 0x1e220ac3f303f9)) (q (w 0x153c3eb40798b0a 0xb0e1d182c288af 0x85a24ec4650205 0xa0422042178b0a) (w 0x1614546449f8746 0x121e24384fc8943 0xa041d1846307d6 0x3ec36184068947)))) (q (q (q (w 0x129622d87de880f 0x129e24684910945 0x161412688750a55 0xf961f583e4849b) (w 0x12a645c80c9043d 0x158a206c3eb0819 0x12ae2cb83e587ca 0xcd411381410835)) (q (w 0x22e423081d4844f 0x12a412941d581a6 0x11a41f582910692 0x2240b4847a866b) (w 0xfdc26184250546 0x11020b4c0c5117e 0xb1c51b82090192 0x2d42cb87130b5a))) (q (q (w 0x12a60d885ea8837 0xeda255c5190955 0x52c163851b13e6 0x7bc243414b924e) (w 0x117c20d43b78726 0x12ee28c8032890f 0x18720f3c4c303cd 0xcbc0e744c189b6)) (q (w 0xecc2bd8472839f 0x13462bb853888e7 0x1fea269c5851041 0x161417044d78b0a) (w 0x13662c2884a85c3 0x21aa26dc5851061 0x161441f44df8b0a 0x138e2c287e489c3))))))) (q (q (q (q (q (q (w 0x29fa272c585101d 0x161443144e78b0a 0xf62c2803c89df 0x97a278c58514e9) (w 0x161413d425f8b0a 0x8762c2821c84f7 0x50406a82f90c19 0x4341e988a285f3)) (q (w 0x73c10483670016 0x117c1fe82eb065e 0xec41d9805e839f 0x21424a85f486cf) (w 0x2b4c06542ab8556 0x23c1c08447019a 0xa041d1838f0776 0x46e08d84fc811f))) (q (q (w 0xeaa1e9c48d011d 0x1b7c2fa855d091a 0x6643e743ab91d2 0xbfc2458302888f) (w 0x92e12582eb019a 0x17e217fc4c50c15 0x21c51a448b9346 0x21e1f5846306ca)) (q (w 0x2a23ec00308f9 0x782262c485071e 0x19ec0e1407f80fe 0x125424b808501da) (w 0x179c1d989e081db 0x7861e582028387 0x80e1c984a3013d 0x2c534819100e5)))) (q (q (q (w 0xfac195818304d2 0xbac152809f01e6 0xff422f81ad0bce 0x23a44a880768323) (w 0x11e203bc6f70dea 0x23c449982b70a46 0xade16588e90d22 0x1a6417b80db0631)) (q (w 0x1dc2f582b70d0e 0x150c40487df046e 0x80c2ef89890596 0x10e203bc191079e) (w 0x36e0c1817f1396 0x1de1de80770941 0xd841ae8a850195 0xbac18d849f065e))) (q (q (w 0x122a065c28108c6 0x27c3ef845b094e 0x150c40d88390596 0xe64361407780ee) (w 0x1282065c0cb0946 0x129441c407780ee 0x80e19985f68323 0x23215bc469053d)) (q (w 0x15d407e408d85ce 0x122c4cf808d0aee 0x1f7c03180ab0f06 0xb2c42287510822) (w 0x6f409683168157 0x1c0404684d1117e 0x1c0c486899f0dea 0xb2c0558839089a))))) (q (q (q (q (w 0x1d4440d8a71108a 0x39203bc0770a86 0x1dc4c4408d847e 0xcec3a240778942) (w 0x1f5422a88168157 0xc641bd891e825b 0x6f4224850302b6 0x24cc1658711133e)) (q (w 0x254c19885431036 0x8c1de809f07d6 0x1de25080770032 0x3ac24982c90151) (w 0x34e52080d28153 0x6ba075c287096d 0x2c44e586c315ae 0x67c15b810700e6))) (q (q (w 0x90c28c820f01ea 0xfac23482910bce 0x66c15280b88163 0x14140b183da8173) (w 0x11a41f5876307ea 0x13f40b8830e82b7 0x67c232832102aa 0x90c1f582b70a3a)) (q (w 0x14cc2e0415588d2 0x108456b83cd0bb6 0x6ec0aa89cb083a 0x11a4020840d001a) (w 0x2e412183eb0bce 0x28c09586c282c7 0xea407f84ab0772 0xdc05c824300ea)))) (q (q (q (w 0x146407a871306be 0x1fba01bc20f033e 0x15ac1f240a38922 0x165c01b80a30bea) (w 0x28e0b180b90a32 0x205c21e8acb0829 0x23a449988bf102a 0x1bdc46280ab0dea)) (q (w 0x24cc411412b8bd6 0x8c4cf89650256 0x1bdc47484eb0146 0x1dc0b180130bd6) (w 0x2b5c1e681ae8147 0xb1c15b80731396 0xa4412385e70b2e 0x16fa0b8c3eb08d2))) (q (q (w 0x87c0b9823103e2 0x123c06d80f3032a 0x109c0d682b70752 0x179c0f78393076e) (w 0xfac2348291048e 0x17ac499812c82e7 0x1c6438b863111d2 0xfdc1c183c8825b)) (q (w 0x219411b850b08aa 0x14405d8823109a 0xada05dc0230bbe 0x49c03942c9858e) (w 0x17040f883cd091e 0xb244e581830462 0x4b422e80bb0b12 0xcd40b8802302e6)))))) (q (q (q (q (q (w 0x91c2f380a30bbe 0x1dc1f584690522 0x6b436184aa8177 0x1f4a093c46903de) (w 0x6b410783690736 0x11a4148857b0d86 0x12ac2cb851907d6 0x7d425e4127824e)) (q (w 0xd2c14781290752 0x3cc0c08287076e 0xe4c0d682b70846 0xa4412385e703de) (w 0x922094c3eb08d2 0x17dc22a8707117e 0x107c21a82c5133e 0x12dc1b285db00a6))) (q (q (w 0x104143840d001a 0x11a414882470bce 0x49c094802307d6 0x3603b80a30176) (w 0x165c28c825b0ac5 0x1dc029c1af0462 0x4ac22840bb87d6 0x1bd443f80a30586)) (q (w 0x1dc00680130bd6 0x4ac248882a8257 0x1bdc4b288e914fa 0x4ae00985eb133e) (w 0x3403b80bb0046 0x25e409888348177 0x21fc091820b028e 0x267c02886f5007a)))) (q (q (q (w 0x3dc009812d0bd6 0x1dc29685570a2a 0x15ac00680a30bbe 0x2ec2b5812b0176) (w 0x205205dc00d00ee 0x23a420985f90596 0x4ae2f586f7118a 0x4b647480230601)) (q (w 0x12ac00985eb0dee 0x4c603b80bb001a 0x177c28a81250245 0x21fc051899f007a) (w 0x3400985eb0dea 0x4b4098856b00ee 0x2ec00985eb0dee 0x852006c077001a))) (q (q (w 0x4fc18581490cae 0x5b4198847103ee 0x18412983fb0b8a 0x3400c859f018e) (w 0x272006c07707d6 0x1162030c07502fe 0x14642f3874f13b2 0x51a04ec2810b2e)) (q (w 0x8dc179805705f6 0x6640b781d280af 0x91c23782a700e6 0x15842b1840513e6) (w 0x2742f385970a32 0xc9c0e982a6813b 0xec4215842d0bba 0x274361857d0166))))) (q (q (q (q (w 0x2762cb85e703de 0x11040ac84f90771 0x28dc1a680c901fe 0x19544ec87a7058e) (w 0x28e2cb85190502 0xca05dc5970975 0x1bd445f876b097e 0x27405180490bd6)) (q (w 0x3412b80f7061a 0x1dc2cb818f0a32 0x200a019c00d0fda 0x14b4420881500ae) (w 0x15c402404980ee 0xdac0e6803a8193 0x6b417586c3059a 0x165c28c845f06e2))) (q (q (w 0xff4243412387fa 0x49603b800d0fda 0x4ac01e852500d1 0xfc4248873f12da) (w 0x22fc43f8049120a 0x17ac37b86f511d2 0xc0c097841b0892 0x177c39482c70016)) (q (w 0x155c12b80f70f4e 0x642cb80330a32 0x343f6812500ee 0x9c0648816807b) (w 0x1dc29688bf10fe 0x12437a84a88093 0x1dc12b80f70bbe 0x12600c8557001a)))) (q (q (q (w 0x1254042808d01d9 0x1243f64069892e 0xce01e8033001a 0x108c01d84af066d) (w 0x179c1fe800708be 0x1261658760807b 0x267c22480b50075 0x1dc1fe80070092)) (q (w 0xcc2f38023001a 0x1240d8899e811b 0xcc011800d011a 0x23a402485f6811b) (w 0x6ac2f540498046 0x3404680490dee 0x2040e5400d8066 0x4541c440338b3e))) (q (q (w 0x163c3064049810a 0x23605c82168103 0x58c064c1730251 0x27b402b40ed80ee) (w 0x21fc04684e5046e 0x13c438186f5117e 0x3b427082c309b2 0x137c26980770a5a)) (q (w 0x13b41844057801a 0x91c2f3839f066a 0x23623483eb0522 0x13bc076c171024d) (w 0x8dc04684d906b6 0x134c03b816309ca 0x15c00684df09ce 0x21c25f83c0822b)))))))) (q (q (q (q (q (q (q (w 0x136428a835509de 0x45427083f10682 0x139c269807700ae 0x3403c800d09be) (w 0x179c0f7839c80af 0x1e40b68216810f 0x12d407588d0822b 0xfc41fb84e109b2)) (q (w 0x10fa075c59f031e 0x4961b281fb0606 0x49426c845509c5 0x17ac26b8449015e) (w 0x3ac35086f70aa2 0x1e400c84ef0b3e 0x15c08a84e5046e 0x3600684d300ee))) (q (q (w 0x120a02bc0830785 0x65c18a4077874e 0xb8411881b50326 0xbac0d680db14aa) (w 0x1e6032824308be 0x5fc07982310369 0x11a414f81ad0326 0x32032c0650bce)) (q (w 0xddc3e84083805a 0xdfa075c083001a 0x248416d81531352 0x1f4408ac0b91472) (w 0x20e075800d0106 0x20e04182250019 0x8943e8816d0059 0x3419f800d0106)))) (q (q (q (w 0x7e42bd8430801b 0x20e0e882b30a42 0x20a075c17f04a1 0x23ac18f4083880e) (w 0x87c0a541258bd6 0xe8c1eb4127890a 0x131414183788253 0xe5c004c0750012)) (q (w 0x9140ff84070106 0x4b61f484fc8257 0x20b44bc83f305f1 0x153c45f8801104e) (w 0x4fe11382aa8263 0x2620380830011 0x20e2b584ab0045 0x7f2004c2450011))) (q (q (w 0x202c40283f3087a 0x30c20a4147917e 0x1fa43fb87f11596 0x30e45f82990aa2) (w 0x20d2004c3970011 0x291a0a4c80304f2 0xfbc15181fd0ae6 0x22fc422883910b2)) (q (w 0x9140f785da8297 0x179c19441598bce 0x179c0f6836703de 0x4ae095800c82db) (w 0x11aa0b7c9cb00c9 0xa6c14f805f0392 0xc7430281c48327 0x7bc239840703f2))))) (q (q (q (q (w 0x119a0d5c5e7048a 0x1c20541af8946 0x6d628c85e707fa 0x1c28d810302d9) (w 0x179c122815903e6 0xd7c081416d87fa 0x40451683ad033a 0x3409581aa838b)) (q (w 0xadc0dd80148257 0x165c57d89cb08d2 0xe5400540158a32 0x13ea0d5c1030332) (w 0x6dc10489cb0b72 0x147416388e302fa 0x6b401d80db032a 0x5f61be845f016a))) (q (q (w 0x22fc1138169108d 0x146c08183d48393 0x179c55a8007091e 0xb1c1ff41cd83de) (w 0x4a4242836f043e 0x15720e9c2810746 0x9641a741f1871a 0x67c02d83e30272)) (q (w 0x6d428c840b03a2 0x24202dc00d048a 0x22e40e1851b03f2 0x5b4003815901a6) (w 0x2460f7800d0bce 0x1b5c1b683b303f1 0x7bc2f382a5039a 0x248c03b83b882db)))) (q (q (q (w 0x91415e419f848a 0x179c0f989ee8387 0xb8c51c827a83e7 0x101c160800883eb) (w 0x2600482d3048a 0xeea040c2ef0101 0x253a0fbc3b30722 0x1ca0fdc589030e)) (q (w 0xd2c1f3842904d2 0x7f623083fd0bce 0xd1c18981530159 0x48438a89231206) (w 0x2540fe81f900be 0xff42f3800d048a 0xff40e7877b08c2 0x25600681ff0bce))) (q (q (w 0x340ff82a502dd 0xdca056c3bd013e 0xb5429d834b0b36 0x7440ee82d903f2) (w 0xfac23482b70a42 0x254056872f1396 0xef4006824503fe 0x5ba04ac5e7013e)) (q (w 0x34056c2a504c2 0x1d94008849e8243 0xb4c12282a9008a 0x29b4039800d038e) (w 0x9a407980db00ba 0x118409083eb035a 0x27c1de800d07fa 0x2b41de40118bce)))))) (q (q (q (q (q (w 0x18a022c09f001a 0x46c0cf405d8a86 0x162c0f384bf03de 0x150c3ef885f1012) (w 0x22fc062831f091a 0x1bdc37a82c511d2 0x11a402e84e9133e 0x44436804507d6)) (q (w 0x27c00680950046 0x460068047005a 0x642022c0570015 0x15e25080110a86) (w 0x12441fc852712d9 0x23a4462800d0012 0x52a02ec5eb0dee 0x22437f89170e62))) (q (q (w 0x128c43683ef018a 0x123404f802312da 0x1bdc474805d063e 0x22fc4c4801112fe) (w 0x128401685eb0dea 0x492031c54300ae 0x18c0c780190922 0x444bf802d00ae)) (q (w 0x241c1dc40118942 0xb612289231206 0x6aa02bc1730021 0x17c118814d032a) (w 0x40407d80fd0742 0xb3c48b802d0e62 0x267c37f82c5022e 0x15c02181b109d2)))) (q (q (q (w 0x2440f78411091a 0x4ac0b682250046 0x6c202bc00d0022 0x89402b812502e6) (w 0x34095809102da 0x5c400840578022 0xb242d0815a80c7 0x123400881d50113)) (q (w 0x1bd40b4891c8123 0x155c02d80f709d2 0x16e0d880110a5a 0xb1409a83c5133d) (w 0x28e402780b705c6 0x6c42f380991242 0x10c0be805b0046 0x24400682450022))) (q (q (w 0x72413b404f80ae 0xb3c48b8731010a 0x13a44cf86f50dfe 0x16c011804f044a) (w 0x244021817d0362 0x341228497092a 0x13e02b80110a5a 0x24600681e903f1)) (q (w 0x2a9a044c0890021 0x99c2478073032a 0x22425989cb01b6 0x2341f582910122) (w 0x89403181250892 0x4400682450172 0x18e02780570bce 0x3412281b500b5))))) (q (q (q (q (w 0x5f40d8405b8022 0x16c22b82a1024a 0x15c02780630086 0x13e008800d048a) (w 0x40a02bc0090019 0xd9401681010802 0x2e400682810692 0x8e4207405b8022)) (q (w 0x1b4c26a890500d6 0xc144018081087a 0x1f64420883b106a 0x18e11280110a5a) (w 0x1f6c040c43d0281 0x54406a40898fc2 0x2414044807f099e 0x51c17683d10c1a))) (q (q (w 0x1fe398887f117e 0x76400f80210a55 0x204401c850b04da 0x6c367807f10ca) (w 0x1264167804b010a 0x245c398805b00c6 0x1b5447488bf10fe 0x1bfc24682c5022e)) (q (w 0x4944cf86f70dea 0xdd405c822509d2 0x440278013034a 0x28200dc0570046) (w 0x66c0938153134e 0x91449082a51472 0xe6006801103a6 0x115c31b81310de9)))) (q (q (q (w 0x1cc4042803904ee 0x126c167891703a6 0x267c37f848d0932 0x115c1508637024a) (w 0x15c011801b1342 0x440278013001a 0x89402e81488037 0x4c27486f5117e)) (q (w 0x1744d040398022 0x95c11280390a2a 0x44027801301ee 0x4fc41d40398036) (w 0x23a445f87451082 0x1bd42488497059e 0x13a4092899f0dee 0x8c0088013044a))) (q (q (w 0x1244150812480af 0x15c05c89a108ae 0x13c009801b0072 0x6e00680470022) (w 0x10400680150255 0x5600d87ed0022 0x4c3f787d100b9 0x5600d8011002a)) (q (w 0x1aac149850b0a55 0x17d4133870d02ea 0x5540fc848d0842 0x10340dd83390696) (w 0x44006824508d2 0x5401187ed0082 0x3ca01cc01b0bce 0x2cc20f80730302))))))) (q (q (w 0xd2c0fc878704c6 0x11a41f5840d0522 0x9142f38039050e 0x1fb40208011001a) (w 0x146c08140398036 0x1d4242819f01ea 0x3d2027c011001a 0x13c28e81c30202)) (q (w 0x2ac0618011001a 0x124416188c511d2 0xb1437b86f5091a 0x1f444cf85eb024a) (w 0x8c01c80130fde 0x1fb40088535002a 0x5600680470036 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,30830375736082308503060484),(2,1787965339641208836),(3,134155922456739),(4,15772115034),(5,13825851550),(6,1523833),(7,93694038668630719277031449),(8,1884281),(9,15503884377),(10,1024121),(11,1711436585058869325),(12,2089195),(14,103670074919330373360607317),(15,2804103279580172009500),(16,3136257265096450080786),(18,1720444883825385534),(19,1720444882751512638),(20,4612172439626495483952),(21,1040449175828365478),(22,628940038625531274757873549402),(23,76775275885572453290459218),(24,102266796179507),(25,140203236450487),(26,14943574136288721600516),(27,1058472919515455578),(29,972894630923747490),(30,70730683811608891829551195),(31,12544348968460132958285),(32,1376393),(33,1638537),(34,532378297377572971383771963550),(35,2089147),(36,63473212929692141958025328299755143172),(37,1842014031989407748),(38,1032513932521261816586825326677),(40,1720477324451766382),(41,8707921675710893605033),(42,7707630123939681408462028804554756),(44,12483231802),(47,13691617436),(48,954879131828691034),(50,8117526769666100748457),(52,427415424190298551760394411288117201092612),(53,222656339492894),(54,11437526295343385591830),(55,126035128790719469157810180),(56,208915598581789),(58,14161297498),(59,14966702170),(60,7933059320682668023977),(61,421967250374600799583454941134059110285316),(62,8523364149785433284766),(64,14353287334230125011031),(65,1040442026116489325),(66,1747438439814627332),(67,1058472920320761946),(69,103367843513966311968006217),(70,1040449725718405302),(71,584378731421095033251739131994),(77,14228349077),(78,71032915257498202103160922),(81,8671010164367663898714),(82,1769956437951479812),(83,1783467236833591300),(84,15975290242131766255641),(87,140203236073635),(88,1058472920320909495),(90,127008090284227),(92,127007083389097),(93,71032915298038296270413914),(96,856739739850376759401481920540),(98,3383639),(99,140203236335784),(100,1040448625401315418),(101,1058464123422433370),(103,100066498166935),(104,1805985234970443780),(105,1040449725718405303),(107,96725281468821115693760544),(108,3791548649173115194211616394778143969532755993),(109,972894628843135132),(112,217708537167902),(113,215509513912350),(114,1751936541212688388),(115,3449175),(117,1058448729051570339),(118,1058472920320909498),(120,116561655300165),(121,9002970490153102311580),(124,873787398689087578),(126,28110846098317549125206020),(127,873787398823305306),(129,873801142919979098),(130,15839338672),(131,14295916706),(132,1071986469458370723),(133,11275272295),(134,999917878962200774),(136,841895944026646574139248672797),(137,264946674236677399775751061508),(138,9371986438618602725545),(140,12617982821817884336153),(142,38387010726462824154325017),(143,14094370921041806483550),(145,8671010164369207656631),(147,4685781376746101317969131613790298),(148,120960709115994),(150,999920078052499616),(153,17046683768),(154,4685882870672667426838),(155,15436021833),(156,1058448727910678691),(157,13422755943),(160,1751970081485447198),(161,129660762420795607546544150),(162,1486240109874995269),(170,8523386671083648786615),(171,1884328),(172,124259109658714),(176,1071983719807115465),(177,127007888842935),(178,10805821596),(185,1040448625401208922),(189,1315075283132653602),(190,69823399142073213685932168),(194,127001042673703),(196,3505286745255513014302),(199,2089050),(201,4787230564779148380400236102959260),(206,8523323606392395554974),(209,4612172461069321281586),(211,129756332163183),(212,93694961032856553415557145),(214,118761551708317),(215,9003002018649968648282),(216,14362935385),(220,828757450534731912),(221,1040450275071565960),(222,3547457),(224,1914088669464338473),(226,69822882516126866869543002),(229,140203706212542),(230,70730683834126889093881946),(233,8523386672181885083738),(236,1878054926387961875),(239,1441185969377484837),(240,4095605075811915669534),(241,40546281669304334273269151064554799274),(242,8539877397150623018251541990006788),(245,1878057675569782834),(246,1098981125026693268),(247,14295916634),(248,7343049350197278062511604193935429),(249,1040452474631790770),(250,1144041310287527999),(251,8191313750910150664282),(252,13691756731),(253,846820806432856401830828367894),(255,129205167038633),(257,7707625167041884735531529015754756),(258,3615931166055868063766),(260,14967038126),(262,15436021862),(264,17114521787),(265,76773652563087320639889544),(267,1376380),(268,983064),(269,9371986439169365205161),(270,1053908290884829226),(271,16040911006),(272,1638503),(273,14228062292),(274,1491001),(276,11806479191216153272361),(277,14362280022),(278,13422755912),(281,115457101651563058035015710),(282,1783477685348655150),(288,14351828127814655426578),(291,1589427),(293,7969961816579030458527),(294,4427705020330682056740),(295,4612127421224354021426),(298,14362566807),(299,129208119910569),(303,1144016567987454044),(304,959369537316561065),(306,36270652577777240387076114),(310,1878059873988960291),(311,12214796342),(312,15704457322),(313,983045),(316,1720444882751512631),(318,11275272265),(319,11275272232),(320,14430134362),(325,7010591510957722460310),(326,117653717458969),(330,14363033689),(335,990910679573143714),(337,15237582610421116452943),(342,139650191523903),(344,15237848374478392541266),(345,1058449279075770522),(347,120960574890146),(348,15533122346360974778418),(349,38388006954228896313811004),(351,4612100383681993441312),(353,127008023060570),(363,927846539149631608),(366,208922913775675),(367,13422755881),(372,15704457325),(378,4685954936513512489010),(382,13423149176),(383,38388006954238242632458325),(387,15704457315),(390,139650796044470),(399,208922913775708),(402,1053968765165699183),(406,999920077112557658),(408,17114587310),(410,1040449725718405289),(418,11953868503918762827842),(423,927844889882189994),(425,12617996333166656823363),(427,117571836378654073933676548),(428,4685936913868196036687),(429,4685914397519326462002),(443,9371986439168358539433),(445,2089143),(448,129206240960602),(455,1058466872805679194),(457,14832803930),(458,990907380635557978),(459,14832468058),(465,14967038042),(469,8458314513573406986869857877508186),(470,127006881923230),(472,121510330343514),(473,121510330736730),(474,242663753972343489486328840217),(476,999920077649428570),(477,999920077649821786),(486,9003078582589929660564),(488,210015244501047),(489,584378731421072507006123483226),(494,1015928),(495,936859236700815528),(496,1724938037488025636),(502,8117423179728046776410),(508,12544200351321898524740),(511,8191345267310241005658),(513,93696436884974090198638617),(514,1071986469458436186),(516,7932973754488771240105),(530,1720444884026613847),(546,314470321617926425320769159172),(547,1040432680737775752),(551,12544686740631343243332),(553,14463967798671241338958),(566,17114521813),(567,1071983718196125859),(570,7047336349525877653591),(573,4095654622004349616158),(574,470967745382299402327263496606319045132292),(575,12618469232568276025431),(576,12618536833294346944543),(578,990907379293085786),(580,14094456486683531477102),(583,127008828465301),(590,69823067015104345826091098),(593,120960709107802),(598,4685869359323693703193),(600,17114579127),(604,572025878461775931),(608,1148544913002635465),(616,1769983380348436484),(620,14362312790),(621,13422788680),(623,17046683772),(624,14228095060),(625,1015832),(626,12214829110),(629,127008023060663),(632,117661972267091),(633,12617996332616766644249),(650,129208120172745),(660,1396163717200535577),(724,130857722831017),(770,11476992165),(793,4686036005156035461182),(795,206716306890777),(802,1062978718233223331),(808,231453774987314),(817,3186971),(825,3252517),(833,3383643),(836,3449143),(839,3383611),(840,3416379),(841,3416411),(847,170982447611963),(849,3219787),(853,3449189),(858,3449173),(865,15906726044),(873,11437553330685045260313),(879,3416427),(880,3481963),(909,38387453542908282603651134),(927,1711436583985127484),(935,134156190892195),(941,842274297670394025),(955,210015244501051),(961,38387859294705713016143897),(963,1098990471815299236),(985,9003078573244416336036),(1087,3383607),(1101,242662544862056434120058617881),(1103,1630371791967707210),(1112,12618036867212637823055),(1114,38387453335714659312222246),(1119,3383679),(1135,140202162692246),(1136,8438017250203577189429330403844146),(1140,3416445),(1144,208915598639163),(1153,104466222637210),(1156,124808261599429),(1161,13208440772759499882534),(1168,127005875314838),(1170,572025879401316411),(1172,3121493),(1177,208915598770235),(1180,4686036005155968368732),(1182,572025879535648827),(1184,4686036004055584309303),(1193,140201692618921),(1194,828762948495548552),(1197,12544200349672563974212),(1199,187475122028636),(1206,1711436585126027349),(1213,11585127268431583174682),(1219,1720444883825385566),(1224,12618144953603694714950),(1225,11437481256048577101871),(1253,14832804012),(1263,12617996333166656921670),(1273,117661368910023),(1275,563009331009085466),(1276,15532554874664910372886),(1279,12765570287955625025562),(1294,209463542431794),(1308,127006345191593),(1372,4686036004055584063548),(1381,25502392365),(1387,1098976177492959380),(1397,107214598815895),(1398,107215202992279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x31430681fb00d9 0x2fc37a88bf10fe 0x4c26c84f10c6e 0x138c0b982c309c2) (w 0x2e427281f509be 0x4410b854f09b6 0x86c26c401b802a 0x153c26d801b0f06)) (q (w 0x44006821703ea 0x5426f84e30542 0xf74006c00d008e 0x5600682728023) (w 0x8343a782b70275 0x6e1c981ef0bce 0x4cc13883251271 0x24f2011c00d0022))) (q (q (w 0x4409982e9064a 0x117c0d74039801a 0xe2027c3930bce 0x6e00680590036) (w 0x1a202bc2a500f1 0x1c5c0c5869103d6 0x162412f8051116a 0x3cc0eb82310b82)) (q (w 0x16417382cb07d6 0xc413785e70266 0x14600680150022 0x4ea02dc15f057d) (w 0x1b0c02b822500a2 0x83422f83fd035a 0x6c02c80390aae 0x6c41a94051801a)))) (q (q (q (w 0x1a440328069045a 0x15dc24682a501ce 0xbc11e87190e2e 0xd6c01389250972) (w 0x14411583f70986 0xb2c10685090036 0xe42ab813305ce 0x54008800d00b2)) (q (w 0x5ec06f81de8037 0xcf412684130832 0x38c132867309a2 0x1ad40de80a901c2) (w 0x1c442c885930992 0x8f412f84b90e1a 0x12441f8873f047e 0xb9c1658509049e))) (q (q (w 0x34111813300b2 0xf4a017c011002a 0x4cc49284b90ad6 0xbc02c80390196) (w 0x8340d2801b0432 0x1b0a028c00d0022 0x23c1dc838101f2 0x15e06583a30252)) (q (w 0x65c204812f0621 0x164c0d984050312 0x60c11885890b22 0x12341cb825f0afa) (w 0x10c109805100ae 0xe4099842f0196 0x864017806100b2 0xa9400d820d034a))))) (q (q (q (q (w 0x8f41ab4051801a 0xae404289df047e 0x15dc2ba849b01ce 0x1ddc49284b90e32) (w 0x8ac10685090266 0x15e008800d002a 0xa940a7828b01fd 0x2c0cb828880bb)) (q (w 0xee41c0825500ba 0x184121838f0776 0x8c40d34063854a 0x12341cb825f0afa) (w 0x341f5806300d3 0x1744aa800a80c7 0xeec1dc838104aa 0x113a02ec2a5071e))) (q (q (w 0x17424688f11252 0x12fc03180f10086 0x144115829500ae 0x16401c82a500c2) (w 0x6c10c802f0446 0x34008820d034a 0xfac03484a280a3 0x864017813b001a)) (q (w 0xe410681a50036 0x8aa017c00d00b2 0x144137802f023a 0x4cc00d82230432) (w 0x3402c820d0a12 0x6e006820d0216 0xbe01283ab0e2d 0x2413882e9064a)))) (q (q (q (w 0x4410683a30502 0xa941424039801a 0x244c2a3818704fe 0x1c5c4c38189078e) (w 0xbc417783ab0db2 0xba419282e3055a 0xa04004803904e2 0x83428481330746)) (q (w 0x34217801b048a 0x19140c940398022 0x108c361805f075e 0x117c1fe89cb035a) (w 0x1d6c02240518bce 0x118c12282a50496 0x3bc03380d6808b 0xfe420c866901ba))) (q (q (w 0x27fc340802101a2 0x6f411c803500e2 0x1944474869303b2 0x1c7c2bb85750d6a) (w 0xf444a087190e2e 0x4400a849107e2 0x44168805a80af 0x106406e80d680b7)) (q (w 0xcf435a81e5037a 0x25b4002870d0e22 0x38c34084d10346 0x16c1f880e100d6) (w 0x1600880150922 0x1ad434480d903c9 0x15d42938719014e 0x634319860d0aee)))))) (q (q (q (q (q (w 0x131c02d80050b26 0x89415680570992 0x1244110804504de 0x1424099822307e2) (w 0x540d28219055e 0x4b2002c00d0022 0x1e1c0b289cb0412 0xa9412582610eb6)) (q (w 0xff40d680db0bce 0x7fc028404588be 0x8ec565811280a3 0x11dc32888e904da) (w 0x1c6c38c8717092e 0xba419280250c66 0x9bc156805104e2 0x14240998005008a))) (q (q (w 0x5401c801b041a 0x834085800d0022 0x19409d4005801a 0x1160068039854a) (w 0xe944748acb0405 0x1224319871b0e2e 0xba41928045055a 0x4cc004839304e2)) (q (w 0x104400d820d0a12 0x42c0068011002a 0xba022c00d041a 0x4410082ef00ee) (w 0x261c0a2824c805f 0x1b8445f81db0aba 0xb3c3878707043a 0xba413885091596)))) (q (q (q (w 0x292028c011001a 0x4400a84990936 0x1b840f8895a80af 0xc7c386870f0d6a) (w 0x1424351805100ae 0xfbc1ac82e904e2 0x14600680110446 0x17dc04d82c504cd)) (q (w 0xe1c0bf88e9065a 0x174403a8717091a 0x1dc01286330e36 0x38c10082ef005e) (w 0xa54256835900a2 0xfbc12285090432 0xba4192822b0446 0x11400d800904e2))) (q (q (w 0x441068133000a 0x34106810b001a 0xadc0d884ac804b 0x15ac268810901c6) (w 0x4400a82190456 0xacc14f402f801a 0x11240d882c501d2 0x12b438e8ab90286)) (q (w 0x114c178815d017a 0x8ac26183f701c6 0x11600680110432 0xadc11681b10115) (w 0x1c1c07388bf023e 0x3411584c30e1a 0xbc052804480a3 0x8ac1fb8497092a))))) (q (q (q (q (w 0x1160068011002a 0x17d42fc82d1005d 0x16242c88593008a 0x144565822b07ee) (w 0x6a2017c00d0022 0x9bc11282ad030e 0xadc075817f0272 0x1c643448545045a)) (q (w 0x272c10c802f084a 0x34115813303fe 0x14aa017c00d0216 0x1a941a2854702f6) (w 0x12c33a816b0716 0x2b2c01a855f0aba 0x1aac47486df026e 0x125c24a87190e2e))) (q (q (w 0xc94011898705ea 0x1044017827105d2 0xfdc00d820d0a12 0x8ac09980250986) (w 0x340088015000a 0x7429789908047 0x88c248820d052a 0x8ac09980250046)) (q (w 0x760068011000a 0x27fc04b848101dd 0x39c15c86930cd2 0x1c6438b857501a2) (w 0x109417f82cf05a2 0xabc284801d0576 0x88c248820d0036 0x8ac09980250986)))) (q (q (q (w 0x540068023000a 0x68c11140058022 0x7623680048037 0xfc4383837b0561) (w 0x63c00e82230bee 0x64138851105d2 0x84402c82cb041a 0x76008800d000a)) (q (w 0x8e00680390419 0x8c43d981050275 0x8c4e584af0306 0x42c006820d0bce) (w 0x12011c00d041a 0x2fc1028059008e 0x864011826f044a 0x83400c82710a22))) (q (q (w 0x63c00e822b07ee 0x12c2011c00d000a 0x55c1f589530662 0x34002820d0276) (w 0x3400d8010804b 0x444b682228037 0xcf403d402f801a 0x13cc08c88b1046a)) (q (w 0x1a2407381e50826 0x8ec017870d0d6a 0x9bc11280bf0036 0x124410c8295004a) (w 0x144417480230446 0xfdc106801904e2 0x140c7801d0456 0x16008800d002a))))))) (q (q (q (q (q (q (w 0x6e00283770229 0x2d4021824702f9 0x76002833508be 0xb7401380ed0139) (w 0x1a1c34488e90e32 0x9bc00e822b0a52 0x864002801b05ce 0x3400880590266)) (q (w 0x140b182de8047 0x96006802304fe 0x165c24681bf03c5 0xb7447882b50ad6) (w 0x238447486911266 0x141fe845f011a 0x9bc17382cb0bce 0x3f2017c00d0022))) (q (q (w 0x25ec0138575021e 0x1c644998acb11e2 0x1a1c34488e90d22 0xc4017822b0a52) (w 0xb9c14e802504de 0x164011827f0596 0x5409982190822 0x17a011c00d0022)) (q (w 0xecc1d8810303da 0x1c0e6848f0a36 0x179c0f7808702b2 0x176c2578908800f) (w 0xff42f3803d03e6 0xdac5758442804b 0x12fc0fb83fe804f 0x7bc16281f91572)))) (q (q (q (w 0xc9c215402f8022 0x111c0db83ad04ba 0xe54005822f0332 0x141c981ef0bce) (w 0xbc081802c806b 0x3415681ef0266 0x27cc1ec83ba805b 0xb40bf846f033a)) (q (w 0x87c00482e9006a 0x3240f78393090a 0x9f40068005000e 0x13c064822d0086) (w 0x340118005000e 0x2b5c1e681a6800f 0x12344e584211272 0xe1413884c302aa))) (q (q (w 0x2c4020822b0376 0x2e406983eb08d2 0x91409985e7000a 0x3400880070046) (w 0x9140918024805b 0xb400280070046 0x248423a8a388047 0x8c11581b104fa)) (q (w 0x8b40028133000e 0x432011c00d005a 0xec1b5802709ba 0x8c002845f011a) (w 0x8e423e4025820e 0x1b4c21d848d0476 0x1a240738693053e 0x1c5c22481b1051a))))) (q (q (q (q (w 0x2fc13c81350e32 0x9411584c307ee 0x4cc10c80050a5a 0x8c156826f000e) (w 0xbf2012c00d002a 0x8c002808d003a 0x227c138401d801a 0xc29f85890b2e)) (q (w 0x10ec11d818706a2 0x39c36f86d304ea 0x1c6438b828d0d12 0xfdc05f8279026a) (w 0x59c00e822b0986 0x9bc11282ad004a 0x14b409980070046 0x440068219000a))) (q (q (w 0x1e1bd8003802a 0x237c0e58aed0075 0xed411584c108be 0x11c02c803105ca) (w 0x167c0c78219044a 0xc00c8307000a 0x76006800704de 0x237c0e58153019d)) (q (w 0xc417283b50456 0x9fc14b804700b2 0x1c137801d015e 0x63c2cf8019060e) (w 0x3400282190006 0xc450e82dc8007 0x1222003c30700b2 0x7600681330102)))) (q (q (q (w 0x163426681e501c1 0x18cc4a0870d0b1e 0x9c411183ef063e 0x340088015060e) (w 0x2ec2d480768047 0xad2012c0050b2e 0x132c23d868f040e 0x249449e813d0e0e)) (q (w 0x942b589f71266 0x2402c80310596 0x4cc002852d0aae 0x44137818f0456) (w 0x1f416b4025801a 0x248451c8377019a 0x9e13e800d000a 0x14161822d031e))) (q (q (w 0xc34051402d801a 0xbe0c780050012 0x249449e813d03c1 0x63c09989f70052) (w 0x3a014c00d0022 0x1a2445f8233030e 0x1c34383858f036e 0xc7c31981830462)) (q (w 0x1640e9848d072e 0xbc13882e90052 0x10c21782190266 0xab413780050586) (w 0x440168225031e 0xb0c116827d001a 0x49a007c00d000a 0xac02181b9072e)))))) (q (q (q (q (q (w 0x2e40cd801b054a 0xb7a00dc18f000a 0x6c13f8005006e 0x122014c00d001e) (w 0x22fc0de8111007e 0x1c442c686b50382 0x24f4386870f0e0e 0x88c1f782dd05ce)) (q (w 0x4400a82e904e2 0x684005402b801a 0x240c1f68605038a 0xb1424683bf069e) (w 0x17dc18f801700aa 0x16417482711596 0x9fc14e80290056 0x88c1f784ad0036))) (q (q (w 0x4c007822b0432 0xc0c78133000a 0x34008801505c6 0x38c0bc80568017) (w 0x1ad4151852b12b6 0x2c38687070d56 0x8ac1f784ad05de 0xc00280130446)) (q (w 0x9fc10c818f0266 0xc1c174800f0036 0x902016c00d0052 0x14ac20b809302ee) (w 0x1c6435586b50ca2 0x3411181410c1a 0x1c400b8084805f 0x5e00880151596)))) (q (q (q (w 0x44401f82290109 0x1c3438886b5037a 0x9ac016802f002e 0xac18382e904e2) (w 0x6c13f829d0052 0x86411183ef095a 0x14009800f0456 0x54001818f0266)) (q (w 0x157a016c00d0022 0x10dc304800102d6 0x194437082a30866 0x1c34387870701ce) (w 0x86409982ef0016 0x8ac1f7818f0026 0xa418382e904e2 0xd440018223067a))) (q (q (w 0x14016833907be 0x34007801b07d6 0x240c1f6849c8003 0x17dc18f82c5091a) (w 0xd8c16b835f05d2 0xfac016833907be 0xa74014802b00b2 0xfbc256801b04fe)) (q (w 0x3c11582190446 0x63c09980050026 0x2e00680110006 0x44430682290889) (w 0x1c4435a88bf037a 0x4005870d0e0e 0xfbc256802d0686 0x1400982230456))))) (q (q (q (q (w 0xa740c781330006 0x864007801b04fe 0x4400a802904e2 0x6c13f82df001a) (w 0x14a000c00d001e 0x15ac17480830012 0x3400883eb000a 0x4434f84028017)) (q (w 0x841f0801c8037 0x88c5658017003e 0x122200fc00d0022 0x22fc13a8437030a) (w 0x1c34383868901ce 0x34156826f0266 0x1c6c19189f88043 0x740a080e50e32))) (q (q (w 0x8ec11c8021002e 0x2413883071136 0x12b4005801b00b2 0x14009822307de) (w 0x63c15681330006 0x413780bf044a 0x54007822b0432 0x9413e4009801a)) (q (w 0x7a005c00d045a 0xfbc00281a50042 0x9f400680030446 0x126424d823b0472) (w 0xba418380231136 0x24116800b04e2 0x9bc1568225017e 0x3c11583ef0002)))) (q (q (q (w 0x63c09982190026 0x340018223000a 0x20c16f40018022 0x14174825704fe) (w 0x12004c011001a 0x4c002400b89d6 0x11fc099400f8006 0xce41f580c707be)) (q (w 0x1c3435a80e712b6 0xc11184910bea 0x3411580050172 0x4005800f0022) (w 0xcc013400b8012 0x34005822d000a 0x112c4af83f88027 0x8b407880130456))) (q (q (w 0x424880090016 0x4400680030446 0xf4402687168013 0x2e00680110446) (w 0xe1c06082251325 0x11ec04286630ac2 0x1c3430688f100e2 0x1ad445f887f0d06)) (q (w 0x131c26483f90d62 0x165c28a800b01e2 0x15b42bb85750a32 0x1244296856b05d2) (w 0x9bc00182230002 0x241568133001e 0x440068015000a 0x1ad407883f88017)))))))) (q (q (w 0x12fc386858902c2 0x2c4a085f50c66 0x88c0008491000a 0x4cc007826f0006) (w 0x440068009055a 0x1c5c05f806e800b 0x141158279026a 0xc1118133055a)) (q (w 0x3c004826f0002 0x160068011002a 0x1400c8047000d 0x88c00083f10012) (w 0x8800d0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457643 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4065,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1110,(R u121 Z2098 121),(R (R Z3207 u125 125) u128 128)⟩,⟨Z315,Z1360,(R Z2301 u61 61),Z3550⟩,⟨Z622,Z1573,(R (R u112 Z2485 112) u128 128),Z3864⟩,⟨(R u90 Z876 90),(R Z1849 u116 116),Z2788,Z3959⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4088,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1156 71),Z2161,Z3319⟩,⟨(R u65 Z409 65),(R u32 Z1394 32),(R u112 Z2357 112),Z3620⟩,⟨(R u70 Z668 70),(R u1 Z1647 1),(R u121 Z2532 121),Z3895⟩,⟨Z942,Z1905,(R u120 Z2838 120),Z3981⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4122,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1237 u26 26),(R Z2219 u123 123),Z3373⟩,⟨Z490,(R Z1479 u125 125),Z2393,Z3733⟩,⟨(R u7 Z704 7),(R u50 Z1707 50),(R Z2646 u123 123),Z3915⟩,⟨Z1013,(R u7 Z1971 7),(R u120 (R Z2908 u116 116) 120),Z4005⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4159,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u90 Z1317 90),Z2251,Z3437⟩,⟨Z548,(R Z1531 u96 96),(R u112 Z2418 112),Z3806⟩,⟨(R Z761 u48 48),Z1777,(R Z2747 u125 125),Z3937⟩,⟨(R u6 Z1071 6),Z2011,(R u121 (R u90 Z2976 90) 121),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1127 7),(R u121 Z2106 121),Z3231⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1372 u123 123),(R Z2327 u125 125),Z3575⟩,⟨(R u6 Z635 6),Z1579,(R u57 (R u50 Z2490 50) 57),Z3874⟩,⟨Z907,Z1860,Z2806,Z3967⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4104,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1174 32),Z2167,Z3323⟩,⟨Z434,Z1410,Z2362,Z3656⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),(R u52 (R u50 Z2557 50) 52),Z3899⟩,⟨(R u52 Z958 52),(R u6 Z1924 6),Z2843,Z3987⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4129,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 (R u90 Z1252 90) 121),Z2223,Z3380⟩,⟨Z513,(R u32 Z1484 32),Z2398,Z3750⟩,⟨(R u71 Z720 71),Z1724,(R u52 Z2655 52),Z3919⟩,⟨Z1039,(R u7 Z1977 7),(R u57 Z2927 57),Z4011⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4166,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u90 Z1321 90),(R u112 Z2260 112),Z3446⟩,⟨Z580,(R u32 Z1539 32),Z2422,Z3833⟩,⟨(R u1 Z804 1),Z1784,(R Z2752 u125 125),(R Z3943 u76 76)⟩,⟨Z1079,(R u120 (R u112 Z2051 112) 120),Z3052,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z373 1),(R u32 Z1380 32),Z2335,Z3591⟩,⟨(R u6 Z644 6),(R Z1584 u96 96),(R u57 Z2499 57),Z3879⟩,⟨Z925,Z1883,Z2823,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4111,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1202 120),Z2177,Z3333⟩,⟨(R u90 Z457 90),Z1434,(R u112 Z2367 112),Z3707⟩,⟨(R u7 Z688 7),(R u65 Z1682 65),(R Z2620 u59 59),(R Z3903 u76 76)⟩,⟨Z985,(R u70 Z1940 70),Z2847,Z3993⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4135,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1260 121),Z2231,Z3386⟩,⟨(R Z522 u76 76),(R u32 Z1497 32),(R u112 Z2409 112),Z3763⟩,⟨(R u71 Z727 71),Z1746,(R u52 (R u50 Z2662 50) 52),Z3927⟩,⟨Z1048,(R u71 Z1994 71),(R u121 Z2933 121),(R Z4015 u76 76)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1345 u59 59),(R Z2273 u76 76),Z3472⟩,⟨(R Z602 u5 5),(R u32 Z1544 32),Z2434,Z3841⟩,⟨(R u65 Z830 65),Z1795,Z2761,Z3949⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),Z3158,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R u71 Z1150 71),(R Z2142 u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z396 65),Z1384,Z2346,Z3615⟩,⟨Z656,(R (R u32 Z1610 32) u64 64),(R u121 Z2525 121),Z3883⟩,⟨Z931,Z1895,(R u120 Z2834 120),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4117,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1231 57),(R Z2195 u59 59),Z3341⟩,⟨Z478,(R Z1453 u61 61),Z2372,Z3718⟩,⟨(R u7 Z697 7),Z1693,(R (R Z2642 u116 116) u123 123),Z3909⟩,⟨(R Z1001 u116 116),(R u70 Z1949 70),(R u120 Z2895 120),Z3997⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4153,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1306 90),Z2238,Z3417⟩,⟨Z531,Z1516,(R u112 Z2413 112),Z3786⟩,⟨Z735,Z1763,Z2706,Z3933⟩,⟨(R u6 Z1060 6),(R u71 Z2002 71),(R u121 Z2944 121),(R Z4021 u76 76)⟩⟩,⟨⟨(R u71 Z311 71),Z1350,Z2283,Z3505⟩,⟨Z613,Z1552,(R u112 Z2474 112),Z3860⟩,⟨(R u50 Z858 50),Z1832,(R u120 Z2781 120),Z3955⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1120 7),(R u121 Z2100 121),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 (R u6 Z316 6) 7),Z1365,(R Z2323 u125 125),Z3553⟩,⟨Z625,Z1575,(R (R u112 Z2486 112) u128 128),Z3866⟩,⟨(R u90 Z882 90),(R Z1850 u116 116),(R u120 Z2793 120),Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4089,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1158,Z2164,Z3320⟩,⟨Z417,Z1395,(R u112 Z2358 112),Z3623⟩,⟨(R u70 Z670 70),(R u1 Z1653 1),(R u52 (R u50 Z2542 50) 52),Z3896⟩,⟨Z945,(R u6 Z1912 6),(R u120 Z2839 120),Z3982⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4123,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 (R u90 Z1246 90) 121),(R Z2220 u123 123),Z3375⟩,⟨Z493,(R Z1480 u125 125),Z2394,Z3735⟩,⟨Z709,(R u50 Z1710 50),(R u52 (R u50 Z2649 50) 52),Z3916⟩,⟨(R Z1027 u5 5),(R u7 Z1973 7),(R (R u120 Z2909 120) u128 128),Z4006⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4160,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u90 Z1318 90),(R u112 Z2254 112),Z3441⟩,⟨Z551,Z1534,Z2419,Z3823⟩,⟨(R u112 Z769 112),Z1778,(R Z2748 u125 125),Z3938⟩,⟨(R u6 Z1073 6),(R u120 Z2043 120),(R u121 Z2978 121),(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1129 7),(R u121 Z2107 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1373 u123 123),(R Z2328 u125 125),Z3578⟩,⟨(R u6 Z638 6),(R Z1581 u96 96),(R u57 (R u50 Z2493 50) 57),Z3875⟩,⟨Z913,Z1869,Z2817,Z3968⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,(R Z1186 u56 56),Z2168,Z3327⟩,⟨(R Z442 u26 26),(R u90 Z1416 90),Z2363,Z3661⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),(R (R u50 Z2566 50) u58 58),Z3900⟩,⟨Z978,(R u6 Z1925 6),Z2844,Z3988⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4130,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1255 121),Z2225,Z3382⟩,⟨Z516,(R u32 Z1485 32),Z2399,Z3754⟩,⟨(R u71 Z721 71),Z1730,(R u52 Z2656 52),Z3920⟩,⟨Z1041,(R u7 Z1978 7),(R u57 Z2928 57),Z4012⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4167,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,(R u112 Z2261 112),Z3458⟩,⟨Z590,(R u32 Z1540 32),Z2424,Z3835⟩,⟨(R u1 Z809 1),Z1786,Z2753,(R Z3944 u76 76)⟩,⟨(R u70 Z1086 70),(R u120 (R u112 Z2054 112) 120),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R Z2138 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z376 1),(R u32 Z1381 32),Z2336,Z3596⟩,⟨(R u6 Z648 6),(R Z1585 u96 96),(R u57 Z2502 57),Z3880⟩,⟨Z926,Z1886,Z2824,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1210 u96 96),(R Z2191 u59 59),Z3335⟩,⟨(R u90 Z466 90),Z1440,(R u112 Z2368 112),Z3708⟩,⟨(R u7 Z691 7),(R u65 Z1684 65),Z2632,(R Z3904 u76 76)⟩,⟨Z998,(R u70 Z1941 70),Z2849,Z3994⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4137,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1261 121),Z2232,Z3388⟩,⟨(R Z524 u76 76),(R u90 Z1512 90),(R u112 Z2410 112),Z3775⟩,⟨(R u71 Z729 71),Z1748,(R u52 (R u50 Z2663 50) 52),Z3928⟩,⟨(R Z1051 u69 69),(R u71 Z1997 71),(R u121 Z2934 121),(R Z4017 u76 76)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1346 u59 59),Z2276,Z3491⟩,⟨Z607,Z1547,(R u112 Z2462 112),Z3854⟩,⟨Z840,Z1798,Z2762,Z3950⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),Z3178,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4084,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1152 71),(R Z2143 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z399 65),Z1385,Z2348,Z3616⟩,⟨(R u70 Z661 70),(R (R u32 Z1612 32) u64 64),(R u121 Z2528 121),Z3884⟩,⟨Z933,(R Z1900 u69 69),(R u120 Z2835 120),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1232 57),(R Z2196 u59 59),Z3351⟩,⟨Z480,(R Z1476 u125 125),Z2374,Z3719⟩,⟨(R u7 Z700 7),Z1698,(R Z2643 u116 116),Z3910⟩,⟨(R Z1002 u116 116),(R u70 Z1950 70),(R u120 Z2901 120),Z3998⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4155,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u90 Z1307 90),Z2239,Z3425⟩,⟨Z534,Z1517,(R u112 Z2414 112),Z3789⟩,⟨Z739,Z1769,Z2712,Z3934⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4022 u76 76)⟩⟩,⟨⟨(R u71 Z312 71),Z1353,Z2289,Z3517⟩,⟨Z616,Z1553,(R (R u112 Z2482 112) u128 128),Z3861⟩,⟨(R Z866 u26 26),(R Z1846 u116 116),(R u120 Z2782 120),Z3956⟩,⟨(R u70 Z1102 70),(R u57 Z2081 57),(R (R Z3183 u58 58) u61 61),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1124 7),(R u121 Z2102 121),(R Z3209 u125 125)⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1370 u123 123),(R Z2325 u125 125),Z3572⟩,⟨(R Z627 u69 69),Z1576,(R (R u112 Z2487 112) u128 128),Z3868⟩,⟨(R Z894 u114 114),(R Z1851 u116 116),(R u120 Z2794 120),Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4102,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1163,Z2165,Z3321⟩,⟨Z421,(R u90 Z1403 90),(R u112 Z2359 112),Z3641⟩,⟨(R u70 Z673 70),Z1661,(R u50 Z2547 50),Z3897⟩,⟨Z951,(R u6 Z1914 6),(R u120 Z2840 120),Z3985⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4126,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 (R u90 Z1249 90) 121),(R Z2221 u123 123),Z3376⟩,⟨Z500,Z1481,Z2395,Z3739⟩,⟨(R u71 Z714 71),Z1715,(R u52 (R u50 Z2650 50) 52),Z3917⟩,⟨Z1034,(R u7 Z1974 7),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4009⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4161,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u90 Z1319 90),(R u112 Z2255 112),Z3443⟩,⟨Z552,(R u32 Z1535 32),Z2420,Z3824⟩,⟨(R (R Z786 u76 76) u96 96),Z1780,(R Z2750 u125 125),Z3940⟩,⟨(R u6 Z1074 6),(R u120 (R u112 Z2045 112) 120),(R u121 (R u90 Z2979 90) 121),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1130 7),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1374 u123 123),Z2329,Z3579⟩,⟨(R u6 Z641 6),(R Z1582 u96 96),(R u57 (R u50 Z2496 50) 57),Z3876⟩,⟨Z916,(R Z1874 u5 5),Z2820,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u120 Z1193 120),Z2169,Z3328⟩,⟨(R u90 Z453 90),(R (R Z1426 u76 76) u96 96),Z2365,Z3663⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2594,Z3901⟩,⟨Z980,(R u70 Z1935 70),Z2845,Z3991⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4131,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1257 121),Z2226,Z3384⟩,⟨Z519,Z1490,Z2401,Z3756⟩,⟨(R u71 Z723 71),(R Z1742 u114 114),(R u52 Z2657 52),Z3921⟩,⟨Z1043,(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4013⟩⟩,⟨⟨(R u71 Z301 71),Z1336,Z2263,Z3465⟩,⟨Z599,(R u32 Z1541 32),Z2425,Z3837⟩,⟨(R u65 Z821 65),Z1789,(R u50 Z2758 50),Z3945⟩,⟨(R u70 Z1089 70),Z2064,(R (R (R Z3099 u116 116) u123 123) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R Z2140 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z379 1),(R u32 Z1382 32),Z2337,Z3613⟩,⟨(R u6 Z650 6),(R u32 Z1608 32),(R u57 Z2503 57),Z3881⟩,⟨Z928,Z1889,(R Z2829 u56 56),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4113,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1216,(R Z2193 u59 59),Z3337⟩,⟨(R Z469 u76 76),(R Z1450 u61 61),(R u112 Z2369 112),Z3710⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),Z2639,Z3905⟩,⟨(R Z999 u116 116),(R u70 Z1944 70),Z2850,Z3995⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4138,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u90 Z1296 90),Z2233,Z3390⟩,⟨Z528,(R u90 Z1513 90),(R u112 Z2411 112),Z3776⟩,⟨(R u71 Z730 71),Z1754,(R u52 Z2667 52),Z3929⟩,⟨(R Z1053 u69 69),(R u71 Z1999 71),(R u121 Z2942 121),(R Z4018 u76 76)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1347 u59 59),Z2278,Z3495⟩,⟨Z609,Z1549,(R u112 Z2466 112),Z3858⟩,⟨Z845,Z1799,(R u50 Z2770 50),Z3951⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4085,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1153 71),Z2148,Z3317⟩,⟨(R u65 Z403 65),(R u32 Z1392 32),(R Z2351 u48 48),Z3618⟩,⟨(R u70 Z664 70),Z1640,(R u121 Z2529 121),Z3885⟩,⟨Z937,(R Z1901 u69 69),(R u120 Z2836 120),(R Z3979 u76 76)⟩⟩,⟨⟨⟨Z161,Z4120,Z161,Z161⟩,(R u57 Z1234 57),Z2214,Z3353⟩,⟨Z481,(R Z1477 u125 125),Z2380,Z3722⟩,⟨(R u7 Z701 7),(R u50 Z1701 50),(R (R Z2644 u116 116) u123 123),Z3911⟩,⟨(R Z1003 u116 116),(R u70 Z1951 70),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4003⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4156,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u90 Z1309 90),Z2243,Z3433⟩,⟨Z540,(R u90 Z1525 90),(R u112 Z2415 112),Z3801⟩,⟨(R u32 Z745 32),Z1774,(R Z2721 u61 61),Z3935⟩,⟨(R u6 Z1067 6),(R u71 Z2004 71),(R u121 Z2973 121),(R Z4023 u76 76)⟩⟩,⟨⟨(R u71 Z313 71),Z1354,(R Z2297 u61 61),Z3531⟩,⟨Z618,Z1571,(R u112 Z2483 112),Z3862⟩,⟨Z872,Z1847,(R u120 Z2783 120),Z3957⟩,⟨(R u70 Z1103 70),(R u121 Z2093 121),(R (R Z3205 u125 125) u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1126 7),(R u121 Z2104 121),Z3211⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1371 u123 123),(R Z2326 u125 125),Z3574⟩,⟨(R Z628 u69 69),Z1578,Z2488,Z3873⟩,⟨Z898,Z1852,(R Z2804 u114 114),Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4103,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1168 32),Z2166,Z3322⟩,⟨Z425,(R u90 Z1405 90),Z2360,Z3651⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),(R u52 (R u50 Z2553 50) 52),Z3898⟩,⟨(R u52 Z955 52),(R u6 Z1915 6),(R u120 Z2841 120),Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4127,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 (R u90 Z1251 90) 121),(R Z2222 u123 123),Z3378⟩,⟨Z512,(R u32 Z1483 32),Z2396,Z3746⟩,⟨(R u71 Z717 71),Z1721,(R u52 (R u50 Z2651 50) 52),Z3918⟩,⟨Z1035,(R u7 Z1976 7),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4010⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4165,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u90 Z1320 90),Z2257,Z3445⟩,⟨Z553,(R u32 Z1538 32),Z2421,Z3830⟩,⟨Z792,Z1783,(R Z2751 u125 125),Z3941⟩,⟨(R u6 Z1077 6),(R u120 Z2049 120),(R u121 (R u90 Z2982 90) 121),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1139 71),Z2112,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1375,Z2334,Z3589⟩,⟨(R u6 Z642 6),(R Z1583 u96 96),(R u57 (R u50 Z2497 50) 57),Z3877⟩,⟨Z921,(R Z1875 u5 5),Z2821,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4110,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u120 Z1196 120),Z2170,Z3331⟩,⟨Z454,Z1428,(R u112 Z2366 112),Z3665⟩,⟨Z686,(R u65 Z1681 65),(R u52 Z2600 52),Z3902⟩,⟨Z982,(R u70 Z1938 70),Z2846,Z3992⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4134,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1258 121),Z2227,Z3385⟩,⟨(R Z521 u76 76),(R u32 Z1496 32),(R Z2404 u48 48),Z3757⟩,⟨(R u71 Z726 71),(R Z1744 u114 114),(R u52 (R u50 Z2661 50) 52),Z3922⟩,⟨Z1045,(R u71 Z1991 71),(R u121 Z2932 121),Z4014⟩⟩,⟨⟨(R u71 Z302 71),(R Z1344 u59 59),(R u112 Z2266 112),Z3470⟩,⟨(R Z601 u5 5),(R u32 Z1543 32),Z2427,Z3840⟩,⟨(R u65 Z824 65),Z1794,(R u50 Z2760 50),Z3946⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),(R (R (R Z3100 u116 116) u123 123) u128 128),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1148 71),(R Z2141 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z385 1),Z1383,Z2339,Z3614⟩,⟨(R u6 Z653 6),(R (R u32 Z1609 32) u64 64),(R u57 Z2506 57),Z3882⟩,⟨Z929,Z1892,(R u120 Z2833 120),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1229 57),(R Z2194 u59 59),Z3339⟩,⟨Z474,(R Z1451 u61 61),(R u112 Z2371 112),Z3716⟩,⟨(R u7 Z695 7),Z1687,(R (R Z2641 u116 116) u123 123),Z3906⟩,⟨(R Z1000 u116 116),(R u70 Z1947 70),(R u120 Z2888 120),Z3996⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4139,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u90 Z1297 90),Z2237,Z3415⟩,⟨Z530,(R u90 Z1514 90),(R u112 Z2412 112),Z3778⟩,⟨(R u71 Z732 71),Z1760,Z2700,Z3930⟩,⟨Z1057,(R u71 Z2000 71),(R u121 Z2943 121),(R Z4020 u76 76)⟩⟩,⟨⟨(R u71 Z310 71),Z1349,Z2281,Z3498⟩,⟨Z610,Z1550,(R u112 Z2472 112),Z3859⟩,⟨(R u50 Z849 50),Z1821,(R u50 Z2771 50),Z3952⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4087,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1155 71),Z2152,Z3318⟩,⟨(R u65 Z405 65),(R u32 Z1393 32),(R u112 Z2356 112),Z3619⟩,⟨(R u70 Z667 70),(R u1 Z1644 1),(R u121 Z2531 121),Z3886⟩,⟨Z939,(R Z1902 u69 69),(R u120 Z2837 120),(R Z3980 u76 76)⟩⟩,⟨⟨⟨Z164,Z4121,Z164,Z164⟩,(R u57 Z1235 57),(R Z2217 u123 123),Z3372⟩,⟨Z484,(R Z1478 u125 125),Z2382,Z3724⟩,⟨(R u7 Z703 7),Z1704,(R (R Z2645 u116 116) u123 123),Z3912⟩,⟨Z1004,Z1958,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4004⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4157,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1316 90),(R u112 Z2250 112),Z3434⟩,⟨Z543,(R u90 Z1526 90),(R u112 Z2416 112),Z3803⟩,⟨(R u32 Z751 32),Z1775,(R Z2722 u61 61),Z3936⟩,⟨(R u6 Z1069 6),Z2005,(R u121 Z2975 121),(R Z4026 u76 76)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1356,(R Z2299 u61 61),Z3546⟩,⟨Z619,Z1572,(R (R u112 Z2484 112) u128 128),Z3863⟩,⟨(R u90 Z873 90),(R Z1848 u116 116),Z2787,Z3958⟩,⟨Z1105,(R u121 Z2096 121),(R (R Z3206 u125 125) u128 128),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
