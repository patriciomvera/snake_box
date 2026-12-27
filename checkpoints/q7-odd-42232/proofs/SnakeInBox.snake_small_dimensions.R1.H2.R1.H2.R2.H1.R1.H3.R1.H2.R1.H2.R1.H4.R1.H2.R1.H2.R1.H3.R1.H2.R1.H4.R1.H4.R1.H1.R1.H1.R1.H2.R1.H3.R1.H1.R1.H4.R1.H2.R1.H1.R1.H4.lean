import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2443930 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657491050586) (lf 155655) (lf 155655)) (lf 3288719403) (lf 1794243) (lf 3227955)) (node (lf 1695919) (lf 66524279136281) (lf 1144036915530088606) (lf 3482023)) (node (lf 1946378261) (lf 69823216705591) (lf 139104127639725) (lf 11274616839)) (node (lf 88859811084653856798556166) (lf 119311039013063) (lf 140754602934462) (lf 98967321215016))) (node (node (lf 172037) (lf 16040452263) (lf 122609976533143) (lf 3178813)) (node (lf 10403094675) (lf 136351858475188) (lf 565285) (lf 3375485)) (node (lf 6375612447) (lf 1144019320927797406) (lf 16040911055) (lf 15704580202)) (node (lf 3288670245) (lf 1053962173263995074) (lf 3482023) (lf 117659824472116))) (node (node (lf 40134926082057) (lf 3959840787) (lf 8389353549) (lf 3244363)) (node (lf 1237015) (lf 1548349) (lf 6912811049) (lf 1187973)) (node (lf 270367) (lf 1630403) (lf 140753462198448) (lf 12483436602)) (node (lf 58827831894059) (lf 1695823) (lf 3244303) (lf 139650191573046))) (node (node (lf 918828892453732484) (lf 11437260579666835947542) (lf 8523603999) (lf 3318163)) (node (lf 10330428900450345598984) (lf 139100906021045) (lf 130857723322570) (lf 14362386518)) (node (lf 29139809902627) (lf 56630687899719) (lf 208915598770236) (lf 16912621692)) (node (lf 7315267629) (lf 16040714439) (lf 3522841) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 128658296356966) (lf 1204357) (lf 1204357)) (lf 3154468903) (lf 186922681532436) (lf 3424565)) (node (lf 401425) (lf 31339638497305) (lf 843875) (lf 3473779)) (node (lf 4093878293) (lf 69823216672799) (lf 1957999) (lf 12214919222)) (node (lf 127005875314855) (lf 972891882211803272) (lf 17249067257) (lf 116559507521576))) (node (node (lf 1220741) (lf 3288703017) (lf 119311374647496) (lf 3408193)) (node (lf 1220629) (lf 33539064422427) (lf 61029808365639) (lf 3539325)) (node (lf 4228112407) (lf 1441185969645944864) (lf 140203773485287) (lf 16912539772)) (node (lf 101716705222823) (lf 630859) (lf 3178761) (lf 136351522422836))) (node (node (lf 237585) (lf 11363464596172608782372) (lf 696349) (lf 3342673)) (node (lf 47832446984211) (lf 33539064504365) (lf 1621361843396739112) (lf 11275378728)) (node (lf 10805805200) (lf 5704818755) (lf 140753327751344) (lf 14228267092)) (node (lf 102816082649251) (lf 6375989323) (lf 3178773) (lf 119859250413626))) (node (node (lf 385055) (lf 104465954168982) (lf 69825364451407) (lf 3514795)) (node (lf 50031738740763) (lf 139100905971869) (lf 130857655943338) (lf 15436128358)) (node (lf 3557105701) (lf 98531217785703672605851654) (lf 16980476092) (lf 12080021528)) (node (lf 90673421238059478307651620) (lf 5436465225) (lf 3359011) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 136355146301546) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 1761367) (lf 3408183)) (node (lf 1450129) (lf 8120639529) (lf 7181492323) (lf 3375481)) (node (lf 12684861595) (lf 140200551866543) (lf 69826438291535) (lf 14227767303)) (node (lf 127005875364007) (lf 58829979607107) (lf 3187075) (lf 128654135607336))) (node (node (lf 188423) (lf 3691421747) (lf 6107521051) (lf 3547567)) (node (lf 46732801155093) (lf 11584834534455804051482) (lf 15503769766) (lf 3441023)) (node (lf 10671579287) (lf 4765294659) (lf 140203773485231) (lf 1187864)) (node (lf 792726454291169416) (lf 893005) (lf 3178765) (lf 109963377180726))) (node (node (lf 1417361) (lf 11363464596172608667668) (lf 12839492371139302883356) (lf 3490133)) (node (lf 84023517546408279781031942) (lf 4094074925) (lf 59930565173291) (lf 12214902838)) (node (lf 3422904355) (lf 117111478853827) (lf 25233924152) (lf 14630920282)) (node (lf 837765199746654370) (lf 100949364644900102929465414) (lf 3293461) (lf 138550948364346))) (node (node (lf 1302673) (lf 3825655861) (lf 140202699612375) (lf 3457381)) (node (lf 120409073885339) (lf 4228341807) (lf 7315742765) (lf 16644087928)) (node (lf 774711505958748292) (lf 127007486173379) (lf 210015244632126) (lf 14227767320)) (node (lf 15906218155) (lf 941365585509941392) (lf 3162411) (lf 139652204838996)))) (node (node (node (node (lf 1597603) (lf 139654620758136) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 1540282755446259734) (lf 3359035)) (node (lf 1812127763) (lf 136901614297269) (lf 7181459491) (lf 3506553)) (node (lf 1302559) (lf 860289795624386718) (lf 17114718443) (lf 14630838362)) (node (lf 26940786663461) (lf 129207314800843) (lf 3260675) (lf 100067638165556))) (node (node (lf 1237127) (lf 3959873587) (lf 745549) (lf 3227973)) (node (lf 83418980840616371656237060) (lf 104466222637226) (lf 843849) (lf 1105925)) (node (lf 14966579351) (lf 11880144576919061954627) (lf 16040960177) (lf 12080783412)) (node (lf 1400875) (lf 14027432133) (lf 3293453) (lf 126456051843126))) (node (node (lf 1679493) (lf 101167217803412) (lf 6376054863) (lf 3490135)) (node (lf 963870385950048390) (lf 68723570810925) (lf 13355938164705535279146) (lf 13422862408)) (node (lf 11476967587) (lf 1630279) (lf 140754200232120) (lf 15704662122)) (node (lf 3020251173) (lf 13893198023) (lf 3375385) (lf 119860189937736))) (node (node (lf 1433735) (lf 3825655849) (lf 140202699579599) (lf 3441003)) (node (lf 837756402579759250) (lf 4228309023) (lf 16980484331) (lf 17046741118)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 141304358756543) (lf 15704342552)) (node (lf 12684992677) (lf 1745043) (lf 3457325) (lf 136353804124246))))) (node (node (node (node (node (lf 286739) (lf 136354072559706) (lf 286739) (lf 286739)) (lf 3288719399) (lf 1794195) (lf 3277107)) (node (lf 927837191354318982) (lf 3825639465) (lf 1144036915261587614) (lf 3359091)) (node (lf 237595) (lf 69823216705583) (lf 16980484301) (lf 11275395112)) (node (lf 100616656707747) (lf 936859236700815496) (lf 140203706269886) (lf 100066832859176))) (node (node (lf 303109) (lf 16040583343) (lf 136903762043093) (lf 3277117)) (node (lf 10403111059) (lf 136351858475176) (lf 1603340847549022244) (lf 3391869)) (node (lf 2080595991) (lf 11806195463340117327904) (lf 16040911023) (lf 16643981319)) (node (lf 3288670217) (lf 1053962173398212802) (lf 3514795) (lf 119858847760436))) (node (node (lf 79791760605864921497911300) (lf 92484965266054652776169490) (lf 8389353501) (lf 3440975)) (node (lf 47830433718291) (lf 4094124085) (lf 991305) (lf 196613)) (node (lf 2214830105) (lf 1663171) (lf 130857723101360) (lf 13422362641)) (node (lf 58827831861283) (lf 5436465223) (lf 3260687) (lf 109963645616186))) (node (node (lf 253969) (lf 11437233557518980268054) (lf 52232909938767) (lf 3375457)) (node (lf 10330428900450345582600) (lf 139100906021037) (lf 130857723322538) (lf 14630469637)) (node (lf 3557072931) (lf 47834057990211) (lf 141304224653501) (lf 17046683665)) (node (lf 4094009381) (lf 16040845519) (lf 3195163) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 14564368581) (lf 3506485)) (node (lf 663569) (lf 66524279119913) (lf 876643) (lf 3506547)) (node (lf 237589) (lf 105015911309487) (lf 69826438324327) (lf 12482723847)) (node (lf 100617059360931) (lf 1663051) (lf 17249050873) (lf 117659019165736))) (node (node (lf 1351813) (lf 11215841098488869093392) (lf 136354006221012) (lf 3440961)) (node (lf 29138736029715) (lf 34638576115739) (lf 131407143297191) (lf 3359103)) (node (lf 6375596055) (lf 1441185969377509408) (lf 131407411994831) (lf 17046683655)) (node (lf 97318121824393) (lf 7315497035) (lf 3211529) (lf 138550545711156))) (node (node (lf 368657) (lf 11363464596172608782356) (lf 1024077) (lf 3375445)) (node (lf 47832447049751) (lf 33539064504349) (lf 1925227) (lf 12080021509)) (node (lf 1335331) (lf 5704851525) (lf 811059) (lf 14362001425)) (node (lf 129204361715875) (lf 6375989319) (lf 3195157) (lf 126456320278586))) (node (node (lf 647199) (lf 101167352037526) (lf 69825364451359) (lf 3375461)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 1941613) (lf 15704342533)) (node (lf 3557138469) (lf 127007083520195) (lf 2089087) (lf 12214255640)) (node (lf 11879686315) (lf 12396576851988690042896) (lf 3227941) (lf 128657088397396)))) (node (node (node (node (lf 1597575) (lf 138554169589866) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 188022797295686) (lf 3424567)) (node (lf 1712273) (lf 8120639513) (lf 6913024067) (lf 3408249)) (node (lf 12684894365) (lf 140200551866527) (lf 13503584176538450182190) (lf 14228185172)) (node (lf 6715398561535624495238) (lf 12175256455500821782594) (lf 3195139) (lf 136350717116456))) (node (node (lf 319495) (lf 3959857203) (lf 1558297154224209946) (lf 3391811)) (node (lf 46732801187861) (lf 11584834534455803985946) (lf 130857387475110) (lf 3473791)) (node (lf 12819095707) (lf 5033730115) (lf 140203773452495) (lf 11274616849)) (node (lf 828755251310133384) (lf 14027432139) (lf 3195149) (lf 116560447045686))) (node (node (lf 1679505) (lf 103915996881045) (lf 1826911) (lf 3359063)) (node (lf 118209782145171) (lf 4094074909) (lf 59930564976683) (lf 12482723845)) (node (lf 6644129827) (lf 117111747322053) (lf 141303956054201) (lf 15435874321)) (node (lf 1053937981860438178) (lf 14027448523) (lf 3211543) (lf 139650460008506))) (node (node (lf 1433745) (lf 31339772813353) (lf 122610245099679) (lf 3342697)) (node (lf 102815008776339) (lf 4228341791) (lf 68726792478797) (lf 16912449541)) (node (lf 810742502000967812) (lf 127008023044291) (lf 210015244501054) (lf 14362001432)) (node (lf 11879686309) (lf 1761493) (lf 3244331) (lf 119861129461846)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 1540282755446259734) (lf 3391803)) (node (lf 3422740499) (lf 136901614297257) (lf 811045) (lf 3539321)) (node (lf 2214846491) (lf 1144019321196298414) (lf 16040943823) (lf 15435874311)) (node (lf 2751782949) (lf 129207314768067) (lf 3326211) (lf 102266661453876))) (node (node (lf 1368199) (lf 3691405347) (lf 1024091) (lf 3227975)) (node (lf 117110136283283) (lf 104466222637210) (lf 843817) (lf 1089543)) (node (lf 14966841503) (lf 13624713411) (lf 17248936145) (lf 12214255633)) (node (lf 25841543503907) (lf 15906513101) (lf 3326221) (lf 128655075131446))) (node (node (lf 1417373) (lf 103366241058964) (lf 8523604055) (lf 3539287)) (node (lf 18143619768341) (lf 95509714816837451367415836) (lf 13355938164155175485482) (lf 14227767301)) (node (lf 11476983971) (lf 43435608825923) (lf 16711876792) (lf 16643981329)) (node (lf 7315234859) (lf 14966972619) (lf 3408153) (lf 126457259802696))) (node (node (lf 1695879) (lf 3825655833) (lf 140202699579551) (lf 3457387)) (node (lf 981871590655615122) (lf 8523341879) (lf 15906726093) (lf 1187975)) (node (lf 56628003266595) (lf 1646665) (lf 140203773386943) (lf 16643981336)) (node (lf 15906218149) (lf 1794263) (lf 3178801) (lf 138552827412566))))) (node (node (node (node (node (lf 548883) (lf 138553095848026) (lf 548883) (lf 548883)) (lf 4228259887) (lf 1744981) (lf 3375413)) (node (lf 139273) (lf 3825639449) (lf 778273) (lf 3391859)) (node (lf 2214830101) (lf 69823216705567) (lf 16980484269) (lf 12080021511)) (node (lf 127004935774371) (lf 972888033719779464) (lf 141304359002361) (lf 102265856147496))) (node (node (lf 565253) (lf 1450033) (lf 136903762043081) (lf 3350935)) (node (lf 1237139) (lf 136351858458792) (lf 1892455) (lf 3416479)) (node (lf 4228112411) (lf 1441185969646010416) (lf 17114718415) (lf 16644104312)) (node (lf 89462576903014139050622984) (lf 1679437) (lf 3547567) (lf 126455917625396))) (node (node (lf 756683911430455428) (lf 1482805) (lf 696397) (lf 3178833)) (node (lf 47830836387863) (lf 4094124077) (lf 991273) (lf 1089560)) (node (lf 270365) (lf 1613893) (lf 1153052362329948336) (lf 13422960712)) (node (lf 10994520702001000833058) (lf 6376005711) (lf 3293455) (lf 116560715481146))) (node (node (lf 385041) (lf 11437260579666835849238) (lf 69825364451415) (lf 3408225)) (node (lf 1269787) (lf 139100906021021) (lf 1071986469458493610) (lf 14630821978)) (node (lf 29140078370853) (lf 56630687883331) (lf 17181941996) (lf 17046839422)) (node (lf 7315234853) (lf 8781650092566125297862) (lf 3244315) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 14564368533) (lf 3522869)) (node (lf 1187977) (lf 66524279119897) (lf 811075) (lf 3539315)) (node (lf 499741) (lf 105015911309471) (lf 69826438324303) (lf 12483354682)) (node (lf 127005338427555) (lf 58829979623499) (lf 141304291885304) (lf 119858042454056))) (node (node (lf 1613957) (lf 11879702697) (lf 136354006221000) (lf 3473729)) (node (lf 46732801122323) (lf 32439015923739) (lf 15973802182) (lf 3383707)) (node (lf 6375858207) (lf 1441184869865881632) (lf 131407411994799) (lf 17046757502)) (node (lf 101716705222793) (lf 663629) (lf 3227913) (lf 139650057355316))) (node (node (lf 630801) (lf 11363446580124630417428) (lf 1024029) (lf 3391829)) (node (lf 84022336846697872777953286) (lf 68723570860085) (lf 61030211084363) (lf 12080685108)) (node (lf 2885984291) (lf 5704884293) (lf 24831082546) (lf 14362484822)) (node (lf 129205167055019) (lf 7449731143) (lf 3227925) (lf 128655343566906))) (node (node (lf 647215) (lf 104465886920854) (lf 69825364418639) (lf 3391845)) (node (lf 10404224882845128286226) (lf 1564735) (lf 8389501035) (lf 15704563818)) (node (lf 88253503491431971867082756) (lf 127007486189767) (lf 69826438225983) (lf 12482723864)) (node (lf 11611234469) (lf 14027448521) (lf 3211559) (lf 136353669906516)))) (node (node (node (node (lf 1335443) (lf 139653681234026) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 188022797295638) (lf 3506487)) (node (lf 1543675923) (lf 66524279021593) (lf 6913024035) (lf 3424633)) (node (lf 12684861589) (lf 140200551833775) (lf 13503516619794991923246) (lf 14362402902)) (node (lf 8486285992611741450374) (lf 12175328513094859710530) (lf 3219847) (lf 138549740404776))) (node (node (lf 581639) (lf 3557187619) (lf 122060489179290) (lf 3424579)) (node (lf 83418980732527781374738436) (lf 11584825526706189451290) (lf 130857387475110) (lf 3506559)) (node (lf 14966579355) (lf 5033746499) (lf 140203773452463) (lf 11275477032)) (node (lf 828759099802173576) (lf 13758980293) (lf 3244301) (lf 117659958689846))) (node (node (lf 1286277) (lf 103366442524836) (lf 6376087639) (lf 3408215)) (node (lf 118209782210711) (lf 8389107765) (lf 13355938164705535475786) (lf 12483338298)) (node (lf 87650737709102135901454371) (lf 918844288368394372) (lf 17181909208) (lf 15436226662)) (node (lf 1053944579064430763) (lf 14027448519) (lf 3227927) (lf 116561655005256))) (node (node (lf 1695889) (lf 31339772813337) (lf 140202699612367) (lf 3359083)) (node (lf 120409073901723) (lf 8523341883) (lf 68726792478765) (lf 16912523388)) (node (lf 1368103) (lf 127008023109831) (lf 1720444884026638398) (lf 14630469656)) (node (lf 12685025453) (lf 1794261) (lf 3260715) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 122610110881991) (lf 3440955)) (node (lf 10109040946669330530323) (lf 136901614280873) (lf 7315677221) (lf 3187075)) (node (lf 2214846487) (lf 1144019321196298398) (lf 16040943791) (lf 15436144742)) (node (lf 26940786663433) (lf 981897982156300482) (lf 3416479) (lf 109963242962996))) (node (node (lf 1630343) (lf 3691405331) (lf 745501) (lf 3162443)) (node (lf 117110136348821) (lf 103366643761306) (lf 8121016393) (lf 1106053)) (node (lf 8191210140627843104918) (lf 1614019) (lf 17248919761) (lf 12215001142)) (node (lf 32438747504683) (lf 15906480325) (lf 3162383) (lf 136351656640566))) (node (node (lf 1679517) (lf 1499191) (lf 6376054815) (lf 3391835)) (node (lf 10330428900450345598996) (lf 103916399665325) (lf 131407546245323) (lf 14228168788)) (node (lf 93469629776035) (lf 47833655337027) (lf 2072701) (lf 16644186232)) (node (lf 3288703013) (lf 16040714443) (lf 3424537) (lf 128656283091016))) (node (node (lf 1433759) (lf 8120639543) (lf 1144036915530088654) (lf 3285391)) (node (lf 1286173) (lf 8523341871) (lf 15906726061) (lf 196615)) (node (lf 56628540137507) (lf 4899528773) (lf 140754603065566) (lf 16912449560)) (node (lf 15906349229) (lf 1761475) (lf 3260721) (lf 139652339056726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652607492186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 5704818709) (lf 3391797)) (node (lf 270353) (lf 8120639541) (lf 193520355377184) (lf 3424627)) (node (lf 270365) (lf 69823216672815) (lf 1135037413930401964) (lf 12080701492)) (node (lf 127005338443943) (lf 972891882211819656) (lf 17249067261) (lf 109962437656616))) (node (node (lf 1122437) (lf 3288719401) (lf 136903762026697) (lf 3375425)) (node (lf 1269907) (lf 1531963) (lf 7449927751) (lf 3441021)) (node (lf 6375596059) (lf 1441185969646010400) (lf 17114718383) (lf 16912449543)) (node (lf 97318121824421) (lf 5167996997) (lf 3383707) (lf 128654940913716))) (node (node (lf 900799099506311300) (lf 29140480991253) (lf 1024085) (lf 3211601)) (node (lf 47832447000599) (lf 8389107771) (lf 598057) (lf 11274616837)) (node (lf 270361) (lf 4899512387) (lf 140753461969072) (lf 14227767313)) (node (lf 10994736874783114616866) (lf 7449747535) (lf 3424531) (lf 117660227125306))) (node (node (lf 647185) (lf 104465954168998) (lf 52232909938719) (lf 3490145)) (node (lf 50031738724379) (lf 139100905971885) (lf 129758144315562) (lf 15435874309)) (node (lf 3020234789) (lf 56630687948871) (lf 17181941948) (lf 11274616856)) (node (lf 7315365933) (lf 1712209) (lf 3277083) (lf 119860995244116)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 118761551593620) (lf 3359031)) (node (lf 1319057) (lf 3825541145) (lf 811043) (lf 3252619)) (node (lf 10537361557) (lf 140200551866551) (lf 69826438324271) (lf 13422878792)) (node (lf 127005875298467) (lf 58829979639883) (lf 3162371) (lf 126455112319016))) (node (node (lf 73735) (lf 797232803100295312) (lf 1794139) (lf 3522881)) (node (lf 29139004497941) (lf 11584834534455804051498) (lf 15973802150) (lf 3408255)) (node (lf 12819112095) (lf 1597507) (lf 140203773485263) (lf 196625)) (node (lf 828759099802173604) (lf 630853) (lf 3326217) (lf 102266795671606))) (node (node (lf 9887797121271134814212) (lf 11363464594523139899412) (lf 8389304349) (lf 3424597)) (node (lf 84023517438318590189256710) (lf 68723570860077) (lf 61030211084331) (lf 12214255621)) (node (lf 2886000675) (lf 97926090784102505085681668) (lf 2039929) (lf 14630469649)) (node (lf 129205167022243) (lf 7449862223) (lf 3277077) (lf 136351925076026))) (node (node (lf 9961593105864873607174) (lf 1515577) (lf 69825364418591) (lf 3424613)) (node (lf 10404368998033204142098) (lf 4228341815) (lf 7315742797) (lf 16643981317)) (node (lf 99517145063587) (lf 127008023060679) (lf 210015244632158) (lf 13422362648)) (node (lf 12684992683) (lf 14027432137) (lf 3457321) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 188022327394326) (lf 3522871)) (node (lf 1812111379) (lf 101717107974313) (lf 7181459523) (lf 3449251)) (node (lf 846764701413228692) (lf 140200551833759) (lf 16040943847) (lf 14630469639)) (node (lf 1384489) (lf 129207314784459) (lf 3227907) (lf 139649252048936))) (node (node (lf 1122439) (lf 3557187603) (lf 745557) (lf 3178821)) (node (lf 83418980840616371454885892) (lf 105016045559963) (lf 991335) (lf 3539327)) (node (lf 12819095703) (lf 6644359235) (lf 17248936173) (lf 12080021521)) (node (lf 828759099802157192) (lf 15906480331) (lf 3260685) (lf 119858981978166))) (node (node (lf 1417349) (lf 103366442524820) (lf 8523604059) (lf 3424599)) (node (lf 963857191810515078) (lf 8389107757) (lf 13355938164705535475754) (lf 13422362629)) (node (lf 11208532131) (lf 954875284410613892) (lf 17181909176) (lf 15704342545)) (node (lf 3288703019) (lf 14966989007) (lf 3277079) (lf 117661166649416))) (node (node (lf 1302663) (lf 66524279136309) (lf 140202699612319) (lf 3391851)) (node (lf 120409073868947) (lf 4228309039) (lf 8389500973) (lf 17046683653)) (node (lf 30239321546787) (lf 7896134315035445444742) (lf 1720444884026638398) (lf 15435874328)) (node (lf 15906250925) (lf 1745091) (lf 3309867) (lf 128657222615126)))) (node (node (node (lf 73733) (lf 12819226791) (lf 14967038103) (lf 3522875)) (node (lf 10134659219) (lf 101717040857256) (lf 892965) (lf 3219847)) (node (lf 4228128799) (lf 1144019321196232862) (lf 17114718439) (lf 15704342535)) (node (lf 26940786647049) (lf 1053955576194228418) (lf 3449251) (lf 116560312827956))) (node (node (lf 1122313) (lf 3959840803) (lf 8389353557) (lf 3195211)) (node (lf 954848892909928580) (lf 104466155389082) (lf 8121016361) (lf 1089553)) (node (lf 2214846489) (lf 13624729795) (lf 140753462198480) (lf 12482723857)) (node (lf 58827831877675) (lf 1062963875027697860) (lf 3211535) (lf 138550679928886))) (node (node (lf 1679533) (lf 11437260579666835947558) (lf 8523604047) (lf 3178845)) (node (lf 10330428896601853558792) (lf 103916399665309) (lf 131407546245291) (lf 14362001413)) (node (lf 1351717) (lf 47834058006599) (lf 8389500989) (lf 16912449553)) (node (lf 4094042157) (lf 14966972615) (lf 3490073) (lf 136352864600136))) (node (node (lf 1695903) (lf 66524279136297) (lf 1004422578034032798) (lf 3309935)) (node (lf 2214830107) (lf 8523341855) (lf 139104127639757) (lf 1105944)) (node (lf 56628540203047) (lf 4899512329) (lf 140754603065534) (lf 17046683672)) (node (lf 1433647) (lf 1761427) (lf 3309873) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207613e82870f31 0x12c240fc2910f05 0x12c2410c36f0312 0xffc00d4823830a) (w 0x16fc037482587fa 0x164c34f85be904f 0x5fc414c00700de 0xb542b0417d82fa)) (q (w 0x140427f80609057 0x14062c2857e89ff 0x182416c5850af9 0x1ab4307482f8a0a) (w 0x163c34e85b09063 0x20d60038833809e 0x16ca2c7c58f000d 0x16fc2cac04f0b2a))) (q (q (w 0x20de2c385648b67 0x13a40fe83b700c1 0x5ac41941fd89c6 0x169c3254833800e) (w 0x1674303824a9073 0x11dc23a80829077 0x20fe27c84e0907b 0xf92420c0c704c1)) (q (w 0x161c2bf43e586b2 0x21162c3857c9087 0x211e189847b0b05 0x32e06580c902f9) (w 0x15f20bec6a50d25 0x212e2c388498a4a 0x20a426c5870b01 0x15f2427c3130622)))) (q (q (q (w 0x88c04148518b12 0x1a84356867490a7 0x122c27684d48ceb 0x215e28b84e890ab) (w 0x214a42cc1cf09d1 0x8040e2485387c2 0x8cc166824890b7 0x179c33e85f490bb)) (q (w 0x217e1b784b08beb 0x181a430c29904d5 0x147c2a3417d82fa 0x118c1b3841290c7) (w 0x18ee347863a88c7 0x1a5c35848658b82 0x932434c65710cf 0x1862435c0230042))) (q (q (w 0x21b615786198b4e 0x1a44437c6ad0d55 0x21ce14e855a90e3 0x194243ac6a50c99) (w 0xa5c13546518b46 0x21e6438855090ef 0x183243dc6930aa1 0x1a442a8460d8b4a)) (q (w 0x21fe22b857290fb 0x1552440c8310c09 0x108c2aa4883884a 0x221e14c855a910b) (w 0x15fa444c6a50d45 0x1ab4341488b8a3e 0x17ba446c54d0c0a 0xa6413445a18b42))))) (q (q (q (q (w 0x223e14c85568bdf 0x224601280210811 0x15ca449c2e10575 0x15ba44ac5a70d56) (w 0x15ca44bc413079a 0x1812438c55110e2 0x109c2ad4899912a 0x178e34f85e29137)) (q (w 0x16fe03780ef0b7e 0x15c244ec2c10acd 0x18aa44fc573079e 0x1a52450c6950d2e) (w 0x1ab431346958b3e 0x15c2452c60f1147 0x19a42ef486790ce 0x19b2454c699114f))) (q (q (w 0x1a94303466d8d4a 0xf1e1e3856e8c0f 0x18a2455c45f090e 0x20e435548ad8c0e) (w 0x22c61378556915f 0x176a459c21f0105 0x38c12888b58c0e 0x22de0118021003e)) (q (w 0x21da45cc86f0cc5 0xdbc25648778312 0x11e4299857c9177 0x22fe22d8572917b) (w 0x12ba460c30f0575 0x162c37948c38312 0x20be281882e918b 0x2312463c29b0ab5)))) (q (q (q (w 0x14442b748c985aa 0x15bc28485468a23 0x23360a380e29197 0x2312467c3f30dbd) (w 0x233e46786db088e 0x234616085670de5 0x1022467c8cf0aa9 0x176c469c59d0c9a)) (q (w 0x8400f814701c6 0x233c21186db004a 0x60c41248cf8dbe 0x1b3c36586c710c2) (w 0x7413d8285051e 0x1b7c06088cf0d72 0x1b2c46488b68d73 0x20960a386cf110e))) (q (q (w 0xc3c37982c70da5 0xc9c45f86f70b0a 0x169c355826905da 0x17742cf862b0bb2) (w 0x51c00f802101c6 0x209636788250aa6 0x22dc46882d5116d 0x20940a3888f0d96)) (q (w 0x1ae406386cf0182 0x223e137855a904b 0x1b5a464c2850d95 0x111c36d84270972) (w 0x1b1c0c486e7118a 0x23244478861051e 0x223e16682b08daf 0x30441286d71161)))))) (q (q (q (q (q (w 0x1ae635c80c70d9e 0x1a642d185df1199 0x168e010801f0aa2 0x168a1e2c3c5078d) (w 0xf1e35c86ef0526 0x194a2d1c8af0add 0x1a5c32b45df8d5a 0x1b3e43484128d73)) (q (w 0xd8436bc45b117e 0x22be17d8572904b 0x1aac45f48c588b6 0x146442848c98b4e) (w 0x234643786a0919f 0x23562d386530825 0x15c246bc3c70d85 0xc0445f48d985f6))) (q (q (w 0xbbc0ba825e91b7 0x147c25748dd895e 0x23861ac84b491bf 0x1542471c5210959) (w 0xa1c2a848e584fa 0x23a61b684ac91cf 0x23ae29283ed0a8d 0x23b61ee83d30a8d)) (q (w 0x23be25c84bb0f0d 0x23bc3ed84c70f1d 0x1ff421187f091df 0xa2402080e291e3) (w 0x23d626386d891e7 0x152247bc4c70e89 0x14402980930a0e 0x23ee291854691f3)))) (q (q (q (w 0x12ba1bac37511c5 0x6d2471c523031a 0x145c40848fd8312 0x23fe244848b1016) (w 0x19fa31ec69d0c79 0x1bc28a85c50cc2 0x240e058824a9203 0x104a482c09111f1)) (q (w 0x16442c7490786c2 0xd641a283828b1f 0xae22c8c4130812 0x130c3a2490985da) (w 0x6d40c4873c9217 0x243e1468550921b 0x9b22d8c5b1009d 0x161c43149118312))) (q (q (w 0x922489c0930122 0xa1c48ac2330586 0x246625b8754922f 0x102248dc2c3064d) (w 0x1d24398891d8162 0x1d1414e84270e72 0x12e425081b70eba 0x57c048808d096e)) (q (w 0x2be057824a923f 0x136c26b83ab0725 0x247e326891e8757 0xcb2490c23104c1) (w 0x150a0f1c1e303ba 0x14428f89130a0e 0x244e049809100a6 0x1ba491c359082d))))) (q (q (q (q (w 0x51c19645b38b66 0x164e34f8592924b 0x151c28385630571 0x8e428487410a86) (w 0xc8417d825f0ae2 0x1a442d3860f0d56 0x1c402980510aa2 0x1cf4049809100e6)) (q (w 0x6dc489876504de 0x5d40c2818903a6 0x23403980510362 0x247c3aa815f0122) (w 0x97c43386128ac7 0x151c3b2850905f6 0x219e04980911226 0x108c3a2834b0e91))) (q (q (w 0x8c44334927884a 0x154c14e873d0e72 0x6dc0ba818904de 0x1d542b1875d0362) (w 0x57c048808d123e 0x219e11c854c8ac7 0x15822a4c58b0a91 0xb843b0891f89da)) (q (w 0x96c16088670e82 0x1d6424584090152 0x131c3a284270e92 0x962494c2990e7a) (w 0x1762495c4090152 0x155a496c60f0d5a 0x109c47b492f8b16 0x23da495c92b0e92)))) (q (q (q (w 0x24a44954931884a 0x1a14326815f0942 0x1cd40b487390d46 0x13143ae44a18ac6) (w 0x158c39a84a10c9b 0x31c17782608943 0x24a613785508ac7 0x2342628735036e)) (q (w 0x1674349815f0122 0xa6c0db492b8942 0x6da499c091011a 0x98249ac091011a) (w 0x31c39849378472 0x102441c86829273 0x249c3a480b10a9a 0x98c063874d0846))) (q (q (w 0x1cf439881750462 0x5a439a829b0362 0x57c2458091011a 0x24c439a483984de) (w 0x1d7441c8739053a 0x12842ce86111256 0xb8447c49278eb2 0x51c06e48f98122)) (q (w 0x2a447c825a9263 0x249c3a680c71262 0x154c13785db02be 0x1ce439882990e7a) (w 0x12842ce86111072 0x23e6495875d0eb2 0xbbc11c819b04bd 0x1cd439e88f90e82))))))) (q (q (q (q (q (q (w 0x20e439c829d0532 0x1674308875904de 0x66e495875d0942 0x51c020828f01c5) (w 0x20e621287450e62 0xa3c071819f0645 0x1cf413482ed028e 0xa3c49880c1018e)) (q (w 0xb0441c874d0e62 0x1ce412c82550152 0x66c49a873502d2 0x176c314892b0eba) (w 0x66e0af84a10b3a 0x18ba0cfc45b0add 0x1adc19383238b4a 0x13b42a487608943))) (q (q (w 0x1526049809109d6 0x12c22cec2930aa1 0x63c25a45a5831e 0x9bc140890c8c5f) (w 0x121a41cc091011a 0xa742ab413f827e 0x2436160856891f3 0x1cf40c4829b04d5)) (q (w 0x194c20a80c1018e 0x624462873c924f 0x24ae048808d036a 0x1ac4495826f1199) (w 0xdfc20986570b3e 0x176433584a306fa 0x116c2a489270b4e 0x1d5439a89130eca)))) (q (q (q (w 0x1cc424584b9098e 0xdf63a287590336 0x167c32586570b21 0x23435586b10b4e) (w 0x162c465437f8126 0x24c04884470ec2 0x1d243b2845b06fe 0x18121bec37d084e)) (q (w 0x8c412684150bbe 0xa7439e8739018e 0x9bc25d87350536 0x162448985570eaa) (w 0xdfe1be87310336 0x244046829b11f9 0x93444082608a93 0x1cf439c80c70462))) (q (q (w 0x12ec39a829b053a 0x16043aa826f05da 0x114c2c489130aae 0x1cc40cd837d06fe) (w 0xdf628485428337 0x24428c84f90a89 0x31c20a437f8126 0x167e2ef86908b23)) (q (w 0x1ce22d3c1690499 0xa740cd87310162 0x12ec2ab873506fe 0x1a94342437f8b0a) (w 0x19a430a464b8caa 0x1a5c30946158cb2 0x93232bc6b10c27 0x10941c3466b8162))))) (q (q (q (q (w 0xdbe049808d06de 0x151a355c86500dd 0x219604980910b16 0x15fa440c4b70eb9) (w 0x8c412448cb85da 0x24ae0b48248924f 0x198a49ac4c50e69 0x146448246638bbe)) (q (w 0x241604980910a8e 0x150a49cc93904c1 0x19d426b493b89d6 0x199e33486668ceb) (w 0xa5614a88390e69 0x1cd241cc4b90ea9 0x1704037493d898e 0x984065825e8b83))) (q (q (w 0xbec30a82608197 0x24fe063827b0b22 0x12ba4a0c2f50ae1 0x145c3ac4943830a) (w 0x24427584ed0a86 0x13e43ac49458126 0x244284850b0a8a 0xd441bc45458126)) (q (w 0x1bec03a83870712 0x1d721a8c093011a 0x147c2be49479232 0x185a4a5c5871293) (w 0x1a5c2ee46178c62 0x25362c285548bbb 0x10944a7c4b90e89 0x19a435a856e92a3)))) (q (q (q (w 0x1a5c33749538cb2 0x25562c585548cdf 0x193a4abc5290af9 0x145c256464f8d2e) (w 0x256e187826c92b3 0x175a4aec2330491 0x1bc06685c30cfa 0x161c2c4881692bf)) (q (w 0x1534325841292c3 0xa408a882e92c7 0x200c21387d892cb 0x25a625c87fe92cf) (w 0x15324b5c29b11dd 0x16f24b6c7c30466 0x7042d945bd8d3a 0x5ac1c7838d12df))) (q (q (w 0x19ec25184d509ae 0x153434486810ce2 0x1f3c04182330232 0x1c8c37788111006) (w 0x102c2aa87250eb6 0xb441780fd05ca 0x13ac4b08527068a 0x142428c8525106e)) (q (w 0xe340df896e8817 0x195426a84d708c6 0x1a1434086a50cf6 0x8cc231c54d0d12) (w 0x46407e82e50f9e 0x20444018083105e 0x1bc43ad87230dde 0x1ec2338c4eb0e4a)))))) (q (q (q (q (q (w 0x1dbc14d84550b22 0x1a9432a84b911de 0x12e44b6467b8d0a 0x12e44b3467b8cf6) (w 0x109c41782e50cf6 0x19ec25c86d88cf7 0x19c63388557084e 0x192e433864b0b21)) (q (w 0x1f2c325896b0f71 0x20bc3bb82e508aa 0x1ba43ff8557084e 0x102c20786711016) (w 0x20dc4b289610a4e 0x142428f85190a4a 0x122424588088817 0x19c41fa840a8ce3))) (q (q (w 0xe7a205c51f0a32 0x20f41a1c4350686 0xe7c23187e6873f 0xb9408887c50466) (w 0x13ac281882f01fa 0x1fa404188370232 0x1b743a387110db6 0x142420587eb0e26)) (q (w 0x146433885270a4a 0x12e43ea440b8a3e 0x1fb43f48555084a 0x1f5a231c51f0fca) (w 0x20a33dc4270972 0xfcc3fc46898e4a 0x1554211867a907b 0x25842058463107a)))) (q (q (q (w 0x20f42aa84230fea 0x258428f840b08c6 0xe7c21b87d88817 0x1b64387882f0222) (w 0x140c29385250a32 0x16021cfc4b9106e 0x20c18b846388f6 0x118a33dc70d0f5e)) (q (w 0x1552231c083109e 0x162428f875512a2 0x162404880930a8e 0x8cc11887ae907b) (w 0x38c45a824a909f 0x1bfc02081470162 0x8cc38787030e26 0x97418a867b0106))) (q (q (w 0x19ee1378245053e 0x15042a3850307e1 0x19ec14d8319042e 0x155c2aa8423084a) (w 0x15f42bf847908f6 0x19ee160883d0b12 0x147c1cf84370ffd 0xfec2a7855d0816)) (q (w 0x20f433d8555084a 0x16242aa439f8b12 0x252c20e84ac8817 0x162444188ef0a3e) (w 0x12e4387467b929a 0x11e442548678e3a 0x16241cf8566916b 0x118e4338462873f))))) (q (q (q (q (w 0x219e29383110afd 0x220c41e839f08c6 0x22ca1cfc8b50b12 0x107425984638076) (w 0x252c2aa857f08f6 0x22d441e85890a3e 0x10dc3cf439f873e 0x155c14e883d8f46)) (q (w 0xfcc1fd839f0cf6 0x1a142a6439f8b12 0x8e4177825e8cf7 0xfc2459c2790d0b) (w 0xb1c3e643bb8776 0x95408a80be916b 0x4ec18f411584b2 0x121c1e18412929b))) (q (q (w 0xc3442943c388b2 0xf541f0854292a3 0x11bc2b9496186ee 0xc9c451865292cb) (w 0x228e13d81470b22 0xc6e18e807d0635 0xac218ec18f04d9 0x99a4b5c2390602)) (q (w 0x4440fe496d8312 0x1fa20fec2bf0572 0x22a4070496f896e 0x25c62ec80e09153) (w 0x15ba4b9c1cf0571 0x1a8c2b049758a16 0x31c3b846a38d4a 0x25e60ad82b892ef)))) (q (q (q (w 0x1a31cc68f0c71 0x10ec3f345938b26 0x25f6232841292f7 0x16e602786610b71) (w 0xc244bfc4610ae5 0x84c108825e9303 0x16f62de806e8423 0x260e27d84fd00c1)) (q (w 0x1a4a4c2c1350575 0x130c3ea46a38d46 0x19de3528676930f 0x924304c6970c11) (w 0x262e43c819e9313 0x15424c6c6950aa1 0x22e424346a38d46 0x263e13a88409173))) (q (q (w 0x26461f183d70a8d 0xbaa4c9c39909c1 0xa14193499580be 0x248c2594997828e) (w 0x183c329826502ea 0x31c2a886910d5a 0x5c601581708c1f 0xd520b9c02b02e5)) (q (w 0xb41ab4355805a 0x65601d819486af 0x3620c9c03b0325 0xe406b40d98072) (w 0x194e01e885281af 0x11a429c1d710b5 0x23c0a44047806e 0x11601b8044811f)))))))) (q (q (q (q (q (q (q (w 0x2fa0a4c091045d 0x24c1f840bf8052 0xdde01e8376845f 0xeea1bcc03d06f1) (w 0x7c02143bb8126 0xfae04583ea8087 0xd3a05cc0210171 0xd41b4434f804a)) (q (w 0x606019818086d3 0x342066c0310199 0x8c0b640d18062 0x2de01080b682db) (w 0x8aa05ac0210169 0xc4067422b8112 0xfc601e8950819f 0x25821a8c42706a1))) (q (q (w 0xa04307485b807a 0x165e2cb80068c1f 0x1a2ccc599000d 0x16dc02740078b36) (w 0x16d62da804e8b37 0x1ba027c5bb009d 0x171403745b78b86 0x2762e3809c80df)) (q (w 0x7a20aac5e902a9 0x180412141e98bf2 0x90e30182428b77 0xce22e1c6350671) (w 0x190c1e843398c66 0x1716341854c87a3 0x15322e3c6870a99 0x1a342a645e98d16)))) (q (q (q (w 0x7a634081e88a9b 0x17822fcc6690cb1 0x18c430f45e18c62 0x55635681548c03) (w 0x186a2e2c6ad0b89 0x1a9432e46038d4a 0xce635283388c37 0x27230fc6a50cf5)) (q (w 0x1a5c2e1409d8d2e 0x171e34b85c68b87 0x172a2f8c69d0be1 0x1a7c31f45cb8d3e) (w 0x16b634785ac8c63 0x17522e6c68f0b99 0x1a3c2f545d58d1e 0x165e34785968bd7))) (q (q (w 0x17f22ddc68f0b75 0x19f42cc45fd8cfa 0x166e33e859a8b33 0x17422dbc67d0b6d) (w 0x198403745d18cc2 0x16be31285ae80df 0x13a003c625000d 0xe400d404f8c4a)) (q (w 0x1ee03d801a8073 0x6a01bc0370035 0xf400d403b8076 0x1de03b801a807b) (w 0x6a03cc0790035 0x1c6400d46258df6 0x18d6386801a8c67 0x6a31fc7030035))))) (q (q (q (q (w 0x1bfc00d46438e3a 0x1976383801a8cb3 0x6a330c70f0035 0x1cb400d46698e42) (w 0x19f6392801a8cf7 0x6a340c7290035 0x1c4c00d46838e12 0x6e38a801a8d0f)) (q (w 0x20a007c00f0105 0x4c04140118022 0x20e35e80828027 0x10e042802f0085) (w 0x112023c027008d 0x9c01b4045804e 0x18963608624806f 0x18ca041c6c10105))) (q (q (w 0x1b5431a46338dca 0x18fe364863e8c6b 0x1962321c6e90c85 0x1b3432e46598d8a) (w 0x198636c86608cbb 0x19ea334c6ed0cd1 0x1bc433e467b8df2 0x1a0637a86808cfb)) (q (w 0x1a1a341c6d10d05 0x1b8400d46878dba 0x51c147832c8037 0x13840f884e88d17) (w 0x8cc141892a83e3 0x95c0fc81708d1b 0x1a5e05d868f84b2 0x12d234ec16910b9)))) (q (q (q (w 0x1a5a34fc03d0076 0x10ec3194697802a 0x1ab60f584e28d4b 0x1af63ba80c70f6d) (w 0x1b0614782790ed5 0x1b043c1827b0ecd 0x1b6609c80d68dab 0x11f6240807f08f9)) (q (w 0x1206015802904b1 0x15ca372c07d0905 0x22bc3d746ed8602 0x1bd6163891e8de3) (w 0x1bc437dc2f50ae5 0x13a40f881d08de3 0x138237fc08107b6 0x260c27147039306))) (q (q (w 0x63425a4707839e 0x874110815c8e13 0x1c3e26287968e1b 0x3ea389c43b100d) (w 0x9fc3b34715826a 0x106213fc81f0502 0x12dc3fa4719818e 0x7f60e781fc8e3b)) (q (w 0x200a390c2c70649 0x8e412f47258876 0x1ff422a88068e53 0x115c22d87f28e5b) (w 0xb0c346472d8e5a 0xa4414387808d1b 0x21762f188268f07 0x1a32491c4c50f09)))))) (q (q (q (q (q (w 0x20d244cc2f51132 0x1c3c40c492b8592 0x169e05885a692a3 0x25863d184550f41) (w 0x1e2a4ccc4c50f19 0x13143c0499b898a 0x267e25d880a933b 0xb242c784450b61)) (q (w 0x123424780b3015a 0x181c30f824d12ba 0x22643c649a18466 0x1a324d1c72d100e) (w 0x183434649a58c0e 0x187c35749a78a9a 0x268a4d5c6ed1353 0x22643c449a3886e))) (q (q (w 0x20f439689a30fe2 0x7a627881e89347 0x3b24d6c5970bc9 0x10dc3e449af90ba) (w 0x16044d189b18f8a 0x268414487749347 0x1e8c2b981690d5e 0x1b8c38b874f0f1a)) (q (w 0x26ce3968437100e 0x1fc43c488990f3d 0x200a4d9c72d1366 0x8cc30f49b5898a) (w 0x26e64cd87f8936f 0x20024d9c9b31361 0x122424587ff0a52 0x2014119882d134e)))) (q (q (q (w 0x26ee21b878d0f46 0x122c3f485290fd5 0x20b44d389bd8912 0x1e243cf87ef0466) (w 0x13143c749bb9376 0x15444d08692937f 0x1e3440181690516 0x10dc37187170e9e)) (q (w 0x1e0426287a89343 0x15f24d0c9a11383 0x1544349861f137a 0x1e7c3f682330516) (w 0x26864dd89a10f12 0x4c00780110c65 0x26844d847518ea2 0x26864d182ed1366))) (q (q (w 0x268e0458087090d 0x15bc1e686ab06d1 0x1552181c0350606 0xc0c3f186ab884e) (w 0x1abc2468489098e 0x104c33289a30252 0xc0e4d28655082a 0x269a332c5cd0b69)) (q (w 0x332181c2330606 0xa2407485930ba6 0x2574158809504e6 0x235c2b382c1049e) (w 0x180c2098415006a 0x1ac435786090d72 0x12340b48233117e 0x13e42b24273891e))))) (q (q (q (q (w 0x122c13988150ba7 0x30c495895c84e7 0x1df420a892b8512 0x22fc35886090d72) (w 0x1c9c3af86f31036 0x5a4246848f04e6 0x8cc4d38439087a 0x265c3b342738606)) (q (w 0x22fc181c6b70646 0x26963cb82f50586 0x3ac41a427384e6 0x26c62e987a6934f) (w 0x4342d849b38916 0xb1411385bd075a 0x121c1e183270656 0x9bc3b480c5028e))) (q (q (w 0x8e4060879904d2 0x171c3338323082a 0x1ac435a86b70d72 0x1eac4d982f5117e) (w 0x1e0436587050e6e 0x71a139c2730f5a 0x89c11485970be6 0xac4157832501d6)) (q (w 0x181430386190c52 0x1cac34682830586 0x8cc17688990dee 0x2694245848f091a) (w 0x15cc34687968be7 0x171430f86050d5e 0x17ce17682330be6 0xb1411481bf03d1)))) (q (q (q (w 0x1aac3ce416782ce 0x59c4d841e986ba 0x1cdc21e84390b6a 0x1b2c38281e90b2e) (w 0x171c209823f0482 0x26cc35886b30d72 0x17cc3d68781117e 0x24ac3be41e985da)) (q (w 0x1234247843d0872 0x182435c85c7082a 0x8cc0b488bf0d62 0x1d7c37987951036) (w 0xbb40f487ab0e4e 0x22643d141e984e6 0x7a60f488070f1a 0x1ff43c588990f41))) (q (q (w 0x1a420f4c72d03d2 0x1e0c2a882f51192 0x239a139c8990f26 0x1e5c2f9c68d02fa) (w 0x270439682731032 0xa9c4d081e91372 0xf841bb41e988fa 0x187c357856e84e7)) (q (w 0x1792365c4910a16 0x1c1607780b50b9a 0xc9c07f80970236 0x232612582b1132e) (w 0x265c495c3230d6d 0x235434849a1917e 0xb240b2824891ab 0xb2624b861e82cb))))))) (q (q (q (q (q (q (w 0x26963a9871b0b65 0x15ca4d8c3f303d1 0xc0e17a82c30606 0x26ce3c684370f11) (w 0x155421284c70fb1 0x22624dcc89908ae 0x26e64dc880308ae 0x5924ddc4c51365)) (q (w 0x11142ca41658466 0x26ec4dc49bd8892 0x7a64d881e91366 0x7a440384370fe1) (w 0x180435b41e99362 0x26e632283ea8c03 0x7a64d881e91079 0x1f92382c0970e09))) (q (q (w 0x20f644c845b07f6 0x17024d8c2890ee1 0x3fc11380b50b9a 0xc944cb8327012e) (w 0x16fa07fc24b0562 0x20f43c445bf841a 0xfd43f8483d87ea 0x232241ec83d1377)) (q (w 0x182411982f50586 0xc8c35786030d62 0x20f40f448c98d6e 0x1ac43c1898c907b) (w 0xbd416180fe9387 0x13143c440ff8466 0x180c19180fe938b 0x3fe349869b0c0e)))) (q (q (q (w 0x271e3ca84c5102d 0xea28ac67f0a29 0x21724e4c013001e 0xc9404b80ef0402) (w 0xb0c15882af0496 0x1ac4304823305ea 0x1adc19186af0c06 0x272e059824a90bb)) (q (w 0x8aa4e6c2330596 0x25c07785e70bfa 0xac4125806d139f 0xbd4161885d064a) (w 0xc8c35786030466 0x1ac430489cd0d6e 0x27460a0832690bb 0x5ac42e49d38586))) (q (q (w 0x1ccc217895d13a6 0x182416182f50e02 0x217635b83230d62 0x116c4eac3fb0f15) (w 0x22b412549d78606 0x275a4ecc0b1132e 0x182448a49db82d2 0x276c4a086b1122b)) (q (w 0x3bc2fa81c693b7 0x245435886fa8beb 0xc9a4eec9d702d2 0x18ac2b382c1090a) (w 0x5a44ee856d122a 0x245645889d713b6 0xac415780ad0b7d 0x181c30189cd0496))))) (q (q (q (q (w 0x15cc349846108be 0xb0c42e85510ae2 0x1ccc380879305ea 0x24540b48233085e) (w 0x1a6c2a8877a90bb 0x245442e895d0c1a 0x8cc17a82c313b2 0x275e4de882690bb)) (q (w 0x20424edc20d0b65 0xa243bd49dd8916 0x217448a828b13bf 0x1e1e261878693c3) (w 0x27843c9828d0ecd 0x1f8a42ec91510ba 0x182c45388f31106 0x1dfc05881470496))) (q (q (w 0x16c2479c2330586 0x11142de89158452 0x18a41e1868b0892 0x182c30385df0cce) (w 0xbcc0a3824b0c0a 0x1dfc05882c305e2 0x1bdc11988f30ffa 0x131440c87630e56)) (q (w 0xbbc3e0472b8f2e 0x278616189d891e7 0xa0c119872b0efe 0x20f40f4885d0f2e) (w 0x1cae0ad81d083d3 0x1df414482f513c1 0x20f40f487951036 0x116c20a41e98466)))) (q (q (q (w 0xc9c0a38768907b 0x22fc35b8323113a 0x131c3ce88830f42 0x220e24587a690bb) (w 0x1ea417a88b110b9 0x1eb43d58781133a 0x182434e41e983d2 0x144244ec6a710bb)) (q (w 0x225a458c46d0d9e 0x21b4302446d88da 0x1872436c16503b6 0xb3410682af10ba) (w 0x217435848978466 0x267622381e890bb 0x25c4f1c5e701dd 0x8cc0b2824b0b36))) (q (q (w 0x279e04c841493cb 0x37a4f4c4c50eb5 0x37e010801f078e 0x1dca268c4d1038d) (w 0x142c40549eb8846 0x27be04a841493db 0x21b2332c6650169 0x2794158486d8466)) (q (w 0x1ac435786090c06 0x165441388970ae2 0xb342b0844b10da 0x225e22f84610466) (w 0x15c44f8c0ab0b7d 0x21bc12582b1055e 0x1a9c35086090c32 0x118411982cd112e)))))) (q (q (q (q (q (w 0x1dc422689f388be 0x1b6c217885d0ae6 0x105242ec7110e8e 0x27d64f380ef0246) (w 0x1b0a42ec9b110b9 0x1041f548b7916e 0x46c05a848701c2 0x191c2e6806b0246)) (q (w 0x177430e406b93ca 0x3bc37e82b101c2 0x4018802f0bce 0x113411988970b36) (w 0xb342b0886d0896 0x1d2a000c48508c2 0xb3445b800107e6 0x16d2000c48508b6))) (q (q (w 0x25c4d1859500d6 0x199c435824b0562 0x1ad42ee86090c06 0x42b986b10d5e) (w 0xb342b0844b10da 0x2274000c44d0466 0x1562035c85d085e 0x21ae22d877b13d6)) (q (w 0x2d2436c0110cf9 0x5a4127889d812e 0x1bbc3ad85b50b9a 0x166c2f389f4916f) (w 0x15644f589a30d86 0x158422581db116e 0x10bc11982cd089a 0x199c15882af1112)))) (q (q (q (w 0x1ad430486b90c06 0x21ac2b986b10d5e 0x1ac137828b0512 0x1ae11982cd10ba) (w 0xabc2b881e513b5 0x181c301886f12ba 0xa2e11986930d22 0xa2c2a888850f25)) (q (w 0x1ccc16685610896 0x118422687010d8e 0xa2e22d878b08be 0xabc2b880970b7d) (w 0x1864437824b0562 0xa2c35386a10c12 0x8cc166846108be 0xa2e22687010e66))) (q (q (w 0x3bc48f8069038d 0x16e42cd85f70bce 0x7640a680970896 0x257412582b1055e) (w 0x1abc30488890c06 0x113414585730d62 0x1b1c3998233059a 0xa2e008863e83b3)) (q (w 0x7642acc2850ecd 0x7a417a806b0f12 0x3ba035c99d085e 0x116441341d98bc6) (w 0x1ac4dd46c7825a 0x264077406b933a 0x225c2b940998246 0x1814306886f0d52))))) (q (q (q (q (w 0x1b8c38b874f0d3a 0x7a417a844d0876 0x10ec3c6412380d6 0x1ac0f481230d3b) (w 0x1c06223897a8247 0x7a434e82830245 0x7a4035871300d6 0x48e394879880d7)) (q (w 0x3c00980110cb9 0x51c193469d8e72 0x1582435c2c710bb 0x1ac4e0489789ee) (w 0x25ee17a886a916f 0x1bec22d88850f41 0x1eb4223879f116e 0x25ea4cec06b03d2))) (q (q (w 0xc8c3b4855704de 0x15840ed82ae9363 0x26c435b49bb859e 0x7a43d688b7133a) (w 0x6e4271406b80d6 0x22de11989e083d3 0x2ba4cec28905ea 0x243a057c2330596)) (q (w 0x1d1c38887ed01fe 0x1dea07fc289133a 0xec42ca42cb8be6 0x118407f82ca933b) (w 0x1bec22d89d508be 0x1e342f9880281ff 0x199c4d142cb88ae 0xb2c37d45f38d32)))) (q (q (q (w 0x49c2df40ff81fe 0x92c15882af015a 0x13143b342cb8466 0x26c616182b08b7f) (w 0x3fc26283f50f19 0x180c31449d588ae 0x8cc16189970562 0x27541fa880293b7)) (q (w 0x154207fc0ff08ae 0xeb424345f38be6 0x3fe07f86fa875b 0x12b24eac4c50f29) (w 0x243c2df49e586e6 0x23222dfc6b10d2a 0x27de3c989f58506 0x3fc2df8405085e))) (q (q (w 0x2d42e885fe8b7f 0x39c07582010456 0xabc192824b03ba 0xbd416189170562) (w 0x1ac430482330f06 0x1adc19186af0c06 0x243c20284c50f1a 0x3fc35886950b7e)) (q (w 0x174616189968b7f 0x22643c9478385ea 0x16fc4fb48998b7e 0x3fc202889908ae) (w 0x1ac430485a68b7f 0x1e4c3f682330ef6 0x277c07f85bf1386 0x3fe07f89c30f26))))))))) (q (q (q (q (q (q (q (q (w 0x1fb22d3c4c307d5 0x173405a45bf888e 0x1ac2c580fe9133 0x92c4f882ae9387) (w 0x18a43048603015e 0xb0c3c189db0c56 0x1c9c21782330512 0x118444f85710ebe)) (q (w 0x270c4fa877d0ae6 0x2be202842f05ea 0x63c1fb83f90075 0xb240e349db895e) (w 0x2d42e485f10b1e 0x58407380eb044e 0xabc1588783064a 0xc8c4ae824b02ca))) (q (q (w 0x1abc35b86090c06 0xb0c14185730d62 0x1bcc402845705ea 0x101405789c30e4e) (w 0x22dc3be40af8466 0x162c3f782f50506 0x2be07f806b015e 0xfcc3c540eb8606)) (q (w 0x2bc075845b01ff 0x58614288b681d7 0x3ac3c481658ece 0x15ca057c0af05ea) (w 0x101417a843b13ea 0x1aa4191886a81d7 0xfd439643038512 0xc0c00048b787e6)))) (q (q (q (w 0xc0e22b84050512 0x186412587050561 0x435386a10c12 0xbd41818283089a) (w 0x1014075845708c2 0x605782cd0466 0x27ca075c4470e8d 0x113421d86db0e22)) (q (w 0x15ca075c28901d6 0xa2421d80eb1192 0xbd42238771088e 0x2322000c0af0002) (w 0x3fa075c4050ab2 0xbd421d80eb117e 0x592057c001015e 0x2bc075c78905ea))) (q (q (w 0x54c26840018002 0x3fe1ae8412815f 0x16d20b2c00112a1 0x162c0b243038b5a) (w 0x596000806b1036 0x111c3f883f50e25 0x21720b2c00102ca 0x5944e044d185ea)) (q (w 0xa3c0a3832a8ab3 0x1eac2c585588b5b 0x48a035c16500d6 0x12bc13789db02ea) (w 0x1e92091c6cd1136 0x145c09146198976 0xbd448f87a70c32 0x1e7c16386b10c26))))) (q (q (q (q (w 0x48e3578889088e 0x1e7230cc28f12f5 0x1e042b98123098e 0xfcc3cf412385ea) (w 0x48c22d87a1088e 0x5943d6806b0ab2 0x48e142890280d7 0x3840b2c5e10cb5)) (q (w 0x10542cf85508ab3 0x243c0be824a8e0b 0x11a42b7417d8162 0xa4016840e88d3) (w 0x232628b84ae805b 0x240e00880130071 0x25ee05582370495 0x27060c4829b0365))) (q (q (w 0x98e130820f04c5 0x16541e5812d104d 0xa64133412d806a 0x123c11a861e8797) (w 0xb6616c88969387 0x171a419c1631065 0xd3a44bc48f046a 0x7bc15f434f874e)) (q (w 0x20ec30841ef8576 0x31c3bf43a784c2 0x276e30f86109077 0xba403049df84c2) (w 0xd9c41442e785ce 0xf541bc42e986ca 0xd2441a43798682 0x111c34043d5869a)))) (q (q (q (w 0x27c623288ae906b 0x19624f9c4bb0c7d 0x123c2c749f5850a 0x162c41a448d891a) (w 0x1554006800b0012 0x12c42918192891f 0x217c47a4193895a 0x18ac34a859c906b)) (q (w 0x19f24fbc147064e 0x145c45d49f98aa2 0x27f6262863e93f7 0x138a4ffc2fb04bd) (w 0x8442b84a01839a 0xb343514307860e 0x281608383269407 0xa340be4a07821a))) (q (q (w 0xc16182897e82fb 0x1a424e9c2f313a5 0x13b43514a098b8a 0x111c1fa86869417) (w 0x2836006800b0012 0x188a507c48912c5 0x167c20b46238b36 0x4ac2b9459f8aa2)) (q (w 0x16f2095c30904c2 0xb4409643098a1a 0x105420b84450892 0x177c125826104c6) (w 0x176c2ec86071062 0x1afc00e80b101ba 0x31c0a3823104e2 0x137c2b2412d8da2)))))) (q (q (q (q (q (w 0x11fc15f807d03a6 0x15fc31a83e30e2a 0x98417682ef0b02 0x1be432d85850c2e) (w 0x18cc22a893f082a 0x31c096868707ea 0x3400580090822 0x8c4138805700aa)) (q (w 0x87415f42638da2 0x11e423d87150106 0x16142bf858108e2 0xbbc17d86350df2) (w 0x34005800905da 0x159a02ac6d100aa 0x9c44ec82c10b16 0xfcc36e86d10462))) (q (q (w 0x2c131801b00aa 0x1a9202ac009001a 0x340058009141a 0x154131c6810107) (w 0x156004800b001a 0x1b8426fc4550b21 0x241fa863307e6 0x18ca32dc00d0016)) (q (w 0x10dc00d86a587f6 0x177c32d86dd025a 0x15433e890f0d22 0x24005800d0da2) (w 0x9c4177891a80ab 0x15444508326825b 0x1b7616989ca8cb7 0xc9202ac0550d89)))) (q (q (q (w 0xc4415f471585aa 0x12dc33e48a1839a 0x9240ee83249237 0x217432c41dd85a2) (w 0xac4e5c25b0582 0xa4006800b0012 0x6a506c0550d9a 0x5e406386e9106a)) (q (w 0x96414e863f0cb2 0x3400580090056 0x98402a86cd0052 0x20d6368825f02ea) (w 0x284633e859d0d89 0x28343158695106a 0x20d6006800b0012 0x20d4309862b1395))) (q (q (w 0x3400580090056 0x20d602a86cd0052 0x154366826f0901 0xb841314835906a) (w 0x20d4177863504b6 0x3400580090056 0x15436686d10052 0x272e170825a906b)) (q (w 0x18d413180290056 0x1b3436888350472 0x24005800d00aa 0x156176888a8053) (w 0x19f2368c23d0c3d 0x80c192483593fa 0x22243144203841e 0x4842b9420f8ac2))))) (q (q (q (q (w 0x6240d94121823e 0x12dc37484c50d92 0x27f601480270056 0xa4013802b1381) (w 0xe6428d84e09383 0x12044fa865c941b 0x9bc006800b0012 0x197622a84148903)) (q (w 0x2400589fd0cf9 0x11942b949f5801a 0x284e187857e93fb 0x27d42ab858b04c5) (w 0x98e006800b0012 0x163a4fac4650829 0x1aec00e8237046a 0xf9c11285428d77))) (q (q (w 0x285e06a826c942b 0x28661a486bb0b61 0x27ca50dc0c104d9 0x27ce006800b0012) (w 0x98c4f9829b1235 0x3400580090052 0x27ce22a84129237 0x2876168816b04a1)) (q (w 0x16c4021814301c5 0xd2c1a486bb0b52 0x1afc00e8409069a 0x10c46641438162) (w 0xd341a585950b56 0x181c0a186dd11a6 0x2c435f801d10ea 0x98c14d8a108287)))) (q (q (q (w 0x3400580090052 0x1a6445381428d77 0x120436486bb0d26 0x10241a68a188287) (w 0x181c126825105a6 0x7635f801d10ea 0x9140cb848f0549 0xcb2247c14304c6)) (q (w 0x38c2b382c10346 0x154c04181470d02 0x340058009091e 0x98c1228197054a) (w 0x5a400e86290bb6 0x7624080b10286 0x1aec31f82290d15 0x287430386290d26))) (q (q (w 0x2c004801d05a2 0x760588481001a 0x150c42d83810059 0x256425781910292) (w 0xa402b800d07e6 0x19a428b88c30a2e 0x2c00484eb09da 0xb2041c029001a)) (q (w 0x270431f88f5084e 0x27e4006800b0012 0x3400580090d2a 0x50e48d86e90902) (w 0x50c0d1c6a71055 0x20e48d86e90106 0x6240d882251249 0x1204013802b054a))))))) (q (q (q (q (q (q (w 0xa448d86e904c6 0x23d20a1c62b048a 0x27044aa863f084e 0x246c3748143091f) (w 0x7434380830d02 0x50e004800d0016 0x8b419581d31211 0x2c01581b1044a)) (q (w 0x6242408057004e 0x51c014891b0dd2 0x18ac1228263054a 0xb42a98566804f) (w 0xb0c31a80270057 0x1a0413181430582 0x2c00e86870106 0x98a013c009001a))) (q (q (w 0x3400586870056 0x27f437c402b8012 0xb601482ed061e 0xaec0a1c13101ad) (w 0xa940c4802d04da 0xb0416186350056 0xfd4319824504c6 0x1a041f986e10d62)) (q (w 0xa448d86e90106 0x34005801d0d0e 0x145c270402b8012 0x35c03f839d09f2) (w 0x1a041f983f500b2 0x1a1c48d86e90106 0x24006800b003a 0x145c2c58540805b)))) (q (q (q (w 0x644152814909f2 0x98c01480570312 0x1a04122891b0dd2 0x3400e86870106) (w 0x265a02bc0090016 0xb402b826d05da 0x9c31580290056 0x2c004848e804f)) (q (w 0x340058687001a 0x9c34a89f90012 0x1ba424080830d02 0x2c00e86871236) (w 0x15fa00ec009001a 0xa5c41a40278a52 0x2400e86cd0532 0xa4131800d0016))) (q (q (w 0x2e2968a008013 0x372004c0090d89 0x8d4126400d818e 0x256c31a401d82c6) (w 0xe411882330d06 0x20ca014c0090076 0x742015c34d0692 0x9f44c6402d83da)) (q (w 0x44407c40578d62 0x20e14989f680b3 0x15ba0e8c3b50739 0xef41aa422d88ca) (w 0x26f42d58042849b 0x2c40a38a1d01c6 0xd3600484fe84c7 0x20ba030c00900c1))))) (q (q (q (q (w 0x2408a43558012 0xed60048982822b 0xf21dec0090d3d 0x2401d403d8012) (w 0x1ee004807a8077 0x1da01cc0090071 0x2438140778012 0x1e600480788903)) (q (w 0x1c1a0fec00903f9 0x244e4448f8012 0x16ae004890289ff 0x1d42004c00905cd) (w 0x1d41fa841308aa 0xe12173c07300e2 0x35a1bcc38906f2 0x176e133826b026e))) (q (q (w 0x18ce118827104bd 0x196231fc231141d 0x1cc40088013001e 0x29605286d88d3f) (w 0x1aee1fc83f70cb1 0x1afe05d80bd01f5 0x1b16368823b0b2d 0x12b41b5818f0079)) (q (w 0x81c41346c9895e 0x1b362b8889f0242 0x1a0a36cc4850cb5 0x1cf4008800f0026) (w 0x61e0c384ae8dc3 0x159c2b282e506a9 0x49408189ae8dd3 0xb7c03046f98866)))) (q (q (q (w 0x73c273470385ba 0x20be17082b88e0f 0x1cc2419c29b0aad 0x62449a4295852a) (w 0x1c6439e826d106b 0x3042b982ed0e62 0x1a4443785df0832 0xe1c1ac82950aa2)) (q (w 0x116c3aa8093011a 0x90a14ac90b096e 0x147c43242438b32 0xe7c1bf874c8e33) (w 0x1d821bfc7190eaa 0x23362c58719888e 0x452469c64707d5 0x1cd204fc259013e))) (q (q (w 0xbec42048f59186 0x242616b83249207 0x1582485c0bf04b5 0x21bc236491b858e) (w 0x244431446d8bbe 0x4a420a48638126 0x1ac446241298ae6 0x19ac39849258d72)) (q (w 0x18cc0ba81b102be 0x24404682710462 0x23e2335c6130c12 0x19ac39c88cd919a) (w 0x24d639e83f30e92 0x24e24c1c5910e61 0x1d4249cc2710462 0x116c22b874d07f6)))))) (q (q (q (q (q (w 0x2636039807100ea 0x1d244d7c3f30e99 0x19ae309866b1272 0x263449a89830e99) (w 0x1cf417d86b10d72 0x24d639e82fb0ae2 0x9f443c88d90e79 0x236639e89350eba)) (q (w 0x6141b983ff0c49 0x22ba49ac4af095a 0x24d448c493988ae 0x231446c85090e9a) (w 0x9f42a8869110de 0x55c0da49358e7a 0x6d6048808d036e 0x68e17d866b0345))) (q (q (w 0x6de20184010c49 0xa740da843b0ea2 0x13ac3b081a30e72 0x1d742a385430b16) (w 0x1d446c8509126a 0x24c048807300e2 0x12ec3aa41a38e7a 0x25cc3a046258a2e)) (q (w 0x1d32335c2c1058e 0x1a8443788c507f6 0x1d440db866b0ac2 0x1cc03a84eb0876) (w 0x1cc2b5832100e2 0x14c283873d00e2 0x150a0dbc76100a2 0x24c04885078c4a)))) (q (q (q (w 0x18960d18735036e 0xdf6049809106f9 0xb1c0dc82b90e81 0x19dc2b084d70582) (w 0xdf42b886af1112 0xc8431287590916 0xbec039856b00e2 0xdf60db87610e7a)) (q (w 0xdf427685070eb1 0x24c0488761036e 0x1cd20dbc1a30e6a 0x6da1bec1a30c9a) (w 0x6de284837d10ca 0x10521bec58b0a89 0x31c283c6b10d72 0x116c39885750a8b))) (q (q (w 0x131c3a2836f0e9a 0x1cf40d1873505f6 0x12ec3aa864d036e 0x5c20d1c1a30e6a) (w 0x152439a41b782ae 0x1d1425c84c70eaa 0x189614c855b084a 0x1cd43aa829711f9)) (q (w 0x18943ae84c5096e 0x1d12048c091011a 0x130c39a87551042 0x1cd2312c4c5096e) (w 0x1d742a4836f11ee 0x6d40b9436f8c4a 0x12ec39a829b1266 0x18943ae836f0eaa))))) (q (q (q (q (w 0x5ca048c0510122 0xd440da8749119a 0x1cd43a2829b1266 0x1443aa84bb0972) (w 0x1d22028c1a30122 0x155c44d858b0e32 0x145c0cd41738532 0x111c3b0886512aa)) (q (w 0x5cc34e87310162 0x1d1403a807300e2 0x1442a48735098e 0x66e0d180910e9a) (w 0x1d8444489451055 0x109c2b789550d5e 0x5cc34e819b0e92 0x152439a84c70e8a))) (q (q (w 0x1cc038807500a2 0x68c048874d08b6 0x1a442ef82e680a3 0x12c414983590aa2) (w 0x1d540c487310856 0x131425b82950e6a 0x2443a680510eba 0x131447a40518346)) (q (w 0x66e0ef822a82e7 0x14428481730345 0x79c19641738eba 0x5cc48c41b583c2) (w 0x100c36441738eba 0x1d843a8837d0eaa 0x1d43a48447086e 0x5cc284807300e2)))) (q (q (q (w 0x1b220f3c1a300a2 0x68c0f3835107f2 0x10440b980510a12 0x68c2a4883880a3) (w 0x24f4028874502e6 0x1d32028c0510e8a 0x1460d180510122 0x26ba048c231131d)) (q (w 0x237c3b24173818e 0x162443141a380a2 0x130c14ac75d03cf 0x1d92173c0510eca) (w 0x15420f3c05103ce 0x19743a8435184f6 0x177c1f983f50e9a 0x1cf40b983510d22))) (q (q (w 0x1d74039807100ea 0x20d40d1407183ce 0x1c60f3875d00e2 0x1ce02889130ec9) (w 0xdac21583570711 0x23402984ad1176 0xb9c3a2854f0126 0x1d94039852900e2)) (q (w 0x1443b2829500a2 0x1d92038c94700a7 0x1c42c48051120a 0x102a038c0510eca) (w 0x2204028876506fe 0x1d2403880530eaa 0x1d54205888080e3 0x2202028c0510eca)))))))) (q (q (q (q (q (q (q (w 0x253c3aa8051084e 0x14603880530eaa 0xc9c19682050455 0x1c6177893680a7) (w 0x1cc2039c18304cd 0x73c271405180a2 0x23631182da80eb 0x5c2049c2e10ad1)) (q (w 0xb342b0417382b2 0x2c413a824a8347 0x9d643488be83cf 0x249a14ac30f04cd) (w 0xd4616a82e784e2 0x1fea1b7c60712b9 0x13fa1bec81b107a 0x144231437f8022))) (q (q (w 0x4c00883bc88c7 0x50a27fc051001e 0x23a427f41438146 0x3c00986428a93) (w 0xb2311c0510022 0x864395402d82b2 0x2be0ed80ae8c4b 0x12d20edc333069d)) (q (w 0x148c0c343338a52 0x190e1f186fe869f 0x2326c6e71349 0xd417440018ad6) (w 0xae011802a806b 0x240a174c54b0d89 0x914000466b84f6 0x1b1625d878c8003)))) (q (q (q (w 0x8841bfc05106fd 0x1bfe09b86528443 0xd5a38cc1610ef9 0xe161c283870772) (w 0x1a021dcc4bb0f29 0x1440088013001e 0x1cc625c87e08e57 0x51c420892d01b9)) (q (w 0x9c411880c70162 0x1ce6048877c8e6b 0x1cf618a85310afd 0xd9c1b286170195) (w 0x1ce2065c9630a9a 0x24c239cc54d0c2e 0x1ffa3a0c0b1050a 0x3c2d546c58d8a))) (q (q (w 0xbbc43545ab80a2 0x5a43c2474584f6 0x1d3606387688e93 0x1d563cd82390f31) (w 0x1d6648d88d10df5 0x15da3aec6fb0f35 0x25023b0c61f0d5e 0x6140d9476590de)) (q (w 0x1440d680448367 0x208625b87a4835b 0x20d618b83150d39 0xaf241cc2930ed1) (w 0xf64256486381e2 0x34e069826c90cb 0x22061ec833f0739 0x4400780130c69))))) (q (q (q (q (w 0xba42da463580a2 0x236609d8984919b 0x9ac25886ff095d 0x4c14546ff80a2) (w 0x144381428b80a2 0x11d423b86888e07 0x4c436468980a2 0xa144bd486d80a2)) (q (w 0x23de1b684b291eb 0xd3247eca090aa1 0x144030434d80a2 0x194e028865280c3) (w 0x112023c051008d 0x1441aa404580a2 0xed602883b486ab 0x4a1f8c05107e1))) (q (q (w 0x144007401380a2 0x460288010801f 0x7f2240c0510901 0x14424741fd80a2) (w 0x260288008891f 0x26fa028c0510dd1 0x5dc4ff46e9896e 0x24020bbc2790476)) (q (w 0x258a480c571113e 0xa043b9490386c2 0x244e148878a920b 0xfdc00d85db0306) (w 0x246613783f307f2 0xfcc48c89050f69 0x5bc4cd49058aa2 0x6c0c2899a9233)))) (q (q (q (w 0x12dc3fa83f907ee 0x13b433a492787e6 0x15ba33ac48b123e 0x1fd2499c56b116e) (w 0x24cc284850b095e 0x56c482869110de 0xfdc00d81cf0fee 0x142499c3f307f2)) (q (w 0x24cc3fe89358b0e 0x10ec3fd493387e6 0xfcc1fa87f31266 0x24de21d87f29267) (w 0x1fea49ec3f307ea 0x24f61f9893d126a 0x142c098831d0fe9 0x7f417287f701f6))) (q (q (w 0xbb428482b9057e 0x22bc43f856f0f6a 0xfe41fb801b0e5a 0xfcc3fe83f50fe6) (w 0x138c28b871c928b 0x247c2b087f709d6 0xbb445b85728e3b 0x1fec38e82c10572)) (q (w 0x21bc3498889128a 0x1ff449989050d22 0x16ca38ec3f3127a 0xb8c0304905871a) (w 0x2f412d406185ca 0x5bc48b87a085c7 0x126c2e342e582be 0x126e3048233122e)))))) (q (q (q (q (q (w 0x1dca499c4d10ee5 0xc8c499893d8526 0xb0417a887f0d6e 0x1f1c41b85690ffa) (w 0xfcc1fa87f30e3a 0x126c30e82ae928b 0x86c42187fd05ea 0x5740dc81d50e1a)) (q (w 0x7563e382c30466 0x7543c5888d05c9 0x6c1198927098a 0x1c743e383f907ee) (w 0x13e43fb848b0a0a 0xb8a0eac3f3128a 0x7543d080091232 0x6c4a2850306aa))) (q (q (w 0x7561f983f907ee 0x1fd20e5c1cb0021 0xfcc25b892711be 0x1c7437a87c685cb) (w 0x249c25785170fee 0x7543fd84b70fea 0x1d9435041d587e6 0x1fd4257850903aa)) (q (w 0x1c743e384b7124e 0x7561f982e50ffa 0x9ce25782730961 0x15cc35b83231265) (w 0xb0c137856b0e5a 0x24e2172c3f307ea 0xb0424dc4d11256 0xfd43f985530ace)))) (q (q (q (w 0x9bc1f981d50ff2 0x1c7628180088e1b 0x22362b387658aca 0x1dcc3da870d12a9) (w 0x1fe417287a10532 0x1fe2172c3f303aa 0xb941f981d50ab6 0x95c2c587648e1b)) (q (w 0x1adc19187830f42 0x10344f5872d0ae6 0x7543fc82e50e1a 0xb961f9856b07ea) (w 0xb94386c9370ff5 0xb9617a83f307ea 0x1daa3b2c4270815 0x231a48cc29304fa))) (q (q (w 0x7c43124927884e 0x41c4ce493389d2 0xc9c41581e10d9a 0x18ac35386b10e2a) (w 0x624135410785aa 0xc26287830883c3 0x16aa38ac30f0b05 0x6a49bc5330a6a)) (q (w 0x2516009800f0022 0x5224a3c29712d9 0x7de2a3853f03ee 0x14fe00780130cf5) (w 0x12c21b9c3730969 0xb54193494f8442 0x260e18b8a1692f7 0x34c49b83730071))))) (q (q (q (q (w 0x23da069c98304da 0xc5c00943738a66 0x149c4214533862a 0x34c21087089087) (w 0x1e1a069c19104da 0x161c4464421898a 0x39e07389a68f0f 0x6ca47bc5290b05)) (q (w 0x4429f41b382de 0x4dc09882be8a7f 0xed43818862926f 0x1fe21dac4e309f6) (w 0x116c3fa486388b6 0x206c22d87fa9307 0x26361dc880c930b 0x204212ac29d04a9))) (q (q (w 0x11d421a498f93da 0x1fac24887e8933b 0x1e942e88776934b 0x8cc44749a78f96) (w 0x3e608780f8911f 0x26be18b83150021 0x26fe09d81330869 0x2706111821b09c5)) (q (w 0x1fa44e4c4bb0f11 0xc44189801093d7 0x27de0e4815c93db 0x3e230cc92b0c31) (w 0x100c03d40f98142 0x9c43de49f98802 0x142c40649ff850e 0x186437d4a019026)))) (q (q (q (w 0x15de28585768c33 0x26c2504c0810631 0x37c36149b18466 0x1ea411982b081bf) (w 0x67c3e346c38f9e 0x284609b85aa941f 0x1f4250bc2f50f99 0x131c3c94a1985ea)) (q (w 0x24ac2684a1f8fbe 0x1fdc50b88be9443 0x1d5642787549447 0x138a07cc0f904b5) (w 0x180415741cb8396 0x213e17d87ae8c03 0x1df2512c4b71019 0x24763f787ab123a))) (q (q (w 0x1e82513c4b70c45 0x1c241de474d8e9a 0x8e43de43bd89fe 0x28a617787b28e13) (w 0x1f52515c4470fc9 0x28b63f487e5120e 0x71a4f1c59b13c5 0x71e15a82b10416)) (q (w 0xad63fa85910eed 0x1f1a517c2870f59 0x28ce17a8a3188b6 0x2062507c941141d) (w 0xbd43e5486390c6 0x1f4422387c4946b 0x23ce47987d2946f 0x28d201cc0a30071))))))) (q (q (q (q (q (q (w 0x28e2b98a170a16 0x22ca51cc2f50f85 0x111c406417982f2 0x28ee51587fa9167) (w 0x1e9251ec8b30fd1 0x1b9251fc78f0d1a 0x20f43fa46e58102 0x27de4fb80109483)) (q (w 0xafa521c4470fd5 0x51c3bb4a45839e 0x292633b84d6948f 0x12d2525c2fb0f71) (w 0xafa526c3df07c6 0xbec3dd4a4f81ea 0x1e3c285879094a3 0x219e2c4886694a7))) (q (q (w 0x1ef252ac8af0f75 0x5a43c44a5785f6 0x28c2b74a598f3e 0x16602c80f88147) (w 0x295207cc48b1025 0x1eca52dc56f0a16 0xbd44794a5d888e 0x2986236864c94bf)) (q (w 0x42436c00f10d9 0x2122531c30d0616 0x111c3ea484988ea 0x295c40c4a658fc2) (w 0xb3411982ae94af 0xa44149876694cf 0x29a616983268523 0x209a0b9c1ed02e5)))) (q (q (q (w 0x2362ca808d13a2 0x16520f6c2291211 0x117c2308827089a 0x13dc16b85609213) (w 0x29ae004856893a3 0x29b604380890655 0xd4e1f78353077d 0x192441383eb027d)) (q (w 0x134209fc04f0b2a 0x111c34343bf851e 0x29c61cb870694df 0x2834008851d0395) (w 0x283616c85b08397 0xb3e27b82cf0ac1 0xc92123c2470811 0x1712539c2c3050e))) (q (q (w 0x13ec5384a758466 0x9de13b892094e3 0xaa53bc2870f49 0x3c3434a79815a) (w 0xc4c4f6801314f7 0x29fe238857c94fb 0x2a062bf8849135d 0xa2e00784c50515)) (q (w 0x2a0e18881fd00f1 0x1bd651b86f51485 0x15fa542c3170e55 0x290c4094a87862a) (w 0x23361b288cc9487 0x246c15784eb03d1 0x7a616388890c06 0xc5c18a884910d9))))) (q (q (q (q (w 0x161c28c857c9513 0x2a3620180769517 0x1712547ca890afd 0x2a463e887bf0472) (w 0x2a162c082231509 0x1b8411c84890b89 0x7c2549c6350c46 0x14bc4c941f18732)) (q (w 0x29ac1cb84e09327 0x80408d85f4952b 0x28222fac325064e 0x21043bc4a0980fe) (w 0x5e43c84a978fee 0x1e020bcc8090f76 0x1e3c3c8849114ea 0x32405683a68f1f))) (q (q (w 0x2ce0598a78874f 0x1fc253cc84b10d9 0x1f8a54cc7eb0a16 0xea285c7dd0a16) (w 0x131c3c547dd82ae 0x186622d86188f17 0x1eac54dca1902c1 0x1f443f7881b0efa)) (q (w 0x2a7e0b185f4953b 0x159a550c16f0229 0x162c446471d8e3a 0x2a9625d87849547) (w 0x1e0a553c83d0fed 0x131c3cb4aa99256 0x18643b84aab8fc6 0x1fbc3f887890fca)))) (q (q (q (w 0x2ab613d886a8c33 0x24fe3be8239127d 0x1c6640d8a190e31 0x286050810f017d) (w 0x10042ed87dd0229 0x1b411540bf8806 0x51c243832907d6 0xdec30c8771032e)) (q (w 0x1ac435c82f5145a 0x1adc19186b50cce 0x1fc451d845b0df6 0x13c32485b90bfe) (w 0x1d6427b86db0e8e 0x1fc422d82c7009f 0x28ec223844d0896 0x6f42e0406d946e))) (q (q (w 0x26416281190566 0x87c2f385b5063e 0x17bc43085990b2e 0x3041b283670f7e) (w 0x8e411f82410892 0x180c222837d0826 0x1ac435786b90b8e 0x261450c84890df6)) (q (w 0x1d7c3f7881b0ff6 0x1b43e886f30e4e 0x43e51e83fb085e 0x116c226844b009d) (w 0x13e3e287e5058e 0x1aba08ac4470fe1 0x122427bc6fb136e 0x1f4440d89850f56)))))) (q (q (q (q (q (w 0xfec51e810f00da 0x43e42a87ea80db 0x1a843e28a750f3d 0x233c33886f5088e) (w 0x21ac3b545db80da 0x171455286198472 0x1bd435086a90646 0xa6414e8a3d0ce2)) (q (w 0x9bc17688cf0bb6 0x1b42c485810aae 0x185c420877c8bb7 0x1fec3df82390a9a) (w 0x19c42ed87d1150a 0x155c13782ed119e 0x1604424885107f6 0x1eca036c06d0b12))) (q (q (w 0x1f5a2edca29155a 0x131c3e147598f16 0x9ec2b147d78f0a 0x1f7645285638472) (w 0x1f943d9877110d6 0x28a43d9877104f6 0x2156177876a9083 0xbd43c1892b117d)) (q (w 0x1f943f8879f0ee2 0x171c248817890d7 0x9ec3b441798c26 0x116c3654a2d84e2) (w 0x111c40d4a858f9a 0x1f92557c7f1155b 0x278c4d8497792ee 0x18742228a0703ba)))) (q (q (q (w 0x29d42e386270c0a 0x5843b9872f074e 0x1d364bb874d0586 0x1ecc3cc89e10ed5) (w 0x277c46b874c92ef 0x1cd43d7474d92ee 0x229404849df8eda 0x1f943cf87710ba2)) (q (w 0x6b41c149e18f66 0x10a447683d907a6 0x15541ab84350686 0x140c20081110aae) (w 0x162c2b2856706aa 0x162c2e983fb00da 0x2a143e3406d80da 0x276c2b141ad8f96))) (q (q (w 0x1f4c3bf87c10472 0x158c3d943578ffa 0x1ee21c1c7e50ee2 0x19c430f42b5856a) (w 0x1e743c1876e87a7 0x1e740b0876e91db 0x25c0e349e39472 0x161c544884c940f)) (q (w 0x202625b8808950b 0x20d642588351099 0x26b2544c45b12e9 0x1b0c224809913ce) (w 0x180c41e8493092a 0x1ac435786b90b8e 0x8cc16182f50df6 0x1fe43d4881910c6))))) (q (q (q (q (w 0x1bbc391880b0fda 0x1b0e25b880e8927 0x2ac604380890659 0x196e17981410cb5) (w 0x2920e8c33b03a1 0xa9c52f40a5883e 0x107e18888428677 0x34a52fc5311505)) (q (w 0xd9c45840d38a6a 0x276614289d89163 0x4fa366c0890d99 0xf3c165413f9346) (w 0x236536808c8597 0x2202131c28504c5 0x86c27489c1076e 0x11ec23184b509fe))) (q (q (w 0x29fc01388bd0afa 0xc54069421b8a52 0x2fe1fd80be81a7 0x1dea179c2f31361) (w 0x8cc2e286050246 0x100c33e44b58586 0x12d43f6467d8802 0x202c244806d0f9e)) (q (w 0x171c35344b580da 0x22f6119855d0dea 0x1cf4540853314f5 0x14642bf88410a32) (w 0x11d423b84470b12 0x26a437d473d917a 0x8cc22987f1117b 0x157451b873d088e)))) (q (q (w 0x270651489e08e7b 0x9144e088331391 0x270639e87ef0b16 0xb0c4ec85271195) (w 0x232e119877d0e56 0x274c09188550e99 0x91453a86270c0a 0x10bc41982c30466)) (q (w 0x1d362c4855704de 0x8cc091868d0ecd 0x12ec3c749c98586 0x272430282450ba6) (w 0x11d446585890e9a 0x1cf44e0858908ee 0x74d896a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,92367500042293),(3,15089733908562725355524),(4,139101912670389),(5,1062978720179380399),(6,84628017358724685541613588),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,1387139475112747028),(19,1153061708111863998),(20,9408713264989821378611),(21,210470662604424519479910858758),(22,102266259726501),(26,2089303612203088261587729672962052),(27,106663500726409),(28,106663500800151),(29,106663836401810),(30,109414427410578),(33,145140367032329),(34,1376393),(35,1638537),(39,5152356030628454908511260326731860),(40,17181941947),(41,96725281459813916304801824),(42,140754603008063),(43,25703686199),(44,6863004037123065208978),(48,139101912670395),(53,139650057699387),(54,9187514498682141180090),(55,14942214005766452543494),(56,1396148323836420118),(57,855785096552456355),(58,1071986469458370723),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,66524614721561),(70,29231415499001094665654242568064841852182478241796),(71,1319068),(72,11437373172956055117849),(73,139104060137653),(76,1270064574820999191),(78,15532383704339938705427),(79,954864288220348567),(80,14228349077),(81,14094366441083222614110),(82,1826967),(87,1342132618984276011),(89,25692219556204164505796614),(90,10182981046451145187346),(91,10182981059645553156114),(92,10182981059645553180693),(95,986404878976213173),(101,140212620121136935216862573005727053430788),(102,10256632915856673923090),(103,10256777031044749778962),(104,10256777044239291965458),(105,9408879931715770310831),(107,117658348609682),(108,117659959222418),(111,18790940677),(115,15121510078609214046209153087049875460),(117,7822176161813196349480),(124,138554169589859),(127,1540282755446284355),(131,8518926508084899576100688876322820),(135,109416420706182284243009610),(138,139652204839037),(144,210015244001311),(145,11363577188362316300313),(148,14094852773211955453983),(149,115463853326510728799469599),(150,1441184320042999840),(159,479133192635847967051101789558443071291396),(161,14362566807),(164,97318457409704),(170,124825206662251983023669283),(176,382840057146810393),(178,2810137),(179,1914088669464338473),(182,10773132750418941878306),(184,94569275629730),(185,11476992165),(187,1396185707164540963),(188,1042416243725059668676247511090),(190,4464494904794943995929),(192,10847144907794660253730),(195,130857387286697),(201,1040440377788924066),(202,1035923583082487970),(205,1369127825113989160),(207,210015244632151),(209,1711436585125765173),(214,70730646913602296476024882),(217,8523224523902394065032),(218,1441211807900737568),(219,94569275646117),(227,6369414459848786694579663816376346),(229,1062978719373877406),(232,119860593516741),(234,14295179350),(236,14499546182396724600850),(237,1459212463790161989),(238,96725429042773705840017453),(240,1040432681274646678),(241,1441182670104338464),(243,93090424327065194845323289),(244,126039298403418813279723570),(246,11806479191216153272361),(247,104466155413658),(248,1071985918628978861),(251,1153052360450621608),(254,1071985916682657955),(257,1441184869865873447),(263,176480005750844),(264,11437481256048577101871),(269,1153061708111864023),(272,131405465313438),(277,1369121227842879528),(278,1720444884026613847),(279,114912791199944),(289,1338782651207984607975840436764676),(291,12544168813477774123045),(294,130305551278274),(298,1121499673456353444),(305,6247675430039044540199953204641796),(313,1040449175090118822),(314,188574767702078),(315,11437526295343385714710),(319,100066833408057),(325,927837192025522297),(328,11275280441),(330,1148520721666203814),(346,12618608891991587340382),(356,229255355588658),(357,234990830374753901008364076009824521238251360695222278),(359,208915598368813),(364,208915598319661),(369,959370086870974621),(370,117106511888443),(371,1387141674270367780),(372,126045163706887432245919748),(377,1414162722144378906),(385,9777116656828877504516),(386,210015244214303),(387,115463853326510728799469615),(388,117572721930475793989894150),(397,139650796044470),(398,1040435979809480854),(401,3547457),(409,1148547113099509926),(412,15385025950923876761667),(413,139650191056955),(417,8634076146023695745178),(422,139104127639708),(423,15503581353),(424,1387177408398270500),(425,1062966623806767305),(426,16980484252),(427,9371909862031505735778),(436,12027736546106405347394),(439,15384854805890759827492),(441,1148544912465666214),(442,15503909071),(443,963883583378350274),(444,8486475169087140429960),(446,12618716999275512823830),(447,113261375971486),(449,11437945212580626333755),(450,7969948313477736579208),(463,140204713124055),(467,1764780104064937907077560326832147),(469,7343049350197241128486661276581930),(470,193520355352608),(474,8781708645407252717738),(476,138549740404839),(477,130306155331784),(478,71939609590682877617750162),(479,11806488197316097679385),(481,1585455091161882656),(482,210015244394575),(483,1677910021),(485,1121500773102297254),(488,126941269766614630185648198),(489,229263879749682),(490,1724175665335251888982071854546948),(498,8781650092566125297735),(501,1513254010252525640),(504,1076469725167837367),(517,17114800344),(527,140204712616111),(528,13423149177),(561,113262516822174),(564,1720444884026613839),(566,227057674674255),(574,139652943790294),(576,130857655943324),(582,1751954682080706564),(583,1071985916481134748),(585,42208019473269888003842577944304894011),(589,38386752350434308429111321),(592,1724912746170351648),(602,69521425968614783696437301),(616,11806488197316097802265),(623,1540281106178695193),(635,572011035054530613),(639,1071983718733037726),(640,1148557009912447166),(643,210562785665046),(645,9371999941715869622344),(648,1720444883556876367),(650,14905469169396917846062),(665,1148531167764930743),(671,1144027566728003710),(674,1724930340168327193),(676,1071983718397493406),(678,28991832114),(684,12654718653737749102600),(689,1396163717200535577),(699,14093884488297558556734),(711,14351864145614343290884),(712,1540282755446136857),(713,14499438098204019703812),(714,14499483139698522718212),(715,14647012050793696116740),(716,14794586003383372529668),(717,14794631044877875544068),(718,25233924121),(719,544983388365717526),(720,3481897),(721,187475256262750),(722,127006882062499),(723,1513276000686424140),(725,113261375897751),(726,1441185968840581145),(727,3350793),(728,14315015698961427202052),(729,1582216129875072045039775274549252),(730,14610163604140780027908),(731,14794640053176776130566),(732,14942204997467551956996),(733,119988027662287466500734994),(734,14351918195407746891782),(735,136353669947512),(736,14610172612439680614406),(737,15532599903513553174595),(738,27716763698),(739,28253634610),(741,3219733),(742,3252501),(744,1441185969578876953),(745,17181941995),(746,3252503),(749,96721887808381444122173465),(750,3449113),(751,3383639),(752,3547417),(753,3219739),(756,28723396658),(757,3252517),(759,1121500773102297238),(760,3186987),(761,66526762172433),(762,3568263526443546791099684667418792828747341842),(764,3514711),(766,3285297),(768,14130485216627722174506),(769,3416379),(771,3416373),(772,3449141),(774,3547445),(775,71939609207815877536702489),(777,3449143),(778,2810167),(779,3547447),(780,96720780746997206494937139),(781,3416411),(783,27985199154),(785,1035941175671111782),(786,102266125508775),(791,1071983718196240547),(792,3219787),(793,1396149973036736550),(794,927843789497942074),(796,3252549),(797,3252551),(798,3187019),(799,3800452665382594338869),(801,1058468521871622306),(805,3615985224644760625177),(806,569483248557709473859642834972),(807,3449173),(808,3514709),(809,131404995747998),(811,3137847),(812,106663500726296),(813,544968544220545055),(814,188022595969046),(816,900826588974825544),(817,2892119),(818,1703910586891928834940339568640004),(819,3514721),(820,1053948976305422442),(821,11437553330685045260313),(822,3416421),(823,3449189),(824,15705358435),(826,563010433741979690),(827,3416427),(829,1144020968852832382),(830,136354140012664),(832,1135013769598091388),(833,873798394140835894),(834,1396148323836420134),(835,954869784503271508),(836,9408956492909703970936),(837,1441184869328953369),(838,169328750534697),(839,828761848514101396),(842,3449209),(843,959367887847751827),(846,927840490963058740),(847,113261375897624),(849,563016481123041336),(850,968380583385383002),(853,140754200207561),(854,1071986469458288813),(860,3449175),(861,14295515160),(862,981884780365406231),(863,8043739782374401204373),(864,12214280233),(865,139653412798585),(866,126458468302938),(867,118478235595455469220659206),(868,1071983718397567122),(869,572015983461122098),(870,118488824206697214043758598),(871,210562785665094),(872,229254751510547),(874,12215189561),(875,69824827408446),(876,544987785875390520),(878,11363577186163293044765),(880,927841590474686518),(882,139652943757487),(884,15436415097),(886,1720444882952609847),(888,1720477324451766366),(890,14020660531782445645949),(892,470966416093421721140699818178605127696390),(893,210015244501051),(895,1040436529632567462),(896,14631469181),(897,112162871140533),(898,544987237797265430),(899,1062978718233223331),(900,1116992771199557683),(902,138553096585302),(903,139649252049017),(905,139652607492221),(906,1148548761762881719),(908,76776087542279808324427829),(910,140754468839605),(912,11806479191216354689072),(914,136354072600696),(916,11437260581316170539046),(917,1135020367473262716),(918,139652608213087),(920,138551887888487),(922,3210116308882340356121),(924,623959260116193397756779733042),(926,5050872178763372000395349556215861),(928,1261054628464893974),(930,1441220604195168281),(932,837761893560393765),(934,2843683972269854961677361407990582573990895669),(936,981897980142665818),(938,102266796671027),(940,117661167321174),(942,14094150240809358442548),(944,4685968444563615367218),(946,140204444393673),(961,1441221703706779673),(963,17114833077),(965,117659019165769),(1003,109963646402618),(1006,1445703313101611033),(1028,128658296479850),(1038,100067638714425),(1039,819747499278802998),(1040,126455917781044),(1041,127006881947811),(1042,572013783363952702),(1043,14462598659850004201478),(1044,1582191371073917402547305542893572),(1045,208915598770229),(1046,1148557009912447198),(1047,1139515171880214698),(1048,3383607),(1049,140754199961769),(1050,9408979010355669139508),(1051,17114833132),(1052,98964167139380),(1053,1143983580423577623),(1054,188025011888150),(1055,139104194748618),(1056,7896161326732638060603),(1057,140204712640687),(1058,140204713033950),(1059,1148548761293119647),(1060,140754602909903),(1061,140204712902863),(1062,140204712902846),(1063,837769594772381754),(1064,140204444598494),(1065,1342104578082299938),(1066,100059786469400),(1067,129208120066218),(1068,1071985917487964323),(1069,8707827083075684679856),(1070,1441185969646010393),(1071,127008023060646),(1072,1121496924677259414),(1073,1144050659156230239),(1074,130857387548875),(1075,140204444180655),(1076,3137879),(1077,9371909876325022335035),(1078,1117005968963780728),(1079,3383679),(1080,572023679438274616),(1081,136903694655657),(1082,3416405),(1083,1040432131384615062),(1084,25703686200),(1085,27918278712),(1086,27649843256),(1087,210015244476478),(1088,119860459299015),(1089,128654940856372),(1090,140754200223957),(1091,136903694672053),(1092,3416445),(1093,140754603008190),(1094,17181941941),(1095,11585118262331840045082),(1096,22817710085),(1097,1139515171880214682),(1098,227057674731582),(1099,28253265955),(1100,14647093112288856678418),(1101,136903493492920),(1102,10182981046451346538517),(1103,210015244378174),(1104,1148547110146531482),(1105,3468379733113864380441),(1106,2629943),(1107,3514649),(1108,13909097250749998612488),(1109,1720568580225490976),(1110,2629941),(1111,210015244501047),(1112,69825901289551),(1113,138553900974165),(1114,1053944575775555645),(1115,17047396447),(1116,210562785607712),(1117,130857387614409),(1118,572011035054530610),(1119,210015244443710),(1120,1148521271623344282),(1121,130857387352233),(1122,210015244443703),(1123,136903694672041),(1124,15772475558),(1126,4649845584685702444752092005276336517189517316),(1127,140204444573918),(1128,3137917),(1129,1765455589385273416),(1130,207264250781766),(1131,188421),(1132,122608164495519),(1133,1720444882482847799),(1134,93700532710676800060448818),(1135,17114652838),(1136,130857387212871),(1137,15503581347),(1138,25233924151),(1139,25233924149),(1140,130857387548873),(1141,1153061706232570032),(1142,11806817026064157048891),(1143,15436677288),(1144,9372067505057135509588),(1145,1144016572148334655),(1146,1387141674135920659),(1147,1148547113099706558),(1148,140754199945385),(1149,1153048512159940783),(1150,66527030607922),(1151,136355481845859),(1152,7748194937405214223364851924860934),(1153,3800470683630535516210),(1154,145655974592827369775372087065332959723524),(1155,1540287703718486089),(1156,2576175533388375817046445634142212),(1157,7822266263499604983954),(1158,16980475965),(1159,206716306628633),(1160,1040435979809530006),(1161,963862687354896441),(1162,117268608628417157407047684),(1163,1387175209643450404),(1164,12214804537),(1165,208915598770235),(1166,12544920993788905619524),(1167,208915598762044),(1168,11437260579666835972118),(1169,102265856663610),(1170,188574767702071),(1171,1121513418693992617),(1172,25234448505),(1173,3137857),(1174,2547993),(1175,16980582584),(1176,1261038683667218452),(1177,1071985917487956135),(1178,17114833083),(1179,102815747006615),(1180,210015244476471),(1181,130855843790957),(1182,117655865049145),(1183,76167012667214396912001079),(1184,210015244632123),(1185,130857387237539),(1186,963883581633183830),(1187,1040435979809628329),(1188,140754603008222),(1189,140204712976606),(1190,1144036913717919918),(1191,1076487318360604830),(1192,139654621102206),(1193,188574767890526),(1194,16980582616),(1195,1153061708111864030),(1196,15772475590),(1197,1148520721598955670),(1198,11363464597822077575204),(1199,1582161660512826952449269436645382),(1200,981902378591313972),(1201,441404446367858738),(1202,1720444882482872351),(1203,8043757814362546061384),(1204,126458467663945),(1205,11585127268431583174682),(1206,1040435979876753577),(1207,126458065264724),(1208,15200369335909667225608),(1209,1058450378654703779),(1210,1720444883825385566),(1211,524941589422900824336364912690),(1212,855787295844130979),(1213,11806479191216153337888),(1214,1540300897656692806),(1215,210015244238879),(1216,210015244181535),(1217,1035945570563047519),(1218,1144052858179518559),(1219,116561655308372),(1220,15532428756830967447588),(1221,572023680512221240),(1222,138553901514876),(1223,9150639029325103300719),(1224,140752455327920),(1225,1148547663123931343),(1226,1135019818724262044),(1227,1441185969645985817),(1228,119858042708058),(1229,117659019452502),(1230,1148538315395907738),(1231,136354877866025),(1232,4685864841978694770713),(1233,23623090193),(1234,1053968770869780564),(1235,11806952137355070062654),(1236,25703497778),(1237,4685914399166714798130),(1238,10441154401987918348292),(1239,1148531167496429731),(1240,1414164371814653978),(1241,119860995883048),(1242,136354072313897),(1243,229254751543349),(1244,1747441190875791432),(1245,114859537981652103437107245),(1246,1769961385753706500),(1247,120410080796831),(1248,338958294126014819755939360521360849199157),(1249,27984830499),(1250,116559507824724),(1251,138555109474428),(1252,1387201049911582773),(1253,1139513522209980564),(1254,11363577187812761837597),(1255,1825538196356770724629394328084501),(1256,25502392365),(1257,1441184320110108703),(1258,138549740404857),(1259,210473382429295761660389146628),(1261,20871659570),(1262,136355146301539),(1263,56221765618782987887263797),(1265,60453153980244636308406331),(1266,130857387614403),(1267,1540282755445907475),(1268,16643334161),(1269,126458065649748),(1270,1148531167496462499),(1271,1540282755445858323),(1272,1720444882751512631),(1273,188022595969094),(1274,1540300897656692758),(1275,7600900822769125843102),(1276,14698537122),(1277,129208120172745),(1278,1720444882751512638),(1279,136351656124469),(1280,9298212981914779746415),(1281,4612231013359887515701),(1282,1441185969646010397),(1283,52178243255081260601996605983754985491),(1284,113812272791734),(1285,563016481055932472),(1286,960756323050346804231322861572),(1287,1720492717882990702),(1288,113262516879511),(1289,1153061708312830135),(1290,130857722060849),(1291,1053944575909773375),(1292,1135009369202589759),(1293,104465886920727),(1294,1387139475112828948),(1295,136352864993400),(1296,14130777950603501305881),(1297,14094366432287129591914),(1298,138553901154425),(1299,1035941175671111801),(1301,117661972275286),(1302,12080062519),(1303,1144013269855313977),(1304,963872583362273338),(1305,963872583362273343),(1306,1035930177400258623),(1307,138552693702714),(1308,900822188578897983),(1309,138552828133462),(1310,138553901875302),(1311,11364230276286700634171),(1312,12618608891987896352790),(1313,138554170310762),(1314,1058450378587398298),(1315,15435874337),(1316,15385080012813586153514),(1317,1035927978377003071),(1318,127008559980710),(1319,986392784549527711),(1320,1053942376886517823),(1321,8634112146777865838632),(1322,14094366414690983952478),(1323,1144050657008746559),(1324,954862088324022309),(1325,14094366414690983927902),(1326,116560447381558),(1327,9408897930169482076306),(1328,68626060551072722619819077911963746332),(1329,927846539149631651),(1330,138552693817416),(1331,11585118262331840045098),(1332,11806195461140892614685),(1333,139104060276917),(1335,954869784503271549),(1336,1058466322714157219),(1337,11806461176817845182512),(1338,227055728287797),(1339,1035926878462722105),(1340,77078356169948671977439352),(1342,77076843347766401886961748),(1346,77078356169948674997543032),(1347,1153061708312797359),(1348,1720444883825385559),(1349,140204713009374),(1350,120409543688351),(1351,77380661411837423222448248),(1352,15238145614256983212130),(1353,124830077305328158717100190),(1354,9335124487766491750581),(1355,767593554413067105440985702450),(1356,9371999948312939389012),(1357,623977999536475226615006535705),(1358,9372081013111265853564),(1359,29231214808625535312688619515614779011505802403858),(1360,7822248249101431103634),(1361,16980582581),(1362,102265856516154),(1363,12618626906386405867542),(1364,1724948480231120921),(1365,139651399876734),(1366,139654889193557),(1367,139654889898110),(1368,175925887434769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443930,get4 s2443930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc1ab89a90de1 0x91438c806b0b16 0x1cf4229874d0466 0x277a1abc4b51382) (w 0x18d442182ed062a 0x1c663e8847508ee 0x6b43aa88331549 0x1f4c2c582450ba6)) (q (w 0x1f1c3e887c50e32 0x6b625a873d06ae 0x1daa1abc0110d0d 0x198238cc271050a) (w 0x198600780130022 0x1cf62c485270afd 0xd5e007801306ad 0xc543dc87350eed))) (q (q (w 0x188c3f4873d05da 0x1d363fa847708ea 0x114c3a684f7101d 0x6b625a81ad0f96) (w 0x13de2c485d30ce1 0xeee2a383bb0a81 0x26b23a6c4891479 0xcdc4f3809902a6)) (q (w 0x20f420982b1055e 0x1ac435786b90c06 0x203c51a86fb0892 0x1f2c3a682c309ee) (w 0x1c6c3f486e70fea 0x10bc0d6854b0912 0x1dfa0a9c4b508a6 0xbbc06541ad8246)))) (q (q (q (w 0x2a3c3de89ff066f 0x1bbc22985270b0e 0x1a2411987230eb6 0x9142498447102e) (w 0x1f3c25a880b085e 0x12240a987ed0ff2 0x21020a9c1531016 0x11d41ab873d062a)) (q (w 0x1fba249c06d08ee 0x1fc2249c4931546 0x124c55187ef009e 0x1eaa027c1530f3e) (w 0x18640bc4493888e 0x2a4c191873d05da 0x1bd435386a10d52 0x1efc11c833682f3))) (q (q (w 0x1fec379875f0e4e 0xc8c30c417982f2 0x246c35386a90b8e 0x1efc11c80ca866f) (w 0x1fec379875f0e4e 0x85c2a084eb066e 0x14642bf82ed0632 0x16242ab826f02f2)) (q (w 0xc6618a873c82f3 0xc642d5837f10c1 0x114c24988f902f2 0x1624036847708ea) (w 0x1e64325876882f3 0x2a8c3d0869d0632 0x114c23a847702f2 0x24fc3df417980da))))) (q (q (q (q (w 0x114c22387fb1036 0x246c0d3893a8633 0x19540ab8889032a 0x28ac0608415013e) (w 0x27e2f783cb0532 0x206c50c827506f9 0xf5c1f1809f0ff6 0x17bc06081390b56)) (q (w 0x253422984930632 0x1d542e3409f8dca 0x1d7403586b11066 0x27c551858b0f5a) (w 0x1b6036845302f2 0x27e2c886150ac5 0x13e0a9806d009d 0x13c3cd8aa3146d))) (q (q (w 0x2a8c459404f82a6 0x13c036c7a50fd2 0x54c036848902a6 0x20da036c5bf009f) (w 0x24b400641798e3a 0x6560a3827b0ac6 0x1ea40368787102d 0xd2036c04f02a6)) (q (w 0x75c0de83290282 0x179416280990566 0x8fc2c785970b62 0x1bbc222861f0482) (w 0x180c3f687230eb6 0x1adc191842f06ca 0x1ae4209883d0892 0xbd437d86af0d62)))) (q (q (q (w 0x2064431880b0fda 0x202c03684890ff2 0x26aa027c04f0f9e 0x4c537406d8472) (w 0x16044f68313001e 0xd5a0a9c58910ce 0x32a0dec72b088e 0x261417d82710462)) (q (w 0x1efc37987270ebe 0x247a065c7fb101a 0x1fac16a819f11a2 0x13c426a41d79532) (w 0x165c32085b50726 0x1caa13ac41306ca 0x219c2c0831302a6 0x11dc0de41538b12))) (q (q (w 0x219c2c4884902a6 0x23120a9c54f009e 0x1f943d982311352 0x100c0fe86868633) (w 0x22fc0cf82ed0a12 0x73c1868a4e866f 0x13ac2018a6f0396 0xcdc35788891056)) (q (w 0x12240eb83190802 0x153c02787e50fd2 0x7f20e5c153022a 0x15cc2b782ed0a12) (w 0x72e22381ca8633 0x9bc50e84071239 0x10043408a6304d2 0x3041b2858f0b62)))))) (q (q (q (q (q (w 0x171c1be8413046e 0x193c30486b9112e 0x1fec3af87270de6 0x100c3f784450912) (w 0xc642008680866f 0xcdc3588a891026 0x153c02780cb0806 0x112440684891036)) (q (w 0x72c3f787fb130a 0x124c3cf40cb82a6 0x27e2065c0cb0397 0xe6428d833790b2) (w 0x153c02787e903ae 0x4560a981150196 0x146c200885900f5 0x111c08a41d78732))) (q (q (w 0x19dc13a41159476 0x1abc11a82370d72 0x204c2b786cb0d62 0x111420181d71402) (w 0xf042a7804f085e 0x1d7c39386f31036 0x2614224880d0912 0x54c08a87ef0ff6)) (q (w 0x142065c1cb0196 0x13c06581158b16 0xc4453e40cb8a9e 0x297c1cd84e882a7) (w 0x22820e5c531039a 0x10520e5c1cb01ee 0x121a13ac74102ca 0xc4c2c043578282)))) (q (q (q (w 0x7bc0e944b588ee 0x16ac4ad86e089ef 0x1dc0de454b86fe 0x75e20081d700f2) (w 0x16fe28e81cd0769 0x13c0658aa303ad 0x1c0a0ebc4030a9e 0x4407a82bd14e2)) (q (w 0x73c2df83b50a36 0x13c06581d7076b 0x5441d541d78a9e 0x16d42d885bb0c7a) (w 0x104c224809b06ca 0x1abc35c8677107a 0x1b2c27884ef0d62 0x204c50088b10ade))) (q (q (w 0x1bcc40d89850ebe 0xeae3388245088e 0x26c1b281510485 0x19dc41e841309ae) (w 0x2a2435886af0d72 0x1c9c4098a010d96 0x111c379881b130a 0x16241d58671048a)) (q (w 0x75c551825d1066 0x153c02782a70196 0x32c5518a3d085e 0x104c22488cc8487) (w 0x13bc35886af0d72 0x204c46286cb09e2 0x206c4c2875f0e4e 0xeae1d584470de6))))) (q (q (q (q (w 0xd941c982e90c81 0x19dc222841309aa 0x1b2c35886af0d72 0x1efc4628a011162) (w 0x206c4c287271026 0x19c41d584470de6 0x153c02782a7085e 0x32c55181d70486)) (q (w 0x90e0658aa3147a 0x128a174c58911f1 0x18e40af81db83b6 0x43c16085b504aa) (w 0x19dc25c856113a2 0x112c226866f1112 0x67c27686b10d5e 0x1fc454c87eb0fde))) (q (q (w 0x90c3f486db0e8e 0x2a8c0eb867105d2 0x111c4c6410f8196 0x27ac08780cb1546) (w 0x2a8c51d410f821e 0x25d2065c10f0196 0x9c4490410f8a0e 0x75e4f187c2833f)) (q (w 0x1efa121c4d10ed1 0x292c2b9425594ba 0x13b452143ab94b6 0x21bc1d545078ac2) (w 0x32e1fd80ca8757 0x20322ddc58b1559 0x1d5c2d945bf8972 0x9b22d9c6eb0e3e)))) (q (q (q (w 0x8c40f341438286 0x7ac0fa82b883cf 0x23442b041eb8292 0xedc21a41f58ae6) (w 0x26a215bc703056e 0x124426b44358462 0x142e28587da8bcb 0x188a30cc3610c7d)) (q (w 0xf8425846398972 0xf7443243e1895e 0x12c411084ac8c7f 0x192e14d896c8443) (w 0x6340ad8a4f09fd 0x253c1de418d895e 0x1e9c39a8778877b 0x1fac3fb8a510f76))) (q (q (w 0xec01e84b08d53 0x100c06584010dcb 0x364047813c8dd7 0xbae175808f8796) (w 0xbac38dc05d0685 0x7bc15d82bf02b6 0x634008851701ea 0x100c06586eb11c6)) (q (w 0x249420941ef822a 0xbae4c287fb0f7e 0x111c3f288c50f65 0xbac28386a110de) (w 0x25e416083591556 0x1ec0fe8185031e 0xf842a484ad06e2 0x7bc03f80810a42))))))) (q (q (q (q (q (q (w 0xfec08a84030196 0x118c32984ae83df 0x100c37243718442 0x14ac42c44638802) (w 0x185431946538732 0x26143df87ab0826 0x185422d81f48c2b 0xb041fd8aaf1476)) (q (w 0x298c0ba84eb057a 0x12bc1ac84e301e2 0x25640e7848f0ca6 0x7bc17683b50a2e) (w 0x7d637581150196 0xd0c1dac05d1329 0x13b42458a488687 0x15c435482eb0d5e))) (q (q (w 0x14242588359155e 0xaf40dc815b095e 0x3d40fa82ed0686 0x454065837107f6) (w 0x185637581ef14c6 0x2342d883630b1d 0xc9406482270452 0xdf4224841304f2)) (q (w 0x1c9c3f787bf0f2a 0x26143fd86f30ebe 0x1ae444483230a0e 0x15c435886af0d6e) (w 0x1c0c1d2808d955e 0x14240ad82bd0582 0xa9c25688230962 0x2a82114c2450296)))) (q (q (q (w 0x242a1b1c015053a 0x5415e81590e36 0x12bc284808c86fb 0x23616082450296) (w 0x52404684ab0a85 0xb7415b83a507de 0xddc1b1837d0e06 0x3d41fd86150452)) (q (w 0xbb4153837114c6 0x238c00c811503de 0x2360fa80cb0dd6 0x1fc1f0818f0641) (w 0x7bc37588e3011a 0x56c257408d8196 0x1f04048877e83df 0x12b20fac7fd0f5a))) (q (q (w 0xafa114c3df07c6 0xbec3df42b789ee 0x222428382ea85bb 0x206a175c56f0d5e) (w 0xd6417588150cea 0x6e40ad85090962 0x29140c6831d0582 0x4ec09c88d9057e)) (q (w 0x238c008847301ea 0x32c08a82290dd6 0x12b2046c08d08a6 0x63629a807906d6) (w 0x2124175c51f09fd 0x234065858910ce 0xd8e2008a8c8643 0xd0c0ad82df011d))))) (q (q (q (q (w 0xd8c15d82bf07f6 0x12d447b85850806 0x1fc23b831301ea 0x23e065808d0642) (w 0x25b216fc52d09d1 0x62414d83218dfe 0x8861bb822086fb 0x25ea239ca3f0f95)) (q (w 0x1d12255c261114a 0x109c43944f78fba 0x18562c485568a5b 0x205a319c51f10a1) (w 0x287a329c81109da 0x14d40c346a18842 0x24642a841878d42 0x12dc47287b88d43))) (q (q (w 0x51c13d800c8d53 0x6560ca877a801b 0x20343d28a030f95 0x6be15081ae8dcb) (w 0x1e4a150c5630ef5 0x1c0e37486eb933e 0x62e18a818b04d9 0x1a2425b82eb0c45)) (q (w 0x1c6e0c483728d13 0x1f0a38eca750d21 0x100c0c6471f8986 0x282c3f7418d91c6) (w 0x28ea39ac7ed0fd6 0x1d1634885df0826 0x61a3a6c447102d 0x21043f74187831a)))) (q (q (q (w 0xd942c7418d8f8a 0x1d7625b88b28eaf 0x107c0c3876992de 0x1d343f6478f87ea) (w 0xfd420f878f0e9b 0x1f2c11983d2883f 0x12dc1e9c6930f4a 0x61c20f804f0f0e)) (q (w 0x20742a883f508e2 0x149c2c38787150e 0x11c41fa841f009e 0x111c409478f830e) (w 0x90411f87568f4f 0x13cc2d8861f0826 0x177c226891b09ea 0x13ce34986911112))) (q (q (w 0x1d5e2a882930ee1 0x1fa43e287ef09e6 0x1d1c38887eb134a 0x3143be44f38db6) (w 0x7fc3e8823f006a 0x124430f84470136 0x268c3d388751122 0x177c3338a3d082a)) (q (w 0x1a4c34886990e8a 0x12dc2ce8776806b 0x1e3c279803503ff 0xfd420f804f08a6) (w 0x1dca01ac18708e2 0x1e843aa82c302fa 0x149c2c38787150e 0x28ec1fa87e50f8e)))))) (q (q (q (q (q (w 0x61c20f804f006a 0x23ea01ac47107ea 0x155425983bb0702 0x1cf42c4821f042e) (w 0xfd429380350196 0x9f4394403588ea 0x87e2c385d282fb 0x9f42578191103d)) (q (w 0x114c1fa87450aa2 0x87c1a7853108e2 0x1d3401a895906b2 0x6461fa8035043e) (w 0x13c3b4821f0069 0x11c401a81cb0322 0x11d41b8403587ea 0x6461fa80cb08ee))) (q (q (w 0x1cf20e5c03112bd 0x1a2201ac0350322 0x64601a847508ee 0xd40c882eb0195) (w 0xd61fa847508ee 0x252a0c8c6110541 0x149c42242a1806a 0x3e45484381806a)) (q (w 0x1a4c34888890dea 0x61c1fa896e883f 0x1d340c383810eba 0x1da20c3c3f50702) (w 0xd4428438187ea 0xfd40c380cb0a6a 0xf860c283e0830f 0x161c25a884b0c45)))) (q (q (q (w 0x61c15084b708e3 0xf4c2a84475806a 0x11de25b878704fa 0x1e1c40e875511f9) (w 0x11d423b87b90922 0x11d615088090542 0x13c2c384b514f1 0x61c01a83f508ea)) (q (w 0xf4c47344758542 0xd42388787106a 0xc3c42643d3830e 0x18d438e88e688e3) (w 0x1e1c41a884d062e 0x124401a818708e2 0xd4150884b07a6 0x3c33442a188ea))) (q (q (w 0x212c18b89af0a66 0x61c01a82a1109a 0xd423a8a8508ea 0x27e40c283728543) (w 0x131426187890faa 0x147c2c183f502a6 0x183c3be4153806a 0x147c2c182ed0f7e)) (q (w 0xa840a98447006a 0x54e1fa82a11476 0x118c257818504fd 0x54c28f841f0aa2) (w 0xe020a9c3f50542 0x54e0a9827f8542 0xdce07a83130575 0x56c14a82970dd1))))) (q (q (q (q (w 0x3d41b982bf0686 0x147c292854b06c6 0x61c01a8715061e 0xd0e0a9825d0542) (w 0x160c17680830ee1 0x1f1416380350a3e 0xfd44b783f50fde 0x27e21a1c2a10686)) (q (w 0xc5c39589d507c2 0x61c01a851f0b06 0xd0c22382a102a6 0x9ec3bd415384fe) (w 0xa840a9874c84ff 0xe6419b415387ea 0xd454581528543 0xa8629782a0866f))) (q (q (w 0x54c1a1c5190b05 0x61c0de4363806a 0xd8c18983f5066e 0x13fa0dec1530542) (w 0xa8647b8529062e 0x26721b1c625095d 0x5f412a405980b2 0x28dc35086911062)) (q (w 0x14a417684af02ea 0x6f40a9803511ee 0xcdc3b483f5066e 0xc5c513417d87ea) (w 0x54c0be82a10686 0xd8a0bec035030e 0x7c61cc885703e2 0x13a4016840300b1)))) (q (q (q (w 0xb61cc852f00fe 0x13ac25b8a770dc9 0x14bc0f88993005a 0x54c0c3833702fa) (w 0x184446e402d837a 0x238419c40598472 0x19f42c7848d030a 0x5ac0b180b30b62)) (q (w 0x1bbc222868d0f26 0x924125875b0e46 0x1641d382c30c0e 0x1fe44ff82c30892) (w 0x65202cc7bd0472 0x2a541a681170152 0x1643d440b38012 0x26fc1c583970166))) (q (q (w 0x1f3c3fc83f50fda 0x4cc09782ed0a52 0xa843de88f710da 0x205c0f4819080b3) (w 0xa843de823900b2 0x14a43e787f9030e 0xb402788f705da 0x54c0de803507ea)) (q (w 0xb4027852903e2 0xfec1fa8153037a 0xdda027c589005b 0x13c4a44059867e) (w 0xb41fa80cb006a 0xd62938a86805b 0x4c00780110cd1 0x1db40f3879a809f)))))))) (q (q (q (q (q (q (q (w 0x23dc18a82a08167 0x13f43568540822f 0x47c08e8260825f 0x19ac3098106823b) (w 0x15a208fc28505f6 0x232099c5670a6e 0x19720a9c80707ea 0x2a40a980dd02ca)) (q (w 0x15542dd87f081bb 0xfdc1fc867a82a7 0x89c17885ac82cb 0x61e25b881682fb) (w 0x64623f802d0905 0x24b400641398272 0x126430f400d8122 0x163c16985b08123))) (q (q (w 0x201421b87ee832b 0x20ec47841bd8e02 0x1b241bc41e7880a 0xe241f983f90a76) (w 0xa86261881883e3 0x1eba19bc58b1109 0xce63cc876b0f06 0xcfe4a0884f0ae1)) (q (w 0x1df43ca83bf0fa1 0xd8e17d87b6869b 0x20021b9c6bd0fe5 0x213a1bbc80509da) (w 0x2a5a19dc8f30676 0x131c3c643798916 0x1ae42c882548703 0x2ab422d88bf0d62)))) (q (q (q (w 0x9560c6833b1476 0x63412a84470ef9 0x22bc3da42559546 0x23c08a81bc8733) (w 0x176c3b8411584aa 0x227c4eb4255888e 0x1d7c1a68981058a 0x1e540be87270de6)) (q (w 0x1efc3f7881b0efa 0xcec31586b104aa 0x217c2638a6482fb 0x1efc360872902ea) (w 0x7a208ac1150f2a 0xb1c44485070a2e 0x297412a82390c52 0x28dc0be8613022a))) (q (q (w 0x4560de808f0676 0xb42c481790379 0x1f1424d87e682f3 0x5f63d987710fe2) (w 0x5e60bc8aa30229 0x10444a814712e1 0x1fcc3ba878d0d7a 0x228a0f4c967100e)) (q (w 0x1efc40d87fb05f6 0xd8c0f442558efa 0x153c12a843b100e 0x2a8c1fa88b70846) (w 0xb042ab826f02f2 0x154c206825883d3 0x9ca12ac17903d2 0x1a3c0db834d8032))))) (q (q (q (q (w 0x154c12a825303f2 0x5e4213842303d2 0x7ec42d819283d3 0x9cc0db815703e6) (w 0x5e4211842707ee 0x31c44a897082af 0xbec0a3827b0082 0x206c4c287fb0fc2)) (q (w 0x64e3be87950f7e 0x8f406489e70139 0x16d42e685970172 0x1dbc0bb81ed01fe) (w 0x268c2c887670dfa 0x1ae4333832301be 0x1ad435b85dd0c26 0xbec462845b0d62))) (q (q (w 0x108c20282450eb2 0x276225844d084e 0x27405cc3f50f6d 0x96a04ec43b0daa) (w 0x20c42b187d301ba 0x51c02080e10bb2 0x1dfc3f181e70daa 0x2743e0879711e2)) (q (w 0x55c0c98427080a 0x2a8c211842703d2 0xfcc0bc409d82f2 0x55e1fa817881bb) (w 0x1dd41b185450ae5 0x1cb440387b70fe6 0x37621d80dd02ae 0x384309819d04c9)))) (q (q (q (w 0x189c2ec86b10656 0x1fec44a80c7117e 0x206c0a382fb130a 0x1df43ca87bf07e6) (w 0x2742ad826f01ba 0x156204ec1791546 0x51c26f8041018e 0x1efc40287e10ff6)) (q (w 0x259a020c77d0f2a 0xb42a7843b0702 0x1d9413788850082 0xb430a85890816) (w 0x1060bc8aa3013a 0xb9446286570ac5 0x3762a288c4813b 0x2743e3815788b6))) (q (q (w 0x13dc3e9409d8d76 0x27440d87fd0efe 0x27614e892f05d2 0x111c3be8985013d) (w 0x5de51d818d146e 0x14b404e80470365 0xba414e892f02ee 0x261406e409d8082)) (q (w 0x55c0b240dd9036 0x1004201801a82ef 0x6e3fd843b0fe6 0x1dd420084030cb1) (w 0x6c0bb877d0876 0xa7429680470366 0x6c04781bc8037 0xba414e892f013a)))))) (q (q (q (q (q (w 0x10ec05c401b8082 0x24bc00d87bf14ba 0x6f200dc041053a 0x24bc00d842307f6) (w 0x6e020829d10e6 0xa6449780bf0379 0xdf400d40418036 0x2e6389881a813b)) (q (w 0x1e3405fc28f1261 0x2fc3ca41778eea 0x2fe0bb843b0efa 0x106428483590959) (w 0x176443785df0ade 0x30434780a9017e 0xa641e585ef031e 0x63c1fb803a8153))) (q (q (w 0x1c3405c80a90dfe 0x108c49786150e5a 0x10404e8697110e 0x1041fa801b0532) (w 0x1df406e87be8037 0x8bc02f81488077 0x1f0401687b68083 0x1d8a04ec45b08aa)) (q (w 0x7da054c74f005a 0x1fea020c3bb0082 0x2fe211803b8076 0x32a06ec3f30075) (w 0x6f40468a9d022a 0x23454e887301ba 0x2fc06ec0dd037a 0x4563528944817f)))) (q (q (q (w 0x4c00784370d0d 0x5de06587510022 0x5e61368051063d 0x3c01e83bd02ed) (w 0x25ea0bbc0110026 0x9b417688bf1256 0x1cac1f98945031b 0x218434e82850b16)) (q (w 0x51c0bb85ab06fe 0x1a020c9c53f0d3e 0x14fc0c9818d02f2 0xdfc430869d050a) (w 0x5dc1f989450b56 0x51c00780110026 0x115448141798d3e 0x1d4431186610922))) (q (q (w 0xbac0148765009e 0x6440bc88cf005a 0x16ac1bf88610d3a 0x4c0bb83f3128a) (w 0xe120bbc00f0022 0xdfc2584179884a 0x44009800f007a 0x8c408f418d8c72)) (q (w 0xf401b8178823f 0x19840088013001e 0x10dc3a84037831a 0x1a7c0ab853f005a) (w 0x44009800f0d0e 0xf60bb86e1128a 0x1d9429f81570d3d 0x5dc3708945007a))))) (q (q (q (q (w 0xda01ec18d0cc2 0x254a01bc03d07e6 0x45201ec9f508ca 0x44007845b08ae) (w 0x24a443641158026 0x7845134177806e 0x44007868302ee 0xdc43685ab0026)) (q (w 0xbb4136417791ca 0xdfc45785730d06 0x4c008800f0b56 0x5dc348886f022a) (w 0x41a08ac03710da 0xcd41ca4177850e 0x5e623286f90826 0x23f20c6c4f90125))) (q (q (w 0xa1c2e9804f0916 0x1a74014803710da 0x440078587111a 0x3e08a853f0026) (w 0x1d44007843b0e55 0xa2c08a853f005a 0x1bea007c03710da 0xd04258401188ae)) (q (w 0xf8c2c0401384e6 0x2962014ca090afe 0x91416182491392 0x3a01bc5c50c0a) (w 0x84c2b9404f862e 0x1c6c00741158ade 0x10220c9c315062e 0x19920cec5930662)))) (q (q (q (w 0xc00e82490212 0x1b3c4fe410982c6 0x21a44fa41b388ca 0x8e43da41e193fa) (w 0x21e437641e78f8e 0x148c290800e83d3 0x7ce0c488c883db 0x12020fcc4c30fc5)) (q (w 0x17427d85430766 0x31c2cf405d8a2e 0x22ec3bf87fd0502 0xd640f987c11032) (w 0x20640fc8517095a 0x7ee440895883f3 0x8be20783f30859 0x3a11ec4dd0959))) (q (q (w 0x1de03b807b00f2 0x8f203cc4030802 0xaf203dc3b71102 0x11ec007423d839e) (w 0xc4c188800e84a7 0x99614e892e84ab 0xcec13a808f0e59 0x2c43fe800d018e)) (q (w 0x54c3e0877f084a 0x1eb4202892f0536 0x109c4aa400d84ca 0xc7a006c00d0fe2) (w 0x1da03fc07f0102 0x22ba0a9c3ff07fa 0xedc1ce4265886a 0x139a139c4e309d2))))))) (q (q (q (q (q (q (w 0x1ca213dc4e307ba 0x3a145c23913b6 0x2da172c51b0a3a 0x2de07080e3012a) (w 0x62414b86ff128d 0xbae0c4832081c7 0x57c3f8815d02c9 0xabc48b81ad0372)) (q (w 0x171c2e2861d0c0a 0xfc43e982c30466 0x62417684b1095e 0x1eb40f988150916) (w 0x38c175829b1032 0x3542cf87fc82cb 0x12c4257835903da 0x59413680c11032))) (q (q (w 0x624175826f0536 0xf6060803c82cb 0x1eb20d6c13b0321 0x1e844b0845b005a) (w 0xc5e23286fa8623 0x7450e819504a1 0x6562c58564803b 0x1e1218fc3010aed)) (q (w 0x3ae263878101d6 0x23ac007813b0afd 0xc8601a851f1296 0xd063e982330f59) (w 0xda1bfc9911095 0x149c42840378466 0x15f21c0c00f0322 0x1f121cac57f0276)))) (q (q (q (w 0x67a059c7af0166 0x10dc3d187b706e6 0x67e3aa854d0c2e 0x114c3d085910f31) (w 0xbb442a884d0246 0x17e40598383033e 0x15342f4860d0c2e 0xe041ca851f0ce2)) (q (w 0xb42c580290eaa 0x257439b419f873e 0x57c1c8838d01ce 0x6c40a784d5037e) (w 0xabc06f8a9706e6 0x1c40ba80330562 0x19e42f0860d0c2e 0x171c2a6828b0c3a))) (q (q (w 0x2744b140338eaa 0x1ee43da87b106c2 0x1f0c22a86188363 0x1e6c3e387cb0f92) (w 0xe0c17780328707 0x147c02386710362 0xe543b285090a72 0xe7c0148381033e)) (q (w 0xb0427c84eb005a 0x20cc3aa81950ace 0x155c137888d00a2 0xc7c15a40338b16) (w 0x5d40fa8a97069a 0xa2c35886170bf2 0x11e2e3854d0bd2 0xe0a0cfc3e10441))))) (q (q (q (q (w 0x67c33881b1008e 0xfe403b80d9027a 0xcdc396847d07ee 0x1d54089811107ea) (w 0x13e42ab826f111a 0x20cc019833b0636 0xd542c5856700a2 0xce43e04047832a)) (q (w 0x67e21b896881b3 0x1e743b7874304c5 0x183406f817d033e 0x1d54065854d0bc2) (w 0x10bc21b817c833f 0x6042f685e30132 0xac4157814f0412 0x364059826104be))) (q (q (w 0x1874315860d0c2e 0xcec3aa85c70a9a 0x1d544bb87ae8133 0x67c252809881b3) (w 0x1de409187ea8133 0x12c20a7c8830916 0x3040ba813d083a 0x1814418826104be)) (q (w 0xdd41a7800f029e 0x10a406c80990ce2 0x44416080fd008e 0x22343aa81970226) (w 0x13e42aa855704de 0x20cc019833b0636 0xd542c5856700a2 0xde42e24047832a)))) (q (q (q (w 0x1dca04cc7551062 0x53c268806d08b6 0x26431386050166 0x1094213800d01b2) (w 0x22343aa82c1008e 0x13e42ab826f0aaa 0x14441980330676 0x360ca858b0ace)) (q (w 0x1d9a019c2430f35 0x1f5c47684c70f06 0x9bc35b83230066 0x5a44ae87d68067) (w 0xcc2b940478c12 0x102019c56b0e5a 0xd428f894b0452 0x12ec26387e30fb6))) (q (q (w 0x10428f88ee8133 0x1e5c01a814906fe 0xa7c21385050132 0x22342ab81950aaa) (w 0x1f2204cc00d0b16 0xc2448a40b385ea 0x1ac4116868b0872 0x1e143b680470c56)) (q (w 0x1e6c39f870b0da6 0x1e2c50b82f505fe 0x2640198a390166 0x13e41fa8423084e) (w 0xb04446805101fa 0x340ca83550ace 0x162c2aa855704de 0x122c00087cc8067)))))) (q (q (q (q (q (w 0x75c3ea40479106 0x34446805101d6 0x2aaa04cc0330b16 0x3404c8429073e) (w 0x266019858b0aaa 0x20543e9848b006d 0x10dc3f440378f5a 0xc844d984bb0ffe)) (q (w 0xdc01680350292 0x9bc028850509f2 0x65404c829f0066 0x342c5888d0aae) (w 0x8d40ce8826806f 0x11b432881150826 0x182c43785df0b8a 0x30c06282510c0a))) (q (q (w 0x1db422d82750162 0x1d2439f870b0da6 0x15ac035879b0f8a 0x1e8400087c681b3) (w 0x109401b804701b2 0x155413780330132 0x159c160800d0aae 0x65427c8051111a)) (q (w 0x22b43c140018b16 0xf7c317400d8d1a 0x4ec0c880290c86 0x9e013852912ae) (w 0x12ba019c38f1209 0x164201bc8591266 0x32a023c4870cc6 0x111c3b840998036)))) (q (q (q (w 0x111c43587c481b3 0x264016808d153a 0xe1a046c3fb0002 0xfd4046409987da) (w 0x27604e87b4811b 0x28b43b582850f31 0x44e0f684b281d7 0xdc209ec145090d)) (q (w 0xb544c4414f8276 0x9e41188169020e 0x3c2958548820f 0x60646a855082fb) (w 0x1da0cac91b146d 0x1df20cec3f907ee 0xb7440d419f828e 0x201422a87fa8363))) (q (q (w 0x1dd421f877c83af 0x5406b41f58ee2 0x5600a80fa81af 0x1da00bc01701f5) (w 0x3dc03b40a7814e 0x3ce079807681ef 0x138203bc0bb00ed 0x55c38940bb8a52)) (q (w 0x8262ae86f481f7 0x652110c2310955 0x273416541958aba 0x90e25b87ca8453) (w 0x2592128c2fd0ae1 0x81c2de426185fe 0x16244194275879e 0xa2e060841a84f3))))) (q (q (q (q (w 0x28da14fc46106ad 0x1f2215ac4050002 0x43e8843b07ea 0x35a15ac2b50f8a) (w 0x86c01340d7826e 0x11ac17f8572804f 0x86e17d8176826f 0xe601c8131002d)) (q (w 0xe601c81310029 0x4a2165c4ed0fd5 0x8ec048412988de 0x8ee22382ca8123) (w 0x8ec21d83f506ed 0xc34089423b8aba 0xb2e0c484b28227 0x25fa129c47904a5))) (q (q (w 0x31420a42dd85fe 0x3e439c431b88ce 0x88e1118a10863f 0xc8605a8003140d) (w 0x4dc2de830908d1 0x12dc0fc880e866f 0x138a1a7c54f0e1e 0xd644be43578a2e)) (q (w 0xde6554801086e3 0x14021bfc3df1059 0x251a0a7c82d029e 0x30c41443838326) (w 0xc2c00740c5818a 0x2e2185c2b9061a 0x4557800107ea 0xc3626187428173)))) (q (q (q (w 0x245a1c3c4890c3d 0x1d2a1cac1a3093e 0x189c43783f3117e 0x21c16682f50652) (w 0xe7622387470112 0xe741cfc43b0151 0x7d62ae81f4873b 0x48c0fa83570195)) (q (w 0x181c1668233080a 0x42421d85f48247 0xce406f859113ce 0x181c12282a70e32) (w 0xec411989bb073a 0xb3448f888f0206 0x299c0dc823b0246 0x20ac275860305ea))) (q (q (w 0x1ac435c85dd1112 0x40e37d86b70646 0x249c4d384b911d9 0x1bec35b83230206) (w 0x914153872d0e1a 0x8ec1ab856b0aba 0x180c17a8a670372 0xfcc444882b09d6)) (q (w 0xa9c1c384728207 0x40c3038233048a 0x299c0dc823b06ae 0x20ac275860305ea) (w 0x1fa2081c3f51112 0x48c1ab8103070e 0x13ac53381b90476 0x2224119882b05ea))))))))) (q (q (q (q (q (q (q (q (w 0x1a407741038c06 0x40c01680b88213 0x1c4a0fac7010247 0xe02081c1230206) (w 0x6e427283db07e6 0x15fc176813b14ce 0x13ac2c488cf0a32 0x68c11d860303ea)) (q (w 0x200a081c1031112 0x181c444843b072a 0x2ba091c02d0206 0x494533888f0212) (w 0x8cc056861f01de 0x222422781a30c06 0x17dc19081c7087e 0x166c2dc85e70b9e))) (q (q (w 0x180c11982d91386 0x68c1d88021073a 0x93c44482cd0216 0x8ec2658607059a) (w 0x2be11988890346 0x2ac391848d1419 0xe7430f80af051a 0xec4010895d0206)) (q (w 0x93c444810b0346 0x863038233059a 0x187a055c2850169 0x68c0108233093a) (w 0xd3c40c40219112 0x2e415040af8172 0x2e44a840b58fc6 0x4bc10a81488207)))) (q (q (q (w 0x27a2084c4e30a82 0xa2439741258002 0x5a40448085034a 0x18b41418ab0810b) (w 0x5d404282d50b42 0x1cdc092875f1192 0x2ac2042c9e90036 0x1cdc16a8283041e)) (q (w 0x13b4000875f0036 0x1242d980010ebe 0x134031806500ce 0x2164f480850096) (w 0x13404284bb0c99 0x19402580670092 0x10dc3a3408580c6 0x496149872e8113))) (q (q (w 0x4be22a845b0151 0x49609781250be5 0x1d4c092885f0e95 0x1d2a09dc30d096e) (w 0x1d4c0c2812502a6 0x4ec0428733096e 0x1d2c0978046824b 0xa6c044873b110a)) (q (w 0x1d7c2c285570e5e 0x22c3b180a9073e 0x1ccc092875b010e 0x22e445f4047810a) (w 0x226043808b025e 0x22e09280010eb5 0x1d7c21d83fb0e9d 0x9c4110412f8116))))) (q (q (q (q (w 0x4ec063872e8277 0x22c3af808705f6 0x21e023812f0e96 0x11c04482ed0c95) (w 0x21c39d812f0e96 0x4943ad80850e66 0x11c00d8736808f 0x1d0a023c1250eb6)) (q (w 0x10ec3af40878972 0x249c04340898116 0x21439981570e76 0x19c024804d0c9a) (w 0x1d2c03180650096 0x32c054872f025e 0x1d6c02380890e9e 0xc0c0214047824a))) (q (q (w 0x53a00fc047003e 0x1e8a024c4ad06fe 0x6740de404b8036 0x12bc0c2802d009b) (w 0x200a024c5290092 0x8942a340638002 0x23ec10b888a80cb 0x51c454855080cf)) (q (w 0x94a017c02f0062 0x23438b4031806a 0x21600087270876 0x2143918293005d) (w 0x5cc4e5402f8dfa 0x1f3c0c087c6810b 0x22638487ce810f 0x22e13580d704cd)))) (q (q (q (w 0x16c2054c4c30fc1 0x11c2ca40d7808e 0x4be02385b4824b 0x166a0a4c0470b71) (w 0x11c037414f808e 0x11c2db406f805e 0xbc2de4181805e 0x11c2e041a3808e)) (q (w 0x11c41341a5805e 0xbc2c741c7805e 0x83e017859683eb 0x166210ac02f0b25) (w 0xbc0034217805e 0xbc02386c6800f 0xbc02389d68443 0x11c017822884d7))) (q (q (w 0x9c602389bc8453 0xae01780470055 0x1be2144c02f0d99 0xc22146c02f008e) (w 0x39a150c02f008e 0x2402073c02f008e 0x2422166c047005e 0x4fa181c047005e)) (q (w 0x11c131413f805e 0x72e02381ca84c7 0x47e023802f023d 0xc26017804707a9) (w 0x5e6023802f02f1 0x5de023802f02ed 0x76023802f0039 0x41e023802f020d)))))) (q (q (q (q (q (w 0x9d6023802f04e9 0xce023802f0065 0xc360178047066d 0x31601780470189) (w 0xbe01780470435 0x35a023c1a301ad 0xb4c502421b83ea 0x1154016880285a7)) (q (w 0x1f22190c7f910c6 0x1e1219bc7a3105e 0x13a19cc7970022 0x6141a6404f862a) (w 0x37620580dc830b 0xc5603785ff0455 0x4a0c2c1850339 0x4e0ce83f3031e))) (q (q (w 0x35a1a6c50306a5 0xf5c0fb434f8c7a 0x1062c488510082 0xca1a9c2ed1049) (w 0x642019c1c1037e 0x1ffa0c8c08100fa 0x259c2ad41bf896e 0xa6c25c83578a9e)) (q (w 0x201405c811f0f6e 0x1fcc37180010b12 0x3ec402411f87e6 0xdf43db80010b12) (w 0xfcc3f9811f0ffe 0xd5c4b4804b01f7 0x12e07d87a3053a 0x440280550275)))) (q (q (q (w 0xdcc0a381570172 0x1e8c44287b70fe6 0x25a402588f906fa 0x1dd402586ab0fb2) (w 0x12e2a78063037a 0x10140de40558d8a 0x15207dc54f00c6 0x7f40ce40558036)) (q (w 0xbb425d87ff0a2e 0x1dd41f987f31342 0x3ec3f3804b0f1a 0x1543d182d50172) (w 0x47e2a78063100a 0x1b8c3db8363020d 0x7c2083c04b0f1a 0x259c2518555068a))) (q (q (w 0x1a9c263866f0fb2 0xddc245891f008a 0xb54083811f1002 0x1e3402a87a302d2) (w 0x201407d87e70096 0x3ee05c854f00c6 0x3ec15a805500d5 0x18c0de40558096)) (q (w 0x131c3ec87650a9e 0x12e02580550f1a 0x3ee3c68063936a 0x19e28f806703ed) (w 0x41e16b81b50d45 0xe2204cc36d0131 0x44401c411f87de 0x1f418982b68277))))) (q (q (q (q (w 0xb444281bc836b 0x64402041f18b12 0x2032020c51f0c66 0x1f840f880410982) (w 0x8c418f40418f2a 0x12417682790f7e 0x7c43fd85891116 0x16fc02082e90f56)) (q (w 0x1aac0de40418fc2 0x1062c48041005a 0x1fbc0478a9b0569 0x2fa024c0411036) (w 0x68c4dc408f8082 0x23a0f8c3c5017f 0xa8406b41f786fa 0xc74284803c84f3))) (q (q (w 0x1540c78a63095e 0x343e883f5033a 0xa641f987ab0ff6 0x109c04c889b01ba) (w 0x1e5402284c70fc2 0x1df4020881b03ee 0x203446383b8801b 0x109c398403d801a)) (q (w 0x23c006880d007a 0x3406581bc801b 0x1eac02481bc807b 0x1df4006803d0036) (w 0x24e43d8400d8002 0x3bc2f181c68037 0x1060698252807b 0x1902022c63f00b1)))) (q (q (q (w 0x8dc0764049841e 0x16621d880c80ab 0x10ec3f483f50095 0x6000880d1166) (w 0x202a047c1970dd1 0x23e04780018002 0x265c09780951131 0x1a4441881dd04ee)) (q (w 0x181c125869b0646 0x26613e82310d26 0xc9a065c2050659 0x1a4441882f9023a) (w 0x97a069c69b0646 0x13a06ec17f05ee 0x147c44582cb07be 0x24d43aa40ed9296))) (q (q (w 0xa4c3ba40ef8f0e 0x12c25b8802823b 0x1ffa0fbc7ff02ff 0x131425b878d03e6) (w 0x20043db804b1006 0x816124891f0462 0x201447381230d25 0x48e02588030b0e)) (q (w 0x12c401851f037d 0xf040e081ca837f 0xbb40278997055e 0x27bc20c81bf0afe) (w 0x177c30187f30246 0x1a6c19189d30d22 0xa1c11982c30496 0x1a4c303804b1006))))))) (q (q (q (q (q (q (w 0x212c027412384ba 0x19419241bf909a 0xb0c473869b0646 0x200c2c387c9050e) (w 0xf5c2bd82ed0096 0x1e8a032c1bf009e 0x1962c38065111a 0x78c1d682f1027d)) (q (w 0x42c3ba81470ba2 0xd841b389170496 0x48c30386670646 0x239c34986990d36) (w 0x1e8c11982870586 0x1ffc28c88010f0e 0x1fcc032888b0afe 0x1b8c01a81bf04a6))) (q (q (w 0x1f242c3804b1006 0x8940d7878c806b 0xc940af81750332 0x20c419189170d0a) (w 0x1a4c348869b0c0e 0x1edc177827d11ce 0x12c40182c3048a 0x8ac2fe85d680cb)) (q (w 0x243c3ba40cf819e 0x1bec01a88068217 0x1a44010886f100a 0x200c03288e70d26) (w 0x762032c7c90096 0x26c40828289012e 0x2cc2378325064e 0x1a444378603100e)))) (q (q (q (w 0x181c125869b0646 0x1f2411982c30d26 0x48e0258803050e 0x11640ee83150649) (w 0xbbc06980dd097e 0x6fc4a587b70ffe 0x8cc03284530246 0xb0c0258803050e)) (q (w 0xc8c34888310c0e 0x1a4c01088050d36 0x6fc3db40dd8f92 0x841918805025a) (w 0x114c08586930d36 0xa9c025880300ca 0x2014010887a8217 0x12c4018287037e))) (q (q (w 0x12c47388028043 0x25406d80ce8247 0x77419282030332 0x245c125868500e2) (w 0x34c30388310646 0x1a4c348869b01ba 0x843db82ef0246 0x12c40182870216)) (q (w 0x861618233054e 0xa9c010845300c9 0x80408d89ce8043 0x77419281a1020a) (w 0x92c15789b1064e 0x18243018323122e 0xa1c35886af0d6e 0xf2032c2c30466))))) (q (q (q (q (w 0x83409380970202 0x180c12582af1362 0x8cc31586290c12 0x51c44e403d8586) (w 0x92c11489b1028a 0x48c34986070c06 0xc9409082750b92 0x1bec44f803d064e)) (q (w 0x201c05980651282 0x12c40182870042 0x861618233054e 0x1dd201ec13b0571) (w 0x12c40180658502 0x12c08e880280e3 0xf241a78392812b 0x135c26c84970752))) (q (q (w 0xafa059c20b012f 0x36e18580cf8276 0x1b72080c23b1235 0xd2406b820f046e) (w 0x41650e8409075e 0x200a085c51f0e29 0x2ea08dc04b0aa2 0x13ac08b833307b2)) (q (w 0x222448f891b1002 0x254163811b0d26 0x42c3e4894b100a 0x45c0c480fa822f) (w 0x114c1878034822f 0x161c4454035822e 0x4e201ac0350237 0x13418e818f149a)))) (q (q (q (w 0x48601a81170082 0x4842bc802706ed 0x1a4c44482a71236 0xd440280950aa2) (w 0x9e0258803022e 0x1f24187894701f5 0x5a410240fb804e 0x222413681890f1a)) (q (w 0x2542a886930c0e 0xb5401387c9061e 0xd407d87a3100a 0x1052013c04b1006) (w 0x177c01380358182 0x200c04a85510d22 0x114c02087f30096 0x4d40da4027822e))) (q (q (w 0x20c418382cc8083 0x3ee230869110de 0x200c0ea88b70e09 0x304133826f0096) (w 0x7f208bc31d031e 0x236c0ea41218a2e 0x1a44025880310de 0x4843e488030aa2)) (q (w 0x201c08b87b70096 0x200c08b87b700ca 0x63c37f40658096 0x1c613780710f6e) (w 0x1a4443788bf03a9 0x200c40380710aa2 0x19603282ed0096 0x1c603285290959)))))) (q (q (q (q (q (w 0x641ec81ef04e5 0x1c401b80650a52 0x5201bc0650a52 0xdc0fb40158222) (w 0x19604a8550806f 0x200c3c388e70f45 0x24d406e40718096 0x1c40ea87870f46)) (q (w 0xc72038c04b1006 0x1ffc17683630182 0x177c5448573082a 0x1a4403240dd90de) (w 0x1c440388b701ba 0x200c0ea80371002 0x49411040658096 0x1b6422584f505e2))) (q (q (w 0x1c622682c71236 0x2ca065c0cb0db1 0x214c04b40b38426 0x157c059832b04ea) (w 0x35c2f881a30196 0x11342258485020e 0x1a6c19186930cee 0x116422e80710aa2)) (q (w 0x1c62a886931112 0x25e01b806506ed 0xcc4251806302d9 0x122c30f809b03ea) (w 0x4bc2f5866d0dc6 0x158441582d701ae 0x1c420a8413012e 0x22242ef844d0896)))) (q (q (q (w 0x2542a886930d22 0x1b8c0ea8065100a 0x20040a5804b1006 0x7343a84037806e) (w 0x25cc15d82b901e6 0xa1c1bb86a280c7 0xb542ae804b1006 0xed403140658996)) (q (w 0x12b4189836b1102 0x23a405d800b02fa 0x13ac28c817f0ffe 0x48c34988891056) (w 0x843e482450fb2 0xf42031c8010aba 0xfa43f9835f0a26 0x71c33f845304a6))) (q (q (w 0xbdc0a481250686 0x26406981e505da 0x1edc1c5823106a2 0x1ffc01380bb0016) (w 0x843e488070dc6 0x13ac34a880105aa 0xa1c2a886930c0e 0x18a013c04b1006)) (q (w 0x9c0258803097a 0x18c351844d0896 0xb54380840500ca 0x12c4018287100e) (w 0x8449a87c8804f 0x12602483928043 0x9c4028021100d 0x843c387a28043))))) (q (q (q (q (w 0xdc0ce4027900e 0x7c2e680b6806f 0x41c226844b025e 0x1a6434d88a70646) (w 0x1b8c3ba81470aa2 0x254202804b1006 0x200c01084c3032e 0x266401388050096)) (q (w 0x9c0de804b1006 0x21e436c86fa803f 0xfcc3f3402185ea 0xcac10381c704e2) (w 0x1a6c43783231282 0x117c24285510d22 0x15ac371872d08c2 0x200c01082c505ea))) (q (q (w 0x7c17a88710096 0x200c08e804b1006 0x43416d40278096 0xc9c13a81df0c42) (w 0x154434d83230656 0x200c14982450aba 0xc0a031c1470096 0xcac10380658896)) (q (w 0x1b6434d82d70646 0xa4c00f86e30aa2 0x1c60a3804b1006 0x15c403880631009) (w 0xb743ba80270ae6 0x4c435f4063803e 0x1c612b82690142 0xa5c04280370141)))) (q (q (q (w 0xb8400f836300e2 0x1f244498245066e 0x21bc03182ed004e 0x11341d680d6804f) (w 0x22ac08381a300ca 0x1a6434d86670646 0xbf401388050aa2 0x1b8c43782dd00c6)) (q (w 0x12c4018293003e 0xa4c43e8775028e 0x9e02588030eea 0xcac168820704d5) (w 0x1f9c1438147132e 0xfcc02588030dc6 0x15c444f87f30eea 0xb7434d8323117e))) (q (q (w 0x1e8c091869110de 0x23d2031c01f004e 0x1d0413880d105a2 0xde01b87e680cb) (w 0x71c0d285d500ca 0x181c37181471156 0x1a6433388a70d26 0x48c348886f05ba)) (q (w 0xbec17e80270f46 0x1dd4208801f00c6 0xfac09e845080e3 0x2b405880cc810b) (w 0x68c0d281050baa 0xdc382846d1386 0x181c43a82870dc6 0x1a4443782dd0d26)))))))) (q (q (q (q (q (q (w 0x200c01387a30246 0x18c17d82fd0096 0x15ac038872d0fe6 0x494469401f803e) (w 0x15bc28484ae804f 0x21bc0c4816508ae 0x28d443f40378d22 0x21bc2e28489101e)) (q (w 0x10e4073404b8d22 0x7e44d888150592 0xdc19d887f0fa6 0x58c0b483390096) (w 0x1a4c301802302d6 0x8e2a8869110de 0xde1c8838d0435 0x1f3a025c0b91031))) (q (q (w 0xbfc1934063856a 0x51c3b840718282 0x25e21d801e812b 0x33c4bc400d801a) (w 0x1ec16f409982b6 0x32056c1cd0016 0xfd400f400d811a 0x25a059c43b011b)) (q (w 0xcc26a4097805a 0xb400f403389ae 0x32e07384328173 0x20e2067c5510095) (w 0x340c340d1850e 0x147c16540d3901a 0x10c11a80b681bb 0x12540bd81bb02aa)))) (q (q (q (w 0x68c0fa85cb0b5e 0x78c32286470c92 0x241c1b2802707d6 0x30c1ac80dd101a) (w 0x10541e189f3090e 0x229c33383230636 0x10f421c84370bbe 0x154434886990d36)) (q (w 0xb400f819f03ae 0x1df414987fb0de6 0x2de0068817032e 0xda06ec00d138d) (w 0x5415f4037846e 0xe200ac9370572 0xe615b81d300b6 0x10600b80410215))) (q (q (w 0xc3c18e802d00b6 0xae4088804080b7 0xadc053805b03a6 0x1c0c187802d063a) (w 0x7ac2a14041801a 0xb4392881680b7 0x7c21d80d281e7 0xc3c1368189005a)) (q (w 0xe401e40418082 0x14944fb4039856e 0x540ac8131007b 0x29438a802d0132) (w 0x19d440840d3861e 0x1a8a082c00d102e 0x41405b81078476 0x564160803d01aa))))) (q (q (q (q (w 0xb404c80150372 0x29438a850904de 0x230201ec30f00e6 0x1c5201ec03d01a6) (w 0x4c44fb8525014a 0xe404c801502b2 0x296016830f0082 0x9bc01e810713a9)) (q (w 0xa5405282bb0582 0xc3c02080390132 0x293437540b7805a 0x142438a82530272) (w 0x6e404c80b7020a 0xb401c8015007a 0x29415d82c10082 0x1c5200ac00d061e))) (q (q (w 0xc3c06d821d0322 0x54c00a802d0102 0xc3c01680db0392 0x5a01cc0150102) (w 0xae415f80a70222 0xe4136818b0432 0xc3c016801500fa 0x5e00682a4802b)) (q (w 0x3448c827f0f79 0x2b41ba800e8073 0x3410f80f2801f 0x1ec42c804c807b) (w 0x10610f8519005a 0x10ec10f8a250079 0x104026c02d003e 0x1f621d8a248083)))) (q (q (q (w 0x175a040c4b70eed 0x2660668365042e 0x1ec464862510ad 0xb427e8041009a) (w 0x189402f81fa8083 0x1464271802d1192 0x12b2026c0410176 0x10ac08f4045808a)) (q (w 0xecc02d81ab033a 0x9540e8888100ba 0xb447488df095a 0x2c28c80750176) (w 0x1140068041009a 0x2e02085190176 0x1340058847001d 0x1dda005c519005a))) (q (q (w 0x1f400f400f8526 0x2c01e802d805a 0x10ec3d5400b843e 0x106006874c807b) (w 0x1dea022c27d03d1 0x343d4404d801a 0x17600687ec80b7 0x1f7a02fc00d0ff1)) (q (w 0x3440b407b801a 0x296006858c80fb 0x2042053c00d0f79 0x3421540ad801a) (w 0x2ee00686ee816f 0xa8a066c00d0f25 0x3447f40d3801a 0x36e0068a5681ab)))))) (q (q (q (q (q (w 0x1cd2079c00d0ca5 0x340fc4105801a 0x42e00689dc820f 0x222043c00d010d) (w 0x341174089801a 0x45e00683208223 0x8a08ec00d131d 0xb0c300400d801a)) (q (w 0x121c50a832c8047 0x12a08fc1470526 0x2c0834121945e 0x48e29088e8820f) (w 0x17a093c3f30309 0x94184412d9336 0x3161e380c4804b 0x7a098c3fb003d))) (q (q (w 0xe5c00f407980f2 0x4e61cd801e826b 0x7a07ac0f5003d 0x3dc00f40f181e2) (w 0x3de217847c803f 0xe8209dc42f0745 0x161c076413d885e 0x161c01881be81db)) (q (w 0x556410805a8063 0x3ba0acc55100b5 0xf42c3888b009e 0x56e0aa80b90782) (w 0x196c32e82270395 0x1e843c083250106 0x3b417682c10482 0x159c3cd825d0062)))) (q (q (q (w 0x161c49a80ef1116 0x1a442ef815b0172 0x3440ac869b0646 0x2e401e815500b6) (w 0x2c441861e807b 0x16c068887b007a 0x3be21b80b8807b 0x55607984eb106d)) (q (w 0x18c0acc6af0021 0x133c3b0415b8096 0x8cc0ad8603055e 0x18c17a848b00b6) (w 0xd6c2e1415b8096 0x3a407381c7068e 0xac426981c10386 0x13c4092848b055e))) (q (q (w 0x3a421940e789de 0x133421e8125038e 0x186c22b850d0a1e 0x1ec09d834c82c7) (w 0x56c07383c10012 0x3a415682a9038e 0x10cc2b48125065e 0x7040e1843d0196)) (q (w 0x3cc24584eb09b6 0x19dc30d8603054e 0x13c40b185750d62 0x115c05d80ad09de) (w 0x32e0aa804b05ea 0x10c42b482c10565 0x13ac30180cb09a6 0x12c17a80f3015a))))) (q (q (w 0x554025815902aa 0x71c48680708197 0x332073c2d3024a 0x16c38c82831186) (w 0x2ec02d80e702b3 0x15cc35b83230126 0x39e025845709d6 0xbfc150843d01ad)) (w 0x13c427780bb01ce 0x3cc02e80cb00c6 0x143c08e850d0a12 0x39e05681550096))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436021862),(3,1842008533760098308),(4,139101912670389),(5,2089195),(6,628929759472107184099063906341),(7,126451958202425),(8,210015244476475),(9,127007888834743),(10,1148556459149582519),(11,12416614568),(13,14094213292303653232712),(14,6247170344760028166065747717668868),(15,873801142919979098),(16,572023677156548664),(17,14130485216077563707434),(18,3136257265096450080786),(19,24483625881584896529629188),(20,1153061706232447158),(21,3136257270044453732370),(22,140204645859449),(23,126941897095547263136473092),(24,140204712845495),(25,60149798141751235799932432834730622980),(26,188026622558295),(27,2170443155347193376926270300061700),(28,1491001),(29,1144052858179993724),(30,17114234932),(32,16913170552),(33,145140367032329),(34,572023679438250039),(35,23576857594774246886965252),(36,222852783929093840212819329028),(37,17046683768),(38,983064),(39,140201558532279),(40,17181941947),(41,96725281459813916304801824),(42,85231410343862726935412763),(43,25703686199),(44,138553900974171),(45,12080578612),(46,14228062292),(47,14362280022),(48,139101912670395),(49,12483231802),(50,534975061757315993504883381023211524399108),(51,1153061707843240104),(53,139650057699387),(54,572011035054530615),(55,222656339492894),(56,1441221703773913119),(57,855785096552456355),(58,1071986469458370723),(59,959373385405841557),(60,1327194),(61,13422755912),(62,16912449656),(63,139651869827258),(64,15436029976),(65,66524614721561),(66,58493090925011555757651898540992593992),(67,7896044184760123605048),(68,102266796179507),(69,963871487609323683),(70,1744986),(71,15435874345),(72,229255355490339),(73,139104060137653),(74,14227767329),(75,2089085),(76,17115575191170116890565914038259302404),(78,117659958763574),(79,423386197688508441),(80,14228349077),(81,14094366441083222614110),(82,17249059068),(83,12214796342),(84,138551887888505),(85,83418980863148113956872210),(86,15704457322),(87,17047576702),(89,1745021),(90,17047289982),(91,14564376788),(92,2089050),(93,983045),(95,2988723862498156331038),(98,26297014565956549695709207),(101,8634035559194713350203),(102,11275272232),(103,206725232705592),(104,12080586809),(105,12416630952),(106,16040001635),(107,1747438439814627332),(108,14228103192),(109,139650191523903),(110,16912810108),(111,18790940677),(113,127005875413161),(115,8633616719481565569108),(117,12215287865),(118,1148557008704037033),(119,2089045),(120,102814874558554),(121,138554169557101),(122,102815008776282),(123,139652943757403),(124,138554169589859),(125,7646782889386956019872701209829426),(127,1540282755446284355),(128,208922913775675),(129,17047027838),(130,9298212972016288890936),(131,129208119795838),(132,1153052362330169512),(133,15704457315),(135,4685954936513512529942),(136,117111411736724),(137,8523287579795943514278),(138,210015244501039),(139,14362280031),(141,140204712976574),(142,1053968765165699183),(143,871606510504189978987528159257),(144,139650057355321),(145,15503843529),(146,1769956437951479812),(147,127007888834729),(148,1720563082667417631),(149,115463853326510728799469599),(150,14362673238),(151,1783467236833591300),(152,1761370),(153,16980500668),(154,129206375243866),(155,210015244476447),(156,129206240960602),(157,1053955576127045723),(158,1053954476615417947),(159,58487938554180660040417698920708382724),(161,963874786144207003),(164,1823999633479925764),(167,1805985234970443780),(169,1761442),(170,140203436998765),(171,69824827285529),(172,1071983716987764793),(176,382840057146810393),(178,1144041311227420798),(179,1914088669464338473),(184,94569275629730),(185,11476992165),(187,126941897095547263606235140),(188,31608786783903552322944493797692688067226759446546),(192,220457316237342),(198,139103993028789),(201,9408879919619531792553),(202,1711484419116605548),(205,1369127825113989160),(206,1745058),(207,16912449569),(210,217708537167902),(214,122609909481663),(216,1144052856032034879),(217,572007186294161470),(219,94569275646117),(223,140204712902839),(227,215509513912350),(229,23576045938027306682605586),(234,14295179350),(237,881511234947517659560595226660),(238,96725429042773705840017453),(240,572007186294095894),(243,963872587053187123),(244,4686017981958144327735),(246,16040911006),(248,115457101611025164501631006),(249,129208119910569),(250,1751936541212688388),(255,25234817145),(260,1711496515489841277),(263,1787965338231652356),(264,11437481256048577101871),(266,1769950939722170372),(269,22972025741072761161400324),(273,131405465510039),(276,427445830382119131187872109894350653554741),(277,1369121227842879528),(278,1720444884026613847),(285,15704498285),(286,1058449279075770522),(289,126456320434234),(291,12544168813477774123045),(294,130305551278274),(296,210015244632111),(304,210015244443679),(305,762655692143438054223627100164),(306,572011035054497845),(312,216059739471876),(316,314470321617926425320769159172),(317,129758144356522),(325,1540314091997552710),(326,7017946483096804039786753329315858),(328,11275280441),(335,193522569969695),(336,1751970081485447198),(357,1071983718196240553),(358,115457101723629448165965854),(359,208915598368813),(361,1441185969377550365),(364,208915598319661),(366,25636626463),(369,959370086870974621),(370,16040943774),(371,1387141674270367780),(373,127005942538409),(377,1414162722144378906),(385,38388006886666652814245892),(386,210015244214303),(387,115463853326510728799469615),(389,927844889882189994),(390,14353287334229856444462),(392,117659824545844),(395,1720444882751512635),(396,14094370921041806483550),(398,1040435979809480854),(401,3547457),(413,139650460467263),(415,1720477324451766382),(416,1144016572014116915),(422,1139527817472065737),(425,860257354729054281),(426,16980484252),(436,12027736546106405347394),(439,15384854805890759827492),(440,1540340482491244631),(442,15503909071),(444,572007184414973977),(449,9408879919618994905257),(450,7969948313477736579208),(460,14094276342698436444246),(469,15238064573652946378846),(470,193520355352608),(477,1153052360316616880),(481,1585455091161882656),(498,8781650092566125297735),(501,1513254010252525640),(528,13423149177),(566,227057674674255),(583,1071985916481134748),(585,138550545391668),(592,1724912746170351648),(616,11806488197316097802265),(623,1540281106178695193),(645,9371999958214516793416),(648,1720444883556876367),(650,14905469169396917846062),(712,1540282755446136857),(721,187475256262750),(722,127006882062499),(723,1513276000686424140),(738,27716763698),(739,28253634610),(751,3383639),(754,13355938164705535516714),(769,3416379),(771,3416373),(772,3449141),(781,3416411),(783,27985199154),(791,1071983718196240547),(792,3219787),(797,3252551),(807,3449173),(813,544968544220545055),(814,188022595969046),(819,3514721),(822,3416421),(823,3449189),(824,15705358435),(827,3416427),(842,3449209),(848,25234423929),(849,563016481123041336),(852,206723622551673),(860,3449175),(865,139653412798585),(869,572015983461122098),(872,229254751510547),(875,69824827408446),(878,11363577186163293044765),(884,15436415097),(888,1720477324451766366),(893,210015244501051),(899,1062978718233223331),(911,109963646017594),(912,11806479191216354689072),(938,102266796671027),(939,206722414092372),(963,17114833077),(1028,128658296479850),(1042,572013783363952702),(1047,1139515171880214698),(1048,3383607),(1051,17114833132),(1054,188025011888150),(1055,139104194748618),(1070,1441185969646010393),(1079,3383679),(1082,3416405),(1083,1040432131384615062),(1084,25703686200),(1086,27649843256),(1087,210015244476478),(1092,3416445),(1093,140754603008190),(1096,22817710085),(1097,1139515171880214682),(1099,28253265955),(1103,210015244378174),(1107,3514649),(1111,210015244501047),(1112,69825901289551),(1113,138553900974165),(1114,1053944575775555645),(1115,17047396447),(1118,572011035054530610),(1119,210015244443710),(1124,15772475558),(1131,188421),(1138,25233924151),(1139,25233924149),(1150,66527030607922),(1155,1540287703718486089),(1160,1040435979809530006),(1161,963862687354896441),(1163,1387175209643450404),(1165,208915598770235),(1169,102265856663610),(1178,17114833083),(1180,210015244476471),(1182,117655865049145),(1184,210015244632123),(1185,130857387237539),(1187,1040435979809628329),(1189,140204712976606),(1205,11585127268431583174682),(1206,1040435979876753577),(1207,126458065264724),(1210,1720444883825385566),(1214,1540300897656692806),(1217,1035945570563047519),(1218,1144052858179518559),(1219,116561655308372),(1221,572023680512221240),(1243,229254751543349),(1249,27984830499),(1250,116559507824724),(1256,25502392365),(1266,130857387614403),(1272,1720444882751512631),(1273,188022595969094),(1274,1540300897656692758),(1277,129208120172745),(1278,1720444882751512638),(1287,1720492717882990702),(1289,1153061708312830135),(1293,104465886920727),(1296,14130777950603501305881),(1297,14094366432287129591914),(1298,138553901154425),(1301,117661972275286),(1304,963872583362273338),(1305,963872583362273343),(1306,1035930177400258623),(1308,900822188578897983),(1312,12618608891987896352790),(1314,1058450378587398298),(1315,15435874337),(1317,1035927978377003071),(1321,8634112146777865838632),(1322,14094366414690983952478),(1326,116560447381558),(1328,68626060551072722619819077911963746332),(1329,927846539149631651),(1332,11806195461140892614685),(1333,139104060276917),(1337,11806461176817845182512),(1338,227055728287797),(1348,1720444883825385559),(1359,29231214808625535312688619515614779011505802403858),(1363,12618626906386405867542),(1367,139654889898110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7b42ba81590941 0x71c08c82ff0282 0x15a404981250582 0x46622b80bb087a) (w 0x334029826f12d9 0x13bc275811880a7 0x55402580ad09e2 0x46607980cb00c6)) (q (w 0x1c419482830455 0x17fc0e382ff0282 0x52409282c100b6 0x2ec21e85690126) (w 0x5140a0804680e3 0x1adc1918070808f 0x13ac08c800112ea 0x3cc05684f109de))) (q (q (w 0x18c0aa804b08ae 0x1c6073805d0196 0x53412480ab049d 0x17dc0e28003046a) (w 0x524160805b0b9e 0x10f42b48093029e 0x1abc304867709b6 0x1c41c7856f0d62)) (q (w 0x13bc24580bb09d6 0x12c22b80ad09e2 0x174065806302aa 0x171a001c0e701e6) (w 0x156034843300aa 0x15444b80370b8d 0x16c2f3843d0916 0x2ec21e8093029e)))) (q (q (q (w 0x186c3588063015a 0x115c17e85750d5e 0x32c07380030096 0x55427884ef09d6) (w 0x234079805d015a 0x4c408b400380ba 0x150a02ac6fb006f 0x14c43b807f0446)) (q (w 0xca41478225019a 0x15a41f382c109a2 0x51c0a484870bfe 0x22405d804d0892) (w 0xbd4119805b054e 0x199c19180370096 0x10dc02a86b50d6e 0xd9410d40538096))) (q (q (w 0x2ec02f86d70892 0x12c17a80010262 0x14c11f8241086e 0x1560b0804c80a7) (w 0xc0415380230de1 0x22f40254023814e 0x55400180530916 0x2b427784f101e6)) (q (w 0x115c098405389d6 0x5540258053022e 0xb74150857080a7 0x35c0ac8a6880d3) (w 0x1a4284850f008e 0x16c05d8571113e 0x112413c856e808f 0x45c2e386b104c2))))) (q (q (q (q (w 0x122c05d813100be 0x55402584f109de 0xc21b8003015a 0x1fe049805a80e3) (w 0x95c12d829702e5 0xb8441788930142 0x117c2d184088113 0x11240e380250a1a)) (q (w 0x2c411a823704e2 0x2ec026808900b6 0xbf4176840500c6 0x12c05680db05fe) (w 0x28644f81c68127 0x2ae2b8850f05ba 0x3cc029807f00c5 0x9c4055407f89d6))) (q (q (w 0x9420440ab8176 0x2c402640258892 0x2ac358864f004a 0x24c03f8235046e) (w 0x55402580f309e2 0x1c40298003015a 0x9619781f48007 0x1b2a029c0610ad1)) (q (w 0x543e84071822e 0x4e4270407f8f7e 0x24c247801e8127 0x354271401f81e2) (w 0x2ae0a182ba8127 0x2c608b827d0139 0x32e2b480bd06a9 0xfcc0ce81830115)))) (q (q (q (w 0x13414780cd0117 0x20206ac26f0072 0x22c14840818526 0x22e137803901aa) (w 0x17c06ac1570099 0x12a073c0a707e6 0x27a073c0e70f0e 0x27e026805f022e)) (q (w 0x34e12b816f01a5 0x2f4088833d0499 0x232079c56906aa 0x1344313886f0022) (w 0x4616082e100c6 0x12c026808b01e6 0xf940d940f38f0e 0x3c4176813d01ee))) (q (q (w 0x3c618582bd105e 0xeb424383c3004d 0x1ad435c81670cce 0x9e37d86b10d66) (w 0x144099853d01e1 0x17c08b802700c6 0x5c40b9801907e6 0x96c12b8297019a)) (q (w 0xd5428180fd017a 0x39c05d85690a0a 0x12c0268147015a 0x44079837b0f0e) (w 0x13404587870096 0x4427c85688023 0x9e00980008023 0x12c17a8a21117d)))))) (q (q (q (q (q (w 0x17c17080630582 0x443c3804d07e6 0x115c3fe40118116 0xd542b4405188aa) (w 0x28c519887e817b 0x67406982e281cf 0x6dc25786e881a7 0x34c12d8257052e)) (q (w 0x15a405e81330a0a 0x15ba05ec0cb0022 0x21743b940cb88ae 0x20c3bf40d3917e) (w 0x1a6c437832301a6 0x22c1f985510d22 0xb8419d82c10022 0x5e2041c787017a))) (q (q (w 0x1f1c31889f50186 0xbfc17e82f5038e 0x1db418b877e8187 0xc8c42e80d38ee6) (w 0x3c6348869b10de 0x15b418e80350f8d 0xbb406580e705ea 0x3fc1af80c4806b)) (q (w 0xbc422a89f30cba 0x3163e987e30ffa 0x52c07880d3006a 0xd634885df10de) (w 0x30c1e6897d0f8d 0x314061c0cb05ea 0x1a4c30d80f101a6 0x132c34885df10de)))) (q (q (q (w 0x52c0468551006a 0xb04008808b033a 0x2f400483a505c2 0x47a01ac3f30106) (w 0x32c284856d0a06 0xe2c15584328107 0x122c1a680510b8a 0xfcc04187d3102a)) (q (w 0x2fc243408390de 0x196c02881470786 0x30c3e987fd05e2 0xc8c06980830996) (w 0x186c43785df0cce 0x1a4434c869b01e2 0x4404585510d26 0xdec1d282e10582))) (q (q (w 0x2f4004803507e6 0x6a004c787011a 0x1544348886f0986 0x3d4172401181a2) (w 0xd4c000401b803e 0x1a4c006836e803f 0xd043e988e70586 0xd63d6804b0242)) (q (w 0x34422b88790de1 0x16c1bc804c80a3 0xa14026408380c6 0x294c25c808e8117) (w 0x9b431781830a16 0xd6406585090022 0x177c4fa80c112fa 0xc6443f82ed03aa))))) (q (q (q (q (w 0x3442a8869110de 0x67445b808d0012 0x10e4169812e8023 0x1824191820f03ba) (w 0x32435886b706ba 0x22fc0f081b30462 0x23e05d80db014e 0x32c18c80130239)) (q (w 0x9a009c08d033a 0x4c35886b9120e 0x52c45b808d011e 0x2402d807b033a) (w 0x4e00883f300be 0x33403982eb003d 0x4c13780eb0506 0x4403d805b00be))) (q (q (w 0x2d40ce83f30012 0xd843178a348023 0x25f42848a3906b2 0x21bc2ef80cb10fe) (w 0x7542a880510d22 0x4e046819d01a2 0x1ac41281270001 0x1ec02f806305ea)) (q (w 0x4401a83f30026 0x1452008c009011a 0xcd4146401380de 0x5c1344005800a) (w 0x5e1ac80c10596 0x1b0c00fc1650205 0x122c30f82310f82 0x2bc40a40278096)))) (q (q (q (w 0x12a430f4027804e 0x85431d809b06d2 0x71c0d2800511ae 0x15bc094897d082a) (w 0x177c23681150ae6 0x1a4c348861b10de 0x52c06881d50aa2 0x4ca002c08d033a)) (q (w 0x4ec257834d00c2 0x67400c818f0246 0x2340858265014e 0xa9c45b800500b6) (w 0x66004801106f6 0x7d40af863703b5 0x6e41c8818302ba 0x12ec26b84d5019a))) (q (q (w 0x1abc11b866f0cee 0x4744ba86cb0d62 0x99405380190002 0x101400180ad0216) (w 0x2ec046819d0296 0xa9c45b800500b6 0x66004801106f6 0x298c21980e51489)) (q (w 0x1c1c13d80a70716 0x1abc27c80d50c36 0x17c00c8319039e 0x441bd8009000a) (w 0x22dc0ce808d054e 0x9c349401987e6 0x643d6804b11ce 0x60c50d40198012))))))) (q (q (q (q (q (q (w 0x15cc378841505da 0x1ac348886f0bbe 0x3440ea80050aa2 0x23404188b7033a) (w 0x64008837b0012 0x245c006808c800b 0x1f4c06786930c0e 0x1eb402581210682)) (q (w 0x160048019000a 0xa40d6400d926a 0x462c3888b1296 0x19a00cc005001a) (w 0x3b4445804f07ae 0x640028587037e 0x26dc01e401987e6 0x19c42a886930486))) (q (q (w 0x34400680050016 0x27a013c0190012 0x34053806307e6 0x3a41794029804e) (w 0xd42538032806b 0x187433c80fd0826 0x187c2e383550caa 0x2b4229805f106e)) (q (w 0x2c0df80310006 0x6400084890052 0x9c05d80630466 0x1405c803d001a) (w 0xfb403340058012 0x46c0088193009e 0x3611489408013 0x46195819b064d)))) (q (q (q (w 0x271200cc4b71495 0x91c251402783e6 0xa633688750c3e 0xc8c26284850021) (w 0x17ec2b685510d36 0xce230850f0542 0xd605880e31225 0xbb417d80890139)) (q (w 0xcc348886f0ae2 0x1422d80350aa2 0x440a387728067 0x154434d8323098a) (w 0x17ec28782f508b6 0x116c49e84610542 0x13e13782ea806b 0x23942a8812d013a))) (q (q (w 0xd44a086b10d2a 0xce22d80331462 0x130c26282630ee5 0x181c188845b0dbe) (w 0x154434c88a70d26 0x143f2803301a2 0x12dc4c1403388b6 0x4c422d87f70066)) (q (w 0x1a543ab403388ae 0x2aa01ac8af0d62 0x1e241d2818900c2 0x157426184c5010a) (w 0xa8417686450cbe 0x98445f87c50a1a 0x21bc33386fb0ade 0xd43d986910d32))))) (q (q (q (q (w 0x1e22028c0050fca 0x1442628551009e 0x4c400280350f66 0xd601980050fd6) (w 0x130c0a381f1090d 0x187c222809b0396 0xe64286883d009f 0x15bc08a88af05ba)) (q (w 0x1a442ef886f0916 0x295434c86670d26 0x146350869110de 0x229c349860700c9) (w 0x4c402840658d32 0x251c044892280a3 0x20f400b841280cf 0x1e840328772802f))) (q (q (w 0x1a442ef825d002e 0x19c34988751122 0x14340c081c70bae 0x45416e82ed0a12) (w 0x1bec00285730ade 0x2442033c69110de 0x13143c881890226 0x2a9c20980c106b2)) (q (w 0x21bc03387f71446 0x4c401986910bbe 0x19e019803500a2 0x1be13782eb0521) (w 0xcc02880670aa2 0xeac3484035806a 0x13c52040518d52 0x25d416e81150bbe)))) (q (q (q (w 0x13e437856f0a1a 0x2243d280650eed 0x71c2eb804f0822 0x1b9c176850d0302) (w 0x15cc2b7811505ba 0x21bc349825d12ea 0x202434c86670d22 0x21bc05180510ce2)) (q (w 0xcc01a896f0d22 0xd601a81ff000a 0x199c24383ad0b4d 0x19142b7850d0d32) (w 0x1a444378115061a 0x13e21b8005012a 0x1402784370fd5 0x1d5a019c0350066))) (q (q (w 0xcc0028035086e 0xe1401285a88067 0x105c01f804306b2 0x2dc0a380c701c2) (w 0x177c37b81970efe 0x1ff434c88a70d22 0x24426181030fc6 0x1a4c3e086d104fa)) (q (w 0x1401988150916 0x1b0c019801f0262 0x594361401f8066 0x10dc00f40258f82) (w 0x7e00280330fe2 0x7c08188e50049 0xbb4044401f8066 0x29c37d857300c6)))))) (q (q (q (q (q (w 0x11140234025915e 0x18a4357860503ba 0x3ac118861f0b8a 0x16c02580db014e) (w 0xd600f80368067 0xfe05385910099 0xd6401f85a500f1 0x9435886b90826)) (q (w 0x9602f804b000a 0x132414184070039 0xd2c01580070ce6 0xa422282370692) (w 0x2ec303861f1386 0xbb400b401d8892 0x1abc2b785730a12 0x16c019801d0caa))) (q (q (w 0x1402e805f004a 0xc09884a50096 0xd400f810b015a 0xd940a88048802f) (w 0x111420985e509aa 0x1ac435786b90cee 0x43c54488b10136 0x2ec02f811700e2)) (q (w 0x14001805d0262 0x474000810b015a 0xe00f804b002e 0x1400bc43700b9) (w 0xe00f8003003b 0x1eca008c5fb0021 0x115c022401f9272 0x29aa012c7b30f8a)))) (q (q (q (w 0x145c41f8029826a 0xce001802b89f2 0x9f411c80fb03d1 0x12dc3dc87cb0d52) (w 0x63419d84cb006b 0x1e201fc0330006 0x13e428b804380ea 0x29cc3cc40458006)) (q (w 0xb3410882070f5e 0x1d54068833f05ba 0x132c25280450676 0x1a44418886f0006) (w 0x3442a8869b0646 0x14240214045807e 0x21bc00c84f90ae2 0xfc06885510d22))) (q (q (w 0xd200cc003008a 0x132c02280190676 0x6600180af0006 0xd6030823d00f1) (w 0xfe09a870700f1 0x6e27c801b006a 0x7cc270802900d5 0x25bc014c4f90a2e)) (q (w 0x6400d80050f8a 0x291c19540358006 0x227c1828013040e 0x1a6c43783231282) (w 0x3c26585510d22 0xc00d802b0f96 0x21c1ac862e801f 0xa409880791462))))) (q (q (q (q (w 0x1bea009c01b0a2e 0x1e943e582c3001a 0x181c301886f0026 0x3442a886930d22) (w 0xc00c801b001e 0x90a006c4b7006a 0x3e00d82f50056 0x3c06880130485)) (q (w 0x6400d800d05ea 0x3600180af0006 0x1b2007c4f914d5 0x40318489006e) (w 0x12c0018033031a 0xda009c00d014e 0x13e40294019801a 0xc27c803f0006))) (q (q (w 0x25ac3688a9e8053 0x24c17386dd03ba 0x6e430486030646 0x8c35886af0d6e) (w 0xa403182c30ae6 0x16c07582310032 0x132c06d80a70026 0x174025800309f2)) (q (w 0xa009c00d000a 0x8fc04c400f801e 0x171c36b84150482 0x1ae400080bb00be) (w 0x121c0a385730d62 0x1c32483eb053e 0x22c4120823f06ca 0x17c2e386d7104a)))) (q (q (q (w 0x199c35880010176 0x4c417a85730d6a 0x122401b800f074a 0x974025802b0002) (w 0xc009801b00c6 0x15402d4001801a 0x6c03182f50002 0x14006804b00ba)) (q (w 0x63400140018006 0x1ebc02b887e800f 0x4003833b0fa6 0x1e0008005002e) (w 0x1a444378437003d 0x2bc075800d8aa2 0x10dc012400f802e 0x1c00b80af054e))) (q (q (w 0x40018005001e 0x10dc013896e800f 0x1400380010006 0x60028001002e) (w 0x3bc00040038f0e 0x122c11888fc800f 0x34400387eb0f66 0x140008003007a)) (q (w 0x1082001c0010016 0x147c0768a130012 0x400185870062 0x74003800512de) (w 0x412000c0010172 0x2a2001c7ef05aa 0x400140058002 0x1e00080dc8007)))))))) (q (q (q (q (q (q (w 0x26464818f00f1 0x145c00483710959 0x4e0008a24801f 0x124a00bc08b00b5) (w 0x98c3be40198002 0xdec3798007032e 0x229c34986070032 0x111c00085510d32)) (q (w 0x71c28887e88033 0x1ecc17e80090606 0x10ec01782dd02ee 0xb64225844d024a) (w 0x2c444886f0fe2 0xc34986910d2a 0x1fbc3cf86db0aa2 0xe06880010032))) (q (q (w 0x2600184470009 0x1040048003130d 0x10ec00340038002 0xc3415082508013) (w 0xd641454019826e 0x6c40c482cb04da 0x8b44fe850905da 0x42ef886f08ca)) (q (w 0x6c1f987fa8037 0xc2a880010d22 0x206a004c43b0012 0x2600480010876) (w 0x13ac11d85170211 0x2404680028037 0x29d4118807e8013 0x154434986910c3e)))) (q (q (q (w 0x2401e800b01f2 0x25c004401d8002 0x4a45304009803a 0xb6408a85df10de) (w 0x2224437844d0896 0x1fd42a886930d22 0x10ec098401d9306 0x203c00e8001101a)) (q (w 0x2425b880d0f4a 0x4004802d0002 0x7600087d08013 0x1f8200fc0010ff5) (w 0x440d40238002 0x9e000877c804b 0x1efa014c00100f9 0x4052402b8002))) (q (q (w 0xbe0008812805b 0x2612018c0011165 0x407c40338002 0xde00081b0806b) (w 0x67a01dc0010075 0x4557403d8002 0x560008014807f 0x102021c00100b1)) (q (w 0x7cc08440018002 0xa405980028083 0x110406b40038012 0xc06880168013) (w 0x203c16380208007 0x5e0098243096e 0x12dc3e582c70d45 0x4c00b800b0476))))) (q (q (q (q (w 0x35c15087788027 0x112c226800f1316 0x1db43b98261059e 0x21bc34988890efe) (w 0x229c06f86910bbe 0x4c1f985510d32 0xc1c09280a0801f 0xc14225844d0602)) (q (w 0x1ff43da81e7059e 0x20c443786931112 0x67200bc5510d22 0x4fa010c8c9031e) (w 0x283c22581150a1a 0x246c3e98a3113a2 0x8ec2b088b5021a 0x199c00780df0042))) (q (q (w 0x1a64444886f114e 0xfcc2a886930d22 0x822007c01306f6 0x27ec2a886931112) (w 0x145c02040218026 0x22240ca84eb0412 0x4c00785510d26 0x28c4378400f805a)) (q (w 0x6c48d40418fa6 0x154434988890026 0x1a444378041005a 0x22fc00b401b8aa2) (w 0xcec00d810701be 0x10434c88a70026 0xfcc2a8869110de 0x21bc0208101001e)))) (q (q (q (w 0x154434986911112 0x8400bc00f07e6 0x150411287208037 0xb400982090a2e) (w 0x10434d83230676 0x654275869110de 0x862a886931112 0x25c00780170036)) (q (w 0x5e0718002801f 0xc04183812b0599 0x4c4010401b8472 0x4c05c81f3011a) (w 0x1ed2010c00f0842 0x69c12c401b8036 0xb41dd80770352 0xdd4464894313ca))) (q (q (w 0x1084001800b0a2e 0x82016c013001e 0x4c0f98107001a 0x360078421005a) (w 0x20c44fe801b0f8d 0x21f400984a510de 0x4c0f981070676 0x3c210800b0996)) (q (w 0x1c7a006c00d0042 0x8ec00786a3058e 0x7a4015400d801a 0x6e2878570801f) (w 0xca010c017000d 0x1a4443786fb0262 0x34012801d0aa2 0x8422b800e805b)))))) (q (q (q (q (w 0x3400e8013004a 0xe0c003400f805a 0x23f2002c0050006 0xac11c800b006a) (w 0x74009800f000a 0x111c3c44005801a 0x1bc0408004801b 0xe4002400f800a)) (q (w 0x12dc0184005801e 0x2600c8008801f 0x4e3d989f10fc9 0xbb401b89470005) (w 0x6617e801a8007 0x6e04684b70085 0x3e00d800f12dd 0x297406c81571455))) (q (q (w 0x2cc00b8131007e 0x10dc009401b801e 0x4e350869110de 0x4c4fd8437130d) (w 0x3c059810703e6 0x243f540138036 0xb5c43786db0fe2 0x1a8c348843f0886)) (q (w 0x5c11d80390d42 0x3c059801b0026 0x13140064009812e 0x42004c0090166) (w 0x21bc19180690032 0x154401786910d36 0xa4c01e803b13f6 0xc0cb8025004e)))) (q (q (w 0x1c2618023002e 0x7a001c00f0012 0x1a442ef84df02a6 0xa4c00385511286) (w 0x3c28f80b9004e 0xc00580150056 0xa4001c009000a 0x2340018000800b)) (w 0x421d80048003 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h76 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443930 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1113 7),(R u121 (R u105 Z2107 105) 121),Z3557⟩,⟨(R u71 Z313 71),Z1385,(R Z2431 u112 112),Z3830⟩,⟨(R u6 Z638 6),Z1547,Z2788,Z3945⟩,⟨Z921,Z1830,(R (R Z3260 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1155 71),Z2214,Z3598⟩,⟨(R u65 Z399 65),(R (R Z1424 u76 76) u96 96),(R u52 (R u50 Z2557 50) 52),Z3873⟩,⟨(R u7 Z695 7),(R Z1585 u96 96),(R u120 Z2838 120),Z3970⟩,⟨(R u52 Z964 52),(R Z1903 u69 69),Z3335,Z4053⟩⟩,⟨⟨Z161,(R u57 Z1235 57),(R u46 Z2337 46),Z3665⟩,⟨Z474,Z1481,(R u52 Z2657 52),Z3902⟩,⟨(R u48 (R u32 Z749 32) 48),(R u105 (R u65 Z1681 65) 105),(R u120 (R Z2907 u116 116) 120),Z3988⟩,⟨Z1019,Z1958,Z3385,Z4076⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1345 u59 59),(R u48 Z2392 48),Z3756⟩,⟨(R Z552 u44 44),Z1514,(R (R Z2747 u113 113) u125 125),Z3920⟩,⟨Z847,Z1754,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4012⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),Z3439,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1122 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3566⟩,⟨(R u7 (R u6 Z318 6) 7),Z1389,(R u57 (R u50 Z2490 50) 57),Z3839⟩,⟨(R u6 Z650 6),Z1553,Z2806,Z3950⟩,⟨Z933,(R Z1851 u116 116),(R u120 Z3295 120),Z4037⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1174 32),(R (R Z2271 u76 76) u112 112),Z3615⟩,⟨Z421,Z1436,Z2606,Z3879⟩,⟨(R u7 Z703 7),(R (R u32 Z1611 32) u64 64),Z2843,Z3976⟩,⟨Z982,(R u46 (R u6 Z1914 6) 46),Z3351,Z4060⟩⟩,⟨⟨(R u6 Z255 6),(R Z1291 u58 58),(R u48 (R u46 Z2342 46) 48),Z3696⟩,⟨Z490,Z1486,(R (R u52 Z2672 52) u56 56),Z3906⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R u50 Z1701 50),(R u120 (R Z2911 u116 116) 120),Z3994⟩,⟨Z1041,(R u7 Z1973 7),Z3412,Z4081⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1371 u89 89) u123 123),Z2396,Z3763⟩,⟨Z596,Z1526,(R (R Z2752 u113 113) u125 125),Z3928⟩,⟨(R u50 Z860 50),Z1769,(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4016 u76 76)⟩,⟨Z1079,(R u48 Z2016 48),Z3477,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),Z2170,Z3574⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1393 32),(R u57 Z2499 57),Z3858⟩,⟨(R u70 Z667 70),Z1575,Z2823,Z3957⟩,⟨Z942,Z1869,Z3318,Z4043⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1220 57),(R u46 Z2285 46),Z3620⟩,⟨Z437,(R Z1451 u61 61),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3883⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2847,(R Z3980 u76 76)⟩,⟨(R Z1000 u116 116),(R u46 (R u6 Z1925 6) 46),Z3372,Z4065⟩⟩,⟨⟨(R u70 Z272 70),(R Z1295 u58 58),(R u46 Z2354 46),Z3713⟩,⟨Z500,(R u32 Z1492 32),Z2707,Z3910⟩,⟨(R u1 Z809 1),Z1721,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3998⟩,⟨(R Z1051 u69 69),Z1979,Z3418,Z4088⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1376 32),Z2420,Z3780⟩,⟨Z616,(R u32 Z1536 32),(R u50 Z2760 50),Z3934⟩,⟨(R Z894 u114 114),Z1784,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4021 u76 76)⟩,⟨(R u70 Z1093 70),(R Z2059 u112 112),Z3517,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),(R (R Z2195 u44 44) u59 59),Z3589⟩,⟨(R u1 Z379 1),Z1405,(R u57 Z2506 57),Z3863⟩,⟨Z686,(R Z1581 u96 96),(R u120 Z2834 120),Z3962⟩,⟨Z952,Z1892,Z3323,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1229 57),(R u48 (R u46 Z2331 46) 48),Z3635⟩,⟨Z447,(R (R Z1476 u89 89) u125 125),(R u52 (R u50 Z2650 50) 52),Z3896⟩,⟨(R u71 Z730 71),(R Z1661 u41 41),(R u120 Z2889 120),Z3984⟩,⟨Z1004,(R u70 Z1944 70),Z3378,Z4071⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1319 u89 89) u122 122),(R u48 Z2387 48),Z3722⟩,⟨(R Z524 u76 76),Z1499,(R Z2724 u61 61),Z3916⟩,⟨(R u65 Z824 65),Z1746,(R (R Z3101 u122 122) u123 123),Z4006⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),Z3432,Z4104⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1380 32),Z2425,Z3805⟩,⟨(R Z627 u69 69),(R u32 Z1540 32),(R u120 Z2781 120),Z3938⟩,⟨Z907,Z1798,Z3247,(R Z4027 u76 76)⟩,⟨(R u70 Z1100 70),(R u121 (R u105 Z2100 105) 121),Z3531,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4137,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1116 7),(R u121 (R u105 Z2109 105) 121),Z3559⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1386 32),(R Z2433 u112 112),Z3833⟩,⟨(R u46 (R u6 Z642 6) 46),Z1549,(R u120 Z2793 120),Z3946⟩,⟨Z926,(R Z1848 u116 116),(R (R Z3263 u123 123) u125 125),Z4033⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1156 71),Z2252,Z3602⟩,⟨(R u65 Z405 65),(R (R Z1426 u76 76) u96 96),(R (R u50 Z2566 50) u58 58),Z3874⟩,⟨(R u7 Z697 7),(R u32 Z1608 32),(R u120 Z2839 120),Z3973⟩,⟨(R u52 Z970 52),(R Z1904 u69 69),Z3337,Z4054⟩⟩,⟨⟨Z164,Z1237,(R u46 Z2339 46),Z3683⟩,⟨Z478,(R u32 Z1482 32),(R u52 (R u50 Z2661 50) 52),(R Z3903 u76 76)⟩,⟨(R u32 Z751 32),(R u105 (R u65 Z1684 65) 105),(R u120 (R Z2908 u116 116) 120),Z3991⟩,⟨Z1022,(R u7 Z1965 7),Z3386,Z4078⟩⟩,⟨⟨(R u7 Z285 7),(R Z1346 u59 59),Z2393,Z3758⟩,⟨(R Z553 u44 44),Z1516,(R (R Z2748 u113 113) u125 125),Z3921⟩,⟨(R u50 Z854 50),Z1757,Z3199,Z4013⟩,⟨(R u6 Z1074 6),(R u71 Z2004 71),Z3443,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1124 7),(R u105 Z2145 105),Z3569⟩,⟨(R u7 (R u6 Z319 6) 7),Z1390,(R u57 (R u50 Z2493 50) 57),Z3840⟩,⟨(R u46 (R u6 Z651 6) 46),Z1571,Z2817,Z3951⟩,⟨Z935,Z1852,(R u120 Z3301 120),Z4038⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1186 u56 56),(R (R Z2272 u76 76) u112 112),Z3616⟩,⟨Z424,Z1440,Z2639,Z3880⟩,⟨(R u7 Z704 7),(R (R u32 Z1612 32) u64 64),Z2844,Z3977⟩,⟨Z983,(R u6 Z1915 6),Z3352,Z4061⟩⟩,⟨⟨(R u6 Z256 6),(R Z1292 u58 58),(R u48 (R u46 Z2343 46) 48),Z3707⟩,⟨Z493,Z1487,Z2700,Z3907⟩,⟨Z792,(R u50 Z1707 50),(R u57 Z2927 57),Z3995⟩,⟨Z1043,(R u7 Z1976 7),Z3413,Z4084⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1372 u89 89) u123 123),Z2398,Z3775⟩,⟨Z599,(R Z1533 u96 96),Z2753,Z3929⟩,⟨(R u50 Z863 50),Z1775,Z3211,(R Z4017 u76 76)⟩,⟨(R u70 Z1086 70),(R Z2034 u56 56),Z3491,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1130 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3575⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1394 32),(R u57 Z2502 57),Z3859⟩,⟨(R u70 Z673 70),Z1576,(R Z2828 u56 56),Z3958⟩,⟨Z945,(R Z1874 u5 5),Z3319,Z4045⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1223 57),(R (R Z2302 u41 41) u61 61),Z3623⟩,⟨Z440,(R Z1452 u61 61),(R (R Z2645 u116 116) u123 123),Z3884⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2849,Z3981⟩,⟨(R Z1001 u116 116),(R u70 Z1935 70),Z3373,Z4066⟩⟩,⟨⟨(R u70 Z273 70),Z1312,Z2382,Z3716⟩,⟨Z516,(R u32 Z1493 32),Z2710,Z3911⟩,⟨(R u1 Z811 1),Z1730,Z3097,Z4003⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),Z3424,Z4089⟩⟩,⟨⟨(R u71 Z302 71),Z1377,Z2421,Z3800⟩,⟨Z618,(R u32 Z1537 32),Z2761,Z3935⟩,⟨(R Z896 u114 114),Z1786,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4022 u76 76)⟩,⟨(R u70 Z1095 70),(R u121 (R u105 Z2093 105) 121),Z3521,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1150 71),(R (R Z2196 u41 41) u59 59),Z3591⟩,⟨(R u1 Z382 1),Z1410,(R u52 (R u50 Z2545 50) 52),Z3864⟩,⟨(R u7 Z688 7),(R Z1582 u96 96),(R u120 Z2835 120),Z3967⟩,⟨(R u52 Z955 52),Z1895,Z3327,Z4049⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1231 57),(R u48 (R u46 Z2332 46) 48),Z3645⟩,⟨Z457,(R (R Z1477 u89 89) u125 125),(R u52 (R u50 Z2651 50) 52),Z3897⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),(R u120 Z2893 120),Z3985⟩,⟨Z1005,(R u70 Z1947 70),Z3380,Z4072⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1320 u89 89) u122 122),(R u48 Z2388 48),Z3724⟩,⟨Z528,Z1506,(R Z2726 u61 61),Z3917⟩,⟨(R u65 Z830 65),Z1747,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4009⟩,⟨(R u6 Z1067 6),(R u71 Z1999 71),Z3433,Z4107⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1381 32),Z2427,Z3806⟩,⟨(R Z628 u69 69),(R u32 Z1541 32),(R u120 Z2782 120),Z3942⟩,⟨Z911,Z1799,Z3257,(R Z4029 u76 76)⟩,⟨(R u70 Z1102 70),(R u121 (R u105 Z2102 105) 121),Z3545,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4138,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),Z2117,Z3563⟩,⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1387 32),(R u48 (R u46 Z2439 46) 48),Z3835⟩,⟨(R u6 Z644 6),Z1550,(R u120 Z2794 120),Z3947⟩,⟨Z928,(R Z1849 u116 116),Z3291,Z4034⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1163,Z2257,Z3613⟩,⟨(R u105 (R u65 Z409 65) 105),(R (R Z1427 u76 76) u96 96),Z2594,Z3875⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),(R u120 Z2840 120),Z3974⟩,⟨Z972,Z1905,Z3339,Z4057⟩⟩,⟨⟨(R Z188 u76 76),Z1269,(R u48 (R u46 Z2340 46) 48),Z3689⟩,⟨Z481,(R u32 Z1483 32),(R u52 (R u50 Z2662 50) 52),(R Z3904 u76 76)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1693,(R u120 Z2909 120),Z3992⟩,⟨(R Z1025 u5 5),(R u7 Z1967 7),Z3388,Z4079⟩⟩,⟨⟨(R u7 Z286 7),(R Z1347 u59 59),Z2394,Z3759⟩,⟨Z580,Z1517,(R Z2750 u125 125),Z3922⟩,⟨Z856,Z1760,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4014⟩,⟨(R u6 Z1076 6),Z2005,Z3445,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1126 7),(R u105 Z2147 105),Z3570⟩,⟨(R u71 (R u70 Z342 70) 71),Z1391,(R u57 (R u50 Z2496 50) 57),Z3841⟩,⟨(R u46 (R u6 Z653 6) 46),Z1572,Z2820,Z3952⟩,⟨Z937,Z1860,(R (R Z3313 u96 96) u112 112),Z4039⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z1196 120),(R (R Z2274 u76 76) u112 112),Z3617⟩,⟨Z431,Z1445,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3881⟩,⟨(R u7 Z706 7),(R (R u32 Z1613 32) u64 64),Z2845,Z3978⟩,⟨Z994,(R u46 (R u6 Z1920 6) 46),Z3353,Z4062⟩⟩,⟨⟨(R u6 Z257 6),(R Z1293 u58 58),(R u48 (R u46 Z2345 46) 48),Z3708⟩,⟨Z495,Z1488,Z2703,Z3908⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3996⟩,⟨Z1045,(R u7 Z1977 7),Z3415,Z4085⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1374 u89 89) u123 123),Z2399,Z3776⟩,⟨(R Z601 u5 5),Z1534,(R u50 Z2758 50),Z3930⟩,⟨Z866,Z1778,Z3231,(R Z4018 u76 76)⟩,⟨(R u70 Z1089 70),(R u120 Z2043 120),Z3500,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3578⟩,⟨(R u1 Z370 1),Z1395,(R u57 Z2503 57),Z3860⟩,⟨(R u70 Z676 70),Z1578,(R Z2829 u56 56),Z3960⟩,⟨Z947,(R Z1875 u5 5),Z3320,Z4046⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1225 57),(R (R Z2326 u110 110) u125 125),Z3625⟩,⟨Z443,(R Z1453 u61 61),(R (R Z2646 u113 113) u123 123),Z3885⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),Z2850,Z3982⟩,⟨(R Z1002 u116 116),(R u70 Z1938 70),Z3375,Z4067⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1317 u89 89) u122 122),(R u48 Z2383 48),Z3718⟩,⟨Z519,(R u32 Z1494 32),(R Z2721 u61 61),Z3912⟩,⟨Z814,(R Z1742 u114 114),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4004⟩,⟨(R Z1054 u69 69),(R u71 Z1991 71),Z3425,Z4102⟩⟩,⟨⟨(R u71 Z303 71),Z1378,Z2422,Z3801⟩,⟨Z622,(R u32 Z1538 32),Z2762,Z3936⟩,⟨Z898,Z1789,(R (R Z3236 u59 59) u64 64),(R Z4023 u76 76)⟩,⟨(R u70 Z1097 70),(R u121 (R u105 Z2096 105) 121),Z3522,Z4126⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1152 71),Z2201,Z3593⟩,⟨(R Z391 u41 41),Z1416,(R u50 Z2548 50),Z3866⟩,⟨(R u7 Z691 7),(R Z1583 u96 96),(R u120 Z2836 120),Z3968⟩,⟨Z957,(R Z1900 u69 69),Z3331,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1232 57),(R u48 (R u46 Z2333 46) 48),Z3661⟩,⟨Z466,(R (R Z1479 u89 89) u125 125),(R u52 Z2655 52),Z3898⟩,⟨Z735,(R u105 (R u65 Z1675 65) 105),(R u120 Z2899 120),Z3986⟩,⟨Z1006,(R u70 Z1950 70),Z3382,Z4074⟩⟩,⟨⟨(R u70 Z278 70),Z1322,(R u48 Z2389 48),Z3735⟩,⟨(R Z550 u44 44),Z1512,Z2729,Z3918⟩,⟨(R (R Z840 u89 89) u113 113),Z1748,Z3158,Z4010⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),Z3434,Z4108⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1382 32),(R Z2429 u112 112),Z3823⟩,⟨Z633,(R u32 Z1543 32),(R u120 Z2783 120),(R Z3943 u76 76)⟩,⟨Z913,(R u52 Z1802 52),(R (R Z3258 u123 123) u125 125),(R Z4030 u76 76)⟩,⟨(R u70 Z1103 70),(R u121 (R u105 Z2104 105) 121),Z3548,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1120 7),(R u46 Z2135 46),Z3564⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1388 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3837⟩,⟨(R u46 (R u6 Z648 6) 46),Z1552,(R Z2804 u114 114),Z3948⟩,⟨Z931,(R Z1850 u116 116),(R u120 Z3292 120),Z4036⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1168 32),Z2263,Z3614⟩,⟨(R u105 (R u65 Z412 65) 105),Z1428,(R u52 Z2600 52),Z3876⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),(R u120 Z2841 120),Z3975⟩,⟨Z978,(R u6 Z1912 6),Z3341,Z4058⟩⟩,⟨⟨(R Z189 u76 76),Z1277,(R u48 (R u46 Z2341 46) 48),Z3690⟩,⟨Z484,(R u32 Z1485 32),(R u52 (R u50 Z2663 50) 52),Z3905⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1696 50),(R u120 (R Z2910 u116 116) 120),Z3993⟩,⟨(R Z1027 u5 5),(R u7 Z1968 7),Z3405,Z4080⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1370 u89 89) u123 123),Z2395,Z3762⟩,⟨Z590,Z1525,(R (R Z2751 u113 113) u125 125),Z3927⟩,⟨(R u50 Z858 50),Z1763,(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4015 u76 76)⟩,⟨(R u6 Z1077 6),Z2011,Z3446,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),(R (R Z2169 u110 110) u122 122),Z3572⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1392 32),(R u57 (R u50 Z2497 50) 57),Z3854⟩,⟨(R u70 Z664 70),Z1573,Z2821,Z3956⟩,⟨Z939,Z1866,Z3317,Z4042⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1210 u96 96),Z2276,Z3619⟩,⟨Z433,(R Z1450 u61 61),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3882⟩,⟨(R u71 Z720 71),Z1640,Z2846,(R Z3979 u76 76)⟩,⟨(R Z999 u116 116),(R u46 (R u6 Z1923 6) 46),Z3359,Z4063⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1294 u58 58),(R u46 Z2348 46),Z3710⟩,⟨Z496,Z1490,Z2704,Z3909⟩,⟨(R u1 Z804 1),Z1715,Z3052,Z3997⟩,⟨Z1048,(R u7 Z1978 7),Z3417,Z4087⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1375,Z2401,Z3778⟩,⟨(R Z602 u5 5),(R u32 Z1535 32),(R u50 Z2759 50),Z3933⟩,⟨Z873,Z1780,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4020 u76 76)⟩,⟨(R u70 Z1091 70),(R u120 Z2049 120),Z3512,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3579⟩,⟨(R u1 Z373 1),Z1403,(R u57 Z2505 57),Z3861⟩,⟨(R Z682 u110 110),Z1579,(R u120 Z2833 120),Z3961⟩,⟨Z951,Z1886,Z3321,Z4047⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1226 57),(R u48 (R u46 Z2330 46) 48),Z3632⟩,⟨Z446,Z1457,(R u52 (R u50 Z2649 50) 52),Z3886⟩,⟨(R u71 Z729 71),(R u1 Z1656 1),(R u120 Z2887 120),Z3983⟩,⟨(R Z1003 u116 116),(R u70 Z1941 70),Z3376,Z4068⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1318 u89 89) u122 122),(R u48 Z2385 48),Z3719⟩,⟨(R Z522 u76 76),(R u32 Z1496 32),(R Z2722 u61 61),Z3915⟩,⟨(R u65 Z821 65),(R Z1744 u114 114),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4005⟩,⟨(R u6 Z1060 6),(R u71 Z1993 71),Z3427,Z4103⟩⟩,⟨⟨(R u71 Z308 71),Z1379,Z2424,Z3803⟩,⟨Z625,(R u32 Z1539 32),(R u50 Z2771 50),Z3937⟩,⟨Z900,Z1794,(R (R Z3237 u59 59) u61 61),(R Z4026 u76 76)⟩,⟨(R u70 Z1099 70),(R u121 (R u105 Z2098 105) 121),Z3524,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1153 71),(R u105 Z2209 105),Z3596⟩,⟨(R u65 Z396 65),(R (R Z1422 u76 76) u96 96),(R u52 (R u50 Z2554 50) 52),Z3868⟩,⟨(R u7 Z694 7),(R Z1584 u96 96),(R u120 Z2837 120),Z3969⟩,⟨Z963,(R Z1901 u69 69),Z3333,Z4052⟩⟩,⟨⟨Z141,(R u57 Z1234 57),(R u46 Z2335 46),Z3663⟩,⟨(R Z469 u76 76),(R (R Z1480 u89 89) u125 125),(R u52 Z2656 52),Z3901⟩,⟨(R u48 Z746 48),(R u65 Z1679 65),(R u120 (R Z2906 u116 116) 120),Z3987⟩,⟨Z1013,(R Z1952 u110 110),Z3384,Z4075⟩⟩,⟨⟨(R u70 Z279 70),(R Z1344 u59 59),(R u48 Z2390 48),Z3742⟩,⟨(R Z551 u44 44),Z1513,Z2730,Z3919⟩,⟨Z845,Z1751,(R u46 Z3178 46),Z4011⟩,⟨(R u6 Z1071 6),(R u71 Z2002 71),Z3437,Z4110⟩⟩,⟨⟨(R u71 Z312 71),Z1384,(R Z2430 u112 112),Z3824⟩,⟨(R u6 Z635 6),(R u32 Z1544 32),Z2787,(R Z3944 u76 76)⟩,⟨Z916,(R u52 Z1815 52),(R (R Z3259 u123 123) u125 125),(R Z4031 u76 76)⟩,⟨Z1110,(R u121 (R u105 Z2106 105) 121),Z3550,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
