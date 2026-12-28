import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2474094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244349) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 136354072559706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 195719646969892)) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 981897982156300482) (lf 8389501005)) (node (node (lf 50031738740763) (lf 1105944) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 6107586579) (lf 132507191877809)) (node (node (lf 11476967587) (lf 16107044888) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 16980353243) (lf 3211529))) (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 139654620758136) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 1071983720075411622)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 14027432133) (lf 62129856929895)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 120960373522580) (lf 1859763)) (node (node (lf 99517413499043) (lf 100067638165556) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 69825364451407) (lf 3195157))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 4899528773) (lf 1925227)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 7449731143) (lf 132507192090855)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 88858040197222780681601030) (lf 128655075131446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 140202699612367) (lf 3309863))) (node (node (node (lf 1286277) (lf 3539303) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 1663051) (lf 1071986469458690218)) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447573) (lf 12396576851988690042896) (lf 8855513644349823500462)) (node (node (lf 12819095703) (lf 16107315312) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 12765561280206010400794) (lf 140203706269886)) (node (node (lf 8486322024707295297670) (lf 126457259802696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 104466222547104) (lf 876643) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3244351) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 5167947843) (lf 1612349146651181126)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 5167996997) (lf 132507057873101)) (node (node (lf 10404369013426501156891) (lf 12080701492) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339772813353) (lf 1728659) (lf 132506789224625)) (node (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091061) (lf 14832853149) (lf 3260685))) (node (node (node (lf 303109) (lf 3342667) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (lf 3557187619) (lf 15906480325) (lf 62129856897071)) (node (node (lf 4093878293) (lf 16107233392) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 6376054855) (lf 25233924152)) (node (node (lf 810740302977712260) (lf 119858847760436) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325103) (lf 12913148743045081579550) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218155) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 10182728842672787832836) (lf 11275378728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33538930286643) (lf 14966989007) (lf 140203907735783)) (node (node (lf 4228112411) (lf 12483436602) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 8120885273) (lf 16980345020)) (node (node (lf 100616656707747) (lf 139650191573046) (lf 100616656707747) (lf 100616656707747)) (lf 12819341489) (lf 9371950412022486253726) (lf 3457321))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 58829979607107) (lf 1941613)) (node (node (lf 118209782210711) (lf 15704563818) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 132505178595529) (lf 1974385)) (node (node (lf 10805829789) (lf 16912621692) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 999920078253867210) (lf 3195139)) (node (node (lf 26940786647049) (lf 138551887888456) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 6913024067) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13490495683) (lf 128108608643271)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (lf 132503030849709) (lf 6241787981) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 14698569923) (lf 1085498367919390896)) (node (node (lf 3557072931) (lf 117659019165736) (lf 3557072931) (lf 3557072931)) (lf 139100905971869) (lf 2072797) (lf 3211535))) (node (node (node (lf 1351813) (lf 3359063) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 127008023044291) (lf 136905372803241)) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 5436465227) (lf 61030076833871)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 47834326425623) (lf 16712007864)) (node (node (lf 30239321546787) (lf 136351522422836) (lf 30239321546787) (lf 30239321546787)) (lf 12819292319) (lf 14967070879) (lf 3359011))) (node (node (node (lf 368657) (lf 3424613) (lf 368657) (lf 368657)) (lf 15906218149) (lf 114912455614601) (lf 131407546245323)) (node (node (lf 12147990677) (lf 12214902838) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 16040714443) (lf 140203907735727)) (node (node (lf 6375858207) (lf 14362484822) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 52233044189259) (lf 210015244632158)) (node (node (lf 127005875314855) (lf 126456320278586) (lf 127005875314855) (lf 127005875314855)) (lf 12819243169) (lf 14899970256) (lf 3244331))) (node (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (lf 16040468655) (lf 129206509478091) (lf 8389501035)) (node (node (lf 13745439023113) (lf 16644087928) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 16174948557) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 12080021528) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 999919527894007962) (lf 3293443)) (node (node (lf 10920724719606218145800) (lf 128657222615126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 15504007363) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 136355548954736) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 1071984270166999238)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (lf 11879686313) (lf 14027432139) (lf 1080994218401956012)) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 14765670596) (lf 811059)) (node (node (lf 3557138469) (lf 131952670539816) (lf 3557138469) (lf 3557138469)) (lf 69823216705591) (lf 16980353229) (lf 3326223))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (lf 4094042157) (lf 8486466154191170060422) (lf 1117024664621465768)) (node (node (lf 14161207443) (lf 1089543) (lf 14161207443) (lf 14161207443)) (lf 12148170915) (lf 5302214727) (lf 69826438291535)) (node (node (lf 12684894365) (lf 1187864) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 122609976533143) (lf 208915598770268)) (node (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 17114587343) (lf 3195173))) (node (node (node (lf 9887797121271134814212) (lf 3408231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 936859236700815496) (lf 131407411962027)) (node (node (lf 47830433718291) (lf 13422862408) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 14966595743) (lf 15436226662) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 52232909905995) (lf 140203773386943)) (node (node (lf 127005875364007) (lf 138550948364346) (lf 127005875364007) (lf 127005875364007)) (lf 12416589985) (lf 14899871904) (lf 3211569))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 120410416439491) (lf 7584194637)) (node (node (lf 84626873552489231146975240) (lf 17046741118) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835849238) (lf 6107619411) (lf 132507192107217)) (node (node (lf 6644097059) (lf 14362001432) (lf 6644097059) (lf 6644097059)) (lf 16980091067) (lf 1567303803656044572) (lf 3449251)) (node (node (lf 128104984289445) (lf 139652339056726) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 1053968771877191842) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 286725) (lf 286725)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8338874188302428700867) (lf 195720318058532)) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 1053955576194228418) (lf 8389500973)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 1761491) (lf 132507057856721)) (node (node (lf 11476983971) (lf 16643981336) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 14832853149) (lf 3178765))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 139654889193596) (lf 129204361715875) (lf 129204361715875)) (lf 113812943986883) (lf 136905372803303)) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 14832771277) (lf 69826572574827)) (node (node (lf 1946378261) (lf 15704342535) (lf 1946378261) (lf 1946378261)) (lf 12416639145) (lf 14765555860) (lf 1728691)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 11732412989545260630046) (lf 69825364451359) (lf 3227925))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 40136939708425) (lf 59930565173323)) (node (node (lf 29138736029715) (lf 196613) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 7449862223) (lf 140203907735787)) (node (node (lf 8117414157133615939732) (lf 12214255633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 140202699612319) (lf 3375401))) (node (node (node (lf 1417349) (lf 3359083) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 50032947060803) (lf 1071986469458493610)) (node (node (lf 84023517546408279781031942) (lf 15435874309) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 14027448525) (lf 9372026984762365821102)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 12765570287405265141786) (lf 140203706269886)) (node (node (lf 1384489) (lf 128656283091016) (lf 1384489) (lf 1384489)) (lf 104465954111648) (lf 811075) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3277119) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 1612349146651181094)) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (lf 11216124826914660876304) (lf 6241755211) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 12214255623) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 14698602707) (lf 1085498367919587536)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 16980091053) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 15906611405) (lf 69826572574799)) (node (node (lf 6241361941) (lf 16643981319) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 6376054807) (lf 2040040)) (node (node (lf 810742502000967812) (lf 126455917625396) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325087) (lf 14967070935) (lf 3162395))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 12101424440460528091144) (lf 13355938164705535279146)) (node (node (lf 99516339626131) (lf 12080021509) (lf 99516339626131) (lf 99516339626131)) (lf 31339638579237) (lf 16040730831) (lf 132507192058063)) (node (node (lf 6375596059) (lf 13422362641) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 8120770585) (lf 139104060407996)) (node (node (lf 127004935774371) (lf 109963645616186) (lf 127004935774371) (lf 127004935774371)) (lf 12819341473) (lf 14967087265) (lf 3522857))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 12175256455500821782594) (lf 7584194667)) (node (node (lf 819742003734659206) (lf 16107044869) (lf 819742003734659206) (lf 819742003734659206)) (lf 846776247694688404) (lf 16174948559) (lf 1657386792662171728)) (node (node (lf 10805829789) (lf 17046683665) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 999920078253867162) (lf 3219847)) (node (node (lf 10920724719606218145828) (lf 139651399532616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 6913024035) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758931139) (lf 131407277777063)) (node (node (lf 663569) (lf 3473785) (lf 663569) (lf 663569)) (lf 11879702697) (lf 6241755205) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 14698569875) (lf 1085498367650955440)) (node (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 1810589) (lf 3244303))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (lf 4094009387) (lf 127008023109831) (lf 132506789159081)) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 5436465223) (lf 61030076833839)) (node (node (lf 12684861595) (lf 17046683655) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 12617996332616565440534) (lf 16712007864)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 17114325175) (lf 14967038159) (lf 3391779))) (node (node (node (lf 630801) (lf 3457381) (lf 630801) (lf 630801)) (lf 15906349229) (lf 128107132035269) (lf 131407546245291)) (node (node (lf 810733704834072708) (lf 12482723845) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464596172608782372) (lf 14966972615) (lf 140203773485287)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 52233044189211) (lf 210015244632126)) (node (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 12685090993) (lf 122060556337312) (lf 3309867))) (node (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (lf 11745452199) (lf 120410282221763) (lf 7315742797)) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (lf 11437260579666835947558) (lf 16174948553) (lf 1657386792661942320)) (node (node (lf 2617548835) (lf 12214255640) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 1810525) (lf 3326211)) (node (node (lf 10920724719606218129416) (lf 131955757547606) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570650179) (lf 15504007331) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 138554572243056) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 1071984270166999206)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (lf 132503030833321) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 120960373522580) (lf 679987)) (node (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 16980353181) (lf 3391763))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (lf 7315267629) (lf 8486466157489704943750) (lf 1080992019110232232)) (node (node (lf 12013756563) (lf 1106053) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 6375989323) (lf 69826438291503)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 34638576115739) (lf 122060220809414) (lf 208915598770236)) (node (node (lf 56628003266595) (lf 117659958689846) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 17114587295) (lf 3227941))) (node (node (node (lf 1286289) (lf 3424615) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 1044945627757707400) (lf 131407411765419)) (node (node (lf 30238650343447) (lf 14362001413) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 1712209) (lf 140203773485231)) (node (node (lf 10671579287) (lf 15704342545) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 12765570287955625001034) (lf 17114710238)) (node (node (lf 6715398561535624495238) (lf 139650460008506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 855787295642878112) (lf 14765654176) (lf 3244337))) (node (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 129206509461699) (lf 7584194605)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 5839151171) (lf 132507192107185)) (node (node (lf 6644129827) (lf 14630469656) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 1567320846287601692) (lf 3482023)) (node (node (lf 128105521160357) (lf 126458467762266) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 7315677221) (lf 3522875))))) (node (node (node (node (node (lf 286727) (lf 3309885) (lf 286727) (lf 286727)) (node (lf 8560118009301034123400) (lf 139652607492186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 1892455)) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 1053962173398221003) (lf 110016824881924623630434348)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855784546461073558) (lf 1794259) (lf 132507057856689)) (node (node (lf 12013854883) (lf 16912449560) (lf 12013854883) (lf 12013854883)) (lf 12685058221) (lf 14832853197) (lf 3195149))) (node (node (node (lf 73733) (lf 3195211) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 118210990497987) (lf 132506789404873)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 15906513101) (lf 69826572574823)) (node (node (lf 4093878299) (lf 15704580202) (lf 4093878299) (lf 4093878299)) (lf 16711622839) (lf 1761367) (lf 15168323762)) (node (node (lf 6641602578041397330052) (lf 109963242962996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070832476190) (lf 69825364418639) (lf 3277077))) (node (node (node (lf 1630343) (lf 3342685) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 5436416071) (lf 61030076801067)) (node (node (lf 29139004465171) (lf 1089560) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 14027448523) (lf 132507192090831)) (node (node (lf 1302559) (lf 12215001142) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 8120885321) (lf 16980476124)) (node (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3408169))) (node (node (node (lf 1679493) (lf 3391851) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 58829979623499) (lf 1062978719843958954)) (node (node (lf 118208171532435) (lf 15436128358) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 132505178595533) (lf 9372026984762097385646)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 122610245066907) (lf 3162371)) (node (node (lf 26940786663461) (lf 131954818023496) (lf 26940786663461) (lf 26940786663461)) (lf 103366442483872) (lf 811043) (lf 3473717)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309887) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 11953832472922519257092) (lf 1612345298024710182)) (node (node (lf 139273) (lf 3408249) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 7315497035) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 12214919222) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 14430134467) (lf 1085498367919587504)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 8707854109071898132676) (lf 69826572574767)) (node (node (lf 6241624093) (lf 16644104312) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 52232641470535) (lf 16712007864)) (node (node (lf 810742502202318980) (lf 128654940913716) (lf 810742502202318980) (lf 810742502202318980)) (lf 17114325179) (lf 14967070927) (lf 3195163))) (node (node (node (lf 900799099506311300) (lf 3375461) (lf 900799099506311300) (lf 900799099506311300)) (lf 15906250925) (lf 128106595147973) (lf 13355929156955920744490)) (node (node (lf 10537312403) (lf 12080685108) (lf 10537312403) (lf 10537312403)) (lf 33538661834789) (lf 13893198023) (lf 132507192058031)) (node (node (lf 4228112407) (lf 13422960712) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 1794139) (lf 139104060407996)) (node (node (lf 100617059377319) (lf 117660227125306) (lf 100617059377319) (lf 100617059377319)) (lf 12819308721) (lf 14966988961) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 12175328513094859710530) (lf 68727060930667)) (node (node (lf 963857191810515078) (lf 16107217008) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163456660) (lf 14027432137) (lf 1657386792662171696)) (node (node (lf 1319071) (lf 17046839422) (lf 1319071) (lf 1319071)) (lf 68723570810909) (lf 999920078253801626) (lf 3227907)) (node (node (lf 10920688686960707141640) (lf 119861129461846) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 7181459523) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 10994736881380318609451) (lf 138554169589866) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13758963909) (lf 128108608413863)) (node (node (lf 1187977) (lf 3506553) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 7315497029) (lf 1135039063399416012)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 14832787605) (lf 1085497268139327664)) (node (node (lf 3020234789) (lf 126455112319016) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 16980353229) (lf 3260687))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 10403111059) (lf 57349) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 6376005711) (lf 69826438324303)) (node (node (lf 14832345243) (lf 17046757502) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 122609976631447) (lf 2072701)) (node (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (lf 17114325167) (lf 17114587351) (lf 3522851))) (node (node (node (lf 630813) (lf 3539301) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 16040714439) (lf 131407411994831)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 51133398278219) (lf 210015244501054)) (node (node (lf 127005338427555) (lf 131953878499386) (lf 127005338427555) (lf 127005338427555)) (lf 12685090977) (lf 14899970208) (lf 3326251))) (node (node (node (lf 647175) (lf 3408241) (lf 647175) (lf 647175)) (lf 12819226795) (lf 129206375243971) (lf 7315742765)) (node (node (lf 3825410071) (lf 16912523388) (lf 3825410071) (lf 3825410071)) (lf 11437260579666835947542) (lf 8855378520966094717072) (lf 1657386792527724592)) (node (node (lf 2885984291) (lf 12482723864) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 68725718605901) (lf 3350935)) (node (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 15772442819) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 139654083887216) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 1044962122311188646)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639157) (lf 14765670548) (lf 203416228479026)) (node (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 1826911) (lf 3490067))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (lf 4094009381) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 14161240211) (lf 1187845) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 122060220809366) (lf 208915598639164)) (node (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 122610245099727) (lf 3211559))) (node (node (node (lf 1417361) (lf 3457383) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 1044949476249747592) (lf 129207851638955)) (node (node (lf 47832447000599) (lf 14362386518) (lf 47832447000599) (lf 47832447000599)) (lf 99517816152213) (lf 62127843434569) (lf 140203773452495)) (node (node (lf 12819095707) (lf 15704662122) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 12765570287955625000986) (lf 17114710206)) (node (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 104466222612656) (lf 1859683) (lf 3309873))) (node (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 129207314800843) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 1187975) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552530086) (lf 5839151123) (lf 132507192074449)) (node (node (lf 87650737709102135901454371) (lf 15435874328) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 1810651) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 195720318304324) (lf 3178813))))) (node (node (node (node (node (lf 286739) (lf 3162431) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 61029808365607)) (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 1679437) (lf 139104396091627)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 1728707) (lf 132507057660081)) (node (node (lf 15235113123) (lf 17046683672) (lf 15235113123) (lf 15235113123)) (lf 12685058205) (lf 16980353243) (lf 3244301))) (node (node (node (lf 172037) (lf 3293515) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 127007083520195) (lf 132506789404841)) (node (node (lf 5570224147) (lf 3539325) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 14832738501) (lf 62129856897103)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 136901614297257) (lf 6376054867) (lf 2039929)) (node (node (lf 774711505958748292) (lf 117659824472116) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325111) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 5436416069) (lf 13355938164705535475786)) (node (node (lf 29139004497941) (lf 11274616837) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 14027448519) (lf 132507192090799)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 5839069209) (lf 16980476092)) (node (node (lf 96218610196643) (lf 138550679928886) (lf 96218610196643) (lf 96218610196643)) (lf 12819341497) (lf 140202699579551) (lf 3424553))) (node (node (node (lf 1417373) (lf 3441003) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 58829979639883) (lf 1071985919098699946)) (node (node (lf 118209782145171) (lf 15704342533) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571348) (lf 14027448521) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 122610245001371) (lf 3187075)) (node (node (lf 31338833174565) (lf 136352864600136) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 7181492323) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 1612349146650951718)) (node (node (lf 270353) (lf 3424633) (lf 270353) (lf 270353)) (lf 11879702701) (lf 5436448837) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 2751766563) (lf 109962437656616) (lf 2751766563) (lf 2751766563)) (lf 139100905971885) (lf 1810637) (lf 3162383))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 118211393151171) (lf 136905372803273)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 1695823) (lf 69826438324327)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 52232641470487) (lf 2039992)) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 12819292335) (lf 17114587355) (lf 3277083))) (node (node (node (lf 237585) (lf 3391845) (lf 237585) (lf 237585)) (lf 12684992677) (lf 128107132035271) (lf 13355938164155175485482)) (node (node (lf 12147925139) (lf 12214255621) (lf 12147925139) (lf 12147925139)) (lf 33538930286629) (lf 14966972619) (lf 140203907735759)) (node (node (lf 6375596055) (lf 14362001425) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 52233044189267) (lf 69826438225983)) (node (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 12819308705) (lf 14832771233) (lf 3195179))) (node (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 12819243183) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 963870386419851398) (lf 16643981317) (lf 963870386419851398) (lf 963870386419851398)) (lf 1499191) (lf 132505178579145) (lf 13577312605488510795824)) (node (node (lf 1319069) (lf 11274616856) (lf 1319069) (lf 1319069)) (lf 11658617006051033448476) (lf 990912328639266970) (lf 3252619)) (node (node (lf 10920724715757726105608) (lf 126458199326806) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 15772475619) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 139653681234026) (lf 102816082665643) (lf 102816082665643)) (lf 918844288368394372) (lf 131407143297191)) (node (node (lf 1319057) (lf 3539321) (lf 1319057) (lf 1319057)) (lf 16174686383) (lf 7315628109) (lf 1135039063399415980)) (node (node (lf 120407194820755) (lf 14362001415) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 14832672917) (lf 811091)) (node (node (lf 3557105701) (lf 128654135607336) (lf 3557105701) (lf 3557105701)) (lf 34638576148511) (lf 16980353181) (lf 3293455))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (lf 3288703013) (lf 8486430125394151096454) (lf 1117024664621465800)) (node (node (lf 12013723795) (lf 1105925) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 7449747535) (lf 69826438324271)) (node (node (lf 10805813397) (lf 196625) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 118211661586583) (lf 68726792364093)) (node (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 14967038111) (lf 3178789))) (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (lf 1433647) (lf 1044949476249747652) (lf 131407411962059)) (node (node (lf 30238247673875) (lf 13422362629) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 16040845519) (lf 131407411994799)) (node (node (lf 12819112095) (lf 15435874321) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 51133398278171) (lf 1720444884026638398)) (node (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (lf 12685025441) (lf 122060556337312) (lf 3178801))) (node (node (node (lf 9961593105864873607174) (lf 3441009) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 129207314784459) (lf 8389533805)) (node (node (lf 3825410069) (lf 17046683653) (lf 3825410069) (lf 3825410069)) (lf 11437233557518980268054) (lf 1728595) (lf 132507192107241)) (node (node (lf 2886000675) (lf 13422362648) (lf 2886000675) (lf 2886000675)) (lf 12685107357) (lf 68725718605853) (lf 3416479)) (node (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 15772442787) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 138555109113976) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 16174686377) (lf 15906480331) (lf 1957999)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 14094467220) (lf 1859795)) (node (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 69825364451415) (lf 3522835))) (node (node (node (lf 1122439) (lf 3178845) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 44535120453701) (lf 1117024664621220008)) (node (node (lf 7748434236364146507923) (lf 1089553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 6375989319) (lf 110621361574202983892762670)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 118211594469526) (lf 1711436585126035516)) (node (node (lf 56628540203047) (lf 126456051843126) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 122610245099679) (lf 3227943))) (node (node (node (lf 1679505) (lf 3506535) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 1044949476249731208) (lf 1071986469458690250)) (node (node (lf 47832446984211) (lf 14630469637) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447589) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 14966579355) (lf 16107044881) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 12765570287955624935450) (lf 17114579134)) (node (node (lf 8486322024707362447494) (lf 119860189937736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 104466222612640) (lf 843875) (lf 3375413))) (node (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 129207314768067) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 196615) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 6107586627) (lf 132507192074417)) (node (node (lf 11208532131) (lf 15704342552) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 14832853197) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 131956025983066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161600707) (lf 195720318304292) (lf 3195197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x289608e800f00d9 0x289e4dc85451375 0x1872514c1d10c39 0xfe432f4a2b8396) (w 0x22ac4454a2d87f6 0x28be38e872910fa 0x1ce4518c7791145 0x28d63c880769467)) (q (w 0x1dc3b4889b0f21 0x6f40df8a37801a 0x28ee216853a9473 0x28a251ec3990ea5) (w 0xdcc1ab4a298e42 0x17042b44a3f856e 0x1a3403645c188fa 0x22ac3f54a418d1e))) (q (q (w 0x2916179888b1487 0x1643b288990f05 0x1d940064a47801a 0x2926350860a8ecb) (w 0x1643c2c76b0f09 0x1b23c8c7911497 0x19843338253093e 0x162e2c5806c949b)) (q (w 0xbca527c5ef0e49 0x37417a4a518372 0x214e3bd885294a7 0x217252ac11b0ad5) (w 0x182c3f8885d90f6 0x22844464a5785e6 0x180252dc84f14b3 0xd242b54a5d880a)))) (q (q (q (w 0x127c3a24a5f8e46 0x127c124806c94c3 0x29962f0864e94c7 0x218a533c27d0111) (w 0x29ae44e8a699156 0x29b62f086710c8d 0x1922537c6c10ccd 0x199a538c5e10cd6)) (q (w 0x13545334a73844e 0x208c44c881294cf 0x29de281853c94eb 0x1dac3b485e30019) (w 0x298624e8a608ed7 0x17fa53cc38500d9 0x22ac42b4a7b8bbe 0xa9c1b282d294fb))) (q (q (w 0x296652c87e094ff 0x14fa540c5b50bb1 0x222440f4a838a06 0x2a16216861c903f) (w 0x22ba543c5b70bb1 0xb5c4654a899122 0x10645414a8b8656 0x2a3e2168a82951b)) (q (w 0xb5a548c3250e5d 0xa9c549c029004e 0x1fd63bf87f4952b 0x22243df4a97867a) (w 0x2a6643d88928f7f 0x21da54dc5df0c01 0x222a54ec88f1122 0x22ac4544a9f94fa))))) (q (q (q (q (w 0x1d4c551c88b1543 0x2a9e42987e4954b 0x223445087e105ad 0x2aae1c5806c9553) (w 0x15aa3f4c77d0fd1 0xf92556c5050afa 0x2a643e44aaf853e 0x2ac62da853c9533)) (q (w 0xc7417f4ab38a06 0x167429e4ab5856a 0x2ae63bb8858956f 0x1f7a55dc3ad147d) (w 0x1f0c0f74abd9486 0x1d5255fc7eb0efe 0x16dc29e4ac18b3a 0x2b16450889e9587))) (q (q (w 0x1d72563c5990e89 0xcbc3964ac98d92 0x7bc463472d8c56 0x2b3620985189597) (w 0x182a567c77b0f91 0x1bb2568c89310ba 0x2b4e454877f10e6 0xf8a56ac2bd05fd)) (q (w 0x22a43aa4ad7853e 0x1aac3a84ad98efe 0x2b76551875495b7 0x2b7e16b8ad90fbd) (w 0x1eb2570c67714f5 0x130c3a947ad9136 0x223c3944ae38eaa 0x222c3944ae58ef2)))) (q (q (q (w 0x2ba6454877f15cf 0x1d523d5c8990f55 0x14f42ce8aeb95d2 0x1de44474aed8a06) (w 0x2bc620a851895df 0x10b42a04af38b1e 0x2bde317872a95eb 0x2a92544ca890ea5)) (q (w 0x1ea2552c7290d4a 0x1a4c03647a99096 0x2bee450884e95f3 0x1cbc1958adf1195) (w 0xa40138a770b3a 0x2b7c57688ee95bf 0x2b7c55988f695bf 0x2a2e545872e95bf))) (q (q (w 0x1d4257ec5ab0a79 0x2c062ce8aff95d2 0x1ca2581c8a10fc1 0x9c5454aa99552) (w 0xcac3974a8b8052 0x1cbc1978aca960b 0xdc2565c029004a 0x12dc3a84b078ffa)) (q (w 0x2c2e190872e9613 0x222586c6230e55 0x10b430c4b0f84f2 0x2c4e57d87c49623) (w 0x233c2a48a9111dd 0x74430d4b1581ba 0x2b561d38ad4962f 0x2c662ef86a50c15)))))) (q (q (q (q (q (w 0x106c58dc5df0c19 0x2c7e2ef8608963b 0x28c43f14b218d4a 0x2c961d98ab49647) (w 0x2a6a593c69115f1 0x1cf2594c02b0052 0x16d43af4b2b9646 0x2cbe550884c965b)) (q (w 0x1d423e3c8910f8d 0xa9456f4b318d72 0x35407a8b051196 0x1ddc3f08a8a95bf) (w 0x2b7c1788acb0f8a 0x232c54888cf054a 0x2a2e46d80f5160a 0x2bb23bec77d0f95))) (q (q (w 0x35455988f701ea 0x2b2e1c487488f97 0x2b9c3bf88571635 0x2a52178c2f115bf) (w 0x20241d1872914b2 0x2ad43d388cb0ede 0x22d417888cf01c6 0x10640a683950002)) (q (w 0x22412b842d11c6 0x14f454184d30b6e 0x22dc06a88db0a06 0x152c46b87cb117a) (w 0x236c07a8a8b11de 0xa9416b4001962a 0x3d633b873881c7 0x238a178c3f7086d)))) (q (q (q (w 0x142c57e476f9652 0x202639086608f97 0xcfa45acb2f0ea1 0x1dd43cc48bd86ca) (w 0x1e66424877580ee 0x212615b837305c9 0x2b5a545c329155d 0x12d45844a958652)) (q (w 0x2b5e33b873a955f 0x179c576c41b0c11 0x1ffe44d87fe95fb 0x202e3ca886d1015) (w 0x2132584c0770746 0x22ac4184b1594fa 0x2cce455884c9063 0x2272000c0011185))) (q (q (w 0xc1c3984b359542 0x2cde59a87388e63 0x1ca259cc3070e5d 0x2cf63bb8b3b911a) (w 0xc0259fc67111cd 0x6bc3104b4183ae 0x1f8659e87e09687 0x186259ec69f15fd)) (q (w 0x10a42a04b458d96 0x21ec4104b478b66 0x2d2614c82069043 0x2be609d84ab15f1) (w 0x1ca25a5c69f0ea1 0x1f243bd8b4d9126 0x1f262d985d08ef7 0xb9a5a7c42b0c31))))) (q (q (q (q (w 0xecc3af4b518712 0x1b3c274871296a7 0x191c2ac871c96ab 0x218e3bf886310fa) (w 0xf822c5c58d0b15 0x162a2c6c15502c2 0xe2e3a287470716 0x162c036838d0e91)) (q (w 0x2d5e1c586930d22 0x2d6604b809b0bb1 0x12ac03685970d35 0x2d162198b4496b7) (w 0x1d6c3af83b714cd 0x5bc2cb85d496bb 0x2d8619182fc96bf 0x2d8e36681d50c35))) (q (q (w 0x812555c38d1555 0x3aa5b2c32303a2 0x22a451e4b67816e 0x2da639e889d0efe) (w 0x1d243a3859b164d 0x2aac3488ac696d7 0x14142b54ac796d6 0x208e44c882296db)) (q (w 0x40c2348465148d 0x83c2ae855b01fe 0x211c4374b6f8416 0x2dc603b86bd0f2e) (w 0xf825b9c6710e71 0x1d925bac39506be 0x28cc44747658ece 0x1e0e3c180588ecf)))) (q (q (q (w 0x11aa447c0c705a9 0x28ce3278649091a 0x1da5bbc2a505e9 0x226c3b447918f22) (w 0x178433585fc8ed3 0xbcc54487ee96f3 0x2dee338873a9513 0x2dea5bec1b90c19)) (q (w 0x1d025bfc2eb06be 0x13ec3b24b818ce2 0x2e1620585fc9707 0x21425c3c6af0c15) (w 0x7943764a319462 0x2e2e06e89389713 0x17fa5c6ca3116f5 0x18225c7c77910a2))) (q (q (w 0x21342ff4b918d5e 0x2e56454877f1727 0x17fa5cbc5f90e49 0x213c2ff4b998bc2) (w 0x1d42427c88d0eee 0x1d225cdc6a3172a 0x75c30e4b9d8b02 0x2e860eb8620973f)) (q (w 0x2e6e2f0866b1735 0xbd25d1c6a30ea1 0x1a7c3044abd957a 0x2e9e0cb82d6974b) (w 0x10145d4c1971535 0x2eb60cb82da9757 0x2ebe3bf887d0e39 0x2ec62ef81bd0c15))))))) (q (q (q (q (q (q (w 0x216a5d9c5ef0cbd 0x2ede4578bb59122 0x22bc3f7c8910fdd 0x21fa5ddc2f31773) (w 0x6e438e860b1572 0x2ef60dc860a9573 0x2efe31a893d0bbe 0x11725e0c72912c9)) (q (w 0x26c04a842d0c52 0x2f0e33485fc812b 0x216c3bc88af0ea1 0x2f1e32c835c978b) (w 0x29ea599cb330fd5 0x101428f4bc9832e 0x2f3606782ea9797 0x2e925e5c0c11795))) (q (q (w 0xe543ae4ba58832 0x2f4615e8354979f 0x7405684170a3d 0x23f402f88c101d6) (w 0x17dc539405f80f2 0x1a842f3860894e7 0x2574527895897a7 0x2f225eacba30d4a)) (q (w 0x188c38889590cd2 0x2f5e04d80990e56 0x22a43aa839507c5 0x25c07a889d0efe) (w 0xc1c57340f58132 0x22a45ea875097b3 0x228a5eacbd90efe 0x2f6e39e8bd995ca)))) (q (q (q (w 0xaf44a0894906ca 0x3d41838bd5056a 0x25b4281859d0ae6 0x16444b48a9112ca) (w 0x1d9c39440f58b6a 0x2f76334871097ab 0x227c3a887390d3e 0x22343bf87771152)) (q (w 0x26c04c8bdf9116 0x25a44b6859d0ae6 0x3d44b085b50b22 0x2f8659a875081eb) (w 0x2a445e04be38e72 0x2cd439e40f581ea 0xf941ca835f0eaa 0xc1c04c809707c6))) (q (q (w 0x25a42ce857301ea 0x3d62da896d0b22 0xd5a5e0c3131271 0x22ac4394be5856e) (w 0x2fa637588a917cf 0x229c5f5c7e905a5 0x24f439e8bed832e 0xe541f0832f06be)) (q (w 0xc1c04c80970eaa 0x29f444e4bef854a 0x19dc3528739177e 0x18bc04a896112b2) (w 0x1cac4a2850300be 0x2562ef8b7c80bf 0x18c4311893d12b2 0x216c39c867712c2))))) (q (q (q (q (w 0x22bc3bf8779113a 0xcac4a0485b9152 0x14fc20c885b17de 0x2514281872b00be) (w 0x1ca433b876680bf 0x2645ef87288ecf 0x1d9c4b0485b8136 0x17c4b2885b90b6)) (q (w 0x25b42ce8573060e 0x3d42da859112d2 0x15cc5e0885a80bf 0x16444b4896d0b3a) (w 0x3d607a89450b6a 0x17c07a872f12c9 0x1e42be85c880bf 0x256203cc05f00f6))) (q (q (w 0x1ce203dc6250bbe 0x253207ac777113e 0x264389807b0a8a 0x179c4ae407b8136) (w 0x1ec36486c312b2 0x250455d894880f7 0x1c7407d82a5055a 0x1ec41b887d0aba)) (q (w 0x152449c407b89f2 0xc9443ec96510b7 0x26404b83b307c6 0x1ec2d789549153) (w 0x1ee2ce889d0efe 0x3744ac81b905ed 0x1d7449e89390d92 0x1dfc4b287eb065e)))) (q (q (q (w 0xd7c39e889d00f6 0x25c1f183e1060e 0x250415289690132 0x24f24aac8a9128a) (w 0x2594428832f17ae 0x1d04451807b0ef2 0xe4c334836507ca 0x1d641d687111292)) (q (w 0x17402d894112aa 0x25a404d8099012e 0x21f202dc8a9128a 0x18cc49e405d8656) (w 0x1ca42a28311129a 0x25340dc8b1c80f7 0x18c43178959127a 0x223403d89650c46))) (q (q (w 0x227c3bf877710ae 0x1c44334873f113a 0xf943ac835f0e26 0x251402d805d07c6) (w 0x26c04c80971152 0x227439c405b92d2 0x16a02ec8570efe 0x1e402f89510ae6)) (q (w 0xd9439e405b8b22 0x26404b83e480f7 0x17c42d89508e7f 0xecc19283e28eef) (w 0x1d0a3bcc099012e 0x16444b485730cee 0x2fb41af805b12c2 0xd7c4a0893d054a)))))) (q (q (q (q (q (w 0xf84183832b065e 0x251404c809707c6 0x1e43bb89650ef2 0xc1c5c582f480b7) (w 0x22743bf87eb0e5e 0xd7c195873e8e87 0x1d0c03d873d1282 0xe541d68949055a)) (q (w 0x17c4a8857300b6 0x1de44a2859112d2 0x16e03c877712ca 0x17f202fcb2b05a5) (w 0x29ac32440798cee 0x1d0e33687388e7f 0x1da3bbc5031475 0x19ac5cc47798f26))) (q (q (w 0x1e4e20d8b1e8eff 0x21e23f5c5030a75 0xe5417e485b90f6 0x21f60e5861a90f3) (w 0x1d4a454c4190fd5 0x2ec08e4949872a 0x253632e835c8177 0x1baa4a8cb750ea5)) (q (w 0x20443f949558cee 0x256606782e68fe7 0x2c824aec69f163d 0x1c9202ec67700ba) (w 0x22444284969856a 0x25b615e872490a3 0x3d637580f510e9 0xb4a55dc5df00f1)))) (q (q (q (w 0x4f428e4b1d854e 0xbc01985209657 0x182458a85fc96eb 0x2e2e1fc8482962b) (w 0x1e3a5dfcaa705a5 0x2c4c0f7478f9132 0x177c2f08a069783 0x65c5df8bc897af)) (q (w 0x2f7e2e3875e977f 0x26da5f6c5030a39 0x1cba5f7c2a7054a 0xcc28f4bf1878e) (w 0x1b443894bf3805e 0xefc3ae4bf5852a 0x10c5874bf78da2 0x295e0dc8a56961f))) (q (q (w 0x1baa43fc87f0e39 0x165c0364bf98cda 0x29641694bfb8b2a 0x2e7e2f98b9e97fb) (w 0x1d525ffcbe91479 0x1b2600c3a10b4e 0x15a4129813314c2 0x161c3a48c0396da)) (q (w 0x19c34c4c058a0a 0x75c1824c0780d2 0xab41cc833e9813 0x30360e882fc9817) (w 0x17fc30185e30819 0x206e44c881a981f 0x1a5634a806b0d2d 0xd741aa81331499))))) (q (q (q (q (w 0x1cec56288748d2f 0x177c3054c118dda 0x305627987129827 0x305e21785b30a75) (w 0x215a60cc6350e65 0x109429d485797ce 0x306e1af83dc97cf 0x1d4260ec22706a9)) (q (w 0x202c1d24c1f8d5e 0x202e35386a900ee 0x1f2c29e850f023d 0x308612283548f97) (w 0x1862611cb350e75 0x60c1aa4c258832 0x12dc37a4c27830a 0x30ae0c081aa9853))) (q (q (w 0x2052616c3790e8d 0xd7c1aa48159136 0x96c12c82f2985f 0x205e44488169863) (w 0x1f62404c80906a9 0xa1c3c2c0590f0a 0x1da63b4800c9867 0x30d614f86331829)) (q (w 0x1baa61bc16f07c1 0x12943894c39888e 0x19b439d4c3b8e1a 0x228444f8ad6987b) (w 0x164423878a913f 0x30fe266865e8f17 0xb52620c12b05a9 0xbca621c0c706da)))) (q (q (q (w 0x1cf2622c26904ce 0x11c432f4c4786da 0x1e3e3c780769893 0x1b2625c21f06a9) (w 0x1d22626c6890d16 0xf7a57cc74715f2 0x22844324c4f825e 0x1f8e44887e290cb)) (q (w 0x294a434c87b10d1 0x142c29d487b8616 0x17bc36a865e98a3 0x12443754c5388fa) (w 0x315e21f86ea98ab 0x316626b84c90e25 0x176262dc6870e8d 0x2ba44a44c5d8b66))) (q (q (w 0x3186219862098bf 0x2e2a631c2bd1819 0xc40d24b8b8936 0x6a601881a8834b) (w 0x6aa0d3c031034d 0xcc20b41ab8062 0x77602181dc882f 0x6b20f0c04303c1)) (q (w 0x10c0ed41ad8062 0x77e02181de83b7 0x3b2077c04101dd 0x10407540ed8082) (w 0x299e0228a6681d7 0x12a026c03f0099 0x264150404b807e 0x34e01780d28133)))))))) (q (q (q (q (q (q (q (w 0x10da150c09b09e9 0x11421c4437808a 0x10d602284348873 0x2d9a21dc0450875) (w 0x11417844f58082 0x2d9e195884885e3 0x122615c2451855 0x24c2704025804a)) (q (w 0x1036015840c8093 0x712210c03d0841 0xec0e041c58076 0x70e01d81c28383) (w 0xa1a0cdc0290335 0x9c06442878122 0xa2e048828a8193 0xa22270c5ef14dd))) (q (q (w 0xe407042898122 0x29be2f98b6281c3 0x2bf25b1c2bf1811 0x1145ae4afd8d42) (w 0x2be604b8af896bb 0x2c5251cc03b1471 0x1a944054b158bbe 0x1db63b6800c9017)) (q (w 0x323b8c7710019 0x1e2402c400d8ee6 0x1e1e3c380588ee7 0x1da02cc78d00b1) (w 0x1e5c03b47898f2a 0x1e363ce80aa80ef 0x2aa3cac79f0155 0x1ec40be40ab8f36)))) (q (q (q (w 0x1e6e3da817c8f2f 0x1c720bec7b302f9 0x220438e479d9106 0x1ec6442871c8f3f) (w 0x20d238ec8870e39 0x212c41e47b39096 0x1e36425878c8f6b 0x1e523fdc8110ff5)) (q (w 0x20443cd47959022 0x204645588368f37 0x1fda3cbc8ab0f2d 0x228441c47f79142) (w 0x2ae45080aa906b 0x21fa0bec8a102f9 0x22443cf48379142 0x1f3644c87cc8f3f))) (q (q (w 0x1e82403c899100d 0x226c3dc47a19136 0x1f3e44d87ce8f73 0x2102412c89b1049) (w 0x22243d148399136 0x1e9e44487a68f47 0x1db23ddc8890f75 0x21b43b9476d9112)) (q (w 0x1e2643687888ee7 0x1dc2413c847104d 0x211c03b4771908e 0x1f5640787d480ef) (w 0x162006c80f0019 0x1040104059901e 0x20604080208083 0x82407c8b70041))))) (q (q (q (q (w 0xfc0104035806a 0x10e0218020807f 0x82022c0450041 0x1fc010407d80fa) (w 0x20f647d802080ff 0x82420c8fd0041 0x24440104847923a 0x21b648280209097)) (q (w 0x8243fc9210041 0x242401048819202 0x221648a80209107 0x82443c9250041) (w 0x24b40104889926a 0x226649880209123 0x8244dc90d0041 0x24a401048a19232))) (q (q (w 0x5600a80888043 0x22200bc0170111 0x22ec04440198032 0x23401b80248113) (w 0x136016804c804b 0x30aa025c02d0095 0x8c40748ab8062 0xd645c8034901f)) (q (w 0x20f201fc02d007d 0x2304420483d917e 0x22646080889083 0x212a423c8e1108d) (w 0x2324436484b91aa 0x21fe472887e90db 0x220a440c8c51101 0x23644424883919a)))) (q (q (q (w 0x221e4748886910b 0x2242444c8f91111 0x23d444c489191e2 0x226e468889a9133) (w 0x82450c8dd1141 0x65453d402191da 0x69612281a4916f 0x22ee32f82490ccd)) (q (w 0x69a472c47f0805 0x23d617482e7049e 0x69247dc19714fd 0x22ec34e41a58302) (w 0x14c417b48fd8cbe 0x240641b860d0a63 0x241602280430c41 0x23ec484cb230e75))) (q (q (w 0x23f2486c3650cee 0x1982488c3f90826 0x39c17f49158486 0xaec28487249233) (w 0x147c09f8518923b 0x25ec06e89bc9243 0x24a62f88618924b 0x1162496c41108b1)) (q (w 0x58c0764931882a 0x141c2fa8724926b 0x17dc15c87249813 0x283c04a89c89857) (w 0xe643aa4095933e 0x19dc3388a1098cb 0x31a62f085fc98cf 0x19c42fe4c6b910e)))))) (q (q (q (q (q (w 0x285a637cbd718db 0x57c08e4c7198d2 0x31d6350864698e7 0x31944e18ba31381) (w 0x31e63388a1698ef 0x179c5c34c7198e2 0x31ee269843a970f 0x14fa63ec16301dd)) (q (w 0x100a63fc0450082 0x8a2640c4d3099e 0x197a641c6671176 0x31343304c85989a) (w 0x11c0f94c87844e 0x19c44e04c898636 0xc4c188896e9917 0x262c18d8972991b))) (q (q (w 0xe1c1734c8d991a 0x89c34b4c8f81a2 0x147c1fb853e8d2f 0x324e10c86629923) (w 0x262a64ac2ad05e5 0x268264bc989061a 0x325e64b8311062e 0x28d264cc5e5146d)) (q (w 0x178c64c4c9b8f5a 0x32762ef88369933 0x1de264fc8371159 0xe3452047a78f4e) (w 0x412650c7450e92 0xa9c41b4c9b9936 0x27ec36989fc9947 0x1d1a652c5df0bc2)))) (q (q (q (w 0x166c2cc8a411556 0x18a4395459b9942 0x329e05285629943 0x291a654c7a30f0d) (w 0x1e141444cab8206 0x1e160f781f304b2 0x284a656c5e1106d 0x32be47889650b36)) (q (w 0x1e42658c3170e51 0x292a659c39d0736 0x32d62ff8a350ce6 0x28444b088ed0b35) (w 0x32e626a8434996f 0xbd265dc8ad0ea1 0x2ee464a4cbd8732 0x31941cc83090372))) (q (q (w 0x20ec5b7833c9773 0x208c3c14b6f8ff2 0x28da660c46d197f 0x330e28084ff0202) (w 0xb4a662c1b9170d 0x2bfa0c9c3610326 0x6cc51b4cc78d5e 0x13fc41b4cc9836e)) (q (w 0xb5a666c5ed1997 0x2bec58186011796 0x1e42667c1971797 0x1d52668c957123e) (w 0x1644354cd3873a 0x12545254cd58d0a 0x2f245988601146a 0x1db266bc1970bbe))))) (q (q (q (q (w 0xd843c24cd98a02 0x1f8c3e38b1d06c6 0x64e15381928f0b 0x1a8c51e4cdb862e) (w 0x337e360861899bb 0x338628285870a39 0x15bc639c0af18e5 0x338409e806d14c2)) (q (w 0x94c2828b75180a 0x2dd62c387490e8a 0x1d1a602c4cf1715 0x300c3a24ce39482) (w 0x31cc2904c038e92 0x2aac53084a90ade 0x65c58e4c73871a 0x339e0cb860299cb))) (q (q (w 0x2c72674c88d15f6 0x32d2675c1970fc2 0x192265ac5e10d6e 0xd7c6754ced8ce6) (w 0x2840834cef8e92 0x1eb43e782130682 0x6400a804299e3 0x33d60ac83e099e7)) (q (w 0x33de2fb821d0cc1 0x27c2672c35f19c9 0x13dc5d74cf98bc2 0x31143d380e099f7) (w 0x99c0f540e185ea 0x1784509426784ba 0x23404881f28f4f 0x75c2198cf299fb)))) (q (q (q (w 0x2e4e5d78b9299ff 0x35455b4d018bc2 0x22b417a8755156f 0x60c1144d038fda) (w 0x1dae2f2876a9a0b 0x26b2588c6251621 0x31cc6014d078bc2 0x161c3a287490a0a)) (q (w 0x34263f188fa98e7 0x343603d8d0b9146 0x33aa687c6450425 0x2a5c3ef4d11862e) (w 0xd0254bc193046a 0x28c050879f0c8a 0x28d43d28cf10192 0x1abc50546458f12))) (q (q (w 0x344e14e871499e3 0x19143d280070191 0x28c439d46458f12 0x32a665480c89a2b) (w 0x233a54bc2a7152d 0x2af60008a93157a 0x77a68bc0171121 0x21b20efc1890106)) (q (w 0xd946754d19802e 0x15e43b988429a37 0xb543f187f89a3b 0x49c095833f0ff3) (w 0x1cec24b8a971a3a 0x2a5e153836500f6 0x347e0a380a5020d 0x2a8419f85530ea9))))))) (q (q (q (q (q (q (w 0x3486446888b0fee 0x5400c80171105 0x32643cf49419282 0x156c081833b097a) (w 0x228c44e88110aba 0x6e452287288677 0x3266341873a948b 0xab465e4d2386ce)) (q (w 0x349634188b6997b 0x349e1ce839b1469 0xd9c39d82350679 0x34a60608ba6846b) (w 0x223e1538363111d 0xd0a695c18d05ad 0xd8c6204d2d8426 0x32d60cb8cb49a5f))) (q (q (w 0x1482697c2a71a5d 0x2bc0694d318262 0x65c0f74d338262 0x188269ac0370076) (w 0x57c2b74d3783b2 0x32d635a8cb49a73 0x158a69dc46d0ac5 0x1c9269ec55d0916)) (q (w 0x350615f8d3f8bee 0x19be26f866f0dd5 0x14626a1c39914a5 0x32c450f4bab9756) (w 0x34e669c85689a8b 0x351e1fb844d082d 0xc5444781931495 0x352e2858a3a9a93)))) (q (q (q (w 0x14725d3c2a7174d 0xd9456b4d4d8ae6 0x9c01482d89a9f 0xa1433f86ec9aa3) (w 0xc542b98d0c9aa7 0x355659182d49a1b 0x22b2591cb2300f5 0xa1c37a489f913e)) (q (w 0x35661b2889e9aaf 0x1d526adc49b0add 0x35761b2889f913e 0x2fb419f80c10ff1) (w 0x1fe615385730aa6 0x14626afc5df141d 0xd946884d618a06 0x292c0ca8c0e9ac7))) (q (q (w 0x126c20b4d65902a 0x14646b4c3f91acf 0x17ac0d9860a9ad7 0x35be0dc8c949adb) (w 0xa2411d83670e75 0x19dc5c48a7a8477 0x19fc39d4b899632 0x1cf26b9c3671ae3)) (q (w 0x30c3b54d7586d2 0x65c33c82d70bfe 0xa9c6a4cd491aef 0xc5c4798967125e) (w 0x27da6bccb0315f6 0x16842d28a031a96 0x35dc6594d4b8b3a 0xa9c6a58d779a4e))))) (q (q (q (q (w 0x336c4798967125e 0x2c826a5c317111e 0x352c5068d77097e 0x259c49782a7111e) (w 0x217457d831711e6 0x352e4c28b0319b6 0xa9c2d38d491469 0xc5c4798967125e)) (q (w 0x35de3bb89f69a93 0x84a6a4c59d1a92 0x152c4c24d7b82ee 0x35fe4f48a1f1afb) (w 0x13e46c0cc7313fd 0x32da6c1c8ed12c2 0x257c4758927196a 0xc5c4478193073a))) (q (q (w 0x32de18b8afb15fe 0x32da6c2c3171675 0x2bac4c08d851606 0x2bae50c8a1b062e) (w 0xc5465bc59119dd 0x36163518cae99df 0x31cc50084f91959 0x32b64b288f1195e)) (q (w 0x32bc6c3c40516f1 0x27d46c4c5911ac2 0x22bc4568851195a 0xa9c1988d850ea2) (w 0xc5c65b4cad99de 0x32b66568983196f 0x1aac51a8d791309 0x1d543a8839d0736)))) (q (q (q (w 0x3514446888b1542 0x32b44978967143e 0x167c6c04aeb95d6 0x32b647689610662) (w 0x1ddc2028ba91411 0x20da5d4c5911ac2 0x9641444cef8bce 0x2ea26a2c1f303de)) (q (w 0x32b44f98b3b15f6 0x167450c8a1b062e 0x32b635187529753 0x26126bcc5910e91) (w 0x1a943568a0d1a92 0x32dc6a5875315c6 0x222c57d8b031542 0xc5c394888d1126))) (q (q (w 0x167c6398a009a93 0x1baa6a5c96511e2 0x19ac57d84db10ea 0x32bc6c485d10d46) (w 0x287c6a589f50b22 0x2bac2ce8ba91a92 0x152c4c04aeb8662 0x2fb25d4ca1913ca)) (q (w 0xb5c0608d498b22 0x26c02d85da9b03 0x1644291405b812e 0x2d6204bc02f0066) (w 0x152c4bf405b80b6 0x2a845d1809b93c6 0x2d6618b87291116 0x16c6c2c0970b35)))))) (q (q (q (q (q (w 0x2e6c6578b591b13 0x65c67e4b59832e 0x32be35687529737 0x2443794d8b8736) (w 0x39c0694d8d8126 0x140c5af8d490a7a 0x128400e84169b1f 0x17446a4851901a6)) (q (w 0x2d7e2c8850316be 0x27d26a4c8530f39 0x167465b8d4b16be 0x2ea46bf833116b2) (w 0x17843cf4aeb95d6 0x13e45d188af16b3 0x31cc2cd8993132e 0xa9c19888c9127a))) (q (q (w 0x2ea65978ba296bf 0x10144cb8cb796f2 0x24f42c88d610b36 0x16cc6794d4b9192) (w 0x352c4c84d7f8b6e 0x264a5afc99916be 0x2674198859f18e6 0x262a639c8c9127a)) (q (w 0x1a8c3358bff1b1e 0x166c2e8899709b6 0x2644464893d0b22 0x26645af859d18e6) (w 0x263a575caeb133a 0x2a444e14b5f8a8a 0x32845048bb918e7 0x363e5488c769a97)))) (q (q (q (w 0x17843c2840b0c01 0x31dc4578851032e 0x1cbc18a8047064a 0x27942cd8a111302) (w 0x257c4b088ed1a96 0x25fa3c2ca1b11d6 0xe6418482f501ba 0x31de54882a71382)) (q (w 0x31dc3bfc1970efd 0x65c1848d8098ef 0x352e54889c113e2 0x36241538c770efe) (w 0x22bc42887e30fde 0x105a63bcd891b1e 0x147c6488d818b1e 0x3744fb850317da))) (q (q (w 0xbd406080d5130a 0x1f8c3f78ca105ae 0x31945dc88af141a 0x2a444e383990612) (w 0x1e1463b8197054e 0xd7c6bc478595d6 0x340c4f94bb9963a 0x2c0c5d784f71b06)) (q (w 0xa9c1988bb90fbe 0x178454889c30732 0x2a444e18309032e 0x23b44b0859b1422) (w 0x17442528aaa91db 0x26f42c0838b0e92 0x23821c5c05b11a2 0x23862cd87490b02))))) (q (q (q (q (w 0x23864708b9d13f9 0x14bc06f876b175d 0x34d417a8961946a 0x1f7c5678a4319fa) (w 0x23841af8b1d0fca 0x362c51e86a3032e 0x167c2d285a7054e 0x33944704bb98732)) (q (w 0xbd4297879f0bc2 0x2ee445787e30fde 0x167c1c58399157a 0x2af602d859d054e) (w 0x19ac3bf88631099 0x166c4e086a30bc2 0x16c2ce88d10716 0x16a63cc85a88717))) (q (q (w 0x1e6602d8d851a95 0x25c2cd8a7713e1 0x1f7c52182f501aa 0x167451e86a30f32) (w 0xe2c1cc8abd00b6 0x1e62431c2a71522 0x22bc42887e30efe 0xa9c5488abd10c6)) (q (w 0xa9c548838b0612 0x1e66428877e8717 0x14721c5c38b11d9 0x304431c5050afa) (w 0x23b60cb82a705ae 0x2a8417a8d8b12c1 0xc2447687df1486 0xa9c54889c70732)))) (q (q (q (w 0x169c4798967125e 0x23b62cf8a030b4a 0x2fb428f858f1a8d 0x30428187eb12c3) (w 0x2c0c2818d02957b 0xc1c1cc8abd05ae 0x2a44395872f138e 0x23b44fb859d054e)) (q (w 0x1e141c58a1b032e 0x3744b7438b95d6 0x23b6548898b0f0b 0x23b455ecb3905e9) (w 0x265c5d188af0fde 0x262c464893d0b36 0x361c28c48ed9522 0x23b44c885910a06))) (q (q (w 0xa9c548898b0732 0x265c5d188af10a2 0x23b6464893d0b36 0x128439584530541) (w 0x148c2ed85d50992 0x23b44cc4bb98b22 0x14f427b8b5891db 0x167406a87851322)) (q (w 0x232449e859b132e 0x1fbc55e8a911316 0x1a8c1cc8753115e 0x166c54889971316) (w 0x23b4464893d054e 0x2bac1c5899d1332 0x166e6b18a188717 0x1e1608180ff0191))))))))) (q (q (q (q (q (q (q (q (w 0x156a476c7fb114d 0x32ca49ec89d1022 0x260a55ec5750aee 0x166c4868317062a) (w 0x15cc03d459b8716 0x28d44598d8a95d7 0x15dc19f8a4b0ff6 0x1ec6b985530aea)) (q (w 0x168c2d08365054e 0x1fee1cc8c728aa7 0x3424459c3151301 0x2d663fd8755115e) (w 0x7b2639c17703d5 0xa1420686f50892 0x3140e2864500ae 0x1de440a876b0f7e))) (q (q (w 0xb646a887c7146a 0x179467387e3054e 0x21440cb85ff0bc6 0x1e142498d3a8c8b) (w 0x19143d088250676 0x1fd4452885b146a 0xb646a8889d1022 0x1c5c67387e3054e)) (q (w 0x21440cb85ff0bc6 0x24437a433b9146 0x19dc47f833b0126 0xe6c1cc839d06ca) (w 0x229442d890d062a 0x1d4435586a51746 0x2d646a7889d1542 0x24433b86f48677)))) (q (q (q (w 0xcec44f46458126 0x27ca19dc36516b2 0x1ec54b859f0ff2 0x342c4af88eb06ca) (w 0x1e1619d87fb1166 0x3143b547f9921a 0x2abc2478d271496 0x339c6a882d90dd6)) (q (w 0x1f8c42d8aa10bfe 0x229444e828510a2 0x19dc39d8c111146 0x1d3c1b282a7032e) (w 0xc5449b831511fe 0x1fe63c2833b0ff2 0xcfc33e81271a39 0x1ec39d8d730aa6))) (q (q (w 0xd941538ac50fee 0x52c0508a368aa7 0xcf419f817b0bc6 0x1f8c3fa85ff05b2) (w 0x1cec451889d10a2 0x362c57181970cee 0xd941538553115a 0xc54461893711fe)) (q (w 0xcec3c287f9121a 0x353a0bdc38b0b36 0xc644b7433b97b2 0x266c4cc833b0b37) (w 0xcee1cc898b1522 0x154c446859b0e51 0x231c49d8d590eaa 0x8c410947859206))))) (q (q (q (q (w 0x2ce453f47f982ea 0x52c03b87d30ff2 0x1f8c3fa833d067e 0x1a8c6a788a3113a) (w 0x22b46c5875315c6 0x1e144cd8d5d0aa6 0x231c49d8365054e 0x296416a45539206)) (q (w 0x266419d85528f0b 0x280a19dc38b02f6 0x146a1c5c5910afa 0x16c470455394ba) (w 0x13dc38b85528ff3 0x71414481ea8ff7 0x1dac2f287bd0fb2 0x1ba41c587fb106e))) (q (q (w 0x224c567888d15f6 0x227e18b8ba68ff7 0x1fea459c88d1606 0x30406182d119ae) (w 0xe641ce82a71166 0xd841b183170736 0x154a3fdc88d15f6 0x15cc44f80c105a2)) (q (w 0x158c2af84f70e2e 0x1d4441d8335097a 0x125c2af42d1915e 0x332435e84650c9a) (w 0x13fc3b4818d0f2e 0x21c469e87170a02 0xb446938cb30eea 0x222c57d8b030ff6)))) (q (q (q (w 0xe7437482a7111a 0xcd41b083630736 0x1d44433883b0666 0xb4618b8729115e) (w 0xd7c35a87f91309 0x335c35e47f98ea2 0x223457d87510dd2 0x1d4465a877510e2)) (q (w 0xd8c4468afb115e 0x1fe41b0839b073a 0x154a3fcc2d1115e 0x15cc0cb82d70182) (w 0x158c2af84f70e2e 0x1da22a9c317097a 0x140427f80c91a56 0x349c65987a11a7a))) (q (q (w 0x2bec58187f90aa6 0xd8c18b82a7111a 0x1d4441d833506c2 0xc5c39482d1115e) (w 0xcd66bc892e85a3 0x154e18b87e11525 0xcd42a98ae505a1 0xb4618b82a706be)) (q (w 0x33aa2afc29d0e21 0xb4618b833b05a2 0x22fc0458ac712cd 0xb4619d82d10117) (w 0x1744279854b13d1 0x17fc24a86008f43 0x16846938cb30ed6 0x261406187a10716)))))) (q (q (q (q (q (w 0x2b3c16b8cfd1af2 0x22344498afb1606 0xcd42a981970e52 0xa9c1af836306c2) (w 0xc5c675859d062e 0xd8627885d0866b 0xb4619d833505a1 0x287a19ac0ad01a5)) (q (w 0xb444788965158e 0x13c42ed42d18676 0x154e2d087508717 0x176c3d0c3d50e5d) (w 0x1f8602d8aab09e2 0x1f823fcc4050a31 0x1f866bc8591012e 0xe643fdca91138d))) (q (q (w 0xb4619d82d10fc2 0x1f862a5854713e9 0x20ee29f84d305e1 0x148a3e4c4eb0f91) (w 0x260a44fc02f0066 0xc5447d48b3862e 0x140c2838c7a91c3 0x282c0368bab1262)) (q (w 0x1c44312829d0e52 0x1cec34f86690e16 0x2a8445388970ea2 0x1f943ef87e910a6) (w 0x176c2ce816f11c2 0x16c1b2889f0ba2 0x238668684f3062a 0x292c0938d7b0681)))) (q (q (q (w 0x8ec3eb87d90f9a 0x2dec34181ef03e6 0x258c4f38047032e 0x1cec24b8d1b11de) (w 0x2b3c3fa88a700f6 0xa9c3f287df0fd2 0x238447d831506ca 0xe6c37483150096)) (q (w 0x8ee19d805b05a2 0x8ec4598ceb1305 0x186a11dc2d106ca 0x168459842d18d82) (w 0x5c00c8040914f 0x15cc2ce85d09167 0x25962c885d091c3 0x320a52cc4151ac1))) (q (q (w 0x179c5244a5d8e42 0x29e66478a789493 0x2a5e06182ab05a9 0x12fc572c1511469) (w 0x17c42f9888696b3 0x2f660ad80ea974f 0x1bb25aecb5d0a75 0x99412d8b1910ae)) (q (w 0x358242bc6a50cee 0x17f439c84050ae6 0x21d44288c11958a 0x19dc6c6894f10ee) (w 0x292c5ac4c778bbe 0x102c09688571907 0x1ce439d8753047a 0x2a8453d85fd1652))))) (q (q (q (q (w 0x21d44398851158a 0x1a942ef867710ee 0x11143754c91807a 0x31dc35286771922) (w 0x17f2222c41b0d4a 0x22c4428885b18ae 0x19dc2228751115e 0x30ca222c6a50bbe)) (q (w 0x8f42498259025a 0x1ce439d8d8d0dda 0x17f45948b191712 0x2ed4562885b14f6) (w 0x22bc45688b110a2 0x2e2635285df0cee 0x315e25f848f0091 0x229439c84910091))) (q (q (w 0x20ac62b85fd10a6 0x19dc6c686eb0f1e 0x1d4c42b81510bbe 0x1d4425f8445007a) (w 0x320a415c6a51712 0xc8417e4857807a 0x205640a840c8643 0x14a42104c578926)) (q (w 0x1ce41f48c57103a 0x21d44288ac50bfa 0x111425f882b10ee 0x2e243a885df0cee) (w 0x111c02444458d4a 0x8f402c8aaf105e 0x1cec6c686eb025a 0x2bec562887714f6)))) (q (q (q (w 0x21645da802b0926 0x11143048b1500ba 0x19dc2ef86a51712 0x1794154883680bb) (w 0x20ae1b58c98888b 0x3302417c5ef19bd 0xfd432185a1091a 0x20d441b855d0ac2)) (q (w 0x190e6a485fc87eb 0x2ee25c4c4890819 0x176a5dcc139027a 0x2ee403684a507aa) (w 0x16443a2874904a6 0x315e38c82d29773 0x21443f18c778bfe 0x1246b2882c9907))) (q (q (w 0x326657d88749923 0x177438f87f90bf9 0x97c0bb8210996b 0x33060a985d284bf) (w 0x1bac66bca9d0e51 0xbcc0a6880a99bf 0x29f4521860b05ee 0x177c5e481b9109a)) (q (w 0x91c1ae480b854a 0x4d41ad4ce586ae 0x342606e898699d7 0x1172685c8510bf9) (w 0x44c2b74d0d89e6 0x34ae1ca83569a37 0xe041c184a900d9 0x2dd42c387490e8a))))))) (q (q (q (q (q (q (w 0xe3c1c8806c96eb 0x107420f8a36871f 0xffc263843a8723 0x1a4033869a87ff) (w 0x2e660cc8b988877 0x15ba69dc72317e5 0x2ebc44e4d3d899e 0x352e33b80209a93)) (q (w 0x1cea6a8c05d10fd 0x242416a4d599146 0x35766a880209213 0x359639185b516b9) (w 0x35ee2f185e50ec9 0x65c427c84f0e51 0x3616279845e9b07 0x1d4a6c3c2250cc1))) (q (q (w 0x23126c7c39f188a 0xebc1814d918626 0x16bc3af4d93839a 0x73c149827e9b2b) (w 0x36662dc80889b2f 0x366e35085e71571 0x1ca4140830703f9 0x21dc44588c90dda)) (q (w 0xc43cf8baf1b36 0x367633585e7005a 0x211c27c8b5d1141 0x4c008800f0ae2) (w 0x36745aec4f71182 0xeb446a8a25055a 0x1a7c46888c100c2 0x21fc01084d109ae)))) (q (q (q (w 0x4447481e1001e 0x19403186dd0026 0x18e04486d90d9e 0x2334032c37306a9) (w 0x3c15682a51096 0x230669d80130022 0x22426b80630ebd 0xa0421f86ee80c7)) (q (w 0x80c31a81fd11b2 0x21dc42c832f0c12 0x1e7c41b86431192 0x179c01680311b36) (w 0x2354156843f8cd6 0x472464c75f075a 0x23243af8b5d075a 0x2344030806311e2))) (q (q (w 0x8426884d70d3e 0x4c007887f0d9e 0x23a400886dd03c2 0x212a030c0890db2) (w 0x3c15688c1075a 0xba2031c0130022 0xde41aa40898656 0x2b44394484b875a)) (q (w 0x1c92460c1b90622 0x23c2464cd3b09ee 0x844688d9d087e 0x4c007801110fe) (w 0x17e446480630d3e 0x4c36d88e90022 0x1b4413b86df04f6 0x222030c8d100c2))))) (q (q (q (q (w 0x18e69d802f0062 0x2261db85bb0ebd 0x200c1b7406180c2 0xf3c2ea443f8ee6) (w 0x23a6030875a9193 0x28961da83b71b31 0x1d72568c7f305ed 0xfac235406180c2)) (q (w 0xba41e382ea96bb 0x23a45128060878f 0x23a618588c480c3 0x38244fc573113d) (w 0x27c07981470a56 0xbd46328ae3067e 0x22743f78aa10fea 0x227c03d8b691146))) (q (q (w 0xe6415688bf1172 0x49c3c1409f86ca 0x1cec0a7878f092e 0x311419f823500f6) (w 0x1d4c6328ae305ea 0x2a8452187f51146 0x27c16a87df0fc6 0x22e4011836511d2)) (q (w 0x23e41cc82ad117e 0x35453b88a0813f 0x319417a859d0a56 0x440078aa11486) (w 0x2b9c1cc82ad0026 0x234403088f91b22 0x3cc03188f081e7 0x184468809f119a)))) (q (q (q (w 0x140c5f9406391aa 0x25e04b8898813f 0x3ce0098011001e 0x1dcc401406380c6) (w 0x35e444c414786e2 0x8d600780110026 0x8d246ac5050a41 0x44009889906f2)) (q (w 0x361211ac063001e 0x23a63198033005a 0x1524450842d1aa1 0x4c008800f08b6) (w 0x3542016c033005a 0x84440802d0c5a 0x4c008800f11d2 0xe8406d82f4805b))) (q (q (w 0x28961b58d7091d3 0x44007854b1101 0x8d401688d90026 0x1e52016c06111f2) (w 0x178c3b280d70186 0x22e40118837088a 0x15f446a4235854a 0x32405183f5108e)) (q (w 0x4c0088023001e 0xb5c45f8033005e 0x1ce434087870f46 0x2c0c169836d117e) (w 0x2b144158023054a 0xfd61868729111a 0xfd43cac0a10209 0xb5c19887ab113e)))))) (q (q (q (q (q (w 0x223458182d306da 0xc340cb82a50e52 0x1e8e249873887eb 0x1d52423c68119ce) (w 0x227e1d082f5029e 0x10346448c310511 0x360c300867707da 0x30c08282350e2e)) (q (w 0x1eac40b889f07ea 0x292c3c187870fb2 0xb5c169836d108e 0x2b3c5508a431056) (w 0x225c57d8ac51606 0x1ca444688931116 0xa9419888bf0046 0x158a011c197061a))) (q (q (w 0x8c0794235897a 0xd7c2b9873c8047 0xb4011886c81e7 0x23e40098011001e) (w 0x8e03188d100c2 0xbaa016c6a314e1 0xc401188cd06e6 0x8e0318d3b005e)) (q (w 0x3c31786291ab9 0x2362018c0130022 0x1cac46e80310a8e 0x3c28f88810a06) (w 0xcc01780130022 0x8c478806111f2 0x4c008800f012e 0x1d5457185a88047)))) (q (q (q (w 0x8941df835c805f 0xce3df81c28063 0xd72030c4bf0c11 0x16e43ad4063844a) (w 0xfb63df87da812f 0x174a1fac3b30eb9 0x135c32f47db82da 0x167c3aa48978ad2)) (q (w 0x22fe1de875c9173 0x1802466c4eb0e15 0x1d4a468c4070bc6 0x17401048d98d5e) (w 0x23e62d28b3091e3 0x2da61b680c705b5 0x175a5f9c5a30ea9 0x167c5d14d3b8df2))) (q (q (w 0x35760ad80ec9aa3 0x361a6b8c6d30eb9 0x29fa6c2c5ef0dae 0x15244624b239646) (w 0x440078a911122 0x27c46e80230026 0x46318872a801f 0xc0a009c3b31659)) (q (w 0xaa416b40238646 0xe9c631409f8322 0x99c30548c58646 0x17bc31048dd836e) (w 0x1a94482887e98c7 0x12d45724d918d3e 0xa945fe872895cb 0x4d408f4bfd861a))))) (q (q (q (q (w 0x367609b83e09b33 0x36426cfc3891af1 0x9141144d91801e 0x368e2c887449b43) (w 0x12026d2c69f0c41 0x2bc434c4da78936 0x1d426d4c2530e46 0x4f43a44dab8b3e)) (q (w 0x36b639185910a3a 0x2c9c5208da90e91 0x146425484171b5a 0x16446d187231082) (w 0x12a420b4841801e 0x202e184880a9b53 0x36b60a0813506b1 0x2932520c00f1481))) (q (q (w 0x3c0364a4d801e 0x298e0078a6280db 0x2d5a2c5c00f0b15 0x3c5554b57801e) (w 0x2b1e0078ac69557 0x2d6a593c00f164d 0x3c5b54b5b801e 0x31360078c4c96d7)) (q (w 0x2be25fdc00f17f5 0x3c4824af9801e 0x1160078044920b 0x10a63fc00f18fd) (w 0x3c0404043801e 0x10600780408103 0x321203ec00f00f9 0x3c03f4c85801e)))) (q (q (q (w 0x1a5e007869680ff 0x33ca643c00f190d 0x3c67f4cf3801e 0x300e0078c0299ff) (w 0x338a5dcc00f1771 0x3c4594ce3801e 0x35fe0078d7e9167 0x29e21c7c00f071d)) (q (w 0x3c5ba4a79801e 0x27bc6b789cc801f 0x6e406e897c96eb 0x2dd65ba82f305ea) (w 0x116a6b7c13d01a5 0x3b21ffc45f07fe 0x1c8c17e830102c2 0x6400a88809b5f))) (q (q (w 0x24d249cc939002e 0x34f45b640b98172 0x34408f4d3d8a0a 0x1a7c5a14db1819e) (w 0x2d0e1cc8a3d05e6 0x36ce3948a5b16f1 0x36d601580290c05 0x1a726dbc4f30bb5)) (q (w 0x18840ed8db98c4e 0x297424f83fd0c32 0xae448282b5056e 0x226a6ddc2bb0bde) (w 0x251400b80150032 0x36f61da875c928b 0xedc3af4dbf8dbe 0x2e163408b849b83)))))))) (q (q (q (q (q (q (q (w 0x189c6e1c1cf0c35 0x371e27985d09b8b 0x21443f18c570c01 0x1d141c18b2698af) (w 0x49c64d4dc98e92 0x326e2b1855b0292 0x2fec59383810e8d 0x47a6e5cdc90b2e)) (q (w 0x13fc66c4dcd825e 0x12ac0a0806c99b3 0x373e2fd88368283 0x1cf433e83690f05) (w 0x96c6574dd18e72 0xdec1be806c995f 0x375615b82e51ba7 0x359a6ebc2270cc9))) (q (q (w 0x1c6c2984d67945a 0x376633586468a63 0x1c326edc38d1481 0x7d41ed4ddd853e) (w 0xd5c0c1812f034e 0xc7417682fd06aa 0x28fa6efc067074e 0x377e1d38ddf0262)) (q (w 0x3786300871905ad 0x22e26f1cc2703b5 0x294a6f2c4f9193e 0x37a641b8de78fda) (w 0x2efa6f5c3fb1b51 0xfec20b4ded8612 0x37c608d856e9bdf 0xd6a6f9c6710bfd)))) (q (q (q (w 0x296c3004df58236 0x37e623f85689bef 0x37ee25a84c30dd5 0x303252ac51314a9) (w 0x8e43764dfd8646 0x1d4a33fc67f0e76 0x1c926ffc6ad073e 0x1b943304e018a22)) (q (w 0x15dc2ba8a4a9c07 0x381e15b87249c0b 0x10da704c0b10e49 0xd4c3924e0b87fa) (w 0x383e33d87829c1b 0x17fc1af818b05c9 0x384633885e116f6 0x34a190c2b50641))) (q (q (w 0x2c140694e13803a 0x21ee152887a9c2b 0x17f255fcabf05ed 0x18944174e1795f6) (w 0x9946094e19885a 0x1e3c70dc6bb0ea6 0x387e1d98b609c3b 0x38862f281730bfd)) (q (w 0x1462711c2a505ed 0xcb43974e258822 0x389e1d6875c865b 0x31da405c6771015) (w 0xbf263bcafb1606 0x214c5a64e298392 0x38ae1138660969b 0x69a1bfc37f0e99))))) (q (q (q (q (w 0x2a9c58e4e2d8302 0x38be184819719ce 0x76a568cad110c1 0xd9439d4185830a) (w 0x38ce00e811c9c63 0x1c9271ac01b01a5 0xe6464a4e378a06 0xc741d982fc9c73)) (q (w 0x38f615682f69c77 0x33ca71fc3790e91 0x16c5874cf3802e 0x6400b8904961f) (w 0x3572720c05b002a 0x2d3c7204d5d816a 0x5400c887e969f 0x2e9a720c05b002e))) (q (q (w 0x2d45ec4ba78bde 0x36860c08da097b3 0x3412705c4cd1c15 0xfac5c44d0584e6) (w 0x364e1918d929713 0x2d626ebc5f71bad 0x24c5724b59807a 0x37163668dc495cb)) (q (w 0x37625c8c5e71721 0x238c6684dd98bc2 0x24461fd891099a3 0x33226c1c3171b05) (w 0xb1c19d4cc98076 0xe4601e83908677 0x324211dc1e30475 0x4c40364c918126)))) (q (q (q (w 0xb0448c4e4380b6 0x2e6633a8b989233 0x5ea637c64118dd 0xb1c11d417b83c6) (w 0x2d0e1568b428477 0x19dc4f886c313e5 0x16c6794e458ce2 0x391e074853c99e7)) (q (w 0x299a724c27b19e5 0x5444c4e4b82c2 0x393602d80170032 0x1d72370c27d0dc1) (w 0x1b643ad4e4f8db6 0x393a729c5c51ca3 0x73417e4e558786 0x39662ef85fc9caf))) (q (q (w 0x22ce02d80151165 0x16c3af8e4b0eb5 0x397605a811c9cb7 0x263272fc67713a9) (w 0x243c4054e61832e 0x26344e88947136e 0x352439c4e6393aa 0x268c15689a09a93)) (q (w 0x399e20d8b909ccb 0xbf2636c5e118d9 0x12f45b84e69864a 0x1d543a8855b04d2) (w 0x2c5225ecaa11022 0x14ca58ac41b0d5e 0x39ae2d38755029a 0x2dca736c46114d9)))))) (q (q (q (q (q (w 0x2a40824be197c2 0x4160e68b608153 0x17340b78c4d0e21 0x1744d74e6f80b6) (w 0x39ce0b685d49ce3 0x15aa73ac4db0dd5 0x1f273bc10d0b06 0x2aac3a540e581ca)) (q (w 0x1c2c14e84f117f6 0x250273cc05b0e1a 0x1c5273dc3b7076a 0x1b3c3ad4e7d8c66) (w 0x156c0a587949cff 0x15144d347958ac2 0x6e40de819a9d03 0x3a0674089a49d07))) (q (q (w 0x26b2742c3131341 0x10a43f54e878d5e 0x14ea745c5b31d13 0x44c1ad4e8d8852) (w 0x28d42d185789d1f 0x8f43b98a4b1086 0x1adc2ff8b85025a 0x17845bd867116e6)) (q (w 0x39760ad8e5c9087 0x3a4616282c31105 0x1b2542c62d1509 0x39de02d84771cee) (w 0x3a4e00f847b0455 0x3a5626683fd0901 0x8a274bc32f0e5d 0x198c2fb8e9984ea)))) (q (q (q (w 0x9dc1144e9b8cbe 0x15ba74ec6650cbe 0x2edc6094e9f8b0a 0x163c2c9806c9d43) (w 0x9ec0ed4ea380b6 0x1c8430e89291d4b 0x4a43c78b069d4f 0xb5c260814d0472)) (q (w 0xbdc46e81eb05a6 0x1fa4609860d05e6 0x215453e8a430efa 0x177c0cb8601109a) (w 0x2a6a583c3090372 0x2b40754bc19782 0x186a755ca771d53 0x16c180861d1c96))) (q (q (w 0x16c00c8d189c97 0x16c52086609a33 0x94c12882ec9d5b 0x374e02d8dd29d5f) (w 0xa82758c50f01d5 0x3ace2ea85d90946 0x3ad625484ab0a41 0x3ade3ae8e490609)) (q (w 0x345e02d80191a2d 0x16c0fe8a850099 0x3aee12781aa9d73 0x1de26f9c5e11be5) (w 0x1b207ec78701fa 0x162602d85890b0a 0x1894365842b0c3d 0x29ec12082d29d7b))))) (q (q (q (q (w 0x5746cc4ebf8332 0x29026ccc35b06aa 0x16c5264a4180b6 0x1b602d806c949b) (w 0x132533c05b14cd 0x16c025404d80b6 0x298e02d8a628097 0x2d5a2c5c05b0b15)) (q (w 0x16c5554b5780b6 0x2b1e02d8ac69557 0x2d6a593c05b164d 0x16c5b54b5b80b6) (w 0x313602d8c4c96d7 0x625fdc05b17f5 0x16c00a401980b6 0x5e02d8016802b))) (q (q (w 0x1a5a642c05b1909 0x16c643469780b6 0x33fe02d8cfe990f 0x2ee2601c05b1805) (w 0x16c6b24bb980b6 0x338e02d8ce29acb 0xe3a6bfc05b1afd 0x16c53c438f80b6)) (q (w 0x3e02d800e94f3 0x372a6e4c05b1b91 0x16c6ea4dcb80b6 0x50602d81409bab) (w 0x28ea02dc05b1bb5 0x1b1468c4ddb8e3e 0x3b0632f866504ee 0x3b042fa85f710d9)))) (q (q (q (w 0x1b1436380149d83 0x3b1610d83549d87 0x2dc63a98ae316e1 0x2122763c31312f1) (w 0xbf2764c30702fe 0x1c8c7648ecb874e 0x140c28485071142 0x7247654ec9860e)) (q (w 0x3b244d383171322 0x142428388a10e46 0x26ea764c3070a06 0x1ca42818ec91d8e) (w 0x2dec338873e9d93 0x372c4fb473f8bc2 0x19244f986711d9b 0x27c42f0820914e2))) (q (q (w 0x142428388a1044e 0x36c41754ecf8a06 0x1d544d3839517ca 0x2dec421819706be) (w 0x245c46d87231be6 0x1ad42828181129e 0x2144ee86271322 0x27cc30d8625086a)) (q (w 0x1abc4f786210d46 0x22840c1822713e2 0x1a7c28185090a0e 0x1a8c4f98ecd0e3e) (w 0x21945628afb1d9e 0x3b244458aa1111a 0x141c450822713e2 0x1d720c0c5030a12))))))) (q (q (q (q (q (q (w 0x6044fc83ad0d3e 0x37244f98a710a06 0x3b24446886517f6 0x89c4f8821b0412) (w 0x140c28485071142 0xf042dc80169b63 0x192434f875d0eb6 0x27e46d889f70ce2)) (q (w 0x89c4f885e10302 0x141c45082090442 0x223443285030a12 0x25c00b41819d92) (w 0xd6c1aa815d077e 0x1d6a6d8cb7b06be 0x1a245398481099e 0x1c7c6d889f10cc2))) (q (q (w 0xf046174db18e46 0x1b4472280170e76 0x30be3918db10d9e 0x1cec1af83ad06a9) (w 0x1c8c61789f30cee 0x142428388a10a0a 0x3b244468ac50a06 0x212c4fb4c2f8302)) (q (w 0x140c0c08723185e 0x5442d08e1c9097 0x1b043a9875113de 0x15dc33087830d3e) (w 0x27c433486830d02 0x236c5bd873b0e7a 0x1752617c94f122e 0xe546e687550b3a)))) (q (q (q (w 0x36641ad835502ba 0x372c4fb8c2f06be 0x2b1428487230e3e 0x2a84449885d111a) (w 0x27b40c08ec91116 0x140c42589f90a0a 0x19846c4869c9b33 0x19c34f86a313e2)) (q (w 0xe5408f875300d2 0x1c7c1ad835502ba 0x14144fc85090e46 0x27da6d8c50313e6) (w 0x36c41af837915ae 0x6044258d9913e6 0x2a844468ac50a06 0x1e420c0cec91116))) (q (q (w 0xe04036484b88ca 0xddc1ba806c9b33 0x373636f875c9b63 0x2b2a70ec5e7145d) (w 0x141c45081a117f6 0x27c2722c5030a12 0x1d146c486691a02 0x269c153818b09ee)) (q (w 0x140c0c089cd1c8a 0x36244f84d018b22 0x223441b85e11c8b 0x13dc4d382a70e52) (w 0x3b262818181139a 0x1a8c3ce886914e1 0x8244fc8e450bc2 0x7245b081890766))))) (q (q (q (q (w 0xc5c18689911376 0x1c7c4d382a71d92 0x141c450872309ee 0x27cc0c089cd0a12) (w 0x3b262818d01158e 0xe2417585150e91 0x34063918d011d92 0x5942dc83b5002d)) (q (w 0x5a764c75b0eba 0x24d43af4ecd8446 0x19dc71889a7164a 0x27dc0c089cd0a12) (w 0x27ba767c5031a02 0x1b6c6e689f10bce 0x1d7c26b85bb002e 0x26ec1568a2f1d92))) (q (q (w 0x141c45084f71d9e 0x140c0c089cd0a12 0x27bc70e89f09da3 0xab476486dd0db2) (w 0xecc1db89bb002e 0x228427b8ed1076a 0x6044e685090a0e 0x22400b4e1d8a06)) (q (w 0x3b2676486d10d9e 0x141c4508e1d13e6 0x228270ec5030a12 0x140c28485071d92) (w 0x3b1e2818ec69da3 0x3b1c4dd83b31d9d 0x140c70e8ed113e6 0x264418d89789c3b)))) (q (q (q (w 0xecc17e8ecf8392 0x1ca41838ec71376 0x1c8c70e88a315de 0x140c28485071142) (w 0x141c76788a09c3b 0x140c76389bb0a12 0xc1c76389bb1b5e 0x3b3e2818ec78a12)) (q (w 0x1e3c51a8e051ba1 0x35cc3aa8ae30b46 0x2a846c5888d158a 0x1e3c6e84e059116) (w 0x2af61ce8d73157a 0x381455e86ab0aa5 0x222c5628aa11b16 0x3b3c3944553911a))) (q (q (w 0x245c46d8553157b 0x273428289ed129e 0x27e468089f70302 0x176a6e8c5031c3a) (w 0xc644bc4e058ae6 0x1e7c19b86489d9f 0xcde45788ad10ca 0xc744c8823b134d)) (q (w 0xe544dd82fd16c2 0x27e43938753147a 0x1ec11d8d209da3 0x26444d38365054e) (w 0x27e417e8b61063a 0x1ea769c88d158a 0x2b141b282a71a42 0xc746d74ed5911a)))))) (q (q (q (q (q (w 0x3b4c1ca8ed5134e 0x273439385090e46 0x27dc28289ed0302 0x140c70e89f91a02) (w 0x17845b84daf957a 0xbcc62288370c0e 0x26ec1568399113e 0x1c8c27b8ed11b5e)) (q (w 0x6044e6894f122e 0x140c6e88e1d13f2 0x222c5218aa1111a 0x14541b04607957a) (w 0xc7417282e914f2 0x32542ce89a71376 0x27cc39187551daa 0x5fc0d78a431ba2))) (q (q (w 0x2af44458aa10c0e 0x34044fb8e1d13f2 0x14144f68181139a 0x140c28485071142) (w 0xb941af8c2e86c3 0x264411d89a7063a 0xd841cc89bb0392 0x1c7c303818302fe)) (q (w 0x228428289ed0e46 0x273439385090a0e 0x27e468089f70302 0x140c6e889f31c3a) (w 0x224c42e888d158a 0x3b1c55e888b1542 0x32e430e41818a06 0x1a441c743618c36)))) (q (q (q (w 0x181e3a487450a2b 0x313253cc19f05c9 0x2f145c34abd8b26 0x2a9c47d4bc58d5e) (w 0x16641c74c2f8efe 0x2dac28a87470e8a 0x16661c08c4a8a2b 0x15a4089847700d9)) (q (w 0x32e62828b6b96da 0x34061c3838500d9 0x22ca6d7c1d10601 0x37465fb875d0d9e) (w 0x1bd270ec5b11ced 0x131c21a4e7790b6 0x3b46316861e9d8f 0x10204cc24b0131))) (q (q (w 0x395a769c5f30be2 0x117276ac2b5063e 0x33fc2a14ed78096 0xc7c6d74ed983b2) (w 0x5c4504edb856a 0x11276ec019002a 0x3b7e2188433002a 0x3b8615a831f1819)) (q (w 0x1e1a771c6c90ec1 0x1b3445947bb8f76 0x1b544594ee58d96 0x5c76f4ee78dae) (w 0xebc45983009dd3 0xec458782b5063a 0x59413e80169dd7 0x644444eed89ae))))) (q (q (q (q (w 0x135c13e8eef802a 0x392c6fe4ef182ca 0x2a3c0738ed29de7 0xc8c3138ef29deb) (w 0xe9c1ab4ef783a2 0x3bee1918dae9df3 0x3ba277ec4310c41 0x3ba621983b1075e)) (q (w 0x112778ceed1de1 0xa4c0fe4eff8862 0x18b42138a289e03 0x147c49080d29e07) (w 0x3c1e0e683049e0b 0xd9471888ed067d 0x223457d877e91db 0x3c2e13c81da9e13))) (q (q (w 0x32aa768c42d1da1 0x68c1764cab81fe 0x25cc2a489ba9e1b 0x1b1436388b29e1f) (w 0x34f45c5856e9e23 0xebc1f14f138a0a 0x129c2ed4f158526 0x5c7774f178942)) (q (w 0x6dc359860a9ddf 0x37e62888df88d67 0x2a7e6098a9f0e51 0x3c66034806b0725) (w 0x3c6e0b0815b06b9 0x3212747cdd31d1d 0x347278ec06d08ee 0x8e468e4f1f8922)))) (q (q (q (w 0x1cec39c84df025a 0x2282790c6ed0dd6 0x141429f8f238a8a 0x20468b80450082) (w 0x2512792c07f00fa 0x3c9e183830d0602 0x1a943518ba710fd 0x14142b44ba79b22)) (q (w 0x27cc5bc89f09b23 0x288c65b8a149e53 0x16b42b44f2b9436 0x1d5459785fc9e5b) (w 0x3cc62f987249e5f 0x1742799c5051e59 0x34f47998567098a 0x3cd616187249e67))) (q (q (w 0x27e44f58547130d 0x26d440589c89e6f 0x25ac499899f141e 0x26cc1528b069e73) (w 0x259c506899d138e 0x6e45e24b07925e 0x31e46c189b49e77 0x3cf65118a21133e)) (q (w 0x284a79fc8510c01 0x37dc3944cf199e2 0x23645978c6e9bef 0x3d065098a0b143e) (w 0x1c427a1c6711b05 0x17cc79a43cd879a 0x284c6368a1e9e6b 0x26b40cb89969e8b)))))))))) (q (q (q (q (q (w 0x14ea7a3c60118de 0xc741724f49889a 0x1d327a6cd011e97 0x179c3054f4f9556) (w 0x38be1b28e2e9ea3 0x22f25bccb791429 0x2de450d48bd854e 0x3d4e098811c96f3)) (q (w 0x3d3406881a100d9 0x1744ea4f55857e 0x1d543948a209eaf 0x21344298aa11126) (w 0x3d067a08a209eb3 0x19827adc17b1361 0x286a7aec27d04ea 0x3d7e6338a150cd6))) (q (q (w 0x15a27b0c2210311 0x17dc7ae4f638b5e 0x3c4c7a9851c9ecb 0x1b27b3c5050036) (w 0x20c7b34f6982de 0x5745b64f659eca 0x151c4c14f6782ca 0x26127b5c9e713ea)) (q (w 0x3db64f489f70a8e 0x3ccc7b38f65002d 0x27a42a289f69ecb 0x1c4425084169edf) (w 0xea400b4f718c5e 0x3cce7b28f331ece 0x288a7b2c4a10e21 0x17450c4f7398e2)))) (q (q (q (w 0x3dde633873a9eeb 0x1cbc7bcc3cf0bb5 0x3d4e0578f529ef7 0x23d27bec3cb0bb5) (w 0x144c0404f7f863a 0x1ca47a24f818a22 0x3dcc3aa88af15de 0x540104f459eb2)) (q (w 0x3e160d482549f07 0x3d4c7c3c5050a39 0x28327c4cf1302ba 0x10d27c5ca150d5e) (w 0x3d4c28e4f8d87ee 0x3e362268f8c9f1f 0x22cc073842f0089 0x31fa7c8c53d0fd6))) (q (q (w 0x3e4e2de8019002a 0x221c2f086711e5d 0xc344da4f2f9c9a 0x19c458a4f959392) (w 0x287c4f389f51416 0x3a1c4d54b159426 0x398673089a29d0f 0x27e44f585451441)) (q (w 0x3e66209806c9f2f 0x3e6e5c583f90101 0x16b477780191e5d 0x3e7635787569e5f) (w 0xeb42ce84051e5d 0x1d347cd85690752 0x3e24789811b068a 0x3ccc1ca85051ece))))) (q (q (q (w 0x27342a489749e5f 0x3e7e5db8b909f13 0x275c4d882a7067d 0x3e8e68082ea9f43) (w 0x3e964ce817b1365 0x27627d3c9d91446 0x3d6c4cd4fa59f4a 0x26727adc9d71442)) (q (w 0x28544e38a0d198a 0x340415d8bcc9f53 0x28847ca8728979b 0x37c62898df09f57) (w 0x15a27d6c015099e 0x3a6a7cdca551f36 0x180274dc27d1926 0x22bc3aa8f951eb2))) (q (q (w 0x3dd45054f3f9e7e 0x3cfc7acca21143e 0x3de431c81fd0316 0x9f41ca83af0e22) (w 0x3d3c067826f04f2 0x95279fc5050a3a 0x3cfc31a81a91efa 0x2db4036859d0b5e)) (q (w 0x14747a980cf019a 0x11dc03f845508a6 0x28b46b385dd0bde 0x9d41378f5d1d36) (w 0x3d9c282840504fa 0x6b3cf331e5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(6,15089733908562725355524),(7,16980336837),(8,16712081577),(9,17114521783),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,855784545857093782),(18,145140366901257),(22,1630372891680661546),(23,7748194932568920649095976520384518),(24,9408897926320587399322),(25,14647174186978827886626),(26,106663500726279),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,1513254010252525640),(37,1376393),(38,1638537),(44,15089778950057228369924),(45,139104127639741),(46,69827377897575),(47,37782326334113491792052260),(48,13208364209366475989071),(49,8670825501388973662362),(50,855786745685754026),(54,13691617436),(59,14942214005766452543494),(60,1603350194404737092),(61,1711436584052023349),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,2089119),(69,16174252049),(74,108208232837426736717086790),(75,17114710223),(76,1080961229026295973),(77,128656283213930),(79,1387139475112747028),(84,10404224894390134603803),(85,126033542186047456325828627),(92,122609909522583),(93,837767947586076827),(100,1243008891927830546),(105,98966516703378),(112,28317832031714857941190544562782150670487830790150),(113,11363446581224343371796),(114,968380583385489559),(117,100066162565266),(118,117658348609682),(119,117659959279767),(121,208922041884797),(122,4612194985665668808784),(126,65798368007487139863547262943834980356),(130,855784546461147305),(160,130306960498860),(163,307032101584110996091390001156),(189,8855247873136459685929),(190,126034132481866612198375459),(192,14160961622),(194,819753550150434983),(201,11363460092572981370921),(205,10773132750418941878306),(210,98967523492005),(211,94569275629730),(212,98967322140834),(213,98967590576290),(214,98967590600869),(224,10846928735012546469922),(225,10847144907794660253730),(226,10847144912193109418018),(237,819750800968704162),(238,1035923583082487970),(239,4665513812750333788452296886345887),(240,1035927981531652258),(282,104576178997238185388007450),(285,9150157052351189786665),(303,1342104577746755623),(307,10920972421984172711972),(323,1369121227842879528),(324,1369155862660497452),(325,1369155862660481064),(336,1080978823360118984),(360,8892389116999288766630),(376,1035941177416278213),(400,1121500773102297254),(406,16711590057),(410,98966516719765),(411,948295319537619351837998555195),(413,1080956278068961333),(432,70126220951341722899071142),(447,1139540462862295221),(453,132505916776608),(455,139101912670389),(456,2089303612203088261587729672962052),(483,860287046576799892),(486,8892402629995650343097),(502,2498855),(506,17114710199),(511,70126184003808730751205512),(518,1459208065542299714),(523,112163609419970),(528,12027664488512367419458),(538,963883583378350274),(539,1035941177416278210),(540,1035945575462789314),(541,138554371817629),(543,188185324230183448801647394820),(546,229253677752355),(606,4605276765550311644441555680910001317462802438),(624,1085496718316355754),(634,100067571908759),(650,16980517045),(664,93694961127440391994794022),(681,7646782895129759473395760938139652),(687,1085498367919390893),(708,14832853164),(709,139103053766828),(710,103365905473687),(716,9335110951675620638893),(717,756671261677363240),(724,235235811468354868127023104006),(736,9408897944465281007823),(771,139104395952309),(801,486442641329258546),(802,202318529044497),(823,13577312605488443662409),(831,14021182889409192509485),(842,138554573168874),(843,71939757254703061325463715),(857,13208350698567593484329),(880,8855513644349823500479),(910,237501088940082),(918,16711999657),(920,16712007737),(927,563010433741979690),(929,1711436585461702748),(946,14351864145614343290884),(947,563016481458847800),(948,14499438098204019703812),(949,1769969080590188548),(950,14647012050793696116740),(951,23892639749),(952,14942159955973048942596),(953,14794631044877875544068),(954,15089787958356128956422),(955,127008492937417),(956,14610172612439680614406),(957,19932323896),(958,3547433),(959,1603343596931948585),(961,14315015698961427202052),(962,13909115278344526905364),(963,14610163604140780027908),(964,14794640053176776130566),(965,14942204997467551956996),(966,129660319644891343849947155),(967,14351918195407746891782),(968,1582216129875072045039775274549252),(969,1612349146651091017),(970,7018411948854286449054533474811925),(971,124825206662251983023669283),(972,1896077572711030825),(973,130869835760325128897200163),(974,233103042428978),(975,231453774987314),(976,16711655585),(977,1711436585125912645),(979,136355146301539),(980,3514649),(981,3186971),(982,3219739),(984,235302065684530),(985,3514711),(986,3514715),(988,3219749),(989,10810134324956612395012),(991,3252519),(995,3449129),(996,132505916858575),(997,8191322729518814421142),(998,3186987),(999,3219755),(1002,3350827),(1005,122060556337311),(1008,136353803739161),(1009,3449141),(1012,3547445),(1013,14899929286),(1015,3449143),(1017,3547447),(1018,3383611),(1019,3416379),(1020,14765670469),(1021,138555176222774),(1023,3219773),(1027,3187007),(1028,71939794188723605458084010),(1029,2535581006037317224051904484605958),(1031,106663500726277),(1032,3383643),(1034,1769956439830863938),(1035,3252549),(1037,3187015),(1039,3252551),(1040,3481929),(1041,3187019),(1042,3219787),(1043,3318091),(1045,208915598319661),(1047,1085496718383702214),(1048,3383639),(1050,3416411),(1051,229254751731762),(1052,3219805),(1053,69521462844087434034585750),(1054,106663500726289),(1056,1139517370366443666),(1057,4237626170915343822404785250656909279457492996),(1059,14021128846211247677481),(1060,102816686710948),(1061,145655974592827369775372087065332959723524),(1063,544994935116857380),(1064,3449189),(1065,3481957),(1067,1927017100693637863179502787624964),(1069,3481969),(1070,3481959),(1073,1794196),(1074,3416427),(1076,3481963),(1078,873790697559441448),(1084,828762948696850495),(1085,11437373172956055117849),(1086,8781695141208057520291),(1087,1035934577795940454),(1088,106663500726296),(1089,873797294629208116),(1090,900826588974825544),(1091,1053948976305422442),(1092,1144020968852832382),(1095,11363460092572981239833),(1096,1116999371088609400),(1099,584378731273521082861757259978),(1100,1135013769598091388),(1101,873798394140835894),(1103,115463853326510728799469599),(1104,963876983758012502),(1107,1720444883556851791),(1108,14899929159),(1109,12080996517),(1113,113261375897751),(1114,196271349284958),(1115,1603340847884378153),(1116,1720444882751512638),(1117,1071985919098699949),(1118,11585118262331840045082),(1119,140203705983159),(1120,4464607518428148195369),(1122,127006143865001),(1124,122060556198073),(1126,1085498367919587535),(1128,195717969240100),(1130,120960977502356),(1132,1720444883825385534),(1134,886454532439454422123831173156),(1136,13959422045),(1138,71032730817084561135534275),(1140,93696436745360302324047897),(1142,37782916638932699019886618),(1144,72542707243241762295095399),(1146,6789217068525479542932),(1148,1720444883556819023),(1149,11363757331797856657449),(1150,76171182144862937689981130),(1152,69293271150480804985867245676449382438),(1154,8781690634857503539346),(1156,37782916629923850497703956),(1158,4612194957624632320041),(1160,9298240007917838835907),(1162,8781713157805590323373),(1164,968378385838825619),(1166,15168086163),(1168,14094467229),(1170,981884780365406231),(1172,1071984270166769859),(1174,936859236700807304),(1176,936861435925414024),(1178,122609909031058),(1180,113261375897624),(1182,14056842373115293614154),(1184,927840490963058740),(1186,927841590474686518),(1188,210019539738734),(1190,71032767638504118662086810),(1192,14094105193817968590909),(1194,1657393389933281360),(1196,846777897163571347),(1198,196828621234246),(1200,1049456924771803284),(1202,16980361424),(1204,124258908299445),(1206,124258908332215),(1298,1711436585461260333),(1299,963880283634868278),(1300,8560329690579088072873),(1301,8560329705973257412771),(1302,1071986469458452675),(1303,544989436484976690),(1304,3121509),(1305,7343049350197241128486661276581930),(1306,14462598659850004201478),(1307,1582191371073917402547305542893572),(1308,2089281327771555914135819929124868),(1309,1040453574143393993),(1310,1720444884026351671),(1311,104466155479194),(1312,139104127639708),(1313,3383607),(1314,36573806351875683616440361),(1315,1541626551262151142884897198227460),(1316,1612350796187099174),(1317,14499483139698522718212),(1318,8781708649255677542556),(1319,129208120131762),(1320,93695551328666912121307177),(1321,93694961032856553415655449),(1322,999920078253678739),(1323,272377942098479829593042075689),(1324,120960709140681),(1325,3088741),(1326,71939757146614470708412578),(1327,8191345281054270775475),(1328,16980222155),(1329,130305752391836),(1330,1630363545428901930),(1331,131404995747998),(1332,3383659),(1333,3121515),(1334,1630371791967707210),(1335,1085495069048692899),(1336,1630365194897940522),(1337,1071985917487964323),(1338,2711877),(1339,14899929238),(1340,6936804533563976655011),(1341,195720318345252),(1342,3383655),(1343,11363757331797856657444),(1344,140202162651296),(1345,14430027926),(1346,8523413693780588830886),(1347,118211459940511),(1348,38387453335714659312222246),(1349,1085470876437389472),(1350,14429634631),(1351,127008023060630),(1352,2039991),(1353,1387139475112869893),(1354,1085471975949017248),(1355,11363464596172608577555),(1356,3088681),(1357,195719982514212),(1358,3088753),(1359,544996034964029478),(1360,3383679),(1361,3137913),(1362,4686017992406457630776),(1363,2924853),(1364,4464364296557258113044),(1365,16980213949),(1366,14899962010),(1367,210015244394575),(1368,140202162667670),(1369,17114521750),(1370,104465887043734),(1371,118211593625623),(1372,33249260510079333622497321),(1373,1603350194404778052),(1374,132507057873117),(1375,138665908974841367788668502024),(1376,210021687222334),(1377,118211594150038),(1378,3416445),(1379,2072817),(1380,140203907670206),(1381,16980345013),(1382,120960373596355),(1383,3481897),(1384,13245014476742516326422),(1385,1724940787072729136),(1386,102816686727318),(1387,208915598811196),(1388,227057674731582),(1389,1720444884227965007),(1390,207266465431614),(1391,544992184458739750),(1392,1603350194404778020),(1393,210015244378174),(1394,14462675240287337824262),(1395,27649843256),(1396,25703686200),(1397,1711489362824749109),(1398,13208364209366475923529),(1399,3449209),(1400,120960373596361),(1401,14094541001),(1402,1040453574143320214),(1403,16712081609),(1404,139104395690145),(1405,3416421),(1406,13208377722364716834889),(1407,572023680512278584),(1408,1004372544013058104),(1409,3416373),(1410,2039989),(1411,623991299749885082857206480954),(1412,193137688850243785514731831302),(1413,16711606453),(1414,16712081639),(1415,113262516822174),(1416,8892402627248079429833),(1417,2924841),(1418,5111781309110353409061050347618372),(1419,8781695141208057634985),(1420,1612358493171146790),(1421,196819494158374),(1422,11363464597822077575204),(1423,196819964190790),(1424,1612358493171146822),(1425,4612100382032457539620),(1426,140200014946454),(1427,139104396091548),(1428,23891599365),(1429,120960373465245),(1430,17114521790),(1431,3137893),(1432,1720444883556876367),(1433,2924855),(1434,3137917),(1435,210564866211932),(1436,2039865),(1437,27918278712),(1438,1076430138050854968),(1439,128651249950725),(1440,8523224525002509672598),(1441,7748648061243099940566988172492855),(1442,8892375605650315206863),(1443,118211393167510),(1444,8560118007651766665352),(1445,210022760964190),(1446,23958855736),(1447,71939646596776409353797790),(1448,1139511872942653588),(1449,17114579127),(1450,9408924972659309617328),(1451,16980517083),(1452,14462675234789779685392),(1453,130307833176236),(1454,12175256455500821782597),(1455,900812292571717672),(1456,855784546461098150),(1457,1040435979809480854),(1458,8560329682332281020552),(1459,136901748498596),(1460,93091900048575592447320089),(1461,71032583247640519694049452),(1462,122060556427418),(1463,38365611197765780921311502653806152128594427559940),(1464,63473212942080005790860637184259653638),(1465,208915598762076),(1466,6288116494234482923782149209735209),(1467,11437260579666835972118),(1468,13135216819544397938756),(1469,208915598762044),(1470,13208332681418425950249),(1471,114854631386475358013333611),(1472,1711436585058926652),(1473,117571246064808974679588868),(1474,1603350193397932105),(1475,1612358492768493606),(1476,178125917454405),(1477,128656686538949),(1478,196271215042620),(1479,231454446207012),(1480,1612358492768493638),(1481,486442641329111076),(1482,210563725279268),(1483,8634112169872106864802),(1484,195720250826797),(1485,1333096279584350225),(1486,16980336828),(1487,1044962120432017571),(1488,8781690634857772146851),(1489,1720444884228071518),(1490,1612420071593664610),(1491,7158066364011812626543),(1492,1607854893543809118),(1493,13135072687854855823401),(1494,11363464596172608708628),(1495,227055728476210),(1496,1612349146650828835),(1497,1071986469458731210),(1498,3449191),(1499,3137895),(1500,139104932987065),(1501,14130485214428430483494),(1502,13208364209366475661353),(1503,32644797429120939409686569),(1504,31132348864494847419252744),(1505,195728975347780),(1506,572015983461122086),(1507,72241988714110318246510746),(1508,1603340847884443689),(1509,126038264768719602839863332),(1510,112162334081171),(1511,17114710079),(1512,855787295844262058),(1513,1612350796187099206),(1514,563016481123303480),(1515,15705358435),(1516,12215083159),(1517,563016480049299512),(1518,1085498366040080493),(1519,140202162503839),(1520,4686036005155968368732),(1521,4686036005156035477596),(1522,855787295844245658),(1523,999917328870744259),(1524,1724940787072729168),(1525,15975150614599996686372),(1526,14765711508),(1527,102266795630643),(1528,16711671997),(1529,1720444882751307807),(1530,9408924972659376513193),(1531,140203907309743),(1532,13577366650333441122384),(1533,16980353196),(1534,544968543952085028),(1535,38387564232380472663433271),(1536,1720444882482815007),(1537,1139532766281162962),(1538,128657827389637),(1539,131957302050973),(1540,15772180658),(1541,11585127268431583174682),(1542,8523251547150365376681),(1543,107606351922292306368299012),(1544,15386187957146999423074),(1545,196819964190758),(1546,1085498367650898096),(1547,118211594543299),(1548,136902688047273),(1549,104465954111549),(1550,8670825501939333480611),(1551,1720444883825385566),(1552,7010609527555859259557),(1553,210564866211900),(1554,1071984270166999111),(1555,855787295844130979),(1556,13577312606038266601520),(1557,129206710608035),(1558,16980476091),(1559,37783101309035419548426281),(1560,11437233557518980358191),(1561,188181697009966716149051817988),(1562,132507124703401),(1563,104466222547101),(1564,13577312605488510738501),(1565,1085498367650930864),(1566,1711436585461702716),(1567,8781713157805590569159),(1568,93090719474970923953963037),(1569,93091900048575593386844185),(1570,11437481256048577101871),(1571,1711436584051974173),(1572,8781713157805590569165),(1573,8670825501939333480621),(1574,132507057873052),(1575,855787295642722459),(1576,122060489285830),(1577,1062978720179642575),(1578,13577312605488510902349),(1579,15532464787827211018276),(1580,1085495068512084144),(1581,139104396075196),(1582,118211460325536),(1583,860257355937202232),(1584,8781690634858913194150),(1585,1071985919434211494),(1586,1720444882952609847),(1587,131957099831405),(1588,195720318378052),(1589,107603031895715890569510980),(1590,195721459228740),(1591,1603407919570575428),(1592,13135225823437870047300),(1593,89462576903015238763577379),(1594,109411956125732189210689610),(1595,15385070979222629425188),(1596,1144042956669296749),(1597,1035950524204638402),(1598,122609909285015),(1599,968389381626019986),(1600,8338932739496235008195),(1601,15532644931812305838116),(1602,8892402629447102578844),(1603,72846562340430663319314588),(1604,89464975092337560468619289),(1605,1053942376752324662),(1606,100066833408057),(1607,101167217918109),(1608,7220805238432106194649495996956676),(1609,8781713157803979694253),(1610,11437260581316170539046),(1611,819754099503210553),(1612,3023205),(1613,3858156880637391879129872562009310750438457350),(1614,229255087276082),(1615,210563054059570),(1616,16711999689),(1617,1878054926186668085),(1618,1148549311249539162),(1619,104575551794423932041486355),(1620,188180185188519328770460614660),(1621,15121510078609214046209153087049875460),(1622,1720444884228071486),(1623,1720444884227596335),(1624,206716306628649),(1625,21103076649220553042591711637287256068),(1626,195728305258604),(1627,572019282264440900),(1628,8670969634721742938284),(1629,228706942304350),(1630,11437553315291949621270),(1631,12212086874558538317828),(1632,999920077515251867),(1633,15121652085187000624538223610226065412),(1634,13208440772759499759657),(1635,4686017989107923009592),(1636,2089281327771039405301756061679620),(1637,1878054926790713394),(1638,1878059874593038386),(1639,126038264768719602839863337),(1640,569483248557709473859642834972),(1641,1720444882952609823),(1642,2515296122368746694291070814126084),(1643,24764162104),(1644,14647124667723489001476),(1645,11363739317399145783337),(1646,14093884491596361588791),(1647,4464621033075992297528),(1648,16980336788),(1649,139103993036956),(1650,855786745484386458),(1651,1603340845535633449),(1652,1697916437710413865),(1653,8154307660125851435165),(1654,13355938164155175510058),(1655,1878059875398467634),(1656,9150639029325103300719),(1657,113261375971486),(1658,1004407183126167711),(1659,1071986469458256035),(1660,128657222557782),(1661,227063311908914),(1662,1333096278779002897),(1663,69823399079013472785457310),(1664,13691756725),(1665,1030031100196445177233518551090),(1666,102266125508775),(1667,128654940856372),(1668,1143983580423577623),(1669,231454446207044),(1670,1085495067035615368),(1671,90069069184355891866329122),(1672,544968544220520489),(1673,1085497268139327661),(1674,196271215050812),(1675,9150512897751291936888),(1676,7600842277073078861864),(1677,8117553796212875288733),(1678,28110846062271158846357508),(1679,1270064574820999191),(1680,933445176447453751115191377970),(1681,208915598368813),(1682,1603350193733214249),(1683,118479416146543790858043398),(1684,11363865416539444756521),(1685,846779546229489727),(1686,52178243255081865064906414398525161498),(1687,11363613216609780801565),(1688,990907379897049243),(1689,12080865429),(1690,1333096279584350215),(1691,8781690634857772146863),(1692,990912328639266975),(1693,8892407134145973289120),(1694,120960977592474),(1695,129206710583459),(1696,129206710624419),(1697,767561210961707746907247755289),(1698,752757008528485587979675664392),(1699,128106796474565),(1700,4612172461069388365874),(1701,8855310942778535420013),(1702,14094073949),(1703,1711436585461309493),(1704,14093884491596361850967),(1705,13577366650333440614441),(1706,14056689230934203318292),(1707,911215751445781187544700256296),(1708,230905831325756),(1709,8117553796213076697242),(1710,14362566807),(1711,139653412798563),(1712,14765711556),(1713,563016477834649641),(1714,17114521779),(1715,584378126589245830967124770991),(1716,13624737989),(1717,120960373579976),(1718,1612349146650714147),(1719,103915929641106),(1720,140203505017022),(1721,1711436585461309485),(1722,1711436584052023325),(1723,9298199466722817179734),(1724,2072764),(1725,1751954682080706564),(1726,138546787590217),(1727,1004420926081917090),(1728,121509458256066),(1729,544994935116832809),(1730,1062978720179380399),(1731,8781713157805590405295),(1732,2072811),(1733,1720444884227678255),(1734,202317723713553),(1735,115463853326510728799469615),(1736,122060556427466),(1737,100617059377302),(1738,17114554558),(1739,8781690615065019236521),(1740,1139522868595875996),(1741,34156102471260893316792361),(1742,855787295105851541),(1743,2072757),(1744,102266259726501),(1745,2072812),(1746,1040455772025438319),(1747,981897982089142466),(1748,130305551278274),(1749,1720444884026613847),(1750,995399983804268701),(1751,8523224525002509721750),(1752,13691756731),(1753,544997684500004920),(1754,23891640325),(1755,132505916743840),(1756,76171071441878296795906217),(1757,5111756551216446610158013136617644),(1758,17114710191),(1759,17114652847),(1760,17114579103),(1761,8781695141208057569449),(1762,1085494518957334697),(1763,132506051117257),(1764,139104395952315),(1765,16980517051),(1766,140203236245679),(1767,1878060973500547109),(1768,9408924949568222904471),(1769,112162871140533),(1770,918837140670292132),(1771,1062978718233223331),(1772,1630365194897940554),(1773,1040456323392266441),(1774,1085498367919587497),(1775,6936818045462571794589),(1776,107605761446326966176481300),(1777,57430913249739798144680103),(1778,4685914397519326462002),(1779,125731495252644226545369113),(1780,242662544862056434120058617881),(1781,130307363242181),(1782,32644797429120389653872681),(1783,124808261599429),(1784,990912328102273171),(1785,195721459228708),(1786,8080520683831013228691),(1787,544989435545452580),(1788,1058467972988494019),(1789,1657386792527847503),(1790,1040435979809603753),(1791,1720444884227645487),(1792,124259512377522),(1793,5152326321881675633144491138203818),(1794,13959954525),(1795,124258908332213),(1796,124258908020883),(1797,126457461932231),(1798,1017928977057407131),(1799,117269973957713831009583108),(1800,114861087773932101982724203),(1801,107214464581781),(1802,136899667861650),(1803,229255422951492),(1804,1085496718316462281),(1805,1720571878760570927),(1806,8670956118424228823199),(1807,1148518522240180390),(1808,195720317820963),(1809,11437233557519181594646),(1810,120960373563587),(1811,17114710203),(1812,7010591510958326489251),(1813,8781713157805590405283),(1814,94569476980901),(1815,37782916665954296918351913),(1816,1711436585125765173),(1817,878304192523108507),(1818,98966986522773),(1819,15168364722),(1820,11437553315291949621286),(1821,1148518522441580710),(1822,11437247068867953737750),(1823,16980345019),(1824,1035941175671111782),(1825,112161730027669),(1826,139102583078998),(1827,999917328870596767),(1828,131405465313438),(1829,574474002033287802400930152614),(1830,1135020367473262716),(1831,140203504681135),(1832,140203504943311),(1833,140203504885967),(1834,140203504623791),(1835,7010591510958326538409),(1836,195720318345284),(1837,140202632339607),(1838,102265051635863),(1839,1080966173539803194),(1840,837768498012176421),(1841,594280738954618916048625680437),(1842,837769598329061427),(1843,13208440772759500021833),(1844,1121500773102272678),(1845,115465033918148490453106719),(1846,1630414673927848043),(1847,8892402629446901039265),(1848,8855247873140889280564),(1849,14899970207),(1850,1657439569421647980),(1851,1914091971287842864),(1852,1139543212849725672),(1853,1148531167496405044),(1854,8892393607402762928297),(1855,140203907596495),(1856,963880283500650548),(1857,88255385108873683681992741),(1858,6715425557287482589209),(1859,8634112153374935605300),(1860,122060220784841),(1861,14430101705),(1862,999917328870793417),(1863,66196215737755668879589533),(1864,873801144128135220),(1865,7637866384454172639403),(1866,119860459299015),(1867,2039977),(1868,860289794953273506),(1870,71335294344902343740719266),(1871,986403780874027162),(1872,210563859537958),(1873,1810604),(1874,1076460377775333538),(1875,574474001000288147571924598946),(1876,100066162565269),(1877,999917326991343765),(1878,9335124487216131555484),(1879,1067454278904684692),(1880,968389930576494743),(1881,1080985970185666720),(1882,130306222432404),(1883,77076621914775524683792534),(1884,571996610391582624346675658916),(1885,103915929772194),(1886,1085494517682479270),(1887,107605761603952953134563373),(1888,596758434229790089760484769832),(1889,1085498917607686291),(1890,7010609527555859259555),(1891,963885232645791938),(1892,17114734755),(1893,842274297670418598),(1894,1058459173606678686),(1895,963836846482595893),(1896,8781690628810659405990),(1897,127008827957394),(1898,855784546662473897),(1899,1044949476249747624),(1900,571995401465880107155968999574),(1901,1040432131384615062),(1902,963883581633183830),(1903,8523364145386782736542),(1904,1040435979809628329),(1905,1148550411634589886),(1906,1085498917339250839),(1907,1076489519061254295),(1908,1040449724778799287),(1909,113262516953269),(1910,131406606360739),(1911,1144027566728003710),(1912,1144045711958466686),(1913,574474002033256276653447127206),(1914,1040456322922389687),(1915,8892371099299022782633),(1916,846779546565230746),(1917,1040432131183288470),(1918,8781690634858913095846),(1919,1040449724778561682),(1920,6789190041979778793608),(1921,8523301092793580413097),(1922,115461875728530),(1923,7010587004609718722710),(1924,1697919189106729001),(1925,860287595661549730),(1926,6936804533563641110676),(1927,117659958976566),(1928,1085498917607686295),(1929,1053963273782206618),(1930,828762948495548576),(1931,13758931104),(1932,1135019818724311220),(1933,842270998262964375),(1934,72846562340430665466871964),(1935,28110846084789156983209988),(1936,63145794036036813812166164409535823876),(1937,7896080250945638703177),(1938,9150571455541832466505),(1939,4178617137600627886631051141259317),(1940,13135162773048992120900),(1941,76776087785534663959494724),(1942,990912328639307978),(1943,8707917166064690569407),(1944,127007687327907),(1945,8707854115118675124387),(1946,127007687401635),(1947,139652339662974),(1948,5152301546758361939615233331830842),(1949,4685954936513512267817),(1950,628949711434247903126825713762),(1952,628949711434247930611394707518),(1953,4612231012812748922921),(1954,628949711434247855841114308664),(1955,881484038617951225741583335492),(1956,8597182655677521797317),(1957,846777347407757476),(1958,918834941445685412),(1959,139104060408012),(1960,1612349146919657510),(1961,102265185853589),(1962,918834941445562517),(1963,8855274894738653503546),(1964,9372081032906099441784),(1965,76775940211555689762717816),(1966,1062978719843868847),(1967,138554573144173),(1968,68311208692247067823997091),(1969,1148538865957093578),(1970,8892402629995449065648),(1971,120960977461407),(1972,13691617441),(1973,136353804779640),(1974,138552828035196),(1975,1135024767264325753),(1976,616566986126464315011672588464),(1977,13135225833340722462788),(1979,1711499815500619836),(1980,120960239263929),(1981,136903963312319),(1983,6752323580378060439700),(1984,120410684907682),(1985,72543150109230114912059504),(1986,584364524697841972512619298978),(1987,14765744276),(1988,117660227412026),(1989,9298212981914779746415),(1990,1049456374747553989),(1991,990907379225968795),(1992,67103316034420153043402910),(1993,67405695085809241557319838),(1995,1144050659156885630),(1996,108314982973596),(1997,579423041886100376784526074018),(1998,14093884488297558556734),(1999,1724948483452756038),(2000,777501304935034428973220593690),(2001,918833841732616340),(2002,76171181910645516604006524),(2003,76776087785508279439130748),(2004,886441239089080152942978261116),(2005,13873095594086592053374),(2006,67405731997299143102152851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474094,get4 s2474094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a6e2828f8f0ad5 0x3a7279fcf670b5e 0x47403480671bde 0x22027bacd690ade) (w 0x2a447becd170a92 0x10447c980811dba 0x3cfc1e285051eea 0x359c7998f2f1ece)) (q (w 0x547c78d3c9e7f 0x3d9c2828e9b1e7e 0x144c2b54d679ace 0x15ba79fc15d00fa) (w 0x197c331871f06a2 0x18bc31486e49eeb 0x35a422985d09f27 0x261a7cac5050ad2))) (q (q (w 0x3ec64fc8faf8a92 0x359a79ccf391439 0x16bc7ca4fb38752 0x2bb463f8edc9f6b) (w 0x39043ab88af176a 0x199444285dd0bde 0x135c77883510032 0x35a47ba856f0d3e)) (q (w 0x3eb42ce8505072a 0x3eb463f4aed9ece 0x3dd60408f7c9de3 0x18a4010805d1c81) (w 0x3bc44508f750c5e 0x104404088891132 0x14147978f3315da 0x359c7ca8fb31f5a)))) (q (q (q (w 0x1b2576cfb51ece 0xe041c183451ab6 0x359c2828aed0e9a 0x2bb66e982ea8707) (w 0x356e2ec83cf0e5d 0x18821e2c0870789 0xc741734d6783a2 0x3cbe68082e69de3)) (q (w 0x1fa799c2b51efd 0xad47a64f678312 0x3df61e785d89e9b 0x3dfe4e680dd12e9) (w 0x17621e2c0850789 0xaec63f4f958796 0xaec03e4fb38572 0x29127dac7251856))) (q (q (w 0x1ec4d84a458622 0xadc576407b93ae 0x271c43d898495db 0x6a27dbc9f71366) (w 0xb0c63f4fb98586 0x22ca7ddc725058a 0x3ef63bb8a8f0b7a 0x288a7dfc633082d)) (q (w 0x199203cca1d00f2 0x9bc12a4fc1843e 0x18bc20b4fc384ea 0x3ee615b8fb89f8b) (w 0xe0a7e3c32b05cd 0x1abc50843838afa 0x1a8c5034fc99412 0x3d8a7e4cfc90d4a))))) (q (q (q (q (w 0x3d8e6b48417094e 0x15a474d80851715 0x16bc2be85d09f97 0x3f3e00a811c9f9b) (w 0x3f327e8c2970e21 0x26ca7b1cf6308a6 0xe0c6ca4fcd832e 0x27141cc8f409fa7)) (q (w 0x129c2b44f4193ae 0x3f2a7eacd69082e 0x322c6344fd78afa 0x31b44e94fd99382) (w 0x271c3578a3c98db 0x3f6e4ec8a0d142a 0x31b67ec839918d9 0x3f664ec8399138d))) (q (q (w 0x2a847ed8c6d0ea9 0x3f6e446888b15f6 0x3d047ed8c8d0e51 0x3f3c0ec83049fb7) (w 0x3f762b78e5d0176 0x397405d8f071f9d 0x16c47ee863d0ade 0x31b2783c5ad1716)) (q (w 0x1ca47ec888d15f6 0x3d166468c6d9e8a 0x19c46328b2f18d1 0x275c5098a1f138a) (w 0x16ac2ce8f971e8a 0x25e42a28976965f 0x289c7e7c3131e8b 0x189c7cb8f4118da)))) (q (q (q (w 0x105c0348f07165e 0x15f42ce8383080a 0x2cbe7e98fd70b56 0x2dec18e82971835) (w 0x22945118a171e7a 0x2f5c7778f7310a6 0x24d405b82fc9837 0x2bbc39483070606)) (q (w 0x1a7c7248751115e 0x36dc0b7806d0abe 0x16ac60d859d082a 0x10142be85b10b5a) (w 0x31bc35788b4816f 0x2dc5098a1f1416 0x16c42d68c1b0b3a 0x14c430640b7880a))) (q (q (w 0xc443218a7d1486 0x2724156884d0372 0x3dcc63c8a0f133e 0x276c51089f91446) (w 0x18cc05b8fdb17ae 0x16ac59784530c4a 0xe0c2028fd70b3a 0x57c7a940b79fa6)) (q (w 0x24d67898ce1116b 0x2dc597c5871f96 0x1040e988b2816f 0x2da0e9c2ff05fa) (w 0x2fbc73240b78a0a 0x31b667b807c9837 0x35a431e86c11765 0x15a445a856e9767)))))) (q (q (q (q (q (w 0x8a4066807e99c3 0x31b40364cf780da 0x147208bc10d022e 0x31b67df849b19c2) (w 0x39962fb8ecd0cc1 0x10546db855f1ed1 0x3c1e05b8bb308a6 0xc1c18883031289)) (q (w 0x224474d859d15fe 0x3c4400b8eef10da 0x1b1c76186c51c92 0x2dc1c18f070d3e) (w 0xd941a040b79ec6 0x2de63680b69d87 0x35a4636c16d1b6d 0x14142be80b71a72))) (q (q (w 0x3c1e2688b8a816f 0x3f2c78988b50a39 0x270a79ec57d1e23 0x15144f54f4180ba) (w 0x3da60d182e49ec7 0x15a27b9c59d18a1 0x3c1e2d787631e0e 0x45a79ec5051e79)) (q (w 0x827e5c0830dca 0x393472080171576 0x3f5e732807e9577 0x3bba55dc0151575) (w 0x3934720801711e2 0x1e66af807891e3 0x1e2478c01511e1 0x222c57d8aa10ea2)))) (q (q (q (w 0x31944df4d5f911a 0x31944ea4fdb93a2 0x1e47ed86a51386 0x222c6af8afb1542) (w 0x54c74d4079911a 0x3f542b584530ba6 0x25ca7eec57d0b5e 0x3a6a7efc30d0632)) (q (w 0x9cc3104e9b8afa 0x3f862f786d70cc2 0x5400b8f751db9 0x16ac2d68f8d1fc2) (w 0x19927bacf3d1d36 0x33da7c6c65f04ee 0x11dc73286610432 0x4f41ed42199f1a))) (q (q (w 0x382403f4cf7826e 0x7f467b806d033a 0x9c46af8729060e 0x147410c869f04f6) (w 0x23c47c684771eb2 0x25c210cc57d080a 0x357e4d38cf78a92 0x73403c87291fbe)) (q (w 0x1974036828d04fe 0x338406780cd0cae 0x17dc03f84150a3a 0x3d6447884550432) (w 0x16ac7ba86370c72 0x101474d859d0b5a 0x3cf47ee857d0706 0x114c6604079816e))))) (q (q (q (q (w 0x1e42d88fd50ad6 0xca417440798afa 0x1e62828078816f 0x2b40204219965e) (w 0x1e46c48218851b 0x8663c2872880f3 0x1e222ac2ad1389 0x1eec0cd40798a0a)) (q (w 0x1eee09e8d9c8f0b 0x313a597c41b16f9 0x1b0c3b04c4f8266 0xcfc13082129983) (w 0x3d9c372433f8682 0x3cb21a0c6611c92 0x3f2c2b54d9d88fa 0x8a704cd9d0b62))) (q (q (w 0xd0274dc0410086 0xa3c12a43419d9a 0x225e23e8896851f 0x45c0a986fd0bad) (w 0xf8208bc5b116da 0x2d40204f2d8b9a 0x275419d89ae816b 0x142c2d58f489e7b)) (q (w 0x3d9e06082ea9e93 0x3dd6680832905c9 0x10da7e5c66d0dd9 0x15244ee443789a6) (w 0x15a27a2cf450fc2 0x22427eec50b0b56 0x2f365e68fa30572 0x38ba7f0c54712e9)))) (q (q (q (w 0x398c4d14e2f8cee 0x2e2c0428f529cc7 0x3f8e2828ce11e26 0x3f964c48bbd1341) (w 0xc3c1cc8bbb1479 0x25c44d081b90d4a 0xcec4d789ab1312 0x28f41848bba9fcf)) (q (w 0x271c7ec81b90d4a 0x283450d899d1366 0x398a5ddcc1b13b2 0x2eee60d8bbb1fce) (w 0x3674615807f11e1 0x10547e98fe31c12 0x218c06785050afa 0x26d471789c89b3b))) (q (q (w 0x276c5118a1d133e 0x18d46ce8a911776 0x18d603c8fd3080a 0x18d45ddcd6919c1) (w 0x18d6431857d0a0a 0x141431a862f1775 0x18d603c88630afa 0x2eea670c1d905f9)) (q (w 0x15f443186350c52 0x23c203cc0790a0a 0x18d603f808100fa 0x1e603c85870e89) (w 0x1b9632f8f8d0dc9 0x1742478c6c31e39 0x15144f74bbb8b5e 0x3d8400b4d9d93c2))))))) (q (q (q (q (q (q (w 0x38be70d87909c13 0x1c925c6cb8d18dd 0x5c110835d0aca 0x3dda2b2c2b70be6) (w 0x16bc7cd4f61958a 0x87c10d86351fa7 0x10546e9806d06aa 0x34428282b70c6e)) (q (w 0xc6c6634fe3819e 0x21fc43688890b3a 0x22444438f9b1102 0x1b41aa821f0436) (w 0x10543198bbb1ba6 0x33c06882b708a6 0x114e282851d1fc6 0xa541aa82e103f9))) (q (q (w 0x67c00b8221038e 0x3c8c44242e1856e 0x16b41708bbb9122 0x1347ea8d391fba) (w 0x3f8c2298d690c7a 0x114e282851d019e 0x224444085491141 0x85c10d81191f7a)) (q (w 0x374c036835517ca 0x33c06882b7082a 0x220622985050a3a 0x17cc0cf81cb1c11) (w 0x3c944424f23856e 0x3f5469c85ad1e46 0x33c4408d690c7e 0xdfc22985050a3a)))) (q (q (q (w 0x1592440c38300f2 0x34e47ee8bbb0b5a 0x22043128d691faa 0x1e41bf838308a6) (w 0xdfe282851d019e 0xdfa229caff1111 0x3084576437f960a 0x129c28b85891ba6)) (q (w 0x1e41c182b706fe 0x1596113835c86ff 0x2672440c67719d1 0x86c0c44bbb9f9a) (w 0x221c65b88889843 0x75400b4cb78042 0xb0c674c5f31c12 0x32da792c5ad1e47))) (q (q (w 0x32de2028f9b0b3a 0x3ef626984d70c41 0x46c7838f35196d 0x141403c83831e26) (w 0x65c18b8df6996f 0x220c443886d0bc2 0x2ff26fbc4051122 0x26b44cb89c1032e)) (q (w 0x6b47924fcd9426 0x37c46fb841700d6 0x35a469c837f0c4e 0x1e465b86251faa) (w 0x2e9c57f41ad8a0a 0x35c61c18d70996f 0x226418b88810e51 0x2244441802110da))))) (q (q (q (q (w 0xc5c57f488194aa 0x22244368ba71bef 0x2e9e44888830042 0x2e9c792c2c50e49) (w 0xdfc20288810b3a 0x35c403c85ef0a0a 0x3c9c57f4881835a 0x104444869f06a6)) (q (w 0x167444888830086 0x37c469c865f0cca 0x35a420b8fd51d3e 0x14141bf88810c5a) (w 0x1e46c285ef18a6 0x1d32440c1ad1ae2 0x141403c8b6b0702 0x3c944208724974f))) (q (q (w 0x17bc28280791102 0x189c5d94881835a 0x4641ae4bb38c4a 0x22041618227002e) (w 0x6b46298d851766 0x226a0d6c0790706 0x10c183830d0606 0x44c03648818082)) (q (w 0x2ece2b4856b0936 0x3a7e03c85051fa5 0x220474f8cc71111 0x2244441887f110e) (w 0x3e6c2ce8c051be2 0x141403c837f0706 0x2e3450f4cc7835a 0xe0c7834e9f9426)))) (q (q (q (w 0x1b447e84f078a0a 0x2c1c5c68fcc9e4b 0x86c1ba83549e4f 0x3f461618fcd9766) (w 0x31c47e9cfc90ea1 0x228c44e88511542 0x8842d6801698e3 0x3ddc1af8fe386aa)) (q (w 0xb0c2028f2b18e2 0x10540364c718b3a 0x34e463883811e57 0x30142b781130c6e) (w 0x6b46638f071fa2 0xe0603c85050706 0x1d32704c5ad1c11 0x301469c8c710702))) (q (q (w 0x331c28283831fa2 0xe060d68f0700f2 0xb0c28283831f99 0x3c9a638c079198e) (w 0x16b41c583d503a6 0xdd4036801b06be 0x34e41618331080a 0x74e602856f0226)) (q (w 0x309c0d281871c11 0xb0c1c181d306aa 0x34e41c081ad198e 0x1e42828c71180a) (w 0x3f747a2418786fe 0x6b4202835f1d3e 0x61c3198c71180a 0xb0c1c18fe30702)))))) (q (q (q (q (q (w 0x31c46028d39198e 0x9fa0c3c50500f2 0x372c0c341a5838e 0x9520c3c38100f2) (w 0xd544048fb90dfe 0x6b41c1863906ea 0x1e42828b6b043e 0x2d3455d41c7830e)) (q (w 0x3a44448807f1102 0x3efc1ba83550586 0x11f408c821f038e 0x15ac5b58ba70936) (w 0xe0c2028a550ad2 0x6b4282807906fe 0xc47d641c7830e 0x74e2e182c50236))) (q (q (w 0x15921c0c163017d 0xd2c33243d58586 0x2cf433045658ade 0xd1c4488889192e) (w 0x37da2e1c2c5057a 0x224444188890d3e 0x37c469c865f1d82 0x22244408cb6967b)) (q (w 0xb1474888910042 0x1674372856706ae 0xd1c03f8e028dcb 0x1a9457f4347858a) (w 0x21fc01088891102 0x3eb25a6c8911106 0x1b409e8b4d0702 0xd1c1ae821f044a)))) (q (q (q (w 0x159c1ea88970b3a 0x5bc6db43818aca 0xd6410f806d18e3 0x167459e849b0ace) (w 0x32de361875c967b 0x1e41bf8383167a 0x18f40e381870a0a 0x44c7954b3d835a)) (q (w 0x1c841aa8357043e 0x61c03c8383167a 0x307259ec1ad0c7a 0x2d2c7774c1d8586) (w 0x1c42478c8f11e3a 0x1c841aa8659053e 0x1ca44458aa111e2 0x220c03f80811102))) (q (q (w 0x12846f88d391122 0x3efc034806b0936 0xdfc1c18c1d167a 0x16740c3850500f2) (w 0xddc0364b3d838e 0x170c1ae8b4b843e 0x170e2b285670b3a 0x170c3618b4b0cc1)) (q (w 0x25322e1c5650936 0x226a4a6c7210ace 0x21b4182819717fa 0x224444180430082) (w 0x170c390894d1be2 0x159c1ea45c386be 0xdfc2e14b4b9bae 0x61c0e38b4b0a0a))))) (q (q (q (q (w 0x170e59e838300f2 0x198c34f86c308a5 0x2244441834b1102 0x3efc24d8df10ade) (w 0x14141bf8b3d0b86 0x61c0e38b4b0b3a 0x1b92229c38300f2 0x71c5a5837f0b5e)) (q (w 0x6b4229838300f2 0x170e0c38505112e 0x25346f885af1699 0x2d2c2ce837f0b86) (w 0xe0c03c8187038e 0xe022e1c1ad08a6 0xe062b2849b0b5e 0x223457d87451575))) (q (q (w 0x1fc04088810e52 0x37c469c88911106 0x114c2e18381129a 0xe0c20281c71696) (w 0x6b4282807906fe 0xa047b84187830e 0x226c0dc830903d6 0x1d44390869f060a)) (q (w 0x1a41c1888911e2 0x167469c8fc500d6 0x10402185051faa 0x2134550808100fe) (w 0x65c54d88550efa 0x21fc202837f1106 0x37c4318886d0c46 0x61c03c862f1ad2)))) (q (q (q (w 0x1e460e8cb70083 0xb1431a41ad8706 0x159c6b483570c52 0x17bc7068664838f) (w 0x71c6f8856f0c6a 0x1e460e81870a0a 0xe0c6ca81ad0706 0x71e7c98d68835b)) (q (w 0x20410f88091b2a 0x29542b48b6b00fe 0xe0c60e874d035a 0x6b60c3850500f2) (w 0xd2c33186c30081 0x1e43178d690ade 0x1060d681870a0a 0x35a431483470e49))) (q (q (w 0x61c28284cf129a 0xd1e1c180791696 0x15941c0c5ef0c69 0x2d2c28283471be2) (w 0x17f21a3c38300f2 0x22642ef86771a2a 0x35c40e9887f0042 0x6b41af8405068e)) (q (w 0xe0c03c8b4b0082 0xe0433040418e8a 0x3f1423e807f038e 0x33a41a041c78936) (w 0x11f403c81c70bee 0x1c920e3c49b1f8a 0x93c0e387630cae 0x2e9c52f81190696)))))))) (q (q (q (q (q (q (q (w 0x29542b4856b16d6 0x1e41c181ad0082 0x226a020c1870a0a 0x21fc436896d1e76) (w 0x37c42fc88871112 0x3f8a0d6c6230c62 0x16740d681c78586 0x3c820d6cc051a72)) (q (w 0x2bec44288a510ea 0x18d4635862910a6 0x8444486a30cda 0x221c407883d1132) (w 0x30146f884050a9a 0x301469c81ad038e 0x6b6069851c8043 0x3b12010cd950041))) (q (q (w 0x847cd8bb30586 0x141403c83830e9a 0x6b2010c041030e 0x30142b781131be2) (w 0x10403c837f0a0a 0x29546b7851c8083 0x1e41bf80210082 0x3e3400c40218a0a)) (q (w 0x1062888d39112e 0x2c5203cc1fb07b9 0x61e2028f971e8a 0x85c13b8f6500d9) (w 0xfec0208186838f 0x9520c3c02107f2 0x85c14881d39b62 0x103c319806d0352)))) (q (q (q (w 0x16b42d58019030e 0x15bc69c8113003e 0x61e01083f90a22 0xd0626484d70e21) (w 0x71c1aa84131ba5 0x18f42d68019052a 0x621a3c2b70706 0xd5410b82430682)) (q (w 0xd1c207806d1ba6 0x44c1c18187056e 0xfe4288856f1a72 0x6147de41878042) (w 0xd041218355057a 0x71c12a41858032 0x3e641fd81850522 0x1c92148c01f0352))) (q (q (w 0x189c1c182910692 0x34e42b7811307f6 0x61c010851107f2 0x7c0c2822a8523) (w 0x61413581c6830b 0xadc1b983fb06aa 0xe0c0c386270522 0x14442b781131a72)) (q (w 0x841fc83fb0082 0x61e0cb899a830b 0x27a20e3c1cd04fd 0x85c14742918a8a) (w 0xa3a1a3c375051f 0xa642d6801900f2 0x1b4208863f0706 0x104c6d881130826))))) (q (q (q (q (w 0x14442b78d39030a 0x1e62d7802107f2 0x1e43a684131b31 0xfe4288856f0226) (w 0x10478840798042 0x1e428883f907f6 0x19c44e940418042 0x1444020856880f3)) (q (w 0x2852020c02107f2 0x385428e41858bc2 0x14442b78113003a 0x106010804107f2) (w 0x3e3402085111e21 0xfec2d885ad0032 0xf82020c02107f2 0xa3c036434b852e))) (q (q (w 0x9ac1ee428f9b62 0x339c4cb426b86aa 0x31a44d6437f98d2 0x2f5c2fe437f86fe) (w 0xfe402085688703 0x3a7a010c0210a22 0x26c450f89d706ca 0x862be80208083)) (q (w 0x74a1c1cdb106b1 0x173c1f041d3853a 0x6408c857087f7 0x2e4450944538a22) (w 0x157c036449b9416 0xd6c13a822a8acb 0x6cc3cb456797ca 0xa220c6c18d0552)))) (q (q (q (w 0x16222e1c78f0fae 0x15f428c463199ca 0xea41a546358a0a 0x11f4362865e8697) (w 0x1b963638d868caf 0x30823a6c0151a2d 0x30f23b1c375184e 0x18c452a4797958a)) (q (w 0x10645e946318236 0x44c239806c901f 0x1482239c56b0ad2 0x2cdc3a9486d8b12) (w 0x22061628df490ff 0x220e1dd83b9002d 0x1c42443c6cf0ec1 0xa5c13f48898d9e))) (q (q (w 0x22662c48b6c912f 0xd5244dc2bd1df1 0xd6a478c3750492 0x2dac2b687230caa) (w 0x1954282856e94bf 0x36c444d465586b6 0x2c564128d269577 0x2cde18b831b12e1)) (q (w 0x2cf61b282a70679 0x21b628280d110d9 0x2d2e4d2830d1371 0x15a42b885831cb9) (w 0x142c628853d1c16 0x17a43044b4d8b56 0x2e9e43488b096db 0xcde45683370f2d)))))) (q (q (q (q (q (w 0x2dcc2b98e6d0ad1 0x37ca3cbc865158a 0xc1c43c4bd3832e 0x2e1c39488d9035e) (w 0x21e642c888d115a 0x30864ca8f431355 0x2c22613c5890ba1 0x236425f81510476)) (q (w 0x1d4420c8f7298d7 0x1abc42c88ad1722 0x1640398b5c996f 0x2e2440988191046) (w 0x29b4249823d025a 0x37cc5948b7316f6 0x2bec56288651e8e 0x26446c189a69027))) (q (q (w 0x32dc5c887510a52 0x19c44098859115a 0x2f5c21e854d0d5e 0x2052409cbd71842) (w 0x18243a98b5907d2 0x2a84449885d15fe 0x371a1f4c7291116 0x3eb406948158afa)) (q (w 0x371c28d816f052e 0x15f46368db70e22 0x1032069c50509e6 0x1a7c0694c219032) (w 0x23ec46e89d307d2 0x2c0c567885d1e8e 0x84446889315f6 0xc5c33486810e52)))) (q (q (q (w 0x26b44cb8d83032e 0x10f4409895b140e 0x2e42069cbd70c7a 0x6e442e8aa118d6) (w 0x2a7c449888b036e 0x26cc18b872915fe 0x283450a899d1f16 0x34e069892f12ce)) (q (w 0x34a1f4c0210a31 0xfbc53240d3958e 0x204e15983391992 0x237615a831d05f9) (w 0x12fc29683f10841 0x31ac409883698d7 0x1de4406881f0746 0x6e40db803b00ee))) (q (q (w 0x204e0a884bf10ca 0x259c15a831d1c21 0x6e457f88131286 0x2ca456286af153e) (w 0x21745c8888d15f6 0x222c55088d91126 0x3842409cb570e52 0x21e465bcafb158a)) (q (w 0x37cc4c24879856a 0xc6c5c381e7198f 0xfbc19c864e9993 0xe8c63584210f3a) (w 0x1dc3bc880d103e 0xce625f803d02a2 0x108423588251039 0x9845328ced07de))))) (q (q (q (q (w 0xce625f85290672 0x2dec249812d1a39 0x26146378d2516e6 0x153457d8ac51652) (w 0x29a419c43a38636 0x2364664884d10a6 0xe8c42c88ad1722 0x1abc5eb843d0a9a)) (q (w 0x214466343398622 0x1d445e288af03ce 0x259a0f3c31b0d5e 0x79c19c894310f2) (w 0x204c5ab8311060e 0x215a0f3cbd7087a 0x236411e8493025a 0x2dcc5bd8b911c36))) (q (q (w 0x21745508df318de 0x224c4458afb158a 0x1c8c3cb4339911a 0x31444c843a3996e) (w 0x21645c884190a52 0xce439483070746 0x24ec46386af133a 0x2d7219ccb570b3a)) (q (w 0x8f409684b9197e 0x31bc5bd8a6d0926 0x22bc4288be11be6 0x1d444568865158a) (w 0x12e45ab899c8973 0x1d444578bb51722 0x79c463893b0672 0x34c31e854d0d5e)))) (q (q (q (w 0xce625d8b5c83cf 0x2b145b985731b8d 0xc6c4be464f8b3a 0x1604303480d8e52) (w 0x2034446864f141a 0x1ad4659836e8c0f 0x1dcc40187510eaa 0x22bc577880c8c9f)) (q (w 0x654249812d0c9e 0x37cc6378b7316f6 0x255c1638afb158a 0x2032327c8e3123e) (w 0x2d5c5064803911a 0x265430388030c9e 0x34e069863d03ce 0x820f3c2451c59))) (q (q (w 0x18d4303c4051786 0x200e4468afb0c9f 0x265c394831b12fd 0x34e5eb80d31006) (w 0x203601e803b0c19 0x2bec34087a31cb1 0x15fc25647a3958a 0x1b2409c68908ee)) (q (w 0x125c2fe481d843e 0x6dc35d8c12903f 0x21e62fa88e490af 0x204e34480211025) (w 0x7aa079c0f30bad 0x99c3a9825b04ca 0xd54089881c91cb 0x374c15b881d86ae))))))) (q (q (q (q (q (q (w 0xea473783e094cb 0x1592594c6c7052e 0x12cc3044b57989a 0x2f0e00a8d188967) (w 0x1b25f0c0210c69 0x4dc4314c5190da 0x1c0c62685890bb6 0x34e0698be10d16)) (q (w 0x1822635c5891971 0x176265cc6b9083e 0xb143184cbf82da 0x17dc16186968c63) (w 0x1d445db849a8d2f 0x1abc4b188ef0972 0x371a663ca0b1426 0x1952664c59d0b02))) (q (q (w 0x31c232ac2b71ba6 0x18f43458c4d0b12 0x167440a4c7197c2 0x153450f8c71198e) (w 0x18f2638c0d30c7a 0x1d22664cc711992 0x21445e489b1071e 0x1abc6648751115e)) (q (w 0x1a4c3488a130b16 0x2f843348c710d0e 0x34e0698a0b1336 0xa6c10f81a304a9) (w 0x3a3c036438f86f6 0x1b94229458b856e 0x31c62fa847f0cae 0x15f4282838f0359)))) (q (q (q (w 0x2ab452a8b6b0226 0x34c282859d0afa 0x297c09c85d6835b 0x1a2c62681130b12) (w 0x6b62ce81ad0e06 0x6760ce821d04a9 0x2ab46fc81171f1d 0x45e282806b0afa)) (q (w 0x45a52fc5050a31 0x39920d6c1ad0b3a 0x17dc32b80170d8e 0x2dae41587828caf) (w 0x15a423b8e430a35 0x167428285891132 0x309a0d6c1ad0042 0x6b434587030b3a))) (q (q (w 0x247c42189e0835b 0x36d435786b512ae 0x14142ce86710f2e 0x274a28dcac515f6) (w 0x3642381c9ad06ca 0x214c45287390ae6 0x843038d690cd2 0x167406986330c6a)) (q (w 0x27a20d6c1ad17ae 0x18cc0d686079afa 0x67444841ad81a6 0xe3a0cec21f1102) (w 0x1e5e635838f8d16 0x1e5c08bc68b022d 0x31423cbc0d30b3a 0x37e42b48fd508ee))))) (q (q (q (q (w 0x34c31987970b12 0x6723cbc5050b3a 0x1a2c14d8c7106ea 0x45a0cec59d18d6) (w 0x19a447641178b3a 0x88c0d28657072a 0x1d3444886c7052a 0x11f4036810d0222)) (q (w 0x37e42b480fb08ee 0xa9c08b85891132 0x1e5c4d8819d13ae 0x287c2ce80d30a0a) (w 0x68c7ba410d835a 0x45e15b811180d6 0x390c026846f05c1 0x15a446a81191122))) (q (q (w 0x162444c84731766 0x1d4c1ca8631022e 0x287c2ce851b115a 0x6762828a0b0d5e) (w 0xe544e282b505f9 0x2e1c3a98a3d035e 0xca41d18859115a 0x287c2ce819d13ae)) (q (w 0x2e120ceca0b0d5e 0xdb4433878310a2 0x19c412f873f0c92 0x2e64518882a834b) (w 0x1e3c3e981a48447 0x12fc132815100ee 0x22b424d8b870ea6 0x23bc198851b10b2)))) (q (q (q (w 0x177c4f389631256 0x284c1118a0b0d5e 0x12fc58a846a834b 0x2a8424d86470ea6) (w 0x229444e8bb510d2 0x38c420584071146 0x26c40d289d70082 0x284c33886af033a)) (q (w 0x279c50f85df021a 0x6b449589631416 0x10606986330a9a 0xf72086c4f11025) (w 0x67614f83291a02 0x13ac0fe81cd19e5 0x1b45ab804d049e 0xf8c1ee816f02da))) (q (q (w 0xc8c14f8633021a 0x820d6c9c5034b 0x1b41a8886d0caa 0x93e2c48a650b16) (w 0x1624127868907d1 0x2072127c505071e 0x2d2c15e83a71b62 0x994401872884cb)) (q (w 0x18cc4f085df021a 0x193a086c0d3049e 0x6944dc424f90a2 0x1d54632869f072a) (w 0x99631989cb0ea2 0x994127c24f115d 0x43431989e10bbe 0x3132086c04101a6)))))) (q (q (q (q (q (w 0x297c0108d691a36 0x34c31985050afa 0x31940d28a2684cb 0x18cc2a28b4d139a) (w 0x1d541ca87510d3e 0x3f746b48634834b 0x69406942e18afa 0x4361328041021a)) (q (w 0xb846ce85df0c9d 0x18cc08688af10a2 0xe540d6410d81a6 0x1d443aa8c650d3e) (w 0x177c13289d7049e 0x34c08680411416 0x69615f8e28821b 0x6b6069863305c1))) (q (q (w 0x1abc3a884b91f3d 0x235c4a589e3049f 0x236c4a7824e84cb 0x3674132854513e2) (w 0x11045c8424f9ede 0x4340d6824e84cb 0x153406986330082 0x6b46638a1e835b)) (q (w 0x1062a68041021a 0x4364e682a7134d 0xc8c0d289191d35 0x1a1c0108a5e835b) (w 0x15a2127c0410b02 0x161c6e442e19ad6 0x34c31982e08747 0x34e02085870a0a)))) (q (q (q (w 0x34c1d1893514bd 0x106020824f0b0e 0x34e19481a303f9 0x93e6d883a907c1) (w 0xd521d1ca691099 0x1b1c7374217842e 0xa9c5d743e9852e 0x11be13a83568883)) (q (w 0xd6a239c16519e9 0x152c4f5449b8586 0x27ac2a589868973 0x146e0208a21102a) (w 0x146c51085ab1f61 0x1744fb40418082 0x2f9c7d9451b93e6 0x18c611381888b17))) (q (q (w 0x18d232ac30d16ed 0x15244c046579e92 0x18dc02e86570a36 0x146a39fc0411eb2) (w 0x18dc32b89850a92 0x1cfe020873f1eb2 0x1e5e4f7854912f9 0x1cfc31b8f590cae)) (q (w 0x195c4fc473f8082 0x3d6439f89870a92 0x261a020c0410c6e 0xe245ce46578632) (w 0x328c65d473f8082 0x9cc0c181e09007 0x268c18c89749027 0x210e6c48040903b))))) (q (q (q (q (w 0x18d4436cd331e25 0x1cfc2c0884310c6 0x209c3ee40418082 0x304c12c86ec8b03) (w 0x1aa642e885b0d52 0x1fa39fc51110f1 0x175a1dfc3bf0d2e 0xf0c3ae484382de)) (q (w 0x21e60cb893a8787 0x36f2440c31711f5 0xab448048918da2 0x217444683110372) (w 0x22664458a431126 0x235615683651bd9 0x1d8246bc4a90a31 0x3cba476c6d1076a))) (q (q (w 0x67c17649018652 0x5c6a549198652 0x16041434935802a 0x289e23e88ba8b03) (w 0x622518c5e718e9 0x15144e64a5f8cb6 0x177c4d54a659396 0x207e249881e962b)) (q (w 0x2d2e06e830f05ed 0x2d3628285871805 0x27c25abc1570bb1 0x3aa357c9f90d5e) (w 0x151c4b74b77803a 0x2ece7ab89da973b 0x285a5f3c0171f05 0x2352601cfc90d42)))) (q (q (q (w 0x12ac34e4c138cee 0x286c3528a22984f 0x9e613c81e098a3 0x1362635cf3d1439) (w 0xc544b944398872 0x55c7594c718612 0x12ac251871498eb 0x2c6c6008a388947)) (q (w 0x22bc27d84fd1972 0x1fc43f7883710ba 0x199265dc5df0fda 0x1d4a663cf8d1b42) (w 0x13f45c14cc9915a 0x33a65eb88369707 0x502676c0a1067d 0xfe46d3414184a6))) (q (q (w 0x2e629a80b899e7 0x3a4a29ac48916b9 0x1c9c7a24b5d810e 0xce6244833899eb) (w 0x33fa643c5f7190d 0xad46ef4cff83b2 0x345e1918f149a2b 0x3b0a5d0c5f31741)) (q (w 0x1a4c2af4d19854e 0x6362f5818c9a37 0x34a2f5c6051805 0x1b6c1df40d38532) (w 0x162e391858a877f 0x1aca601c01f1d4d 0x59479f46b38bce 0x74e03581d29a73))))))))) (q (q (q (q (q (q (q (q (w 0x5ea49ac0191269 0x140c7c8417b858e 0x1d8e16187629a97 0x9aa2b3c2b70acd) (w 0x2442e1426b8752 0x303e6da8c0e8b87 0x3452648cdb51921 0x1ba42f5437d86fa)) (q (w 0xcde33683368bd7 0x345633d819914f5 0x22126b7c8690f39 0x221600a8019002e) (w 0x393a6b8cb3518c9 0x2ecc4ec4d7d876a 0x36461978c189b0f 0xb040764d998676))) (q (q (w 0xa8c7348c1a9b4f 0x36f67a089c68547 0x1a5a6e4c5f51c01 0x1d543a883950d3e) (w 0x17d423f86669b97 0xefe36d8225077e 0xefc162811b0061 0xefe1e0875e8063)) (q (w 0xbf21e0c41d16d9 0x33941154b6d857a 0x13be277871499cb 0x377e23e8f810add) (w 0x395a6aacd550e79 0x34fa6f6c2bd0772 0xa541024d3f8586 0x37d607488b29be3)))) (q (q (q (w 0xd6a6fbc6711359 0x734102446f88de 0x256c3c84e01852a 0x1a72701c8e71246) (w 0x26ca704c06900ce 0x38364d589b51ce2 0x26fa708c3ad0ebd 0x260270ac9c91b7a)) (q (w 0x27ba714c97d00ba 0x1341034e2d8a36 0x361e6c389d09c9f 0x1d5272bc2510355) (w 0xa9464f4c239846 0x39962f38648993f 0x1872734ce291309 0x186226ac61b09aa))) (q (q (w 0x1862736c4d1099a 0x300a738c61d1c92 0x9ec3714c03884e 0x14ea747c61d0c32) (w 0x11430e4e918866 0x2e9c3a94e938086 0x1a8c33585e10c8e 0x14442898e92974f)) (q (w 0x13442668ba09d37 0x3a7e0c1861a899b 0x3a9e10f868b0cc1 0x3ace22e8d910095) (w 0x3b0613982770c35 0x1862672cce506b9 0x5a761c4d309ae 0xb146724a6f94de))))) (q (q (q (q (w 0x199a762c08300fa 0xff47384eef8dae 0x1b5c6e14ef99cda 0x3745688b7c9b87) (w 0x2b4620d81b9061e 0x16bc6ca88c90e5d 0x3c31a4b7d8afa 0x35a46f58666801f)) (q (w 0x37ae6b486631b2b 0x2dca783c5471375 0x2bec5628cb50ae6 0xdec122835a996b) (w 0x187a122c2b715da 0x36c41aa437b839e 0x284c3388a1e95db 0x16bc28282e09e23))) (q (q (w 0x360c4ce42e18afa 0x2cbc4cb4f139366 0x2cbe50389f113c6 0xa6c10382510e1d) (w 0xa6c0d182069e2b 0x3c8633486629e3b 0x100a793c62d03fd 0x29d429a4f2b884e)) (q (w 0x1f5440c4a759712 0x191c5358f768fab 0x2e2c27385d094d7 0x15f42d785690c6a) (w 0x25c25c5c2e10a0a 0x3f5a742cfdf1d0a 0x19c47e869d08fe 0xc408e4f2f80d2)))) (q (q (q (w 0x2c7c50640318106 0x1fc2fb8f2e823b 0xc604186db0062 0x2acc45085491271) (w 0x2286459874d002e 0x15f455681530ba9 0xc45be88a10b5e 0x14142be85c11bf2)) (q (w 0x2e2c2d78aad169a 0xc405788628063 0x71a018c5af155a 0x2e6c49d41c7852a) (w 0x16bc40a45c1927e 0xdea018c2e10062 0x4e41c942e18c5a 0xf8c6d88d0104a6))) (q (q (w 0x10d4310437b87ba 0x66e3dc819a8727 0x23d22d7c3c11471 0x6e40f847b98be6) (w 0x22860c181da902b 0x22321e1c6d10785 0x1d7a459c7291ec2 0x8247324b4d877a)) (q (w 0x2e2e00c8be696fb 0x2f9e126825307c1 0x245634589150e19 0x1b2797c6a31bb1) (w 0x38c44d04f3b893a 0x38c44d44f3f936e 0x396c29d4f41939e 0x1c846b34ab19562)))))) (q (q (q (q (q (w 0x70c1f682869acf 0x5ce0b98259046e 0x3754068825100d9 0x180211bc2b705ce) (w 0x9660c58cc70bba 0x20dc3c38cd91a39 0x2dec40f82cd06da 0x2e6456285e116e6)) (q (w 0xfb657d8df30322 0x37560cf81c90405 0x1b2716ce2d13f1 0x10272dcd011e1a) (w 0x108c22c40418062 0x3d0e069806c9e1b 0x28645058a491425 0x3d1e2e2853a9e8b))) (q (q (w 0x3d2639087230805 0x6aa533c3b114cd 0x81610282030532 0xb5a7abc1810a31) (w 0x1fa471181ef01e2 0x213442a8a430efa 0x7445424f61854a 0x383e33c8e0e9ecb)) (q (w 0x7453b84370a7d 0x140c28f8f05015a 0x58c17887ea815b 0x20ec53b4437810a) (w 0x3da4036483b8a06 0x3dc60b18ea89e0b 0x387a21bc4371d51 0x2147544f73839a)))) (q (q (q (w 0x27f27bac83b05e2 0x288a7c0ca030ce2 0x322c4e34c7998f2 0x320e6418d589917) (w 0x35664a9803112d5 0x1ac623386b10c8d 0x18727c1c1810a39 0x58c29f4ea59d4a)) (q (w 0x39c27c6cec31ce2 0x3ab27c7c53902c6 0x3d5a756c067043e 0x60463f4f578a8a) (w 0x5449c85491dba 0x11627c8c0170032 0x140c63f4f9389e6 0x1d367c8874c98ff))) (q (q (w 0x34327c8c4ed1261 0x1cbc3a64d0d8c5e 0x1d343748bb91f2f 0x251446a880a9f33) (w 0xd458283251282 0x6400b8015107a 0x3e6472689350e9a 0x36446508bc31c82)) (q (w 0xd63748f970e9a 0x24e241ec1971905 0x6463f8edd0a8e 0xd44428015002e) (w 0x151c6868884806b 0x31fc76e8045007e 0x5400b80190e9a 0x5649c80351716))))) (q (q (q (q (w 0x2a5c00bc78d0fcd 0x13e408180d90186 0x1a7c3314019854e 0x1ae425f860e806b) (w 0x6e471c403f9662 0x9040a340458622 0x51e16b82d30252 0x2f7a120c66b13c5)) (q (w 0x35f47298015076e 0x1fc03e8014897f 0x12a4721407f8102 0x2902040c5190a3a) (w 0x165c671478d81a2 0xcac39947e78e92 0x27246d589ba910b 0x542dc8e50926b))) (q (q (w 0xcfa49cc0891afa 0x9a43aa41038206 0x388c48542698ea2 0x524a0c0390076) (w 0x32a22e3c5c70b8a 0x1c04f82d30252 0x2adc65e49458322 0x31942978cbc956f)) (q (w 0x3192297caa11486 0x2ade5508a43156e 0x28ba5c5c5b50ec1 0x3440364bc38bbe) (w 0x31fe2f78c8497bf 0xf7a168c5ef05a1 0x6e456f4ca99556 0x325e4d08989192e)))) (q (q (q (w 0x150a671c5491309 0x1b2c00a4d0d9afe 0x189c1684e418d9a 0x30fe61f8c629c9b) (w 0xf8270ece1d1d29 0x3872728cdb10756 0x38762f78e951d36 0x394e0418e510451)) (q (w 0x394a6e2c5ef1b89 0x17bc30d816b0396 0x371400a868b1876 0x1c4c275870d189a) (w 0x20ba729c6270d82 0x17bc3338e1d9c3a 0x39340e5868b0d82 0x13ac6e280151ca6))) (q (q (w 0x1b043868c3b0e26 0x3a8c2ed4dc58c4e 0x5ae626870702d6 0x197c38584991c39) (w 0x72c36085ef02d6 0x5ae6e2829b0c4e 0xa6e34484f10e15 0x189c2f7816b0c35)) (q (w 0x2d147d8416b8d82 0x371414a816b002a 0x5ae31385ef1442 0x1a24387849918fd) (w 0x24125a2c6c100d2 0x14840cf85090a0e 0x1a746dd84a9016e 0xca475785ef184e))))))) (q (q (q (q (q (q (w 0x351c29049058c4e 0x2fec5a887230c42 0x31fe75785ef0d1a 0x148428385030725) (w 0x31fc613869d0952 0x17bc04386d7039e 0x18b431383291d5e 0x2dc0cf807c8727)) (q (w 0x5448e87230a0e 0x241425486d50a42 0x3abc2f78c270d3a 0x36241c986270652) (w 0x50c0ae83da80fb 0x1b540fa8e4902d2 0x10441fb8d950c3a 0xaec4208da10a42))) (q (q (w 0xbb448c82370e46 0x16c3468bfb16a2 0xca475785ef1482 0x1b046dd405b80fa) (w 0xca475789010d3a 0x2dc0cf8e928287 0x2de39185090a0e 0x370c02d8eb50285)) (q (w 0x16e2f7807d016e 0x3cac30b804d0405 0x1ac24f8dbb0806 0x1f62f78dc30e46) (w 0x1044036804d1691 0x194430c40b78952 0x1342138f2b0287 0x1f40368299040e)))) (q (q (q (w 0x17bc1948e93016e 0x1c8c0688a41019e 0x1f602d82dd0572 0x288439c859f1ae1) (w 0x28044e289d713ea 0x5943f58cf5143e 0x15cc0b6808907b6 0xf940ab837a83eb)) (q (w 0xe4e3918518846f 0x3d2423d801503ea 0x73c30a80430e7e 0x1b4026829901a6) (w 0x19a402d80d11482 0xad415b82b90652 0x3404315862d0576 0x1214640875a8087))) (q (q (w 0x7d639187210062 0x14621edc3c507b9 0x7d41ed84850b0e 0x34c30a86131e92) (w 0x1a644208299009a 0xca468080430d2a 0xad415b82b90e46 0x10e31686270576)) (q (w 0x10c0fac4ab0725 0x184c02680d28087 0x189c34a8db91222 0xf6e31684a9082e) (w 0x2b2a02dc78d00b5 0x16c6038e5b0a2e 0x189c02184a907b6 0x94405b40438652))))) (q (q (q (q (w 0xca42548c070d32 0x1b8c018848480b7 0x109c79586191cda 0x81c0ff804d039e) (w 0x1a6412886990532 0xca4563805b03ea 0xae43908e930e46 0x16e021807d0576)) (q (w 0x13479582371df1 0xca4680806d1e3a 0xae43908e930e46 0x1a5414f843b0576) (w 0x7d602d804300fa 0x3cac29082dd1c9d 0xa7c0fa849f0956 0x3a4c39183290d2a))) (q (q (w 0x1f415d82b90e42 0x2da0fac05b0086 0x12a421d8e5b05ba 0x3a4c03e805b03ea) (w 0x1c8415c82bb0086 0x340478240438652 0x146202dc329191e 0x12a4255807d8a0e)) (q (w 0x2de03f804300b6 0x1fa0faceeb1dc1 0x1424290407d80fa 0xa7c0ff4237819e) (w 0x3ef42e843db8c4e 0x186c310862d086a 0x1a5432985190a06 0x67c2f9818907b6)))) (q (q (q (w 0xca405b801f0396 0x12a42558237094a 0x286205bc04300b6 0x67c03e43db8d46) (w 0x8dc05b838905ca 0x10c02d84a90956 0xc4c4c040438652 0x1fa05bc9c300fb)) (q (w 0x272211bc5130a22 0xf92242c9870626 0x167c4fb41f983f2 0x144e1d580148a23) (w 0x161e36a86d70029 0x50a30ac3ab06a9 0x50e2f7849f1d2a 0xdcc1d5811517c9))) (q (q (w 0x194677f8433002a 0x69a346cec31ce1 0x19ac66f469984a2 0x261c351897e8dc7) (w 0x1e362c9851c8e7f 0x33d47b5484181a2 0x14fc7c7853a920b 0x2d467c6853a9693)) (q (w 0x1f6a5f2c5f10862 0x1b5c13f4c078b6e 0x75600a81d51d9a 0x9fe4c0854913e5) (w 0x309e213841108ad 0xedc63fc3b50029 0x17a62f48cca9903 0x332e35d839b0ea5)))))) (q (q (q (q (q (w 0x1fa24dc2270935 0x1fa52acdf914aa 0x1a946d540cd819a 0x27a402e89e09ae3) (w 0x28a46d74d9593ca 0x18e1dc80629453 0x2b526d0c4a70a3d 0x143403f4db98646)) (q (w 0x127c240450f8a1e 0x38da24fc6610cce 0x1b546304dbb8bde 0x1984268866498c3) (w 0x1d4c7d54dc58e3e 0x228c44e8aef1542 0x5940a08d3a9bf3 0x15cc69d4e1d82ae))) (q (q (w 0x1a7c334839510fe 0x1b1400a815702ca 0x1b142894d3b8d8e 0x37e47184e4d8d8e) (w 0x26d446a899f065e 0x276c4e48a0f072a 0x2a2c52b899e91ab 0x39344ed82ad11aa)) (q (w 0x27242ef83e5060e 0x19a41ca8d3b141e 0xec40ab86fb0d3e 0x1b1c36280151c3a) (w 0xd6a46ac6c30d82 0x11450f4a57856e 0x21741f2832b0fe2 0x2764545899d177a)))) (q (q (q (w 0x177c4e38a2314ae 0x2f245998a509a77 0x115c4f44b33854a 0x4742a584050832) (w 0x1fc457d885d1cb2 0x3eda6fcca0d0fda 0xe544c28df914ee 0x37e41978a1e9bf3)) (q (w 0xf941838b33133a 0x55c0b28161072a 0x34ec4d989c7141a 0x38741d888d5141a) (w 0x1b0c00a815d02ae 0x1b0437b86fb0df2 0x1a7c36386530d8a 0x292a46ac6870cd2))) (q (q (w 0x2cca204c7690812 0x17940e14b338612 0x12cc3754d3b8bbe 0x24f439c44b38d4e) (w 0x1b1436380148d4f 0x176c0ac85d08dd7 0x17cc1b041598dfa 0x395c3874361803e)) (q (w 0xa547008f2708a2 0x189c30f8ebd002a 0x6ac101429583a2 0xa54763804d1e2a) (w 0x3b4c2f9861f01ce 0x36bc0b08e4b1dca 0x6ae0e88627181a 0x52101c2c500fd))))) (q (q (q (q (w 0x1fa14ac5b90b76 0xaec03f40cb8196 0xe243a542c58572 0x16e6752861888a3) (w 0x262230cc29516a5 0x1744ca459b8b36 0x24f633889968e1f 0x1a6a1e1c3c30c31)) (q (w 0x36be2558251189a 0x21da6fcc3b70029 0x168c19c4b8f971e 0x8443e9882700ee) (w 0x167c4fd48278976 0xe647ce4e1d93de 0x276c15389b49c9b 0x394e1db83e09c9f))) (q (q (w 0x39b63ae81650eb5 0x264205fc0bf00fd 0x399e4cb898f1cce 0x39c64fc84f91409) (w 0x26426e8c1631ba1 0x25ca5cec98f173a 0x269a749c9bb0a8e 0x1cba74dc9710a8e)) (q (w 0x212a5dccac71772 0x3bfc2dc484b88ce 0x2a1215dc2b50576 0x3a42a045b98396) (w 0x1b6436d80148a83 0x39fe2e28e7e950b 0x52734ce69130d 0x366c4d64ea584fa)))) (q (q (q (w 0x10c44944eaf9312 0x17c42f9807e9d6b 0xaee15c82ba9d87 0x15f44364ec78e42) (w 0x3b0a436c8630c6a 0x22a24acc72112b2 0x307c5c888a98b3a 0x1a3417d8ed89723)) (q (w 0x187677483b10c3a 0x3b0e15281971725 0x2c6a769c4f90bc2 0xfac5234a8d951a) (w 0x291e2ae855b0246 0x170a080c1010f21 0x7ac44f8857007e 0x1f143f68859115a))) (q (q (w 0xc24667403f8372 0x197a3c8c2a50bbe 0x215e6b489111b52 0x262558c5031561) (w 0x934036409984de 0x12ac1ef83dd0276 0xbf413686188277 0x5436a8b4e84db)) (q (w 0x80e1618202969f 0x2b4e6c5828315a5 0xf7a5a7cdc3169d 0xbda04cc3e50132) (w 0x1f1c18781ef01e2 0x302403f40f18fde 0x1b646fc491d923a 0x333e6be875b0ebe)))))))) (q (q (q (q (q (q (q (w 0xefe2e383bf0029 0x4be09c812f0935 0x18626fcc54713ed 0x6c0764e559caa) (w 0x3ae00d80ea81db 0x47a00dc01b023d 0x27403f401d803a 0x47e160807e813b)) (q (w 0x1fa057c0af00fd 0x2cc03f42c18a12 0x2f605e807e8167 0x1fa058c0b100fd) (w 0x39c03f411b8236 0x45608a807e81cf 0x1fa087c10f00fd 0xafc08f407f819e))) (q (q (w 0x47e28382c0819f 0x33a160c0311949 0xaf403145079e06 0x14262868be480c7) (w 0x3b125f2c2371f35 0x179c3584ca5822a 0x350e1568d428d63 0x3432762c7270475)) (q (w 0x177c2594d0d8a1e 0x3b661878f608967 0x291a535c64114d5 0x47c3924a47804e) (w 0x131c2d987ea9dbb 0x58c77344c78542 0x3be675185189dcb 0x3bfe2f885f30519)))) (q (q (q (w 0x17fc2fe81910811 0x1f040e144098ed6 0x3c1614a875e9e07 0x167429c8da50ea1) (w 0x36963d18e2e8a73 0x135c2398ea507c1 0x2d6c717c84302de 0x1c543438693164e)) (q (w 0xa7c2798633186a 0x1a4e2a589748d0f 0x27445d98bb913b1 0xc1c0238abe96b7) (w 0x1cbc4ba8c1b1cc2 0x18bc4e581e3160a 0x27444db81b90e56 0x2c144d14abf96b6))) (q (q (w 0x106458d88590f22 0x140c55f80d50a7e 0x26344e889b70372 0x2afe5488b5b0022) (w 0x268c60d8cbb1c45 0x3acc4428f7f0832 0x6e44e688d3128e 0x1ccc18384f3136e)) (q (w 0x2afc4ed89d10c5e 0x272a65dcb5b1522 0x273465d8ea59fc2 0x2d6c008898d157e) (w 0x151c57b89ca957f 0x2b25adc9cd12ea 0x13dc3fc4cbb880a 0x2ac62da8ab08ff3))))) (q (q (q (q (w 0x3b6425f8bd313a5 0x398473181b916b6 0x2a4458289b71346 0x26344ba8bb913b2) (w 0x2afe74b8abf13a2 0x2b6a5adc0d50a65 0x5bc72e45a58b4a 0x398e1fc851895b7)) (q (w 0x273455f8ca11d49 0x19dc6c489d89d4b 0x214c3bf8ce713a6 0x30420282d70fca) (w 0x39847528bed1ac2 0x27542b989a31836 0x26343978307161a 0x18ae55f872b0c56))) (q (q (w 0x18aa263c4a1098d 0x30ac03f462b960a 0x18ae548862a8fcb 0x186a0b0c16101d9) (w 0x3d44e5869f0c52 0x6bc3c1848f0816 0x177406180f11af6 0x1f8c30185ff05ae)) (q (w 0x228c1b5836d10a2 0x251c487873900be 0x19dc3158abf11a6 0x2c144d1831513b2) (w 0x2a444db8c1b12ea 0x1cb4582898d1cc2 0x2c344ea40f1957e 0x1e52078cabf01e2)))) (q (q (q (w 0x1d943c58cd908c6 0x1ff440288010f56 0xb5c06380c306e2 0x26dc60d81b105a6) (w 0xc544698947121e 0x7cc1428a911346 0x20443be87e903de 0x39843bf884d10aa)) (q (w 0x272c4c68047062a 0x328439689cf13a6 0x2b1c0078d8913aa 0x18ac55f80f10e6a) (w 0x3c64ba8b051346 0x20dc57082cd0e75 0x3d62ef8afb158a 0x1014231c0c10a45))) (q (q (w 0x18ae3138ddc891f 0xc341b68c4117b5 0xa9444f4801854a 0x392c17e48d3861a) (w 0x2cc435c8060957f 0x3106792829480c3 0x72725c16d1ca5 0x6a729c0b502b6)) (q (w 0x28fc729ce5302b6 0xdf418e83a715aa 0x1894274870a86fb 0x3a9614a87609cc3) (w 0xf740b7829d00d9 0x25fa1efcd0107be 0x24f41878eb38ce2 0x267418789849e2b)))))) (q (q (q (q (q (w 0x2c2c7884f159e2a 0x261418a831b1366 0x3c7678a8c8b133a 0x24f418d8a911e21) (w 0x3c546458f1d1d66 0xebc1d880149e2b 0x3c9e33889e29e3b 0x281a7a4c67113e1)) (q (w 0x19c4341895b1b4a 0x3dae75185229ec3 0x143a7bfc50f0a7d 0x39a515c71f1456) (w 0x10c421980e914de 0x5414b870c8867 0x3ad40734a6f9c82 0xedc7714f8d9c82))) (q (q (w 0x39044668a6e9dc7 0x29be14e8ea2919b 0x281a7c7c58f17d9 0x2e7c7bf4f978ce2) (w 0x3e666338625085a 0x2e7c7cc80e91f19 0x3e366338625085a 0x3c4222ec4e908b9)) (q (w 0x3d2439a8549161a 0x3c9c6338eb31f1a 0x1cd4788854509d3 0x319a7c6cc67161a) (w 0xc1c62f4f99961a 0x1a7c30b8301060a 0x39047c68f4901d2 0x1b2463c8f991e22)))) (q (q (q (w 0x150230bc73518ce 0x39047c68f490b6e 0x33c30b454198ce 0x15047c68f490862) (w 0x15045d08f7e8a83 0x317e2a58f108c2f 0x39c7598eb50c46 0x13a463387350c2e)) (q (w 0x187a2a0c5411742 0x3aca30bc62703a2 0x16dc00a461f8a96 0x17c43104f7f8b66) (w 0xbee5d080e705f6 0x2b0a7cdcee90a81 0x3e6c0748b630a1e 0x188c62f8eb29587))) (q (q (w 0x2b0c67f83050866 0x33c2748c670e6a 0x10ce7cd85410862 0x10ce2198f8d1e91) (w 0x3c9a274c19711c9 0x319c31285418c3e 0x7c40238eb29587 0x1d4c79381b504ba)) (q (w 0x2b0c4664c5f873e 0x3b8a7c6cc670cd2 0x17cc74f4ee38b76 0x36c408583590456) (w 0x2dc41ca839900f2 0x2a847718c7918be 0x1ca4449888b159e 0x19c4036892312b6))))) (q (q (q (q (w 0x3c5427984f1053a 0x3774385870d127a 0x181463386e90cd2 0x2b0c39a84331916) (w 0x8ae7c681450106 0x5b438084f11ca1 0x1e42ce85d90e03 0x222c5508a3d0ea2)) (q (w 0x1e60b68c670d3e 0x31e403c8f150e51 0x3e341158c670d92 0x1e639a84331916) (w 0xa7c38a84f30a81 0x319c561866900f2 0x8ae0c08e9080f3 0x1d6a219cddb1621))) (q (q (w 0x3e64788475b852a 0x2f0203cc73500f2 0x151c0cb8f491976 0x2c147938df7008e) (w 0x6e478a8eb315ee 0x322c03c8671140e 0x4449e87351522 0x13ac4444ac398ce)) (q (w 0x2c462af8ea29113 0x13cc5e0c54b1e4d 0x1c543198bc098bf 0x319c14f8eb30cd2) (w 0x32ee03c8f969917 0x37b2623c577188d 0x317c6454ddb8646 0x39f262fcc671d66)))) (q (q (q (w 0x3a8c6e34c8b89e6 0x203459f8f609bef 0x2cfe03c8bd71976 0x3e0434f80410e15) (w 0x19a40a885a30ea6 0x37dc7934e7d8e4e 0x2c2274fcc670c3e 0x2cfc02785771aea)) (q (w 0x2ef47c08e7d036e 0x10457f87530c16 0xa742af87150d3e 0x187c79384f31d3e) (w 0x2174550880d00c2 0x2234449888b158a 0x317c49e8f150e52 0x2f5c334873518f2))) (q (q (w 0x319c3938cbb00f2 0x187e14f8c8a8c17 0x540b680f31c95 0x37da079c8ed1112) (w 0x223456280f3053a 0x13cc30f8f150e52 0x1cd43058c670cd2 0x24c2079ceb31782)) (q (w 0x5bc00a806d09a6 0xa5c75185db18da 0x1d4434f87110abe 0x12c079859d18f2) (w 0x3c54394888b1542 0x150427987350c3e 0x13cc620866918ce 0x319c33480f30a82))))))) (q (q (q (q (q (w 0x3cc5618f1081e7 0x2c1405645418e6a 0x24c614a8e108c17 0x129c6f7493d97ee) (w 0x2cfe2db8e469587 0x30425e0cd330a3d 0x17c40734c1195f6 0x5478d8b629883)) (q (w 0x375c11384cd1106 0xaf44b68d85023e 0x373478248838bde 0x25c418789a096c7) (w 0x2f45cb4c5f98e2 0x37a205ec01d0036 0x5b400a4b97861e 0x27fc61789fc98cf))) (q (q (w 0x3aba638c9931406 0x26a44d089af09f2 0xe5c2d74c799356 0x1a8452486b10032) (w 0x26644cb83651bd2 0x2eec4ca896f1316 0xac2ff85c1032e 0x21343e1886710ba)) (q (w 0x2ebc3cf879d0c86 0x31c47af8bd709f2 0xc1c078803118f2 0x3644395862f0e5e) (w 0x25c7368c7e8033 0x37a22d7c75d012f 0x139c370475d89f2 0x2bdc650875f1efa)))) (q (q (q (w 0x1b862d78ccf0e5e 0x27dc4c88c2f1015 0x245c4f889f313de 0x2f2405c9bb129e) (w 0x2f61aa835d06ee 0x384c147840f0a3d 0x1a40b7824e851f 0x1c8c1018fb9051e)) (q (w 0x202c4d340bd817a 0x1a5405e82a30032 0x1b443ac85bb0062 0x1b6c13b827104f6) (w 0x1cbc1838d91160a 0x1b8414a86df1522 0x665dc8ab10b5e 0x18ea05ec54712e1))) (q (q (w 0xa543688271865e 0x1cbc39580190b5e 0x1cac00c8270851f 0x2d5c00a42718e5e) (w 0x9f413886cf0dfa 0x16bc395828f0ebe 0x540428c7484e3 0x1b7c36e8b63052a)) (q (w 0x642d782710d92 0x174425085188033 0x3eea138c06d1d46 0xa8e284828f8bde) (w 0x147a207c2c50e49 0x16dc7548b77082e 0x16ee281853b0a7e 0x18ee71a80b10e49))))) (q (q (q (q (w 0x2b449086110862 0x1b863958b050a06 0xb650d802d1429 0x3dd403486110c75) (w 0x140c37083f71a8e 0x2582308c72b160a 0x2a44308463b8a06 0x3e3a308c72b0c76)) (q (w 0x16dc54885bb1d52 0x140c308853b0a7e 0xbe40d78c608c23 0x1aac2d08afe8c77) (w 0x1bf628287248dc3 0x1d666b88bb71631 0x1e064800719d9 0x1d7e308854713e5))) (q (q (w 0x34f400a8d391299 0x295408d80630ade 0x202e282896d1a82 0x202a4a6cc511419) (w 0x3cda405c2bd1b92 0x283c31489618c22 0x283a2f5ca1d0bd6 0x18a47e486a10032)) (q (w 0x25b400c8a1692db 0x28724b6c6291f92 0x18a47e4896d0032 0x27943af898092db) (w 0x39c476189b48ebf 0x29564e48611160a 0x25b42f586a30ebd 0x151c4f845eb8032)))) (w 0x17ac4bf89e30c22 0x5eb92da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(3,427444172193749210258517946599324136964117),(6,15089733908562725355524),(7,2072795),(8,16712081577),(9,17114521783),(10,13825851550),(11,93392545056452468608761875),(12,2089209),(13,981874339568910491),(14,981891931754954907),(16,129758010237125),(17,855784545857093782),(18,145140366901257),(22,109417084915129651878133802),(23,7748194932568920649095976520384518),(24,2089179),(25,14647174186978827886626),(26,1062978718233084015),(31,566250962322759596926608412179355490615302),(32,136355080093915),(33,130307631521961),(34,93696437038120666986373161),(36,1513254010252525640),(37,1376393),(38,1638537),(44,15089778950057228369924),(45,112162334195881),(46,69827377897575),(47,37782326334113491792052260),(48,14094924830806597451855),(49,1058448729051619482),(50,855786745685754026),(54,13691617436),(59,14942214005766452543494),(60,128658363621485),(61,114857103286218826661691484),(62,1080930438539059255),(63,106664775925909),(64,1067474072060133531),(68,2089119),(69,16174252049),(74,108208232837426736717086790),(75,17114710207),(76,8855283933276875825312),(77,128656283213930),(78,13020446739),(79,1387139475112747028),(84,10404224894390134603803),(85,126033542186047456325828627),(86,1035946125218578612),(87,106663500800149),(88,106664641708181),(89,116011497177237),(90,106663500800151),(91,1080963974248136761),(92,14967005335),(93,837767947586076827),(94,98961885569076),(95,63475763668198435427893396),(100,1243008891927830546),(101,873797844385112213),(102,106663500816533),(103,13020618931),(105,815246651652620424),(112,28317832031714857941190544562782150670487830790150),(113,11363446581224343371796),(114,968380583385489559),(115,968380584794800279),(117,100066498166935),(118,117658684211351),(119,117659959279767),(120,16711630906),(121,128651250049133),(122,126035128889809657284673589),(126,65798368007487139863547262943834980356),(128,123875743073789724336862161478786553528324),(129,52178243255090629814032643203130474515),(130,855784546461147305),(134,963872586918969395),(135,873801142919995547),(136,99517749108905),(138,873801142920011931),(139,102816485318825),(141,986394983572717723),(142,13209003790334295916614),(143,1728674),(151,1058448727709327517),(157,1067474620473901240),(160,15906611389),(161,8744815164409612288203),(163,419248481291501684398401637844056799313924),(172,1085498917473976479),(176,117660563300503),(181,76775940216086230847529086),(185,459394102711345189),(189,1080933733517140009),(190,126034132481866612198375459),(192,14160961622),(194,138554169589859),(195,1116985074618114085),(198,15237474504785585840163),(201,11363460092572981370921),(205,14499375053308271304738),(206,1085479673134489769),(210,855785096552456355),(211,94569275629730),(212,98967322140834),(213,596756921559801500884354351273),(214,968380585264734377),(224,10846928735012546469922),(225,10847144907794660253730),(226,10847144912193109418018),(227,72846562137745039782396073),(233,8892393595856011739300),(234,71032915225967506482290846),(237,819750800968704162),(238,1035923583082487970),(239,4665513812750333788452296886345887),(240,1035927981531652258),(243,11476992165),(250,1040444775902650537),(252,8597029516245009211552),(257,13020651699),(258,70124486750208470048587912),(267,7010609527555859275949),(268,4464382312605236477972),(273,68726657818669),(277,8523395679382481608790),(282,104576178997238185388007450),(283,14698569890),(285,9150157052351189786665),(288,1053952271551668296),(290,7527113854721228750996),(295,918837140133372064),(300,107603105867361763047284804),(303,1342104577746755623),(306,13208440772759499907141),(307,10920972421984172711972),(308,210015244501039),(309,846779546632339631),(310,9408695262688423854257),(312,122059884953756),(316,1035932929870848162),(319,131955757621360),(323,1369121227842879528),(324,1369155862660497452),(325,1369155862660481064),(326,106663500767381),(327,8671010164369006280891),(328,1135017065582633047),(330,17114587310),(333,1085498367852478669),(336,1080978823360118984),(337,8671014676765062348987),(349,70126220951342271379693736),(352,140203772371034),(354,13020602547),(360,1085496718383702182),(368,8781690621113876734121),(376,1035941177416278213),(381,71939609631215274062962839),(400,1121500773102297254),(406,16711590057),(410,98966516719765),(411,948299853193923863182257569851),(412,1486240109874995269),(413,1080956278068961333),(415,6369414459848786694579663816376346),(416,1085497267535339696),(419,1062952328142102692),(421,1085470876840091808),(432,8560329699376321839267),(445,9298226478424239046832),(446,119859318284469),(447,13135135721761327120452),(448,1603410125640269892),(449,918838790138970266),(453,132505916776608),(455,8892389092256921264297),(456,2089303612203088261587729672962052),(457,14765555891),(465,2974053),(479,1148536116305420462),(480,1612349146651091011),(481,17114734775),(482,1144028117624897718),(483,860287046576799892),(486,8892402629995650343097),(490,1058450378587398298),(493,9150665994297548857451),(495,1085479673134514357),(500,1085496717779263649),(502,126035128862757817111592964),(506,17114710199),(509,995410429366206640),(511,70126184003808730751205512),(516,65305546098163960627262069445190795268),(518,1459208065542299714),(519,124258908389557),(523,112163609419970),(528,12027664488512367419458),(537,8892402627247810994377),(538,963883583378350274),(539,69521167628621112237285525),(540,4827783005190447967763901791666370),(541,138554371817629),(543,188185324230183448801647394820),(544,1860040527677186101),(546,229253677752355),(552,139104060407989),(553,67103463590368790980288686),(554,1116992771199557683),(558,8892375592454497812616),(561,14765555733),(567,846779546229661850),(569,122608164405407),(578,1144014369366941753),(583,14764515349),(589,1058449279075770522),(591,71939757254718455763452074),(593,1085495068377850032),(601,13578415989046484197455),(604,1144024264971591705),(606,4605276765550311644441555680910001317462802438),(607,17114685655),(611,1080982122096296133),(614,1040445327000658083),(618,1044962122311262374),(624,1085496718316355754),(628,115463336817676664797782057),(631,8892393620597171101872),(634,100067571908759),(643,1040442027123564713),(644,127558852731075),(647,14430134434),(648,9298122853297181941851),(649,113262516986030),(650,16980517045),(653,9298239994716450775126),(663,124826276740063985788190775),(664,93694961127440391994794022),(666,1486237360290619461),(668,945856013819046017100032434303),(672,15704498285),(681,7646782895129759473395760938139652),(687,1085498367919390893),(690,8892402629995650449564),(691,70729097265500169176367258),(704,1490718417781882920),(707,131407411994782),(708,14832853164),(709,999917328266600627),(710,103365905473687),(716,9335110951675620638893),(717,810740300024061992),(722,1720444884227907663),(724,235235811468354868127023104006),(727,2089198),(732,8523413693780588830883),(733,968386083494084790),(736,1333164457022914577),(737,33852800861986789043453958),(739,140202699579566),(756,1878057675569782834),(757,1121528264315969647),(771,138551887888505),(773,1121522765482492100),(776,16711868616),(778,846779546229620895),(779,8892402627246200119465),(780,17114259630),(782,70126220951342273325949111),(783,132506990485673),(789,1085498367919579305),(792,71032730672951778725888163),(794,1794244),(797,51512351774918958609258295648273752086),(801,486442641329258546),(802,202318529044497),(807,195728707903586),(808,69823399079015672278532258),(810,11437526295343385714710),(811,1143983582705295413),(823,13577312605488443662409),(831,14021182889409192509485),(835,1139543210366304425),(838,8560329705974935371934),(841,102262702153786),(842,138554573168874),(843,1071985916682657955),(844,130303403532450),(851,37782916783066031587999818),(852,1914091971288031279),(855,9371999949412451016790),(856,13355929156956256428111),(857,1612347497383321641),(880,4686017992405652463672),(881,4464621033075925188664),(882,8892393622247847714991),(885,132507192090782),(894,15168397490),(896,1085498915863093407),(897,8633913994991197044797),(903,8486258948471169884200),(910,237501088940082),(918,16711999657),(920,16712007737),(927,1144042955796766744),(929,1711436585461702748),(934,136353267695774),(940,4685981958111075426342),(941,17114710190),(942,242663753972343489486328840217),(945,8338784108061866098851),(946,14351864145614343290884),(947,563016481458847800),(948,14499438098204019703812),(949,1769969080590188548),(950,14647012050793696116740),(951,23892639749),(952,14942159955973048942596),(953,14794631044877875544068),(954,15089787958356128956422),(955,127008492937417),(956,14610172612439680614406),(957,19932323896),(958,3547433),(959,1603343596931948585),(961,14315015698961427202052),(962,1541591888941272553707278082113540),(963,14610163604140780027908),(964,14794640053176776130566),(965,14942204997467551956996),(966,14094147732),(967,14351918195407746891782),(968,15385530370024054104105),(969,1612349146651091017),(970,7018411948854286449054533474811925),(971,126458199482470),(972,1896077572711030825),(973,130869835760325128897200163),(974,233103042428978),(975,231453774987314),(976,16711655585),(977,229256563843149),(979,136355146301539),(980,3514649),(981,3186971),(982,3219739),(984,235302065684530),(985,3514711),(986,3514715),(988,69823841733316148160954516),(989,104465417085077),(991,3252519),(995,3449129),(996,132505916858575),(997,8191322729518814421142),(998,3186987),(999,3219755),(1002,2662699),(1005,122060556337311),(1008,136353803739161),(1009,3449141),(1010,1058461374173585557),(1011,16980467900),(1012,3547445),(1013,14899929286),(1015,3449143),(1017,3547447),(1018,3383611),(1019,3416379),(1020,14764630085),(1021,138555176222774),(1023,3219773),(1024,11363757365882650009629),(1025,38387453497865138430500917),(1027,3187007),(1028,71939794188723605458084010),(1029,1058466873409495223),(1030,196819494387719),(1031,1612398075589779559),(1032,3383643),(1033,126456052408487),(1034,89464310932993562019962888),(1035,3252549),(1037,3187015),(1038,837768494858059833),(1039,195719647174733),(1040,3481929),(1041,3187019),(1042,3219787),(1043,172879228499638258845803380607088704225286),(1045,208915598319661),(1047,1085496718383702214),(1048,3383639),(1050,3416411),(1051,229254751731762),(1052,3219805),(1053,1035946125218586774),(1054,4612172440176251281449),(1056,14094344349),(1057,122060556337309),(1059,14021128846211247677481),(1060,102816686710948),(1061,17780270328602092265278209970992627716),(1063,544994935116857380),(1064,3449189),(1065,3481957),(1067,76171182144862937689948357),(1069,3481969),(1070,3481959),(1073,1794196),(1074,3416427),(1076,3481963),(1078,15705268404),(1084,92362533806097),(1085,11437373172956055117849),(1086,8781695141208057520291),(1087,4686036005156035461182),(1088,11363757365882918445097),(1089,1062978720179380407),(1090,16712007861),(1091,1148550411030487230),(1092,1148550411970011312),(1095,11363460092572981239833),(1096,17114734767),(1099,8892402604704668139686),(1100,933443363427690749586840150057),(1101,103366643867802),(1103,115463853326510728799469599),(1104,819750801170038951),(1107,1720444883556851791),(1108,14429184071),(1109,12080996517),(1113,8855491066420986871864),(1114,122608030015637),(1115,1603340847884378153),(1116,1720444882751512638),(1117,1071985919098699949),(1118,11585118262331840045082),(1119,140203705983159),(1120,4464607518428148195369),(1122,127006143865001),(1124,122060556198073),(1126,1085497268139516062),(1128,195717969240100),(1129,115463853326546462927396895),(1130,1085498917742534847),(1131,130306893562061),(1132,1720444883825385534),(1134,104465887043750),(1136,13959422045),(1138,115463336817676664395079716),(1140,93696436745360302324047897),(1142,140203907596463),(1144,1067457577842262189),(1146,6789217068525479542932),(1148,1720444883556819023),(1149,11363757331797856657449),(1150,76171182144862937689981130),(1152,918833841732657300),(1154,16644751560),(1156,37782916629923850497703956),(1158,4612194957624632320041),(1160,9298240007917838835907),(1162,8892402629447505428653),(1164,846776247090700436),(1166,1058470169394167970),(1168,14094467229),(1170,981884780365406231),(1172,1071984270166769859),(1174,936859236700807304),(1176,17114292398),(1178,115461787683056913834795062),(1180,2089195),(1182,17114734779),(1184,1396215943801511943),(1186,51176819439514443145693861434781466628),(1188,210019539738734),(1190,9372081028507380973679),(1192,14094105193817968590909),(1194,1657393389933281360),(1196,1040456321110311093),(1198,196828621234246),(1200,139654688473214),(1202,16980361424),(1204,124258908299445),(1298,1711436585461260333),(1299,8781708649257691111597),(1300,70126220825224439517225110),(1301,8560329699926816112809),(1302,1071986469458452675),(1303,544989436484976690),(1304,13355951675504417628234),(1305,7343049350197241128486661276581930),(1306,14462598659850004201478),(1307,1582191371073917402547305542893572),(1308,2089281327771555914135819929124868),(1309,1040453574143393993),(1310,1720444884026351671),(1311,104466155479194),(1312,139104127639708),(1313,3383607),(1314,4464575970687882510377),(1315,31606021167544139204145519899826778643484100395014),(1316,1612350796187099174),(1317,14499483139698522718212),(1318,8781708649255677542556),(1319,129208120131762),(1320,93695551328666912121307177),(1321,93694961032856553415655449),(1322,5152348599360925093410684095184937),(1323,846779546430947482),(1324,120960709140681),(1325,3088741),(1326,71939757146614470708412578),(1327,591806371509156780774545195171),(1328,16980222155),(1329,130305752391836),(1330,963880283903303738),(1331,131404995748023),(1332,3383659),(1333,594249001847615632919595925564),(1334,1630371791967707210),(1335,16175046833),(1336,1630365194897940522),(1337,1071985917487964323),(1338,405366852450582597),(1339,14899929238),(1340,6936804533563976655011),(1341,195720318345252),(1342,3383655),(1343,11363757331797856657444),(1344,140202162651296),(1345,14430027926),(1346,140203773485214),(1347,118211459940511),(1348,38387453335714659312222246),(1349,1085470876437389472),(1350,1612406874165796902),(1351,127008023060630),(1352,2039991),(1353,1387139475112869893),(1354,1085471975949017248),(1355,11363464596172608577555),(1356,3088681),(1357,195719982514212),(1358,3088753),(1359,544996034964029478),(1360,3383679),(1361,3137913),(1362,4686017992406457630776),(1363,2924853),(1364,4464364296557258113044),(1365,16980213949),(1366,14899962010),(1367,210015244394575),(1368,2089175),(1369,17114521750),(1370,104465887043734),(1371,124829523920987902091657271),(1372,33249260510079333622497321),(1373,112162736890010),(1374,132507057873117),(1375,70126220951325229083672742),(1376,210021687222334),(1377,124809402450117),(1378,3416445),(1379,2072817),(1380,140203907670206),(1381,16980345013),(1382,120960373596355),(1383,3481897),(1384,255045269985431156882185461785),(1385,38387564232380471254048809),(1386,102816686727318),(1387,208915598811196),(1388,227057674731582),(1389,102265387180183),(1390,207266465431614),(1391,544992184458739750),(1392,1603350194404778020),(1393,210015244378174),(1394,14462675240287337824262),(1395,27649843256),(1396,25703686200),(1397,1711489362824749109),(1398,918838790139035818),(1399,3449209),(1400,120960373596361),(1401,14094541001),(1402,1040453574143320214),(1403,16712081609),(1404,139104395690145),(1405,3416421),(1406,13208377722364716834889),(1407,572023680512278584),(1408,1004372544013058104),(1409,3416373),(1410,2039989),(1411,623991299749885082857206480954),(1412,193137688850243785514731831302),(1413,16711606453),(1414,16712081639),(1415,113262516822174),(1416,1085498367919497424),(1417,2924841),(1418,126455917600820),(1419,8781695141208057634985),(1420,1612358493171146790),(1421,196819494158374),(1422,11363464597822077575204),(1423,196819964190790),(1424,1612358493171146822),(1425,4612100382032457539620),(1426,140200014946454),(1427,139104396091548),(1428,8892389112048600441007),(1429,120960373465245),(1430,17114521790),(1431,7261682063566814304858785549402167),(1432,1720444883556876367),(1433,3984960624771434192937),(1434,3137917),(1435,98964167139369),(1436,2039865),(1437,27918278712),(1438,11585118262331840045098),(1439,118211594346655),(1440,8523224525002509672598),(1441,7748648061243099940566988172492855),(1442,8892389116999288594608),(1443,118211393167510),(1444,70126220951342273326072006),(1445,93694961001328056549556249),(1446,140202632241335),(1447,71032952232065437472727198),(1448,8560329705974398599366),(1449,17114579127),(1450,9408924972659309617328),(1452,14462675234789779685392),(1453,12618253041643951898694),(1454,932356736383549611),(1455,900812292571717672),(1456,855784546461098150),(1458,8560329682332281020552),(1459,136901748498596),(1460,93091900048575592447320089),(1461,960756323050346804231322861572),(1462,855786745887121574),(1463,38365611197765780921311502653806152128594427559940),(1464,63473212942080005790860637184259653638),(1465,208915598762076),(1466,6288116494234482923782149209735209),(1467,107214598815895),(1468,13135216819544397938756),(1469,208915598762044),(1470,13356212885382383886439),(1471,114854631386475358013333611),(1472,1711436585058926652),(1473,14351958748145626693636),(1474,1603350193397932105),(1475,1612358492768493606),(1476,178125917454405),(1477,140203706212542),(1478,1035896640953155644),(1479,202867143884836),(1480,14094924879186719760487),(1481,486442641329111076),(1482,210563725279268),(1483,242662544862056433569967185945),(1484,195720250826797),(1485,1333096279584350225),(1486,117661167321128),(1487,1044962120432017571),(1488,1071983718196240547),(1489,1720444884228071518),(1490,1612420071593664610),(1491,572019282264277054),(1492,1607854893543809118),(1493,13135072687854855823401),(1494,11363464596172608708628),(1495,227055728476210),(1496,1612349146650828835),(1497,9372026955617991974970),(1498,3449191),(1500,2072825),(1501,1135006073419169829),(1502,13208364209366475661353),(1503,32644797429120939409686569),(1504,115461875728539),(1505,544992185264046130),(1506,572015983461122086),(1507,72241988714110318246510746),(1508,1603340847884443689),(1509,126038264768719602839863332),(1510,74960927961486926848098424),(1511,17114710079),(1512,855787295844262058),(1513,1603350194001715241),(1514,563016481123303480),(1515,15705358435),(1516,12215083159),(1517,563016480049299512),(1518,1085498366040080493),(1519,112162334146709),(1520,15839600859),(1521,4686036005156035477596),(1522,70730351792736861527957666),(1523,130304879992992),(1524,1724940787072729168),(1525,15975150614599996686372),(1526,14765711508),(1527,102266795630643),(1528,16711671997),(1529,1720444882751307807),(1530,9408924972659376513193),(1531,140203907309743),(1532,13577366650333441122384),(1533,16980353196),(1534,544968543952085028),(1535,38387564232380472663433271),(1536,1720444882482815007),(1537,70126220838741285646262440),(1538,128657827389637),(1539,120960709165215),(1540,15772180658),(1541,11585127268431583174682),(1542,8523251547150365376681),(1543,13135541006139197554724),(1544,1878119250502975586),(1545,37783101291021020971835433),(1546,1085498367650898096),(1547,118211594543299),(1548,136902688047273),(1549,102266796671027),(1550,1058450378654703779),(1551,1720444883825385566),(1552,1837510434241421378),(1553,4686036004055584063548),(1554,1071984270166999111),(1555,1044962121103253699),(1556,13577312606038266601520),(1557,129206710608035),(1558,16980476091),(1559,37783101309035419548426281),(1560,11437233557518980358191),(1561,188181697009966716149051817988),(1562,132507124703401),(1563,104466222547101),(1564,13577312605488510738501),(1565,1085498367650930864),(1566,1711436585461702716),(1567,71939794188746147996754086),(1568,8523418197379008184471),(1569,93091900048575593386844185),(1570,11437481256048577101871),(1571,1711436583984865309),(1572,8781713157805590569165),(1573,8670825501939333480621),(1574,132507057873052),(1575,104465953955995),(1577,1062978720179642575),(1578,13577312605488510902349),(1579,15532464787827211018276),(1580,1085495068512084144),(1581,139104396075196),(1582,118211460325536),(1583,100067638190121),(1584,8671010170416655884454),(1585,1071985919434211494),(1586,1720444882952609847),(1587,13825851553),(1588,195720318378052),(1589,9372026955621683495024),(1590,132505916743839),(1591,1603407919570575428),(1593,89462576903015238763577379),(1595,15385070979222629425188),(1597,1035950524204638402),(1598,122609909285015),(1600,17114448063),(1601,4612172440176251281444),(1602,8892402629447102578844),(1603,8892402629444485013660),(1604,89464975092337560468619289),(1606,100066833408057),(1607,101167217918109),(1608,881445951957044213214049804316),(1609,8781713157803979694253),(1610,11437260581316170539046),(1611,55012766377003427652223028),(1612,3023205),(1613,3858156880637391879129872562009310750438457350),(1614,229255087276082),(1615,1724932538856038453),(1616,16711999689),(1617,1878054926186668085),(1618,8633950029289935356063),(1619,104575551794423932041486355),(1620,1139522868662960288),(1621,15121510078609214046209153087049875460),(1622,1720444884228071486),(1623,1720444884227596335),(1624,206716306628649),(1625,21103076649220553042591711637287256068),(1626,1878125847572742251),(1627,15385413319322950934635),(1628,13208440770560141221967),(1630,11437553315291949621270),(1631,14899871903),(1632,1148550411903025342),(1633,15121652085187000624538223610226065412),(1634,13208440772759499759657),(1635,8707921672961711882405),(1636,228706942304318),(1637,1720444883556589615),(1638,1878059874593038386),(1640,569483248557709473859642834972),(1641,1720444882952609823),(1642,2515296122368746694291070814126084),(1643,24764162104),(1644,14647124667723489001476),(1645,11363739317399145783337),(1646,14093884491596361588791),(1647,4464621033075992297528),(1648,8523251547150365376687),(1649,138546787590231),(1650,70729171052474814881349786),(1651,1603340845535633449),(1652,1878129702909657138),(1653,8154307660125851435165),(1655,1878059875398467634),(1656,9150639029325103300719),(1657,119860593516741),(1658,14362935417),(1659,98964167385140),(1660,128657222557782),(1661,227063311908914),(1662,1333096278779002897),(1663,8523364145387386757278),(1664,13691756725),(1665,1030031100196445177233518551090),(1666,102266125508775),(1667,128654940856372),(1668,1143983580423577623),(1669,231454446207044),(1670,7932991760090046677142),(1671,90069069184355891866329122),(1672,544968544220520489),(1673,1085497268139327661),(1674,1603343596663513133),(1675,100617059377312),(1676,11585118260682169860122),(1677,1139543212849496237),(1678,28110846062271158846357508),(1679,1270064574820999191),(1680,933445176447453751115191377970),(1681,208915598368813),(1682,1603350193733214249),(1683,118479416146543790858043398),(1684,11363865416539444756521),(1685,846779546229489727),(1686,52178243255081865064906414398525161498),(1687,11363613216609780801565),(1688,990907379897049243),(1689,12080865429),(1690,1333096279584350215),(1691,8781690634857772146863),(1693,1324112719359836199),(1695,129206710657187),(1697,93696436884974090198638617),(1698,752757008528485587979675664392),(1699,128106796474565),(1700,4612172461069388365874),(1701,8191322743263917785246),(1702,14094073949),(1703,1711436585461309493),(1704,14093884491596361850967),(1705,13577366650333440614441),(1706,37782326334113491792052244),(1707,911215751445781187544700256296),(1708,8456454161),(1709,136904097530047),(1710,14362566807),(1711,117659824758836),(1712,14765711556),(1713,563016477834649641),(1714,17114521779),(1715,8781690619463602692265),(1716,13624737989),(1717,120960373579976),(1718,1612349146650714147),(1719,199567937781810),(1721,1711436585461309485),(1723,9298199466722817179734),(1724,2072764),(1725,1751954682080706564),(1726,17114685615),(1727,1004420926081917090),(1728,121509458256066),(1729,544994935116832809),(1730,1062978720179380399),(1731,9372081028507381481530),(1732,2072811),(1733,1720444884227678255),(1734,202317723713553),(1735,115463853326510728799469615),(1736,16711753897),(1737,100617059377302),(1738,9298240003517442941000),(1739,8781690615065019236521),(1740,9187559523127367524405),(1741,34156102471260893316792361),(1742,1035945575462150246),(1743,2072757),(1744,121510129410196),(1745,2072812),(1746,38094646352575030115476774174121510233378448785412),(1747,963870937585008791),(1748,130305551278274),(1749,1720444884026613847),(1750,995399983804268701),(1751,9298244510966770606236),(1752,13691756731),(1753,544997684500004920),(1754,23891640325),(1755,132505916743840),(1756,102816619503766),(1757,129208120172722),(1758,9298239977124264730678),(1759,17114652847),(1760,17114579103),(1761,8671014676765800259753),(1762,1062978718837366954),(1763,132506051117257),(1765,14094370921041806483550),(1767,1878060973500547109),(1768,9408924967710366326935),(1769,112162871140533),(1770,70124486763725866201800840),(1771,1062978718233223331),(1772,1630365194897940554),(1773,102816619552937),(1774,1085498367919587497),(1775,8670960626971926872218),(1776,107605761446326966176481300),(1777,57430913249739798144680103),(1778,4685914397519326462002),(1779,125731495252644226545369113),(1780,242662544862056434120058617881),(1781,1071985917353828522),(1782,842274297670394025),(1783,124808261599429),(1784,72846340749790159054356616),(1785,195721459228708),(1786,968387181864665239),(1787,132506050961580),(1788,1135024762163634201),(1789,1657386792527847503),(1790,1040435979809603753),(1791,1720444884227645487),(1792,72846340749794557503545480),(1793,579387977797812130688010534940),(1794,13959954525),(1795,124258908332213),(1796,138554573168797),(1797,126457461932231),(1798,9372081028507381432372),(1799,14315182367881767813124),(1800,17114579131),(1801,107214464581781),(1802,9372081028507381448758),(1803,229255422951492),(1804,1085496718316462281),(1805,1720571878760570927),(1806,8486484176281428344927),(1807,1148518522240180390),(1808,195720317820963),(1809,11437233557519181594646),(1810,120960373563587),(1811,17114710203),(1812,1080990362929963032),(1813,8781713157805590405283),(1814,9372081028507381710934),(1815,8818534573513014378653),(1816,1711436585125765173),(1817,878304192523108507),(1818,98966986522773),(1819,15168364722),(1820,11437553315291949621286),(1821,1148518522441580710),(1822,11437247068867953737750),(1823,16980345019),(1824,132507192058014),(1825,112161730027669),(1826,139102583078998),(1828,131405465313438),(1829,140200350449823),(1830,115457101728133599696740407),(1831,1144016572014116915),(1832,918837140133249183),(1833,119857237680279),(1834,17114685623),(1835,130304208838818),(1836,195720318345284),(1837,7527100343922078220436),(1838,102265051635863),(1839,1080966173539803194),(1840,8892402629997193978057),(1841,120960373579971),(1842,13355938164705535516714),(1843,886435798184887008475155849256),(1844,1144052859925217304),(1845,115465033918148490453106719),(1847,8892402629446901039265),(1849,14899970207),(1850,1657439569421647980),(1851,1914091971287842864),(1852,1139543212849725672),(1853,1148531167496405044),(1855,140203907539151),(1856,963880283500650548),(1857,88255385108873683681992741),(1858,100067638714425),(1859,8634112153374935605300),(1860,122060220784841),(1861,14430101705),(1862,999917328870793417),(1863,628946084140271246017618886854),(1864,1040453574143393999),(1865,117659958583350),(1866,119860459299015),(1867,2039977),(1868,860289794953273506),(1869,117659824365620),(1870,71335294344902343740719266),(1872,210563859537958),(1873,1810604),(1874,140203706007726),(1875,8892402629447102455981),(1876,100066162565269),(1877,999917326991343765),(1878,9335124487216131694765),(1880,968389930576494743),(1882,1071984270166909123),(1883,77076621914775524683792534),(1884,571996610391582624346675658916),(1885,103915929772194),(1886,1085494517682479270),(1887,107605761603952953134563373),(1888,1044962122311000235),(1889,3984938117768413618217),(1890,4686017964915714072617),(1891,8560329699924802691240),(1892,17114734755),(1893,842274297670418598),(1894,1058459173606678686),(1895,963836846482595893),(1896,8781690628810659405990),(1897,32644945142702160099057705),(1898,855784546662473897),(1899,1044949476249747624),(1900,107898658781167084682641433),(1901,1040432131384615062),(1902,15168061602),(1903,8523364145386782736542),(1904,1040435979809628329),(1905,140203907670175),(1906,1076489519061786775),(1907,1076489519061254295),(1908,1040449724778799287),(1909,113262516953269),(1910,131406606360739),(1911,8671010170415783207082),(1912,846777347407757460),(1913,574474002033256276653447127206),(1914,1040456322922389687),(1915,8892371099299022782633),(1916,14094467244),(1917,1040432131183288470),(1918,8781690634858913095846),(1919,127008827957397),(1920,6789190041979778793608),(1921,14905428604010761609250),(1923,963870380714803225),(1924,1697919189106729001),(1925,860287595661549730),(1926,7674777890300112691336),(1927,117659958976566),(1928,1135043461243666541),(1929,76168968220261088685293666),(1931,13758931104),(1932,1135019818724311220),(1934,13825990839),(1935,28110846084789156983209988),(1936,1071985917487825005),(1937,8523323606392395554974),(1938,1148550411970019503),(1940,13135162773048992120900),(1941,69823804956933137469309123),(1942,1004417628620947632),(1943,1630372891680661578),(1944,127007687327907),(1945,824258248886730900),(1946,127007687401635),(1947,139652339662974),(1948,5152326320066331323638861588832314),(1949,121509659377820),(1950,8855274923878597517424),(1951,114854815871939288167710774),(1952,114855996481574404088496218),(1953,7527086826525925015688),(1954,108208011521562439939194918),(1955,1148536116574019782),(1957,846777347407757476),(1958,112162468438180),(1959,139104060408012),(1960,1612349146919657510),(1961,102265185853589),(1962,918834941445562517),(1963,120959433384009),(1964,9372081032906099441784),(1965,76775940211555689762717816),(1966,1062978719843868847),(1967,138554573144173),(1969,1144024264971591767),(1970,8523413693780588945577),(1971,846776247694688277),(1972,6936804533563976687785),(1973,13154746516),(1974,138552828035196),(1975,1135024767264325753),(1976,122607761547413),(1977,1148518522240229545),(1979,1711499815500619836),(1980,120960239263929),(1981,136903963312319),(1982,122059750891705),(1983,14967038126),(1985,120956212158550),(1986,584364524697841972512619298978),(1987,14765744276),(1988,117660227412026),(1989,9298212981914779746415),(1992,112713432350856),(1993,1085478024404041864),(1994,122059750891709),(2000,777501304935034428973220593690),(2001,918833841732616340),(2002,76171181910645516604006524),(2003,76776087785508279439130748),(2004,886441239089080152942978261116),(2007,139646433435735),(2008,139652339056761),(2010,8670987643621016510623),(2011,93701049143017298549768254),(2016,8707921672961711890605),(2017,8707723493685574607012),(2019,1121499673456427156),(2021,13577366650333441122352),(2023,963880279540703287),(2025,14094393464882962882654),(2028,9297996782744386895935),(2029,115460902113240587350884446),(2031,100063678767157),(2034,886420080894709274208111444020),(2035,594280738807035956259828752434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e418582a51bd1 0x26e476989a48ebf 0x278c4c789dd0482 0x27f2120c9e513be) (w 0x1fa4b6c9ff0d46 0x1caa5abc5f10be6 0x360428f45eb8bd6 0x2fb4561851e96c7)) (q (w 0x1fc3dc4ac38a06 0x1ee639085f30be2 0x21625dbc07f05cd 0x328479c47918f22) (w 0xcbc4cf8c2f14aa 0x2f844c3830b0e5e 0x26d454889c90e56 0x285c2f08a1d0cd6))) (q (q (w 0x2c145dc86951446 0xeec1dc801494ab 0x134424043bb86aa 0x3ce2268c6610cca) (w 0x288c6098a23058e 0x28746508a0f133e 0x29546c48a911392 0x6a317c72b0c5e)) (q (w 0x2c144da415d82ba 0x5b4728462f8c5e 0x18443178f3694ab 0x2c34305462f8c5e) (w 0xad460182c48c17 0x304e10187249807 0x167c617c05d1405 0x1342628ce2d1c3a)))) (q (q (q (w 0x273a638c01f0bee 0x31d64c989a902f6 0x1bd263cccfb0a31 0xad47a54a9d953a) (w 0x2a3c0b180ea98ff 0xd8c19f4c8b8eee 0x333e31380409977 0x8dc5f28c050add)) (q (w 0x33b66c28014980b 0x1fa127c24f0029 0x384c28f4cfb9812 0x2f5269ec4111a73) (w 0x15dc5ed4d418ae6 0x636107818c9ae3 0xd942828d4d0e79 0x17ec7184d4d958a))) (q (q (w 0x253c5758bec9aeb 0x29fc6ba883709f2 0x35344a98b03054e 0xc6449b4aeb958a) (w 0x38c2575caeb1a9b 0x35f43ad4d758cd2 0xcfa6c0c0890dd6 0x353416a4dc98fa2)) (q (w 0xd941538aeb0182 0xc2c49b4aeb9606 0x25aa6a6ca911286 0x2b146a74dcd80ba) (w 0x21e270ec95f1bd3 0x38746a68a7f0022 0x21e657589631606 0x1502575c01912d5))))) (q (q (q (q (w 0xc2c4b74d4d8c82 0x38761638c5f1316 0x32ac2ba86810e81 0x17a459e823102ea) (w 0x26544c98c0b0732 0x1fdc562898b1206 0x387453f8a9310f2 0x23ec5818365054e)) (q (w 0x387416a80c110c6 0xd941538a910022 0xcea549cb0d1606 0x2a4e549872f065e) (w 0x38c433b80111439 0x645498ac50c5e 0x8245e7833c9527 0x5d468c4e478cc6))) (q (q (w 0x402736c55719b2 0x2cf445e820d01fe 0x23bc49588790fee 0xc644bf41019526) (w 0x241245eca13041b 0x2cb47528f2509e6 0x39c654986c3012e 0x33a43138ee31199)) (q (w 0x15dc0cc87871cda 0x1d0453f89970aea 0x248c47388bd1102 0x39c4509854113fa) (w 0x2c0c5628365054e 0xc454988790fee 0x24ac4778a36917b 0x239e764811e919b)))) (q (q (q (w 0x28de1ee8f1906f5 0x29fe5628d4d1c61 0x38c43348d4d1179 0x132c2eb48bd958a) (w 0x22f46be8f7699d3 0x3dda6a6c365158a 0x22f61b28ac5117a 0x16bc04486d90029)) (q (w 0x16ba36ccd4d117a 0x39b46e746d38da6 0x1cf471887f7054e 0x1a45ecac506ca) (w 0x1dcc3c587a50fa6 0x21e43fb82a71056 0x4ac7188497004e 0xb6456283650e7a))) (q (q (w 0x15043208b0306ca 0x1e1538ac51c62 0x30c4958d7b16d5 0x21e441b80070632) (w 0x125c0138b1d1526 0x2b1439e812b1c62 0x2c0c153836505b2 0x1e944158772800f)) (q (w 0x1cf4718849710f2 0x3223d2cac506ca 0x1c05187a501ee 0x1cf40958027163a) (w 0xa9c1b282d9158a 0x13470040079606 0x28dc0b6861f002a 0x28e14f8f1d07c6)))))) (q (q (q (q (q (w 0x19a438586c50a81 0x3262758ac51c62 0x19a40208c530a81 0x240c3138cd08083) (w 0x32cc1cd85fb101a 0x348442e839d0476 0x310c3948d1d1126 0x21e458182a70632)) (q (w 0x1cf424b80291526 0x2b14718823f06ca 0x22f43c340f7800e 0x23fc4bd839b8aee) (w 0x125c11f804101ee 0x2b141b28e310e7a 0x1c0148a9310f2 0xa7c4cd47a5895e))) (q (q (w 0x284c37581970e22 0x28042bb8cb30202 0x19a424b823f0082 0x2b141b28e310e7a) (w 0x214003802910f2 0x1e94549892b095e 0x61a020c4eb0192 0x65c0034085999e)) (q (w 0xcfc2bb8b808193 0x336465587d10f0e 0x17a42ef8837170a 0x279c50581990322) (w 0x3244cd86330c4e 0xa9c49580851402 0x1fdc5628afb06ca 0x1c0148a9310f2)))) (q (q (q (w 0x1e1c03a88bc810b 0xc6462180f71a3a 0xa443c8b03054e 0x8fc1b2873d092e) (w 0x1d60038ac51c62 0x125c01488790735 0x38c411f83650e7a 0x25ea064c007158a)) (q (w 0x23fc4b780c9199e 0x2144408a9300ea 0x2c0c44040759606 0x1453f833e810b) (w 0x1fdc68e80c90aae 0x20dc11f878b0fa6 0x1cf471884970bf6 0x1c0148ac506ca))) (q (q (w 0x166a002c2a710f2 0xb1c1838fdf0146 0x3dc697800481ef 0x1cd4198873d010a) (w 0x1045818ac506ca 0x13fc083408580ea 0x17ec3d7876d106e 0x1a0401487730f0e)) (q (w 0x1341008e49028a 0x62c3348ddd0c3e 0x3de4cd829f1256 0x3042ba8f871401) (w 0x8c407b87410ae6 0x302c1cc8b3d02ea 0x2a5c16a87f7138a 0x21458189831886))))) (q (q (q (q (w 0x2a4c003804100ea 0x2b141b282a710f2 0x155c2f188368203 0x4043c38d1d0eda) (w 0x5d411880f70e82 0x27146058399167a 0xa443c87f7158a 0x24ac03a8041000e)) (q (w 0xd941538a971886 0x21454989831606 0x28e19180a281ef 0x28c4e2830b01ed) (w 0x1cd416383311336 0x2144c180750082 0x10600381971526 0xa9c18c8c431a39))) (q (q (w 0x8fc01488791606 0xd9439e8497000e 0x26040648ac51c62 0x2a4c0208a19124e) (w 0x33fc30d40079bd2 0x1cf432b8d2e8083 0x28845818ac506ca 0x1d636c80071526)) (q (w 0x21630f81411b6d 0x2582002c0750009 0x2bc203ac62f1b22 0x1b2051c06d1d46) (w 0x36c41ad40c98532 0x46c390865d08ee 0x212207bc5f50bee 0x1b9400a41018652)))) (q (q (q (w 0x1c4207bc47d01ee 0x5b42e781078dd6 0x2c6c2608420830f 0x16a118cd6d0366) (w 0xad4778423f858a 0x108603f851c8737 0x966290840504b1 0x4765118f8b0239)) (q (w 0x24da2abccaf050d 0x3dc43bb45e98a92 0x24dc2a5894b151e 0x18be17785e9129e) (w 0x188429d8ee50a7d 0x147a372c5ef0862 0x253c2a2894b0822 0x1b9639182c50dca))) (q (q (w 0x24dc3d2c5490301 0x6bc31786e5149e 0x24404685c103e2 0x152c49b462f83c6) (w 0x1894440c94b0dcb 0x25860748ee6917b 0x17bc21686211506 0x29fe2f4894e946f)) (q (w 0x250c45e863f146e 0x2b3c0f8862f035e 0x23439387291126 0x2fea317c1e30122) (w 0x19a43308745048e 0x24c6c686f50d3e 0x19144b387e70122 0x17bc2e087c710ee))))))) (q (q (q (q (q (q (w 0x18bc4b1862312be 0x18bc4b18b0503c6 0x24da322cb390c5f 0x19144b188bd8636) (w 0x1dec5cd462f8c5e 0x1dee4b183170c8b 0x33f251bc1af05a1 0xb42549c7291532)) (q (w 0x2340f64a978c5e 0x50a54cc1970122 0x13843308c4d0226 0x1f1443c894706b6) (w 0x17bc54b81af1532 0x1b0449f8d8912ce 0x143e241438c5e 0x6bc1018a99128e))) (q (q (w 0x20bc16884e107fa 0x13863178d8912ce 0x21e44a383771499 0x28dc54c4a978f8a) (w 0x17bc2708143152e 0x24fc6c489670c5e 0x19a444141438d82 0x2a643e28ac50e76)) (q (w 0x259c1af82d1035e 0x60c0ed862f1b12 0x78c1688ec11a0a 0x24fc123862f0bde) (w 0x313c72942478286 0x1bf41928ad509c3 0xe9c44d8cb112c6 0xaf456788930bde)))) (q (q (q (w 0x2a643e28879128e 0x259c31782d1035e 0x3b040c181db1b12 0x18bc2f781e305a2) (w 0x50e1238143127e 0x2db20c1ca9d0e51 0x6bc4a184d51e3a 0x7b44a383070612)) (q (w 0x21d43e388791736 0x17bc048808d10ee 0x259c49f81970c5e 0x257c33b86f51b12) (w 0x259c04880930286 0x3ed434641439b12 0x142421685030eee 0x258c53f81ed8bde))) (q (q (w 0x50c44289631102 0x2b145bf41438c5e 0x1bc7018729111a 0x1cc0298071009e) (w 0xe24175424780a2 0x91e0a1824712ce 0x3e442db8f4d1d51 0x78c0258777151e)) (q (w 0x253c372894b085a 0x91e45e82470bd2 0x24c1c4c66b0de1 0x380c37485eb0122) (w 0x14c038804f00de 0x258a26ac05100e6 0x91e123862f960a 0x21da346c315126d))))) (q (q (q (q (w 0x17ac37886e58f32 0x2440498b0d12be 0x1bc0a18e030ce2 0x1cc0298071009e) (w 0x1bc6123893f00a2 0x1bc70186e509a9 0x1cc0298071009e 0x50c123893f00a2)) (q (w 0x1bc44b38ac712be 0x2e6c589877e89ab 0x13543bd46e592be 0x60a123c247127e) (w 0x60e04880930cda 0x17ac3358b8f0ddd 0x24c398862312be 0x1784123818b0122))) (q (q (w 0x13c03781431c06 0x144039805300e2 0x257c2f5838889ab 0x21dc6f98967158e) (w 0x33f43e287c715f6 0x1bc70180910126 0x1cc0298071009e 0x91c0c584d500a2)) (q (w 0x22f454943898286 0xe244b182470316 0x24fc15a8942848f 0x24fc31783170622) (w 0x252a188c2470d1a 0x1f844a543899806 0xaee3908c030576 0xaec312854b1295)))) (q (q (q (w 0x24dc4b1824703c6 0x389431f42bb960a 0x78c2a583890b22 0x24dc12382c50e46) (w 0x91e15d8b0512c6 0x257c123818312cd 0x380c58289630576 0x1c4027806f0286)) (q (w 0xc44028807300a6 0x380c58686e4848f 0x1c4027806f0286 0xc44028807300a6) (w 0x24fc3bd8247127e 0x151c49b4143848e 0x91c546894e848f 0x29f452182f701aa))) (q (q (w 0x2344a581f10f86 0x24fc15283090122 0x334454889430372 0x1cc02780530286) (w 0x2bdc037807100a2 0x2341848814848f 0x14c0a18cd10122 0x1c40288073009e)) (q (w 0x2c1412342bb80de 0x7c40dc8942848f 0x334400c8dcc8623 0x1cc02780530286) (w 0x257c037807100a2 0x25241904247848e 0x251c3348c2c8643 0xc8449f833b1792)))))) (q (q (q (q (q (w 0x2c645de81af1286 0x2ed442881e30bbe 0x36344398aa110ee 0x259c563895f0d4a) (w 0x14c0a18cd1048e 0x1c40288073009e 0x1dec123caeb00de 0xc42190cd9f127e)) (q (w 0x256c4498e55159e 0x24404681830e52 0x13c029814319a2 0x1bc038805100e6) (w 0x258c45e824712c6 0xc844b3896b048e 0xc146e88e108307 0x250c0d783bd057a))) (q (q (w 0x358c15d81f1128e 0x258c048808d062e 0x60c4af896b048e 0x38ea0c1c893159e) (w 0x6e44a182bb856a 0x24404681f1035e 0x13c029814319a2 0x1bc038805100e6)) (q (w 0x24fc4498acf12d6 0x91c4b188bd0306 0x60c45e87288307 0x1d320c1c24712c6) (w 0x3a2454088ed02aa 0x253c2798ab30b6a 0x258c2a585491296 0xc46563895e82ab)))) (q (q (q (w 0x60e0c1832112cd 0xc86123864512c5 0xc861908515127d 0x1a941c4ccd71b19) (w 0x3344123896312be 0x1cc02780530286 0x60c037807100a2 0x135615e8eca8307)) (q (w 0x35407c80c1078d 0x24fc15a82fd0602 0x23c26a89471ac6 0x22543d48a930316) (w 0x7c40dc8943035e 0x259c3948893159e 0x91c4b181830642 0x50c6688091011a))) (q (q (w 0x144039804f00a6 0x23e49b806f00e2 0x78c047831d0b81 0x2b3c0f881b91286) (w 0x91c4b187291126 0x50c6688091011a 0x144039804f00a6 0x258c45e806f00e2)) (q (w 0x10441c9408d848e 0x3b5449f408f819e 0x16cc18c874d1e3a 0x109459f853b126e) (w 0x1c9c046893b0a1a 0x2bca07cc5e9129e 0xc6449f823f0302 0x24dc2f4808d1276))))) (q (q (q (q (w 0xc4c49b40f981f2 0x3e644080f91286 0xd7c37585410e75 0xe5454a83dd02da) (w 0x222c5628aa10ea6 0x3b520a1c29f111a 0x2cfc74580151e3a 0x15244a5894f0302)) (q (w 0x23449d89370a96 0x1ca433b8a9c8307 0x91e07c80910126 0xc8c0d585f11ded) (w 0x256c2f78c3e8643 0x1bd4656869f0cd2 0x222c42d8aa11b1a 0xc844af87291126))) (q (q (w 0x24ec048809303a2 0xe540c180f9011a 0xc861d9896b1e3a 0x16b44a784f912a5) (w 0x328c4b389650b66 0x257c59d84eb000a 0xc8466885df154a 0xecc78e894712d6)) (q (w 0x24fc07c8395074e 0x1c4039804f0306 0xc86028805300de 0x3a40e68d7f1a95) (w 0x24ec17f82fd034a 0xc8c1908a7f011a 0x34f2190c08d1276 0x252c20883c79242)))) (q (q (q (w 0x1c8c06789370a96 0x1ca20c1c3210306 0x43c036432181f2 0x145634f8c348a1b) (w 0x3e41cc8aa50621 0xf82188c1831286 0xa7c57c8b551902 0x1bd44af45c18c66)) (q (w 0xc84449885b0b82 0xc444b587470cd2 0x23449d80910126 0x25ac723895a8623) (w 0x19a434f86a50d42 0x1fdc42d86f51b1a 0x24c394888d1126 0x250c15680f90122))) (q (q (w 0x2c9c27745c18306 0x17044af8633053e 0xe34046893b14c2 0xc46188835f1556) (w 0x1a7c3618a3d12d5 0x29ec33480f31bba 0x24fc19481ff0316 0x222c57d80051542)) (q (w 0xa7c0c18943111a 0x18cc190808d1276 0xc444b3824712be 0x1d42079c08d1276) (w 0x19a44b5873911c2 0x187c27981550d3e 0x222c5628aa1186a 0x24ec49b8727111a)))))))) (q (q (q (q (q (q (q (w 0x55607c8729011a 0x5544b383790d0d 0x3cc4a3808d1276 0x1a94713896a82ab) (w 0x224c42d86f30d3e 0x251c0aa895f0e52 0x3e4048809301e6 0x392c0a085d681e7)) (q (w 0xa7c367801502da 0x2fd414a8c350c3e 0x253a0aac63309e6 0x24dc2a485d90b6e) (w 0x29fa123c4f302da 0x255c1238e411da2 0x91e046893b01e6 0x380c449866b1ced))) (q (q (w 0x14430d85ef0e52 0x1bc029804f0126 0x3e4048807300e2 0x24ec07989570c5a) (w 0x3e41c440f3811a 0x91c4af80f30d3e 0x163c1c540f39102 0xc460028d02848f)) (q (w 0x1742190c4eb0029 0x1cea1c4c4eb18b2 0x222c5628aa112a2 0x36244b3438d911a) (w 0x1bd4335867712b6 0x224c42d80910126 0xc82048c0f90e52 0x1b40b787131ca2)))) (q (q (q (w 0x17bc07981cf1d4e 0x189c14f8b450d82 0x2b22049c08d1276 0x38e464a896b072a) (w 0x250c07c8093128e 0x24e07981af0306 0x24a277c93d12d5 0x3e4394888b1486)) (q (w 0x1482049c09112be 0x199c1fc8e431b5a 0x80c3448c4d0d16 0xd5440487210e46) (w 0x204c048895f06b2 0x334454f869f0306 0x3e407981af0126 0x1bc0388073009e))) (q (q (w 0x14622e0c05100a6 0x15cc33180f719e6 0x29345ed86890e3e 0x17041af8db106ee) (w 0x21c409809112be 0x60c34b81e10106 0x24c6688a9f0d3e 0x13c07c80f3035e)) (q (w 0x14c037807100e6 0xde462d40f780a2 0x170407b89668b83 0x246207bc09112be) (w 0xddc49f8a570262 0x9e41798c87054a 0x23449d80f7072a 0x1ca44458a431286))))) (q (q (q (q (w 0x60c409809112be 0x24c6688a9f0d3e 0x13c07c80f3035e 0x14c037807100e6) (w 0x2f3c4b540f780a2 0x3dc4a38e39192a 0x24c6688a9f0d3e 0x3cc0d781831286)) (q (w 0x13c394888b1486 0x14c037807100e6 0x253a049c0f900a2 0x356406a84f91566) (w 0x38e417b883712d6 0x250c07c8947055a 0x178407981af0306 0x1c4039804f1c06))) (q (q (w 0x3de028805300de 0x2444af809309de 0x1ca4446888b1486 0x5b4190413181f2) (w 0xa7c277c3e10e26 0x24ec31380f3039e 0x17065bd835f011a 0x11842a8845312a5)) (q (w 0x1d445368ca50b3a 0x170434f86cb1c82 0x2a844328ac516e6 0x290c048895f01ee) (w 0x72c0e7888d1116 0x380c0988b8712ae 0x1ca4449885d0126 0x1bc0388073009e)))) (q (q (q (w 0x6bc07c805100a6 0x22c079808d1276 0x150a045c09112be 0x24da048c50f0ca2) (w 0x24fc048894f01ba 0x1d5415280d50b3a 0x22c1ca82f305f2 0x3dc55081831286)) (q (w 0x73c446888b1486 0x4c45c389570396 0x224c42e80931c06 0x1c4039804f0e52) (w 0x3e4028805300de 0x3cc046893b035e 0x13c74b8962809f 0x27fa027c08d1276))) (q (q (w 0x11d40364051958e 0x89c10f81150216 0x1be2a488fe80a7 0x240c69a831511fd) (w 0x167c00c807480e3 0x1ecc01c84f90a66 0xf401d8b1b10be 0x246a039c06f1256)) (q (w 0x216457d80730c9e 0xec01e85df1636 0x1bc49540738e56 0x167c499407380e6) (w 0xec01e8ade8117 0x2462a588fe811b 0x542878c1701cd 0xbfc76a81a501d2)))))) (q (q (q (q (q (w 0xc7c15a8073122e 0x244c7458eea8127 0x24c03989170a96 0x241c18c808c80e7) (w 0x2b7a039c8ff00e6 0x23fc03989030636 0x232039c03b007a 0x1cc48588ff0626)) (q (w 0x2362e2888680e7 0x3c2039c0731255 0x7bc156818b16ce 0xdc01c830f05ee) (w 0x23fc3f9877d0076 0x2c2c485409380e6 0x203443089030126 0x241c1968073120e))) (q (q (w 0xc9c4a0409380e6 0x1fcc039872f060e 0x1c4049880d10c2 0x2034430877d0126) (w 0x328430840718bbe 0x24e038891f00e7 0x24c48b854711fd 0x24c65089128127)) (q (w 0x28ea049c071123e 0x3ce216862d1456 0x3d945148b9f1881 0x3de216862d0646) (w 0x24aa07cc071123e 0x24aa098c0930a92 0x2f2a0c1c0930f4a 0x34d43e285490302)))) (q (q (q (w 0x24ac18d82a7032e 0x2b2c48343278126 0x248c2f088ff064e 0x164471f890f1b12) (w 0x247c0218450864f 0xc9c481859100e2 0x20dc3fc8c68865b 0xbdc3f6845195f6)) (q (w 0x24ac01d8039061a 0x1142229c5e10126 0x2aac3a444518bc2 0x14ca23ac5910952) (w 0x13dc0c08e1f0116 0xe401e85190726 0x247c0e880931256 0x1144419847500e2))) (q (q (w 0x362449184531216 0xc9c481800f1236 0x243c1968907054e 0x1d1433485911c7e) (w 0x23b400a400f8b22 0x24c048892a8073 0x23144a0403d9226 0x222c0028a43121e)) (q (w 0x1c448f8729111a 0x24c495800f125e 0x24c394892a8117 0xc9e23985d88123) (w 0x30d4720816d010a 0x1c448f829f09e6 0x32d44914085807a 0x247c21681ed16a2))))) (q (q (q (q (w 0xf4007892f00e2 0x7b42a4891683db 0x22c48388ff0306 0x18b404289270cee) (w 0x24c4958071123e 0x244446800f125e 0x13d4175400f807a 0x16dc6808f4d1d52)) (q (w 0x10b454787771f22 0x247c0258131122e 0x34d4483803d00e2 0xdc01d81ef0316) (w 0x240c0488893159e 0x242a007c8ff001e 0xc6c189890301f2 0xf4049892b11fe))) (q (q (w 0x1bc48b400f801e 0x3e049892b001e 0xcf41a181251a3d 0xd0c1198d0e806f) (w 0x2943e988371816 0x130c0708077014e 0xe6465e8d8f113e 0x1fdc1568a3d18ca)) (q (w 0xe201dc04f001e 0x17bc5a740399cfe 0x133c24f403d8c5a 0x18cc22b406f8cce) (w 0x2167ed8a0e80e3 0x2fb2045c45513ad 0x2f7c28e40919d46 0x58417e40939d46)))) (q (q (q (w 0x127463840a58602 0x1e45ea40e19bae 0x3e61b9861480f3 0x1e4a092c4d70b91) (w 0x1744cc4131976a 0x13c51c4161932a 0x7b602787828307 0x1e1a0f7c04f1495)) (q (w 0x13c02c4233809e 0xc06027878a80b3 0x1da196c04f0ee5 0x1e2203bc00f009e) (w 0x1dd219ec00f009e 0x1e3a228c00f009e 0x1de2229c04f001e 0x28d222ac00f009e))) (q (q (w 0x1d9222bc00f009e 0x3c3b64473801e 0x3c0278cc288eb 0x13c0078b6e893f) (w 0x14ce00787688987 0x1dc2006c00f0019 0x13c68e4543801e 0x13c0078cb28aa3)) (q (w 0x3c0278d268b83 0x17a6007876a8b8b 0x2d621c8c04f0721 0x3c5724615809e) (w 0x19160078cd88c5f 0x193e007804f1935 0x12f6007804f0979 0x3f6027800f01f9))))))) (q (q (q (q (q (q (w 0x154e027800f0aa5 0x32aa328c00f1af5 0x2dc2343c00f009e 0x16a2346c04f001e) (w 0x170a2d4c04f001e 0x13c21f45c3801e 0x1b0e0278cd4887f 0x2e0a365c04f1865)) (q (w 0x13c3c246cf801e 0x51e02781468dcb 0xfb6027800f07d9 0x383a377c04f1289) (w 0x13c41346f1809e 0x13c52346fd801e 0x3c6d24731801e 0x13c5844745809e))) (q (q (w 0x3c01f4747801e 0x13c0078408807f 0x13c007884a8813 0x3c027802e8e93) (w 0xbe0278f1e801f 0xbe2027c04f1199 0x27fa3a6c0dd061e 0x1d96716859f18a2)) (q (w 0x1da611980c308e9 0x7b23b5c45303d9 0x22c5d7476d88e6 0x1dce26285d28ee3) (w 0x283a1edc3db1425 0x1ce23baca21153e 0x4b42a847798a82 0x4023bec23d0ef7)))) (q (q (q (w 0x17ac1ed4783833e 0x1e1608d8c0487b7 0x1e1e4d28e311395 0x13d23c4ccaf0dd9) (w 0x2a8c51e416382c6 0x47c0e583608f17 0x1e3e412845686c3 0x85a3ccc5f11e55)) (q (w 0x1b5433342179f86 0xae479847a58bde 0x1ea641181ec8573 0x16ea3d9c78f08d9) (w 0x292253c4a71a8e 0x10dc41d40a5857e 0x16ee1878a50886f 0x1f0e22a87bf0381))) (q (q (w 0x1b2a032c2b700c9 0x3a843a947c79862 0x358421b8bec8fc3 0x1fe63558456886f) (w 0x208c108800b08d5 0xa0c25881ed0f9a 0x3f2c4aa848b06da 0x29c47978743187a)) (q (w 0x2bec53488a510ea 0x1dfc111884d10a6 0x3a5c4c988df0d46 0x2ee4501833100ea) (w 0x6bc19284d48447 0x27ec6628b87137a 0x213453e8075161a 0x264c11189ff17a6))))) (q (q (q (q (w 0x27f45dc8a031d2e 0x88c58289a88447 0xa0e3bd87388447 0x277c308854713d9) (w 0x1744fd8ca112f6 0x2ee450189ff00ea 0xe9c270889a901b 0x3e12270c32515aa)) (q (w 0x1ac14e821f18e2 0x13c452a8014902b 0x3be2413c71109d6 0x20dc54d84f7080a) (w 0x6e40f587c515f6 0xc2415281970bbe 0x3a5c4c984e1137a 0x27ea41dcb051352))) (q (q (w 0xa0441d884b961a 0x2c144068815104e 0x20ea42fce970446 0x5b44fd83e10502) (w 0x88c37586c10756 0x8944044873901a 0x2054439885f0752 0x2c1440682231d2e)) (q (w 0xb4616889fa90bf 0xf8414087051076 0xd2c3458e971bc6 0x88c42f8c4d02de) (w 0x212a41dc4e1101a 0x19a441d83951666 0x203427089bd10be 0x2c144d48e971326)))) (q (q (q (w 0x1bac0b6824689c3 0x20ee34484f10e22 0xfa37fc6ff0e65 0xb4c5df8b030d06) (w 0xc260cb82a50612 0xa5c0ee84d51379 0x321c31189fb0612 0x20ec1e986ff0536)) (q (w 0x1d474b89930dd2 0x26a41118bb91406 0xddc6d8835f160a 0xc544bd422389c2) (w 0x88c4ff86771906 0x26a40cb8bb91406 0xd7c74b8993160a 0x1ab4569422389c2))) (q (q (w 0x188e374880c89c3 0x26a44de83650611 0x2c345828a9113f6 0x3c403a8e971326) (w 0x14450189ff0446 0x2a9c5e942238c46 0x64111430991f6 0x1bfe0cb8aa88c47)) (q (w 0x8cc399c645106d 0x1176215845c901b 0x20ee3948a5b0c05 0x78440986c70cc1) (w 0x1b1e38f851c83c3 0x308237fc3170dfd 0xaa41558601001a 0x15244bf400d8e32)))))) (q (q (q (q (q (w 0x1c7e13f8db313e2 0x146408f8acb1c69 0x4f4129806d0952 0x744779484b8b22) (w 0x21ce191885f8a0e 0x394a2a1c5431e05 0x1f3c22b48778266 0x9ce13988a090f3)) (q (w 0x261421e86111bf1 0xcec4058b069103 0x14143f289b31f4e 0x1044202857d10c6) (w 0x22046ca8d910c6a 0x1caa405c0191446 0x18d440586950042 0x177c3c88bbc9017))) (q (q (w 0x22063088f6c8f23 0x26ca441c32f1832 0x2a4458289c70f22 0x2674506894d0a06) (w 0x1fea442c0191106 0x22144fb87590372 0x202c1118883133a 0x286c00c8a23141a)) (q (w 0x103620686008447 0x27dc650854713d1 0x88a3acc223130a 0x1caa111c75900e6) (w 0x182e21b860b094e 0x88e4408af70445 0x6d635681b51511 0x3cba3acc11506ad)))) (q (q (q (w 0x15665348baf0ab2 0x1db23fdcbb90445 0x202e23484650416 0x115a440c3690b81) (w 0x3ec44d48838f5a 0x221e60f897e910b 0x225600c8ca11c19 0x2286078833b00e9)) (q (w 0x22f642c88ad1721 0x223471c81b10075 0x23364458a431542 0xf7a470cd1b17f5) (w 0xc7427884eb1e3a 0x5b4444801491ff 0xa546fb85d9053a 0x1f72444c4f31e4a))) (q (q (w 0x152c4f0490380ee 0x164422857a920f 0xab4474800e8af7 0x273c1898d430732) (w 0x154c4d4484592f6 0x3d0a485c88d1bd2 0x2a2c0ab816f161e 0x13ac278819d1a02)) (q (w 0x244e6ae8358921f 0xefe73f8bf7077d 0x381a261c79f0985 0xad452749178bde) (w 0x247e20385fc9237 0x3c1a491cb570e49 0x32844b989b90c22 0x26e43058e92924f))))) (q (q (q (q (w 0x26fc39a8dbd15ee 0x2722493c7fb124e 0x2472493c9270032 0x55c720492b858a) (w 0xa7c1ee8a8b1bba 0x108608f8420925f 0x147420a80cd00d9 0x18c2499c11f0a32)) (q (w 0x38840e142c38586 0x388415782f2926f 0xce01984549277 0x1cea49fc3bf1409) (w 0x25ea4a0c5ff059e 0x188c50089438632 0x1843a249459352 0x1a7c0a149478bbe))) (q (q (w 0xd0408f88d68287 0xf741728f1d033e 0xd0615a805b053e 0xb8c4a4c11f0a39) (w 0x2b3421042e3833e 0xf2c0d2894b823e 0x23fc1c585d10682 0xd0615a805b0b1e)) (q (w 0xc4c18d89bd1326 0xc1c3118a0112f6 0x3a2c4ef494f928a 0x15242a581f513da) (w 0x253c4ff805d13f6 0x72415d8a0512f6 0x280402d858f1296 0x253e4a282b50c46)))) (q (q (q (w 0x253c4de831312f5 0x25ea4a7c6231402 0x28044a789930636 0x15244f6494f8c46) (w 0x25ec3118a0112a3 0x255e2a589de92a7 0x256e2818519082a 0x3404751897b12a6)) (q (w 0x257e3118a01070a 0x252c0bf895b0149 0x25ec18e86231402 0x152c500417f8b1e) (w 0x299c1ef495b8c46 0x27fc47f87111f26 0x104428c85730ece 0x1a64125895b13be))) (q (q (w 0x3d54036811f00fe 0xb944bd804b02fe 0x188c500895f0736 0xc7415a8c8f129e) (w 0x21141568d8e82ff 0x290c55086231402 0x1ca4500424b939e 0x16dc75446998c46)) (q (w 0x21163bb8a8f17da 0x2e8c1d08dfb0b51 0x257e4fe866d195a 0x15424b1cd9f1405) (w 0x4b44b2c23d103e 0x17846f98b7312cf 0x2b1457d88df187a 0x28044a78729111a))))))))) (q (q (q (q (q (q (q (q (w 0x259c39d496b8c46 0x2bec33b88df0ece 0x253c394888d158a 0x2b842ef86231402) (w 0x25ac4fe86d313f6 0x253c394888d15f6 0x259e3118a0112c6 0x36fc04486dd0029)) (q (w 0x17450246dd8b5e 0x5fa4b5c96312ce 0x28ae1ca8a299dc2 0x3b40358e990cc5) (w 0x3b6c02d83b108e2 0x5fc77081f50086 0xcc415a800f0a4a 0x1d4c4b6869f1b16))) (q (q (w 0x253c394888b1542 0x28044b589fb1456 0x259c50289630c46 0xbec6864a358dd2) (w 0x3c747748c611742 0x27b451485ef075e 0x1a7c4b68a350b4e 0x1ba451587530eaa)) (q (w 0x27ec394888b1542 0x259c502894f12d6 0xbee3118a0112c6 0xbee17d837d139d) (w 0x30742f7850f0e49 0x216c4f6895f056e 0xbec4de8dff1126 0x27ec394888b1542)))) (q (q (q (w 0x28044b1894f12d6 0xdcc4b38a050c46 0xdbc02b857886fb 0x2b145ea873b025a) (w 0x28044a78729111a 0x20fc33b82c70c46 0x169460084530ffa 0xbec4de8dff06fa)) (q (w 0x253c394888b1542 0x259c50286231402 0x92a1bec9cf12c6 0x253c394888b0662) (w 0x28044b18967140a 0x20fe17d89bd0c46 0x2a846ff8549001d 0x28044a787291116))) (q (q (w 0x8ac4f6495f8c46 0x26f44bd895f1802 0xea41d5801505f6 0xe543aa859d139e) (w 0x222c550883f06fa 0x253c4b589fb0e52 0x28044b38a0512c6 0x18ec4f6422b8c46)) (q (w 0x36e2f78c0101b6 0x209c17dc16f1899 0x264c14f8a8b06fb 0x1a7c06d89fb0372) (w 0x273c1b982f90ea6 0x21c0a7894f197a 0x27fc1d0875512f6 0x2dea06dc9630456))))) (q (q (q (q (w 0x1de46f9881f0efa 0x2b1457d88df13fa 0x28044a78729111a 0x89444b463b8c46) (w 0x18ec06d80150752 0xbe438c89cf035e 0x222c521889f197a 0x1a7c0a2894f0e52)) (q (w 0xe843aa814f0ea6 0x28044b1822b13fe 0x25444bd40db8c46 0x11c421484d8829f) (w 0x3314036801513fa 0x17644fd816f02da 0x13cc4a98f7f0866 0x253c394889310ba))) (q (q (w 0xa743118a0112c6 0x27fc14f8993052e 0x1a040f742f98456 0x28042a5897a8867) (w 0xbe44ef84d98c46 0x1cec2788bdc85f3 0x322231dc35f1a02 0x10fc4ef89930472)) (q (w 0x27ec24986250c4e 0x280446f8a7b0c06 0x2aa41fc12d0c46 0x11cc08480d71ece) (w 0x1c642f285e30f56 0xdbc40f87fd0e2e 0x20fc0c5823d087e 0x4b457d82c711be)))) (q (q (q (w 0x27ec66289fc8213 0x2f54084873a907f 0x2b3c38987110cd2 0xadc198897b1126) (w 0x2234562863b0496 0x1ca4445822b13fe 0x188c5008963129e 0x42427989568213)) (q (w 0x188c50082f912f6 0x36e06d822b13fe 0x32fc3758e41107d 0x16744ad89df09e6) (w 0x27fc06d869f0ea2 0x1ca4449885d0456 0x188c5008963129e 0x50e19481428213))) (q (q (w 0x50c4c9810912f5 0x8ac4ff894f0e52 0x36c3118a0112c6 0xa7c19483dc81b7) (w 0x280457480da8213 0x36e4b1894f0c46 0x258c06d817f1379 0x236462689fc82ff)) (q (w 0x2a2c4fd839502de 0x1c4c31d86270212 0x5fc14f81430e22 0x22344458ac51542) (w 0x36c4de88ff0e52 0x258c4a786231402 0x27b206dc22b13fe 0x5544ef84bf0a8a)))))) (q (q (q (q (q (w 0x8ac4ff80db140a 0x37ca0a1c6231402 0x27f43bc8b7b0efa 0x2bec5c28ac511be) (w 0x28044a78729111a 0x177c0a1817f8c46 0x28140aa89df12c6 0x50e11589ff01b6)) (q (w 0x28140a186dd13f5 0xa5c796414381b6 0x5468088ed076a 0x5fa17cc4eb09e2) (w 0x18944ef817f8bc2 0x27f436489630e26 0x281477182f90da6 0x18ee11589ff01b6))) (q (q (w 0xf442eb857300f1 0x18ec14b82951d4a 0x1b4c3648ee305f2 0x258c4a786231402) (w 0x8ac4ff80db140a 0xeb464a89ce80f3 0x3d444fe463b872a 0x1b263b08cc10d3e)) (q (w 0x18ec36485b5029d 0x224c445885d1486 0x1e44fd81b90e52 0xf0c4de81431326) (w 0x188c50080db140a 0x8ac4ff8963129e 0x36e1e885d880f3 0x1e44d48add1961)))) (q (q (q (w 0xa5450286231402 0xa7c4c980db0b3a 0x27f206dc26f072a 0x222c5508cad0fce) (w 0x27fc3118a010e52 0x53e2d78a048287 0x12443b541438286 0x234c15288011b1e)) (q (w 0x26f45028767144a 0x1bd41d383ad096e 0x2a845218f410dda 0x222c5628b0310b6) (w 0x19dc394888d1126 0x36c4ff81431406 0x280403c89a911be 0xf2414083950c46))) (q (q (w 0x19841218bfa81b7 0x280c4fd874b0bde 0x19a433b86a512da 0x224c42d86f50de6) (w 0x188c50089ff0e52 0x358c4e741438502 0x5473c83ab1406 0x13ac38487071326)) (q (w 0x1e44d48143053e 0xf2413786231402 0x1d6c50280db09b6 0x36244fe40db84de) (w 0x1ca44458aa1195a 0x188c50084eb13fe 0x186c22786208457 0x222c52182f3035e))))) (q (q (q (q (w 0x28044fe85ef0e52 0x1e44d482a50c46 0x90c35186e28487 0x90e3118a0109b6) (w 0x27ea137c3a90a25 0x1ba455282a10486 0x1d2a121c6231402 0x1421e4c595094a)) (q (w 0x347a028c3c90486 0x2b8c32a81231106 0x290c605889f1b16 0x223444587f71542) (w 0x13c44ff82190e52 0x273c028835f1556 0x3c744de82a504de 0x280403c89a90456))) (q (q (w 0x25c50283950c46 0xf2c2ca85da80a3 0x2ba465641239556 0x16543a58a4113fa) (w 0x8663118a0100d2 0x1d2c2eb816f1481 0x2d0c0e889bc8457 0x273c63a8e950c42)) (q (w 0x8ac5fd8ead1176 0x1d544fe859d0bde 0x1ba45508a43195a 0x1e455289fb0432) (w 0x2b9c10cc6231402 0xe5409186231402 0x48e0288097140a 0x8ae593816f0bb5)))) (q (q (q (w 0x48c4ff871111c2 0x3a028c0db00a2 0x19546228123924a 0xe9c4de82a5113e) (w 0x2a845218f410ea6 0x1ca4446888b158a 0x1e44d487110cd2 0x14450180db072a)) (q (w 0x188c5008097140a 0x227c091865481b7 0xe9c35689bd054a 0x2a8452189cf0ea6) (w 0x26a446f888b1216 0x2804501839500f2 0x36c4ff86990c46 0x36e04b8051140a))) (q (q (w 0x131427185ef11f9 0x273c3a9826f12da 0x1a64445890b1542 0x237c3748aa513f6) (w 0x144501839500f2 0x188c5008097140a 0x1514007412381b6 0x1fb445688d31b1e)) (q (w 0x26f44e78bef000a 0x13cc78e826f13be 0x36c09189ff09d6 0x25c50280511406) (w 0x1e44d486231402 0x1e44d48943072a 0x255a007c6231402 0x1463118a0109da))))))) (q (q (q (q (q (q (w 0x32a41ee816f0191 0xc8c02880979556 0x1b2064c97b001e 0xf844fe816f0b32) (w 0x2bec1e481430efe 0x31d44468379057a 0x264c1fa8a050e52 0x26a44bd83190192)) (q (w 0x3c3118a0100f2 0x2aaa064c4db0dd2 0xc340a1897b00a2 0x280403c89a9137a) (w 0x1ba426d80c90c46 0x27f44b686e280a3 0x173c036874b0d1e 0x1ba41e483e102de))) (q (q (w 0x36e3118a0109b6 0x13b42508f5713bd 0x14406d8aab0b2a 0x2804186800f140a) (w 0x26a406489bd0c46 0x1a62028c5af00f2 0x389c4e740c9929e 0x26a4064888d0db2)) (q (w 0x36e0288a0300f2 0x36c5028051185d 0x3c0a183e08247 0x28144a784db0dd2) (w 0x2234562873b06be 0x50e0288a0301b6 0x1314240801d06b1 0x90e03688bb043e)))) (q (q (q (w 0x90c27184a519d9 0xd7c0a1816f02da 0x3c2f786770e76 0x242c4e7888d158a) (w 0x144501807911be 0x48c4fd80db140a 0x27f44b68bf88247 0x1ba4449885b0246)) (q (w 0x36c5028a0309b6 0x14450180c900a2 0x12ec3d4846a80a3 0x192432585ed0916) (w 0x7bc3178cde81b7 0x36c1308c550247 0x1d0c6568ba306da 0x216c5508a25187a))) (q (q (w 0x224c4458ac510ca 0x53c064896d111a 0x26a446f89fd0cda 0x28044a786e900f2) (w 0x1e2409140db8c46 0x237c3a8875318aa 0x48e3118a01129e 0x264a0a1c8df0ef5)) (q (w 0x355a0a7c8c5108e 0x234c03b87dd108e 0x50c248814f137a 0x1a9435586ad13f6) (w 0x26a439d87390246 0x2bec3118a0100f2 0x2d742864077958a 0x87c029801508e2))))) (q (q (q (q (w 0x19dc03b4053844a 0x216c5508a43139e 0x2234449888b1216 0x1de03c88df0192) (w 0x2b5a06dc93901b5 0x289403b414386da 0x3244468ac50286 0x1e44d480db140a)) (q (w 0x1dc6c48a0280ef 0x26f4125888a81b7 0x280418383230e52 0x31e444541438c46) (w 0x17846d98729080a 0x53e4fe86231402 0x280c00780970b2a 0x273c15380db00ee))) (q (q (w 0x25e0a180791352 0x25c5028b2d12a1 0x3c3118a0112f6 0x264c7848728812f) (w 0x280403c89a9012e 0x25e06d89fd0c46 0x25c0a1c0791289 0x29c413086fc812f)) (q (w 0x222c43282191bb2 0x2bfc0c88199111a 0x50c4278db30e52 0x28142f0866b12da) (w 0x25c19883790b5e 0x1dc50180db13fa 0x1e44d486e900a2 0x2c9a028c6231402)))) (q (q (q (w 0x1de470874b1086 0x39e47a7870907f5 0x1c1c61b409789e2 0x1de03b8097164e) (w 0x1a442eb83d70e21 0x1dc555859509e2 0x1c441eb85da80ef 0x2aac2ca84f10d22)) (q (w 0x1d2a06dc05113fe 0x1444ff88e10456 0x1c1c1f0421981b6 0x36c10c80970b9a) (w 0x3c02889ff00ee 0xf5c7028bda80ef 0x253c3118a010e22 0x1444ff80771406))) (q (q (w 0x20f44d4409786be 0x1dc501894f00f2 0x30d44ab897a81b7 0x188c50080db1326) (w 0x25c334805113fe 0x2234064409786be 0x13c46d889cf000a 0x27fc03c89a9012e)) (q (w 0x25e03b8a0300a2 0x26a43118cb11401 0x2ca475240db80f2 0xbec38842198ec2) (w 0xbf2115c2970696 0x234c64289bd0e42 0x1b40ee845708e2 0x398425781ef07b2)))))) (q (q (q (q (q (w 0x545b487110abe 0x5bc0b6897b189a 0x3c03c89a911be 0x27fc61a84f3129e) (w 0x280403b8a0300a2 0x2d418241dd8c46 0x226c029865f0bea 0x27ec0dc89bd057a)) (q (w 0x307438588090c4a 0xa0c63b4243835e 0xa040f582430cd2 0x20ac11581dd07c2) (w 0x86450288e5108e 0x2f4c4e789fd183a 0x145678aa11486 0x222c57d8ac51606))) (q (q (w 0x65c06d888d1126 0x237c2798c351326 0x253c00780791352 0x1444ff80771406) (w 0x211c3bd40db812e 0xf8414f899303bb 0x313439d873902de 0x20ac57d88df0cd2)) (q (w 0x3244468ac5012e 0x1444ff80771406 0x86603c89a9001e 0xd5c10183fd0c41) (w 0x17bc0d7865f00a6 0x264c31e819703d6 0x1c2c3888281053e 0x8ae4048c1d0c46)))) (q (q (q (w 0x26f413981b905a1 0x264c44d819703d6 0xa0414f87090216 0x13c4413801500da) (w 0x8ac112821f09d6 0x25c4a782191012 0x144e78893159e 0x27fc06d80c9111a)) (q (w 0x1dc501800f00a2 0x27f2007c0791352 0x36c4ef800f02fe 0x1d1a007c0771406) (w 0x236460f805182a2 0x1acc2f38061198a 0x25e1528d8e80ef 0x1a7c49f8b010ba1))) (q (q (w 0x264c18b84f3001e 0x26a426c89df0c3e 0x3263118a0100f2 0x36dc6e3816d0249) (w 0x144e780c91112 0x3c03c89a9111a 0x13644ef8ac71406 0x187c4c983170e52)) (q (w 0x1e44d484d913be 0x264a064c6231402 0x13644ef861f1962 0x188c50080791352) (w 0x1ce440a854081b7 0x144e78ea306ea 0x26a406d888d158a 0x13644ef861f00f2))))) (q (q (q (q (w 0x3242b98ac71406 0x188c5ea8a008193 0x36e4a780c90cd2 0x9f40b284d70029) (w 0x2aac2cb8e2e824b 0x1be437d8691164e 0x188c57f8a0082cb 0x594501894f0d3e)) (q (w 0xa520bfc00f0192 0x16740bf8a050da2 0x36c2b985d1001e 0x32437c81651406) (w 0xdb409140c9801e 0x216c5508a250e76 0x2234449888b158a 0x188c5008bd50e52))) (q (q (w 0x1a7c03c89a9129e 0x36e06489ff001e 0x2f9c4fe83951959 0x27fc2cb8bfb1482) (w 0x39d42eb41238192 0x222c42d8aa10246 0x27fc007869f1126 0x19a406d8a030192)) (q (w 0x96c48185568247 0x2e643768dfb02a2 0x27f43bf8ba3195a 0x216c550816f1482) (w 0x224c445812315f6 0x1a7c03c89a9111a 0x280c06489ff001e 0x1a62091c66901b6)))) (q (q (q (w 0x1e44d481231286 0x53a091c6231402 0xde44e782a71b12 0x25ec18c85910e96) (w 0x188c50080791352 0x48e09180c913fe 0x48c501867701b5 0x281206dc0c913fe)) (q (w 0x14d2091c0db0dba 0x1bb425986a90b02 0x1dfc3358db30c8e 0x224c42e885b10ca) (w 0x1ca44468afb1a2a 0x59627e8836829f 0xf0420f82a50306 0x2a144f689bd028a))) (q (q (w 0x53c4fe84bf1caa 0x21741608a9f163e 0x237c394888d1126 0x3c34f80791352) (w 0x48c4fd80db140a 0x3244ff86231402 0xc345a989bc8247 0x280406d8a050246)) (q (w 0x36e03c89a90c46 0x27f42f38143029d 0xa5436f86db13f6 0x188c50080791352) (w 0x3244ff800f0d3e 0xc6457f40c981b6 0x1a7c03c89a912f6 0x281400780db0b3a)))))))) (q (q (q (q (q (w 0x3e3118a010192 0xaf41dd887706b9 0x47c712842080f3 0x47c71289328193) (w 0x6a091cea301b7 0x30741ea815f0266 0x53e0a983e08287 0x171a01ccdc10071)) (q (w 0x69a01cc0391122 0xadc17582e70652 0x3b9c77e417f86e6 0x37f401180cf01d2) (w 0x17bc0e88c611e3a 0x8ae15584748433 0x90e28c84051cb1 0x7040bb800b1465))) (q (q (w 0xe4415581648383 0x92e2fb8e2a82cb 0xa0e23484650ed9 0x275a160c0751441) (w 0x17e476e42d181e2 0xbf61528de485f7 0x2f4a182cc4900d9 0x304445e43799752)) (q (w 0xf0615e8a4e8723 0xb0a1e4cdcb1fa5 0x1c8451342c38bee 0x36c410f812506b6) (w 0x11f42c285890ae2 0x34fc282826f1bbe 0x2cc3f243d18a0a 0x30241b98fc70936)))) (q (q (q (w 0x139421c40b3856e 0x1d7c71643d995ee 0x29dc1ec8e0d1cd2 0x13247518f7a87b3) (w 0x334146806d07b2 0x3ba066c00f072a 0x196406680bf0122 0x17742f7821f0cba)) (q (w 0x2cc1018c1306b6 0x36241d5826f023e 0x2a4449383ad07a2 0x4942658d5a8167) (w 0x17d423d834d0cce 0x2ca066c26f1812 0x382059c0cd17e2 0x3822066c2270282))) (q (q (w 0x3bb42eb40e191aa 0x36c41e58a4d094a 0x33411385f706ee 0x3be1e880b30936) (w 0x3bb400a81570ba5 0x92c7ae8dc50932 0x3340778c711bae 0x34fc2fb82270936)) (q (w 0x1dca059c3d10166 0x30241a88a7300de 0x9bc09a812f0bee 0x1414059815d069e) (w 0x13446c480e11a7e 0x17dc282815d00d2 0xd3c60483511a7e 0x13e464f406f8166))))) (q (q (q (q (w 0x1d947168e0d0eae 0x1a7c09286c514ee 0x362403a800f072a 0x3be5a38ac281c3) (w 0x1d470682fd1c59 0x198c79d8520824b 0x446268deb102a 0x384077812515ee)) (q (w 0x362413783ad1f8e 0xd141ca8a91124e 0x43c05a80af06a2 0x302408d800f023e) (w 0x1bc76e85ef0bba 0x147a008c0b3069e 0x1a5c4a4406f9222 0x313403740b38022))) (q (q (w 0x36c41aa88090406 0x36b434b811f1b12 0x198a037c0110166 0x1bc05ac4ab093a) (w 0x36c4404406f8166 0xd6415b8d328167 0x1b4059825306aa 0x1bc0088dad016a)) (q (w 0x80c7318666816b 0x4434b811f0e42 0x2bc1ae40b5816a 0x1a5c03780b51812) (w 0x2bc363406f8022 0x1a5c76e8c09016b 0x2bc0368da10022 0x47c604821f021e)))) (q (q (w 0x2be03780110d2e 0x386037821f1d45 0x36c6f787a11e2d 0x2bc1ab80e10a32) (w 0x1bc10f811f1dba 0x1eea057c0110d2e 0x384c4888a2d0e0a 0x3a8c39585190a3a)) (w 0x1a5c10f811f1b12 0x2bc10182b70022 0x6f80de 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(2,229256563482677),(3,1878070871990951989),(6,881436280218391847012558733316),(7,1785946),(8,136904969806011),(9,17114521783),(10,13825851550),(11,93392545056452468608761875),(12,2089209),(13,981874339568910491),(14,981891931754954907),(16,129758010237125),(17,855784545857093782),(18,145140366901257),(22,109417084915129651878133802),(23,3431499766209613889540),(24,2089179),(25,30830486299436118354182174),(26,1062978718233084015),(27,777511577262194832877031866391),(28,17114734807),(29,69293757928318545738027149626932740120),(30,1058472919515340958),(31,69122431924164989859205128439862730788),(32,589329584920792353124570816670),(33,130307631521961),(34,93696437038120666986373161),(36,1513254010252525640),(37,1376393),(38,1638537),(39,614054530138126393590352691218),(40,3505232689414258737198),(41,8670884048183659610267),(44,1842014031989407748),(45,112162334195881),(46,69827377897575),(47,37782326334113491792052260),(48,14094924830806597451855),(49,1058448729051619482),(50,104466155479210),(54,13691617436),(55,136905171493051),(56,8892267502764704694441),(57,16711999703),(58,17047691390),(59,115465624213969845684224041),(60,65894058083342404176658583),(61,114857103286218826661691484),(62,1080930438539059255),(63,106664775925909),(64,1067474072060133531),(66,115461787755116711727906910),(68,2089119),(69,1116994974384062515),(70,1148550410560725182),(71,120959769436339),(72,14429814932),(73,115462412607660),(74,108208232837426736717086790),(75,115463853326510728799494191),(76,8855283933276875825312),(77,128656283213930),(78,13020446739),(79,1387139475112747028),(81,115462211207324),(82,963871487609323683),(84,10404224894390134603803),(85,126033542186047456325828627),(86,1035946125218578612),(88,106664641708181),(89,71939794188731302173696170),(90,1022438074712604827),(91,1080963974248136761),(92,14967005335),(93,837767947586076827),(94,98961885569076),(95,63475763668198435427893396),(100,120959769419938),(101,873797844385112213),(102,8670965130020590674083),(103,13020618931),(105,815246651652620424),(113,11363446581224343371796),(114,968380583385489559),(115,968380584794800279),(117,100066498166935),(118,117658684211351),(120,16711630906),(121,1040453574143320233),(122,126035128889809657284673589),(123,1040449724912951465),(124,842272648067367071),(126,980472087971674499862600310788),(128,102816485286052),(129,52178243255090629814032643203130474515),(130,855784546461147305),(131,8892393622246639665310),(132,1085471976418877609),(134,963872586918969395),(136,99517749108905),(138,873801142920011931),(139,102816485318825),(141,986394983572717723),(142,108208232936534519982293062),(143,1728674),(145,13490290850),(151,1058448727709327517),(152,1896075923175432265),(157,1067474620473901240),(160,15906611389),(161,8670974137219912523939),(163,51177793126404014208789262432135839748),(167,855787295105867931),(170,140203907424425),(172,1085498917473976479),(176,8855473075662380572712),(177,122607761776791),(178,69288098611140460453352136186829979652),(181,76775940216086230847529086),(185,459394102711345189),(189,1080933733517140009),(190,126034132481866612198375459),(191,842272647664648340),(192,14160961622),(193,255039224581488759049782706180),(194,138554169589859),(195,8892393622247512080545),(198,124825538942345436901744675),(201,11363460092572981370921),(205,14499375053308271304738),(206,1085479673134489769),(210,855785096552456355),(211,94569275629730),(212,98967322140834),(213,596756921559801500884354351273),(214,968380585264734377),(218,314470924420539200057605742633),(224,4036884102509738602490587085209888001314062375),(225,10847144907794660253730),(226,10847144912193109418018),(227,72846562137745039782396073),(233,8892393595856011739300),(234,71032915225967506482290846),(237,819750800968704162),(238,63145550647115524624941551422867316740),(239,4665513812750333788452296886345887),(240,596758434229916222437499134114),(243,11476992165),(246,1747438439814627332),(247,1769956437951479812),(250,1040444775902650537),(252,8597029516245009211552),(257,13020651699),(258,70124486750208470048587912),(262,1053908840372183093),(267,71333560175305834697695396),(268,1058472920454979753),(273,16913473660),(277,14647012061241271402500),(280,886463599383047497444481114147),(281,1783467236833591300),(282,104576178997238185388007450),(283,14698569890),(285,9150157052351189786665),(287,112163206635689),(288,4868357726709139735996823921557576),(289,1603402427716698215),(290,7527113854721228750996),(291,16174915744),(293,1071986469458370723),(295,7600977395508468514974),(300,7221122197631046786033854966964372),(303,1342104577746755623),(306,13208440772759499907141),(307,10920972421984172711972),(308,210015244501039),(309,846779546632339631),(310,9408695262688423854257),(311,13825990843),(312,122059884953756),(313,100067035119783),(316,1035932929870848162),(319,131955757621360),(321,264946674236677399775751061508),(323,1369121227842879528),(324,1369155862660497452),(325,1369155862660481064),(326,106663500767381),(327,8671010164369006280891),(328,1135017065582633047),(330,17114587310),(333,1085498367852478669),(336,1080978823360118984),(337,8671014676765062348987),(348,127007687352483),(349,140200014946470),(352,17046683768),(353,1058448727910678691),(354,13020602547),(360,12483231802),(368,8781690621113876734121),(369,990895834018422949),(376,1035941177416278213),(380,1148550410157858974),(381,1053968769662468258),(384,1823999633479925764),(386,71939794188743397942329500),(388,4612167936026868097065),(392,35727262007210932133090398961907703858),(400,132505178325150),(403,936852088398545055),(406,1805985234970443780),(410,98966516719765),(411,948299853193923863182257569851),(412,1486240109874995269),(413,1080956278068961333),(414,220457316237342),(415,6369414459848786694579663816376346),(416,1085468677548449961),(419,1062952328142102692),(421,1085470876840091808),(432,8560329699377060315305),(444,38388006967748491758444585),(445,9298226478424239046832),(446,72846562340409222104465569),(447,13135135721761327120452),(448,1603410125640269892),(449,918838790138970266),(452,1085495068310757552),(453,132505916776608),(454,113947752473238513235378284),(455,8892389092256921264297),(456,64984448840290374597271650),(457,14765555891),(461,103366375415956),(465,2974053),(477,7600905337914900496554),(479,140203907539131),(480,1058472920119468215),(481,17114734775),(482,1144028117624897718),(483,945866435821330612),(484,115461271246283196341411934),(486,8892402629995650343097),(490,1058450378587398298),(493,1080992561953177711),(495,1085479673134514357),(500,1085496717779263649),(502,1878069771271315460),(511,70126184003808730751205512),(516,973128469260990032959909281796),(518,107606351877256310094839844),(519,124258908389557),(523,112163609419970),(528,120959299657890),(537,14499703851815465615364),(538,963883583378350274),(539,1035948875004313782),(541,138554371817629),(543,22971841336692315527544836),(544,1860040527677186101),(546,229253677752355),(552,224855362748446),(553,213860246470686),(554,217708537167902),(555,215509513912350),(558,8892375605649040023688),(561,14765555733),(567,846779546229661850),(569,1751936541212688388),(570,1787965338231652356),(578,1144014369366941753),(583,14764515349),(589,1058449279075770522),(591,225330175238654026754770034692),(593,1085495068377850032),(595,8597178152077223305398),(604,1144024264971591705),(606,68623971425746554798507030023783464990),(607,17114685655),(609,145657137991884338798340874955976585134084),(611,1080982122096296133),(614,1040445327000658083),(618,102816686727334),(624,4685981960857706684457),(628,115463336817676664797782057),(631,72846562326900073295118510),(634,100067571908759),(643,1040442027123564713),(644,127558852731075),(647,14430134434),(648,9298122853297181941851),(650,132504641413231),(653,9298239994716450775126),(663,124826276740063985788190775),(664,93694961127440391994794022),(665,1769950939722170372),(668,945856013819046017100032434303),(672,15704498285),(673,252559716987521837669936152580),(680,3431499763460834820100),(681,113945944534685603877838852),(683,115463631965613179963539496),(684,1022576860013942971243906687026),(690,8892402629995650449564),(691,70729097265500169176367258),(701,4575211406829709131780),(707,131407411994782),(709,999917328266600627),(710,103365905473687),(717,810740300024061992),(722,1720444884227907663),(724,3505286745255513014302),(732,8523413693780588830883),(733,93695551328666362029875225),(736,314460346836157933512206548996),(737,4132421980222996709406),(738,1765480878152605755),(739,140202699579566),(756,216060678782980),(757,136905305702511),(771,138551887888505),(773,9187564042675820232886),(776,16711868616),(778,1765463285496799278),(779,8892402627246200119465),(780,17114259630),(782,70126220951342273325949111),(783,132506990485673),(789,1085498367919579305),(791,1765463286167887918),(792,71032730672951778725888163),(794,1794244),(801,486442641329258546),(802,1787979085415464964),(807,57491017589530227767376192838092308498),(808,213861655527428),(811,1143983582705295413),(823,13577312605488443662409),(831,14021182889409192509485),(835,225328059175747842285173432324),(838,945824577541351404649922805790),(841,102262702153786),(842,138554573168874),(843,1071985916682657955),(851,37782916783066031587999818),(855,9371999949412451016790),(856,13355929156956256428111),(865,307042983687591149205452980228),(867,15235514516),(869,22971398560786952654913540),(871,1751948089373245444),(873,17114685671),(878,2089191),(880,4686017992405652463672),(881,4464621033075925188664),(882,188182603630526434778720468996),(885,132507192090782),(887,6247170341737602923058332694675460),(888,1747458785141817348),(894,2576101250941131395784070798860322),(895,544964695325745172),(896,1085498915863093407),(897,8633913994991197044797),(903,8486258948471169884200),(910,237501088940082),(911,8855491115349254373432),(918,16711999657),(920,470966416113736319603704212603372017197074),(921,126045163851022411464196100),(927,1144042955796766744),(930,567654465922341199449848743887566182514692),(931,2877975834164675854366),(932,264946674236686412472698241028),(934,93694961032856002720219161),(940,58639912860837070832418975),(942,242663753972343489486328840217),(945,8338784108061866098851),(946,628949711139082004442771349599),(947,563016481458847800),(948,1541626553982603198926382958813188),(951,23892639749),(952,124830741298040616528920658),(954,76775940166486703441641510),(955,127008492937417),(956,208922913775708),(957,3431499763461975801860),(959,1603343596931948585),(961,102816485286051),(962,70730278001244872233148578),(963,114855332398787750544638024),(965,1697926885889499191),(966,14094147732),(967,181974409265182),(968,7748127963545562685481),(969,1612349146651091017),(970,7018411948854286449054533474811925),(971,126458199482470),(972,8523341629039725543619),(973,130869835760325128897200163),(974,233103042428978),(975,231453774987314),(977,229256563843149),(978,1058472919918264490),(979,136355146301539),(981,3186971),(982,3219739),(984,235302065684530),(985,32039412254177979615526942),(986,3514715),(988,1040456320841851048),(991,3252519),(993,23576045938032805247467550),(995,51509126438461276576852143461451923460),(996,132505916858575),(997,8191322729518814421142),(998,3186987),(999,3219755),(1002,2662699),(1005,122060556337311),(1008,572017632728301606),(1009,3449141),(1010,1058461374173585557),(1012,3547445),(1013,14899929286),(1015,3449143),(1017,3547447),(1018,3383611),(1019,3416379),(1020,14462819373070820950046),(1021,2039932),(1023,3219773),(1025,38387453497865138430500917),(1027,3187007),(1029,2170443155347414701820859834843140),(1030,8458007468476313027856074497294340),(1031,1612398075589779559),(1032,3383643),(1033,126456052408487),(1035,3252549),(1037,3187015),(1038,837768494858059833),(1039,195719647174733),(1040,3481929),(1041,3187019),(1042,3219787),(1043,8892402629994240934062),(1045,208915598319661),(1047,1085496718383702214),(1048,3383639),(1050,3416411),(1051,229254751731762),(1052,3219805),(1053,544994933103591460),(1056,14094344349),(1057,122060556337309),(1058,1040452474631692470),(1059,14021128846211247677481),(1060,102816686710948),(1061,139104127262869),(1063,544994935116857380),(1064,3449189),(1065,3481957),(1067,76171182144862937689948357),(1069,3481969),(1070,3481959),(1071,70126220951334574999658665),(1073,1794196),(1074,3416427),(1076,3481963),(1078,15705268404),(1081,8560329705973458854057),(1084,164382223220766),(1085,11437373172956055117849),(1086,8781695141208057520291),(1087,4686036005156035461182),(1088,2576175528250441160254814041767940),(1090,103366643867675),(1091,14094366384452803477528),(1092,140203907711177),(1095,11363460092572981239833),(1098,9298280541411714957364),(1100,933443363427690749586840150057),(1101,103366643867802),(1103,115463853326510728799469599),(1104,9372067517705546432565),(1107,1720444883556851791),(1108,14429184071),(1109,12080996517),(1113,8855491066420986871864),(1114,122608030015637),(1115,1603340847884378153),(1116,1720444882751512638),(1119,140203705983159),(1120,4464607518428148195369),(1122,127006143865001),(1124,122060556198073),(1126,933445176189055215596311224344),(1128,195717969240100),(1129,115463853326546462927396895),(1131,130306893562061),(1134,104465887043750),(1138,115463336817676664395079716),(1139,17114734803),(1140,93696436745360302324047897),(1144,1067457577842262189),(1146,6789217068525479542932),(1148,1720444883556819023),(1149,11363757331797856657449),(1150,76171182144862937689981130),(1151,132505178398901),(1152,918833841732657300),(1153,167680758104094),(1154,16644751560),(1155,1035937873578999833),(1156,37782916629923850497703956),(1158,4612194957624632320041),(1159,1085482421309481096),(1161,7896062250843532247191),(1162,8892402629447505428653),(1163,1058472920119468213),(1164,846776247090700436),(1165,1058472920119435445),(1166,1058470169394167970),(1167,1603340847549063235),(1168,14094467229),(1169,1040446974791663765),(1171,16711598134),(1172,1071984270166769859),(1173,1058470170266607778),(1174,936859236700807304),(1175,596758434119240240704282599593),(1176,17114292398),(1178,115461787683056913834795062),(1179,107605245117662175701565479),(1180,2089195),(1181,107605835413450544845873187),(1182,17114734779),(1184,114861087508179586424184885),(1187,69293758047160790948467845551450456068),(1189,120960037855394),(1190,9372081028507380973679),(1194,1657393389933281360),(1196,1040456321110311093),(1198,196828621234246),(1200,8818602140153620652183),(1202,881442930085271069356984598532),(1204,124258908299445),(1298,1711436585461260333),(1303,544989436484976690),(1304,13355951675504417628234),(1309,1040453574143393993),(1310,1720444884026351671),(1311,104466155479194),(1313,3383607),(1314,4464575970687882510377),(1316,1612350796187099174),(1319,129208120131762),(1320,93695551328666912121307177),(1321,93694961032856553415655449),(1324,120960709140681),(1326,71939757146614470708412578),(1327,591806371509156780774545195171),(1329,130305752391836),(1330,963880283903303738),(1332,3383659),(1333,594249001847615632919595925564),(1334,1630371791967707210),(1335,16175046833),(1336,1630365194897940522),(1337,1071985917487964323),(1338,405366852450582597),(1340,6936804533563976655011),(1341,195720318345252),(1342,3383655),(1345,14430027926),(1347,118211459940511),(1349,1085470876437389472),(1351,127008023060630),(1352,2039991),(1354,1085471975949017248),(1357,195719982514212),(1359,544996034964029478),(1360,3383679),(1362,4686017992406457630776),(1365,16980213949),(1366,14899962010),(1367,210015244394575),(1368,2089175),(1369,17114521750),(1370,104465887043734),(1371,124829523920987902091657271),(1372,33249260510079333622497321),(1373,112162736890010),(1374,132507057873117),(1375,70126220951325229083672742),(1376,210021687222334),(1378,3416445),(1383,3481897),(1384,255045269985431156882185461785),(1386,102816686727318),(1388,227057674731582),(1389,102265387180183),(1391,544992184458739750),(1392,1603350194404778020),(1393,210015244378174),(1398,918838790139035818),(1399,3449209),(1402,1040453574143320214),(1403,16712081609),(1405,3416421),(1406,13208377722364716834889),(1407,572023680512278584),(1409,3416373),(1410,2039989),(1414,16712081639),(1415,113262516822174),(1416,1085498367919497424),(1418,126455917600820),(1419,8781695141208057634985),(1421,196819494158374),(1423,196819964190790),(1424,1612358493171146822),(1425,4612100382032457539620),(1426,140200014946454),(1427,139104396091548),(1428,8892389112048600441007),(1429,120960373465245),(1430,17114521790),(1431,7261682063566814304858785549402167),(1432,1720444883556876367),(1434,3137917),(1435,98964167139369),(1436,2039865),(1437,27918278712),(1438,11585118262331840045098),(1439,118211594346655),(1440,8523224525002509672598),(1442,8892389116999288594608),(1443,118211393167510),(1444,70126220951342273326072006),(1445,93694961001328056549556249),(1446,140202632241335),(1449,17114579127),(1451,127008828203157),(1453,12618253041643951898694),(1455,900812292571717672),(1456,855784546461098150),(1457,995410979793158292),(1458,8560329682332281020552),(1460,93091900048575592447320089),(1465,208915598762076),(1466,6288116494234482923782149209735209),(1467,107214598815895),(1468,13135216819544397938756),(1470,13356212885382383886439),(1474,1603350193397932105),(1475,1612358492768493606),(1476,178125917454405),(1477,140203706212542),(1478,1035896640953155644),(1480,14094924879186719760487),(1481,486442641329111076),(1482,210563725279268),(1483,242662544862056433569967185945),(1484,195720250826797),(1486,117661167321128),(1488,1071983718196240547),(1489,1720444884228071518),(1490,1612420071593664610),(1491,572019282264277054),(1493,13135072687854855823401),(1494,11363464596172608708628),(1495,227055728476210),(1496,1612349146650828835),(1497,9372026955617991974970),(1498,3449191),(1499,7158183478496469598370),(1500,2072825),(1501,1135006073419169829),(1502,13208364209366475661353),(1503,32644797429120939409686569),(1504,115461875728539),(1505,544992185264046130),(1506,572015983461122086),(1507,72241988714110318246510746),(1508,1603340847884443689),(1510,74960927961486926848098424),(1512,855787295844262058),(1513,1603350194001715241),(1514,563016481123303480),(1515,15705358435),(1516,12215083159),(1520,15839600859),(1521,4686036005156035477596),(1522,70730351792736861527957666),(1523,130304879992992),(1524,1724940787072729168),(1525,15975150614599996686372),(1526,14765711508),(1529,1720444882751307807),(1534,544968543952085028),(1535,38387564232380472663433271),(1536,1720444882482815007),(1539,120960709165215),(1540,15772180658),(1541,11585127268431583174682),(1542,8523251547150365376681),(1543,13135541006139197554724),(1545,124258908389563),(1546,1085498367650898096),(1549,102266796671027),(1550,1058450378654703779),(1551,1720444883825385566),(1553,4686036004055584063548),(1554,1071984270166999111),(1555,1044962121103253699),(1556,13577312606038266601520),(1557,129206710608035),(1560,11437233557518980358191),(1562,132507124703401),(1563,104466222547101),(1564,13577312605488510738501),(1565,1085498367650930864),(1570,11437481256048577101871),(1571,1711436583984865309),(1573,8670825501939333480621),(1574,132507057873052),(1579,15532464787827211018276),(1582,118211460325536),(1583,100067638190121),(1584,8671010170416655884454),(1585,1071985919434211494),(1586,1720444882952609847),(1587,13825851553),(1588,195720318378052),(1589,9372026955621683495024),(1590,132505916743839),(1591,1603407919570575428),(1593,89462576903015238763577379),(1595,15385070979222629425188),(1597,1035950524204638402),(1598,122609909285015),(1599,103366375415972),(1600,17114448063),(1601,4612172440176251281444),(1603,8892402629444485013660),(1604,89464975092337560468619289),(1605,1040449724912943267),(1606,100066833408057),(1607,101167217918109),(1608,881445951957044213214049804316),(1609,8781713157803979694253),(1611,55012766377003427652223028),(1612,3023205),(1614,229255087276082),(1616,16711999689),(1617,1878054926186668085),(1619,104575551794423932041486355),(1622,1720444884228071486),(1623,1720444884227596335),(1627,15385413319322950934635),(1628,13208440770560141221967),(1629,52178243255080958149180773441946755098),(1630,11437553315291949621270),(1634,13208440772759499759657),(1635,8707921672961711882405),(1636,228706942304318),(1637,1720444883556589615),(1638,1878059874593038386),(1641,1720444882952609823),(1645,11363739317399145783337),(1646,14093884491596361588791),(1647,4464621033075992297528),(1648,8523251547150365376687),(1649,138546787590231),(1650,70729171052474814881349786),(1651,1603340845535633449),(1652,1076482371497877664),(1653,8154307660125851435165),(1654,8707921675710759395486),(1655,1878059875398467634),(1656,9150639029325103300719),(1658,14362935417),(1659,98964167385140),(1660,128657222557782),(1661,1058445430181085333),(1664,13691756725),(1665,1030031100196445177233518551090),(1667,128654940856372),(1668,1143983580423577623),(1669,231454446207044),(1672,544968544220520489),(1673,1085497268139327661),(1675,100617059377312),(1676,11585118260682169860122),(1681,208915598368813),(1682,1603350193733214249),(1684,11363865416539444756521),(1685,846779546229489727),(1686,52178243255081865064906414398525161498),(1687,11363613216609780801565),(1688,990907379897049243),(1689,12080865429),(1691,8781690634857772146863),(1692,945863686975029404),(1693,1324112719359836199),(1694,945866435754098844),(1695,129206710657187),(1696,995364245246672952),(1698,752757008528485587979675664392),(1700,4612172461069388365874),(1701,8191322743263917785246),(1703,1711436585461309493),(1704,14093884491596361850967),(1705,13577366650333440614441),(1706,37782326334113491792052244),(1711,117659824758836),(1713,563016477834649641),(1714,17114521779),(1715,8781690619463602692265),(1716,13624737989),(1717,120960373579976),(1719,199567937781810),(1720,4612231004014105788445),(1721,1711436585461309485),(1722,1711498158917771317),(1723,9298199466722817179734),(1724,2072764),(1728,17114734827),(1729,544994935116832809),(1730,1062978720179380399),(1731,9372081028507381481530),(1733,1720444884227678255),(1735,115463853326510728799469615),(1736,16711753897),(1737,100617059377302),(1738,9298240003517442941000),(1739,8781690615065019236521),(1740,9187559523127367524405),(1741,34156102471260893316792361),(1742,1035945575462150246),(1745,2072812),(1747,963870937585008791),(1748,130305551278274),(1749,1720444884026613847),(1750,995399983804268701),(1751,9298244510966770606236),(1752,13691756731),(1754,23891640325),(1755,132505916743840),(1756,102816619503766),(1757,129208120172722),(1761,8671014676765800259753),(1763,132506051117257),(1764,8032611661429480801512135193804826),(1765,14094370921041806483550),(1769,112162871140533),(1770,70124486763725866201800840),(1772,1630365194897940554),(1773,102816619552937),(1774,1085498367919587497),(1776,107605761446326966176481300),(1778,4685914397519326462002),(1779,125731495252644226545369113),(1782,842274297670394025),(1783,124808261599429),(1784,72846340749790159054356616),(1785,195721459228708),(1786,968387181864665239),(1789,1657386792527847503),(1790,1040435979809603753),(1791,1720444884227645487),(1793,579387977797812130688010534940),(1796,138554573168797),(1797,126457461932231),(1798,9372081028507381432372),(1800,17114579131),(1801,107214464581781),(1802,9372081028507381448758),(1803,229255422951492),(1804,1085496718316462281),(1805,1720571878760570927),(1806,100066832883765),(1807,1148518522240180390),(1809,11437233557519181594646),(1810,120960373563587),(1812,1080990362929963032),(1814,9372081028507381710934),(1816,1711436585125765173),(1817,878304192523108507),(1818,98966986522773),(1819,15168364722),(1820,11437553315291949621286),(1822,11437247068867953737750),(1824,132507192058014),(1826,139102583078998),(1828,131405465313438),(1829,140200350449823),(1830,115457101728133599696740407),(1831,1144016572014116915),(1832,918837140133249183),(1834,17114685623),(1835,130304208838818),(1836,195720318345284),(1837,7527100343922078220436),(1838,102265051635863),(1839,1080966173539803194),(1842,13355938164705535516714),(1843,886435798184887008475155849256),(1844,1144052859925217304),(1845,115465033918148490453106719),(1847,8892402629446901039265),(1849,14899970207),(1853,1148531167496405044),(1856,963880283500650548),(1857,88255385108873683681992741),(1858,100067638714425),(1859,8634112153374935605300),(1861,14430101705),(1862,999917328870793417),(1863,628946084140271246017618886854),(1864,1040453574143393999),(1867,2039977),(1869,117659824365620),(1870,71335294344902343740719266),(1873,1810604),(1875,8892402629447102455981),(1877,999917326991343765),(1880,968389930576494743),(1882,1071984270166909123),(1883,77076621914775524683792534),(1884,571996610391582624346675658916),(1885,103915929772194),(1886,1085494517682479270),(1887,107605761603952953134563373),(1889,3984938117768413618217),(1890,4686017964915714072617),(1891,8560329699924802691240),(1894,1058459173606678686),(1895,963836846482595893),(1899,1044949476249747624),(1900,107898658781167084682641433),(1901,1040432131384615062),(1903,8523364145386782736542),(1911,8671010170415783207082),(1914,1040456322922389687),(1916,14094467244),(1917,1040432131183288470),(1918,8781690634858913095846),(1919,127008827957397),(1920,6789190041979778793608),(1925,860287595661549730),(1926,7674777890300112691336),(1927,117659958976566),(1928,1135043461243666541),(1929,76168968220261088685293666),(1934,13825990839),(1936,1071985917487825005),(1937,8523323606392395554974),(1940,13135162773048992120900),(1943,1630372891680661578),(1945,824258248886730900),(1946,127007687401635),(1950,8855274923878597517424),(1951,114854815871939288167710774),(1954,108208011521562439939194918),(1955,1148536116574019782),(1958,112162468438180),(1960,1612349146919657510),(1961,102265185853589),(1962,918834941445562517),(1964,9372081032906099441784),(1965,76775940211555689762717816),(1967,138554573144173),(1969,1144024264971591767),(1972,6936804533563976687785),(1973,13154746516),(1975,1135024767264325753),(1977,1148518522240229545),(1979,1711499815500619836),(1980,120960239263929),(1982,122059750891705),(1983,14967038126),(1985,120956212158550),(1988,117660227412026),(1989,9298212981914779746415),(1992,112713432350856),(1993,1085478024404041864),(1994,122059750891709),(2000,777501304935034428973220593690),(2001,918833841732616340),(2002,76171181910645516604006524),(2004,886441239089080152942978261116),(2007,139646433435735),(2008,139652339056761),(2011,93701049143017298549768254),(2016,8707921672961711890605),(2021,13577366650333441122352),(2023,963880279540703287),(2025,14094393464882962882654),(2028,9297996782744386895935),(2034,886420080894709274208111444020),(2035,594280738807035956259828752434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202057c4ab11ad 0x3f02033c0671b5a 0x206390820307f2 0x36e1018bc71825) (w 0x1caa070c4d719d1 0xa842ed40ef82b2 0x1044070801501de 0x4dc1ac82251242)) (q (w 0x1a43c6813d027e 0x386008806f01b6 0x3024077c2b71c25 0x4403780db01c2) (w 0x104c040806c821f 0x3024070810f0a3e 0x206008806f01b6 0x14642098b2b00d9))) (q (q (w 0x194c1ac82530282 0x1bc00880db0102 0xd4c00880668103 0x384c28e40678102) (w 0x19e60482b700ce 0xd4c0338dad01dd 0x36e00880811812 0x36c431814f0039)) (q (w 0x36b4255806d049a 0xd241a9801100ce 0x34e200ec0811812 0x7433283f9056e) (w 0x20460483530bea 0x19c6d68d3080cf 0xd4c00e866507f2 0x2040088c090bea)))) (q (q (q (w 0x7405a8c12803b 0x3a8a033cd3f0102 0x19641aa806706ea 0x4400e82031826) (w 0x50c2ea401d80de 0x4cc00d8153019a 0x47c1ea8505183a 0xd62008c011003a)) (q (w 0x213200ec2731e16 0x8474740678ab2 0x1a542d685f107ee 0x18d479a8be50f0a) (w 0x6400885050afa 0x148a010cb0d1772 0xfb420289971a52 0x36d439c857306fe))) (q (q (w 0x22b442887e3158a 0x1dfa037c2a5115e 0x27c44c889f300ce 0x1bc3a88dab19f2) (w 0x1be74d800f054a 0x1cac31482411c3a 0x2c143968a91124e 0x17ac00c80750ff6)) (q (w 0x2060108011161a 0x26244d28c5f00dd 0x1d43fd89270102 0x4458685eb0032) (w 0x1cc39586290042 0x86548872d160a 0x4401085410ff5 0x1be6c886108043))))) (q (q (q (q (w 0x2f5c50883911411 0x447af82230042 0x1dfc033837880e7 0x1cc387805d140e) (w 0x1d444a800f054a 0x18443958b0517c2 0x2f5c54889270032 0x1a54111806f0042)) (q (w 0x182a033cbb90022 0x19c57b80211522 0x1be43c821080cf 0x2ab2039c1f90131) (w 0x167c00788631a66 0x26240dc8bc50b3a 0x269c4d689ab1d2e 0x445488927160a))) (q (q (w 0x6403a80670042 0x1cd43b28fd28103 0x2cbc6628e66816b 0x22bc42e80b515ee) (w 0x445eb879f0f3a 0x2a4449382a500ce 0x1fec040801900ea 0x1abc3c840b58042)) (q (w 0x2d427b84f91322 0x19c0088a91124e 0x2d600780810032 0x13e45eb85411d85) (w 0x3c05a89ef132a 0x2a440338011124e 0x21b401087fb0102 0x3a5c04082c70022)))) (q (q (q (w 0x10dc25380ac8023 0x14ec0b1853e8043 0x20616e8cfa80cf 0x162c21281631505) (w 0xc400740ad858a 0x3c47f38074816b 0x441958c1b065e 0x6457b872f064a)) (q (w 0x146f340cd9942 0x306c4d28399060e 0x1d4493872f12ee 0x643fd8a91160a) (w 0x33600880f1019a 0x25dc1cc830b0621 0x2c144938c1b134a 0x4407887fb1522))) (q (q (w 0x1d406689dd0a06 0x83c3b440db8032 0xb5c447846908ca 0x1fa46ec8a710326) (w 0x1dfc426885514d2 0x26ac4ca8a07032e 0x3c44718a0912fa 0xbea070c5eb0022)) (q (w 0x147c058ce350162 0x2a0c212844d1242 0x21843f982f701aa 0x140c3958bbd0372) (w 0x12fc0708bd70bd6 0x3644650872f060e 0x3c58280111836 0x2a444938af70062)))))) (q (q (q (q (q (w 0x147c69e80b081df 0x328425f85031242 0xe5c0c140b1960a 0x290c17a8f510d62) (w 0x13fc06a8a7d14d2 0x190c29f884d0a02 0x2c4202844d1cb2 0x3bc46389970cd6)) (q (w 0x17ac281872b01e2 0xc1c25f80e117ae 0x306c6c88ca10e5e 0xc40078b050022) (w 0x2c6548892715ee 0x2c44cc8791135d 0x140c25f85eb01c2 0x249c018800f15ee))) (q (q (w 0x2c140088a911836 0x1cbc1838ca11b22 0x88c3bf8e448163 0x6e40cb890d1db2) (w 0x27cc4bc899113de 0x328418380b1134e 0x2c1439789271b22 0x2bdc00880f11522)) (q (w 0x446cc80f08163 0x32845dc8e0d00ea 0x36c0588b0515ee 0x2dd45ce40b1819a) (w 0x249c183832f0732 0xa9c21e8a910e5e 0x3c43fd80050fda 0x2c400c80750022)))) (q (q (q (w 0x8203ac0b11d36 0x2c421e872b1522 0x10f4308402180ea 0x2f405840758162) (w 0x88c4868075134e 0x1d65dc801101e2 0x1d44c480191141 0xb0203acb390022)) (q (w 0x1c9c03a8f3d0032 0x1cb40108b0d0022 0x7940b940118042 0x4658280108033) (w 0x2e2c04686d10029 0x8941dc81c68043 0x236228887080eb 0x2c633080530cbd))) (q (q (w 0x385a05ec2030eb1 0x360c4d640cd880a 0x22344328649132e 0x2d3206acbd70e52) (w 0x9dc03c40db852a 0xaf401888bf1d6e 0x36c0418087077a 0x1e600889048063)) (q (w 0x47c03f8b630841 0x15840a580a881b7 0x3a45a040a98ab6 0x3be026820081c3) (w 0x18e2078c0110c79 0x4431f410f8022 0x4ce0088636824b 0x260a09ac0111415))))) (q (q (q (q (w 0x444d841378022 0x4fe00889f4827b 0x287a0a1c01113cd 0x4450c414b8022) (w 0x54e00889c4829f 0x23ba0abc0111425 0x444cd41598022 0x58e008823a82bb)) (q (w 0x1ea0b9c0111eb5 0x447d0407b8022 0x64e0088f588307 0x3c420e3c0111799) (w 0x447a241e58022 0x5ae008816a83f3 0x13a100c0110f4d 0x44045404f8022))) (q (q (w 0x88e00887708117 0x33c211dc0110ee9 0x1c45640118022 0x24040d3400798ca) (w 0x32e03680cb1f46 0x2c5c20087210355 0x3a0d5c6270c2e 0x15b400742418ae2)) (q (w 0x6ae72081aa84ef 0x4d2150c59b02b9 0x207416842fb9b3a 0x5ae6c0816a85fb) (w 0x16e2188cb271b5d 0x1e5c09a43258be6 0x14e11380528657 0x370a197c5ef1ddd)))) (q (q (q (w 0xca472d43458bde 0xd362f78c608693 0x375209dc1410275 0x140c7484141863e) (w 0xd4615e83ba869f 0x3bf207cc2b701f1 0x18b443943538be2 0xde6312845c86bb)) (q (w 0x3821b0c50306c1 0xebc08240e1857e 0xafe7bf8d4a820b 0x1b92122c06b0489) (w 0x3c4c0a543918052 0xeee64b813c8773 0xd021dec6070295 0xd9c44043418652))) (q (q (w 0x32e16280ca8797 0x35e21e8cdb50811 0xe7c0da43d59096 0xf66194892e836b) (w 0x1bba04bc30d012d 0xad413640038006 0x8c6005823084db 0x3a186c505001d)) (q (w 0x8dc00743f58a16 0xfde23b800e846f 0x3a1fcc47f001d 0x11f400743fb8b7a) (w 0x10062be800e87fb 0x3a204c57f001d 0x16ac007441f8b06 0x10e62d6800e886f))))))) (q (q (q (q (q (q (w 0x3a226c5b1001d 0x464007444f8b7e 0x44e089800e8233 0x3a22ec479001d) (w 0x15ac007411b8236 0x11de2b4800e88d3 0x1202007c56f001d 0x153400d44798a9a)) (q (w 0x11ee2a685c88037 0x2c21a7c5b3069d 0xf546d140b18496 0xf6631383d887ab) (w 0xa054c71b0151 0xc7413640038552 0xa2e2ab828a84db 0x11f6186840108ed))) (q (q (w 0x2afa23fc89d1c61 0x2612240c5f303ae 0xb1c18c82fd000a 0x14ec21780148933) (w 0x3a62e380e901ce 0x12864d38cf70279 0x1ca409e44a5965a 0x12ce2a58970894f)) (q (w 0x3ac47a344b7827a 0x12dc4d28b470852 0xede25283b71cf6 0xeb460d8a5312e1) (w 0x222c2528a43072a 0xedc4d389a1094e 0xedc742813c876f 0x16d425043b796a6)))) (q (q (q (w 0x111c37143b7876e 0x55c336814e888f 0x129632282328943 0x129e23b88b5001d) (w 0x5225bc315026d 0x11da227c44f07f6 0xc40a944c988c2 0x1ba265c2a505a2)) (q (w 0x824032406f84c2 0x32e40dd81c089a3 0x6ee2f38b871762 0x3ba0e0c1b91695) (w 0x368c0f240ef853e 0xc2c09b41e58cd2 0xd5c39184688617 0x175a26bc119089a))) (q (q (w 0x39ca26cc4eb0872 0xc3c0f844db889a 0x9ec38841f1808e 0x744011427b852e) (w 0x13962a381428047 0x1b2282c16d1c81 0x11a2285c409083e 0x37d417f450d8236)) (q (w 0x9bc1ab42ff99c2 0x271c01889d88a27 0x1536767813e8a6b 0x155e16383170541) (w 0x54a2acc3f708ed 0x10e423b455f9d0a 0x8dc2b4c3fd0ac3 0xff432f456b8a16))))) (q (q (q (q (w 0x17940cd86028adb 0xa2c5c2840b0fb2 0x3a0cdc2390d96 0x2b144a0456f87f2) (w 0x3ec055457195f6 0x15fe36e81348afb 0x23f460084870f65 0x1aac2f184611542)) (q (w 0x1a9c44e869f0d5a 0x53c39c8be31a92 0x167c27c86410296 0x160e35682868b03) (w 0x114c02780c503d9 0x2fa42d240c582b2 0xcba2c2c4dd0d56 0x4f22c4c0151d9a))) (q (q (w 0xc2e2af8e850616 0x157e2f786d50ad9 0x2f22b6c6ad0ff1 0xfdc13780151b62) (w 0x92c32f83fd07f2 0x4fa2cacd850bde 0x1b74596813515fa 0xff41374597875a)) (q (w 0x11dc0af85888b33 0x157c1fb8e9d001e 0x166e2f9887c8b13 0xe7c35d81bf0fc1) (w 0xfe42fa865e8b57 0x16b4643811a8b5b 0x2c451f45af8226 0x11dc0af80ba8b63)))) (q (q (q (w 0xfdc33240bb801e 0x1c8c53c811e82bf 0x331c25382ec8b73 0x17dc2fa8bb685db) (w 0x29e403f45bd8e42 0x18cc02645bf858a 0x11e20ffc1fd03fe 0x7c6438a7300d2)) (q (w 0x133c67585d680d3 0x29cc113812f06ee 0x13ac00f8203190e 0x133e1fe8476825f) (w 0x171e0078a6306b1 0x371a2e4c4110f31 0xb8476b45cd8b3a 0x10b4366862509e6))) (q (q (w 0x191c40586488ba7 0x175e32081e502b2 0x1ca22ecc1d70149 0x2bbc3cf85ff0596) (w 0x1e4c09a42cb90a2 0x252c03645eb8022 0x2960e480a48bdb 0x31a22fac503023e)) (q (w 0xbaa2fcc519080a 0x1582305cc090fca 0x13343d2445d88ba 0xab42f0875c899b) (w 0x28444c089c313e6 0x22e44c3456193aa 0x1bc538461192f2 0x188e6b584768c2f)))))) (q (q (q (q (q (w 0x37bc3324629861a 0x35a400746359ad2 0x12cc4d246378a42 0x16bc08c86ea8967) (w 0x18e61fb800f0b5f 0x2600483ef0c9d 0x172231dc44502c9 0x30437f463d87f2)) (q (w 0x1f4465d82328c7f 0x192e15386450d0e 0x1432115c2a90455 0x54430b450d846e) (w 0x2e8c65686a31bf6 0x23604686bc8c2f 0x52329c2270179 0x125c37a4655889a))) (q (q (w 0x15bc067449789be 0x3dfc07944df8e46 0x28ea170c42d05c2 0x14b431d456f87ea) (w 0x17bc316885e8c77 0x143c7bf8a3a8cb3 0x17bc2168ba11a6e 0x19744b08af48cbb)) (q (w 0x19ae2168c628ccb 0x197433286d71efd 0xfd421b853a8cbb 0x9de24182768ccb) (w 0x120e08c844d08d1 0x232a336cd8f0d19 0xac01380291bc2 0x14dc76d8124804f)))) (q (q (q (w 0x75c5d0866b0c36 0x17fa014c5ef0a1e 0x6562f08675032a 0x2f6414682450acd) (w 0x6f410a817c8a6f 0x159e6b7864882fb 0x270c4ea83990ac1 0x1f64e1807d143a)) (q (w 0xd7477d8eff0d8d 0x16742644561811e 0xea264cba31e5e 0x38e42a18cbd01ae) (w 0x28241528c9c8077 0x27922a1c9c3135e 0x2cdc150461b8a8a 0x18f6186863c8ceb))) (q (q (w 0x19a05fcc7d017d 0x1a3e39280678862 0x52147c5ef051e 0x46626784690232) (w 0x248a30bc18f0c2d 0x134453846918a06 0x134665686a3072a 0x17bc39280670589)) (q (w 0x462354c3f50d33 0x161a227c3f5089e 0xa6287802901c2 0x38622a86450b51) (w 0x148a357cf1d05fd 0x164455584a907aa 0x364a1eacda31af2 0x2260448f731b4e))))) (q (q (q (q (w 0xf8a2c8c26f07c1 0x26b21d8c16d0762 0x22430c420d841a 0x18662f285fe8113) (w 0xc0402387dd1a89 0x17fc1d184d08d67 0x63c0f543a3972a 0x13460c383e0831f)) (q (w 0x1aee14f862716c9 0xa7c19183b10355 0x210c26c86548357 0xa5c036850b02de) (w 0x13cc60a829b122a 0x136636085ef0c4a 0x15ba2c8c3770b21 0x6ac0ae456f886e))) (q (q (w 0x10dc1fa853c8d7b 0x2e8411b8a4e8d8b 0x157c2d68435019e 0x25c274898a886b) (w 0x1bac0b4838c89d3 0x30d43348c4d0d3e 0x1c420b4c61f053e 0x7fc37581cd0642)) (q (w 0xc8614f83230762 0x371c2ed83e91efd 0x31342d7438d89e6 0xfbc73541138226) (w 0x7b43a2864f08e6 0x20d42cf8c471172 0x2b1441587a3000a 0x320a1f7c4451c36)))) (q (q (q (w 0x132a1b5c36b0332 0xe247244445854e 0xc8c5b0813b0762 0xe9c30f8c35053e) (w 0x3dfc2878e8c8997 0x7fc0e681c91c92 0xa7c61a83230762 0xe0c27a87ca8a1f)) (q (w 0x13435d44f586aa 0x1aee0c8804e8bb7 0x12644c0873f1991 0x19646fe8395130e) (w 0x155c18c88c50a0e 0x1b1e1ea83070616 0x1b2605085a30ac5 0x2552366c6ff08da))) (q (q (w 0x1b4622b856d155e 0x12cc27986250e15 0x26cc33485410d82 0x5236cc3d5135e) (w 0xde460a86db852e 0x1894636804b1c82 0x4b44b285fe86f3 0x15cc1bc84b28dbf)) (q (w 0x26bc4d986d917aa 0x1b8e4d781ab07aa 0x3242012c5490049 0x180c37a81f30892) (w 0x223457d823d050a 0x1ca44498acf10b6 0x154c2ba843f03e7 0x2b1439d812d0dc2)))))))) (q (q (q (q (q (q (q (w 0x1d9c33b8729111a 0x15cc0478a4e850b 0x232c1428767061a 0x112a047c3d51366) (w 0x20ec0f4869f184a 0xbc249849712aa 0x208442d86770ef6 0x1d9c09687291126)) (q (w 0x354c35581f283d3 0x269409281e900ae 0x1b7c2ee8d07011e 0x224c42d8afb0dd2) (w 0x2234562873b025a 0xa143b386770e52 0xf544d988cb1312 0x268a047c9b50dc6))) (q (q (w 0x232c4d98553118a 0x66c4d241e987aa 0xbc2ee86f506ba 0x4b433b88cb0dbe) (w 0x362c4d9836703c6 0x1cec1ea88c51346 0x7a41ea89b30cee 0x2b1442d8aa1011e)) (q (w 0x2234449888b15f6 0x26cc37187670e52 0x2332047c3d5136a 0x25c20cdc43f0a96) (w 0x66c11e82391912 0x15dc1bc89a50a8a 0x2f5439d85730aea 0x26d446589b30db2)))) (q (q (q (w 0x2234562808f1342 0x26243948893159e 0x19b20cdc3d5135e 0x268c60d8399113e) (w 0x150433886c10b2a 0x26844d986050cd2 0xf544d78a431542 0x540b7834a83d3)) (q (w 0x307426b8c4d0ad6 0xe644d185951d4e 0x363c360868d072a 0x1c6468385e1113e) (w 0x232c30286df0bba 0x222c5218aa115f6 0xd7c5ea8573135e 0x1ca44468ac50e76))) (q (q (w 0x26d40f483d51366 0x1ca4445808f1342 0xdc65e419b8336 0x15c109836f0732) (w 0x1f3c3ff88390af2 0x179444f86d10f5a 0x19dc36f87190bc2 0x216c3fb8afb025a)) (q (w 0x2a846ff8a431126 0x26d414280379116 0x2b1433b873b1196 0x1d9c4c48729111a) (w 0x26840cd83d51366 0x1b046ee4057811e 0x26cc0cdc6690a82 0x7ce1ea80570c4e))))) (q (q (q (q (w 0x38e46c7893b0385 0x10fc3de82ad0732 0x2a844468afb03de 0x70e394888b1486) (w 0xd2e275816f0b21 0x1b045a2871300da 0x348c6f989a3135a 0x1cec0e1822d047a)) (q (w 0x15d42bb8afb158a 0x18143948bd5111a 0xdbe1ea88cb1366 0x11266db85051869) (w 0x112e54780e51c81 0x26d414f81f306dd 0x189c0f1808f1342 0x30da0f9c9af00ae))) (q (q (w 0x1a3448a806d072a 0x227c6c786c1168a 0x177438c8d070bc2 0x26bc46586050dbe) (w 0x222c5218aa115f6 0x2b1439d835f0e72 0xf544d98729111a 0x2684394888b03d2)) (q (w 0x7cc4d78627053e 0x7a602b808f136a 0xbcc17b874f194d 0x17a43df846d1a76) (w 0x227c3688455104a 0x1bb438b87190bc6 0x8f411c8df3109e 0x223441a8afb0cee)))) (q (q (q (w 0x37fc521889310b6 0x15d4394888b1542 0x1b842ba81c30ece 0x2234562873b025a) (w 0x70e3b386770e52 0x223456280370e75 0x70c3b386770e52 0x268402b81e303d2)) (q (w 0x26cc46589b5011e 0xb6a01bc3d50c0a 0x3a8a02bc12b025a 0x18941bc84f31a26) (w 0x286c3348607011f 0xf4c17f412b87aa 0x2aec413899108e2 0x36142a2865f1136))) (q (q (w 0x263c15e83a70162 0x7a636085ef131a 0xc2f28c890819 0xa240f581c50016) (w 0x7a2005c19711ca 0x205c0058999011e 0xc0411987c10fba 0x15043418681000a)) (q (w 0x2a84013812b188e 0x2bec5628b03159e 0x1ca444688931116 0xbbc33480370c0a) (w 0x19142d084bc838b 0x234c0d8873708ae 0x65c00581eb17fa 0x224c5678b0315f6)))))) (q (q (q (q (q (w 0x19c44458a431542 0x8cc40b87c103de 0x1a0418087dd0512 0x1ca44468ac5188e) (w 0x3940b341e98d06 0x26441a98f7f02da 0x2664047898f0a8a 0x76c1ca84af002a)) (q (w 0x92c058868d08ae 0x263436088d31b0a 0x7bc0f489991316 0x1462384e90bde) (w 0x150433886830d02 0x2a8452180270256 0x2bec5628b03159e 0x71444688931116))) (q (q (w 0x19a401b86050e52 0x23cc02b857a8257 0x98c109416787aa 0x28476283430ea6) (w 0x1f4c402847306e2 0x4a4479830103da 0x8b47b541c587aa 0x167c70c89f683b7)) (q (w 0x1224205855b13d2 0x7120f5c3d50926 0x22343fb899d03b6 0x304394888b1542) (w 0x20d463b81eb07aa 0x178c44684050dfe 0x1c640c285e10bca 0xee4394883b0e2e)))) (q (q (q (w 0xdc50d899d1776 0x2bfa0edc3d50256 0x115c05085a1046a 0x1c5c32888d301c6) (w 0x65c6c1800b11ca 0x224c56788351606 0x7bc4458a431542 0xc043ee87c103da)) (q (w 0x2b144158233102e 0x223457d8db50aea 0x2e5ea85770e52 0x148a050cb291efd) (w 0x10c414684f1082e 0x28429d853d0ba2 0x6044c8834f00d2 0x1b041bc898f0a8a))) (q (q (w 0x2c4c68999132e 0x36d439d83ed06be 0x15cc57d8ac5000a 0x18143948bd5111a) (w 0x38e01b812b03b6 0xb4c32287370f29 0x11c11580030dfe 0x2c0c6b1819711a2)) (q (w 0xcb43d78233106a 0x2b14423882b188e 0x11e394888d15f6 0x3514023808f13d5) (w 0x1f744498acf032e 0x20ac47b8c470602 0x197c2308ac5108e 0x17bc50e86c10cd2))))) (q (q (q (q (w 0x223457d8bd3142e 0xf54511899f0e52 0x101423186fe8257 0x20ec38c857303b7) (w 0x65c0958d8317aa 0xdc0718a23133e 0x1e2c4ec40e387aa 0x1a7c72087010e52)) (q (w 0xa7c3138ddd0e2a 0x6ac4e3812b87aa 0x7ae1ea8a1b0cd2 0x309c192844b05c1) (w 0x38a0f9c62709e6 0x36a428c41eb83d6 0xd842a289f70a12 0x286c313844913d2))) (q (q (w 0x119c326421387aa 0xec3e884550422 0x33340c884f90c8a 0x61450a85ff106e) (w 0x84c751822d0d16 0x23cc0f186050256 0x219457d82a51436 0x2a8404b88d3111a)) (q (w 0x7ac1ea888b1486 0x38c0d589c7006e 0xee39483d51436 0x66a0c2c41916b5) (w 0x73c077419b8c4e 0x37742cd84ef1cae 0x2bfc3aa869f072a 0x520f5c29f0c4e)))) (q (q (q (w 0x14f422b858d04ae 0x7ac2ce85a10b46 0x7bc1b08079069e 0x15cc2ba835f0892) (w 0xa7c0cd87390e76 0x3920f5caa10c4e 0x14f42d084311b96 0x547bf84570a76)) (q (w 0x19a43408d8503de 0xb8442b85188423 0x115c2d08aff0d3e 0x1ce42b9857503de) (w 0x9fc281834f0422 0x17bc4e1809711a6 0x7ac4ea8a11118a 0x2c0c57d802707da))) (q (q (w 0x222c5218aa1000a 0x2234562882b188e 0xec01b80e307aa 0x3dfc072853c8077) (w 0x20bc1a2859b1dbe 0x25e31385090d82 0x1ce42b9844900f1 0x365c6d884ee81cb)) (q (w 0x193434f82091876 0x7ae2f0829f14da 0x223201dc03b0e51 0x288c108c72907da) (w 0xdc0b58a1711ee 0x38c01d8a1d07aa 0x10041bc8f6e8077 0x306c31f40e387aa))))))) (q (q (q (q (q (q (w 0x35a44c684350a42 0x17bc360865f0b2a 0x84e18686690a82 0x1dec4238b5f1321) (w 0x20ac10987390e76 0x2c0c01380e3000a 0x1ca44468afb158a 0x462013c40106f2)) (q (w 0x16546c28587089a 0x1ce402b855081c7 0x211c50880e30cd2 0x2b1458183ed1056) (w 0x1ca40cb888d15f6 0x286c4758c6b1332 0xec200830d006e 0xcd4291411987aa))) (q (q (w 0x13c40b784170427 0x8d62e885d50862 0x9c21b853b0a7a 0xdc200811906f2) (w 0x1502013c03b061a 0x3dba08cc66901c6 0x36a4109423987aa 0x25c284853d0876)) (q (w 0x271c0958239086e 0x286c31381ab0892 0x4ae1ea8401061a 0x1ca44468ac501c9) (w 0x2f64278827681cb 0x25c28486c50ba2 0x66c0728437069e 0x100418686270356)))) (q (q (q (w 0xfe433340e58256 0x9242c3811b0427 0x1a7426b8c1d0b8e 0x177407183951c12) (w 0xfb436f8a110d1a 0x121c1af8afb0c0a 0x46439c873b0ef6 0x20ac475800513aa)) (q (w 0x363c46983d5158a 0x275446289c3054a 0x222c0028aa11486 0x10041868729111a) (w 0xca072c0e50256 0xe6471c8ae31276 0xec07280368067 0xf541de4027804e))) (q (q (w 0x92c32a850c81cb 0x1b042af85ad1b0a 0x4ae38c81da8233 0x76e21b84010c51) (w 0x157c67642578ade 0x1cec0ee8bd484c7 0x4640b58669133e 0xfb441589db142e)) (q (w 0x223457d8ac5000a 0xec01b84010e52 0x9c47b8a1d1446 0x14442ad402787aa) (w 0x18044e383eb0cba 0x1c6438d82a5001a 0x19e433d814702ce 0x361ea88f3087a))))) (q (q (q (q (w 0x1ff424487ab0f29 0x3a8c1168371038a 0x30409485230ae6 0x17942f184050dfe) (w 0x339c63b87170e32 0x1ba419d800d0772 0x2a8441a87f71606 0x1dfc50a8bbb1116)) (q (w 0x223457d8037133a 0xee1ea80270e52 0x255437a81970b05 0x20b440b8049181e) (w 0xc040f782330fba 0x19dc3b38db50aea 0x224c42d8afb0dc2 0x22345628a25188e))) (q (q (w 0xdc01d80498e52 0x35da01dc43d004e 0xf545d18d510b3a 0x27c2fd87328233) (w 0x1bc444780c7001a 0x20d45818afb11e6 0x604151400d87aa 0xcc4ec854913ee)) (q (w 0x234c22a8453001a 0xd744e382a51bfe 0x78c01b8605130a 0x2bec370803b0c5a) (w 0x28542f78a43111a 0x1ca44458aa10232 0x2d22006c3d5004e 0xee281834f085a)))) (q (q (q (w 0xdc21e80490019 0x161c020400d804e 0x3b7a020c5ef167e 0xd5460e8115044a) (w 0x271c5fe835f06ae 0x2d2413782030082 0x27dc0c0834f0a12 0x28541ea85ef0a8a)) (q (w 0x26745dd8fa50efe 0x223457d8037024a 0x27a401386e90e52 0x111a04fc3d5001a) (w 0x1ba450a8b790d46 0x4561ea888d15f6 0x1faa094c219051d 0x4a44ec41679efe))) (q (q (w 0x60410c89c7156e 0x27c445854513ee 0x3439489e9022a 0x1bfa04fc3d5004e) (w 0x19442368e030d92 0x101c47287170e32 0x265c1bf81971b06 0x2a844498acf106a)) (q (w 0x36d40f688231116 0x22345628c4715f6 0x1b34229416b8e52 0x234438b87190ca2) (w 0x20d40cb8d8311ca 0x222c5508893159e 0x1ca44468afb1b6a 0x234c4c541c59046)))))) (q (q (q (q (q (w 0xd3c5a4856d0082 0x71414589910dda 0x5ac2f785450302 0xfb40f781ed0fb2) (w 0x1d9c0248db50aea 0x216c57d86e10cee 0x222c5218aa11126 0x22345628a25188e)) (q (w 0x15d45ea40418e52 0x494020416b8cfa 0x9c374800d006e 0x23144e0400d813e) (w 0x23144dd404193a6 0x4a44db41dd939a 0x234c02081dd0432 0x1f6414586ed0ada))) (q (q (w 0xfb42a281ef0302 0x2bec33b80491b6a 0x290c550889310b6 0x289462380051116) (w 0xdc394888d158a 0x78c013809f02d6 0x4ac673400d801a 0x19a41ea899d0772)) (q (w 0x1dfc2418a1504c6 0xc3401b899d1f4a 0x1ca44468afb0dd2 0xf540068401004e) (w 0x2de453a8f2e813f 0x98e1ea86e9142a 0x3edc7ec84830079 0x15bc200830d06ba)))) (q (q (q (w 0x169413183d50bde 0x2bec4f4856f13ee 0x290c550888d10ca 0x3401387291116) (w 0x1e3a01ec3d5013e 0x98425d833902a2 0xb47978ba3195a 0xf543748a1516f2)) (q (w 0x10d40ad8586805b 0x3c746fe802309be 0x10dc311409f8abe 0xf54200830d13ee) (w 0x3401e843d0a8a 0x1dec249837e807b 0x3d7c7bb87791b6a 0x2b145128afb0dd2))) (q (q (w 0x56e1ea8729111a 0x1a741fe826f11e1 0x1a7c071820311fa 0x12444238cdf131a) (w 0x36d439d877b090e 0x1ba419d86770ece 0x22345628a2515f6 0x38e1ea85ef0e52)) (q (w 0x199c70482251c65 0x11342c380150cbe 0xfe422e8477001e 0x10040ad85ef01c6) (w 0xc3401386e9006e 0x38e1ea803d001a 0x1aac145889f1205 0x255437a80410d5a))))) (q (q (q (q (w 0x1dec1f687190922 0x36d45128f770dbe 0x1442d8aa11486 0x224c4458afb158a) (w 0x78c3b38729111a 0xdc1ea86e91ebe 0x38c01e800d004e 0x7541d78f3e8083)) (q (w 0x234c04e80151e46 0xff42298651028a 0x62c47e87d707f2 0x1ab435582810516) (w 0x255437a86030d3e 0x1dec01784870926 0x289439d86df06da 0x216c5508a431b6a))) (q (q (w 0x224c4458afb158a 0x19dc3b38729111a 0xf401386e9006e 0x1042f780e303c6) (w 0x360a006c3d5001a 0x1afa01ecce70256 0x21bc62286cb1852 0x1f1c37640418602)) (q (w 0x23144e482a50082 0x19dc302803d133e 0x23dc1f687670ae6 0x290c449885b15f6) (w 0x276c5628a251116 0x288c394888d000a 0x5341d2403d87aa 0x1f5c1798e23100e)))) (q (q (q (w 0x6446282871392 0x180c4cf871904ba 0x211c40f89550dea 0xdb401e84910926) (w 0x290c512873b13b6 0x2bec562800510b6 0x1ca444688931116 0x3451186770ece)) (q (w 0xf543028037004e 0x661b18d10801b 0xf54013cab113ed 0xf61528534806f) (w 0x223444588370882 0x1b74006404187aa 0x39040b68326801b 0x3a8c129824d0e26))) (q (q (w 0x18942798379011e 0x273418489f081c7 0x3b143a3412b9322 0x2bfc3a98bbd02a2) (w 0x288c0308e1b1f16 0x5361ea8a0d0bbe 0x23cc00c8cdb0d85 0x338c4fb401987aa)) (q (w 0x2f04031415b87aa 0x2cfc375824b057e 0xa944e3815b0a06 0x101433488f3028e) (w 0x1904374801913b2 0x28345dd8a9b092a 0x661ea89b3133a 0x2a94460805115fd))))))))) (q (q (q (q (q (q (q (q (w 0x6450d817b129a 0x2a8470d8061029a 0x222c57d8b0310ba 0x1ca41dc888d1126) (w 0x177c511899d1366 0x661ea800d141a 0x1462798b110719 0x1baa031c38d157a)) (q (w 0xa7402881871ca2 0xe34751858f0d16 0x1d4c19986fc829b 0x396445b873b14da) (w 0x2bec56288651542 0x223444581b70366 0x1ca454f8aff01aa 0x26ac4d689891d0e))) (q (q (w 0x3562a0800d136a 0x223446383ed132d 0x15045eb87291b06 0x35600c800d01aa) (w 0x14cc6e385c51581 0x13e427d84fd0802 0x1bac03184b28367 0x357c0dbc503167e)) (q (w 0x383406a80451342 0x1ca444589891486 0xf544da800d1356 0x10e41f48014808b) (w 0x10042418dc71b6e 0x2843f541d5861a 0x106434f829b1b62 0x6dc07883bb1fca)))) (q (q (q (w 0x344d58b15029a 0x33dc4d3889310ba 0x383439480451346 0x1161ea80d5001a) (w 0xbea005c1e90015 0x65c472800b03aa 0x1ba4002899513a2 0x20dc15583ee836f)) (q (w 0x14620f4c5df09f2 0x1b6a129c401061a 0x1bac234870d0872 0x94a12ec4830b5e) (w 0x2a84449885d03d2 0x10143b7888b1062 0x223457d81971536 0x524322856284c3))) (q (q (w 0x205c3aa82311712 0x7b411985a31036 0x10f41298c47128e 0x1e8c562882b106a) (w 0x2bec0cb8a9b080a 0x11b40238d448293 0x7b40f788230fb2 0x11e0cb882b188e)) (q (w 0x2344023840104b9 0x27340a480f113ba 0x2f2433482610302 0x145628641032e) (w 0x177c42e80610dd2 0x2bec3b781b70f46 0x224c567888b1542 0x2d7a023c729111a))))) (q (q (q (q (w 0x26344c881e903aa 0x6dc2ef8061008e 0x224c42e8acf000a 0x1dbc44588311542) (w 0x11e394888d15f6 0x534472800b03b5 0x144ca89d1032e 0x222c5508893159e)) (q (w 0x1ca44468afb0ede 0x1b6a005c0470dd2 0x1bac385870d09d6 0x175462384008293) (w 0x5140b685b70e8a 0x20320dbcac51056 0x4842a88191059a 0x31345ea8a7b0e76))) (q (q (w 0x18c07881490cd2 0x1843d181b70dd6 0x2174023800b0bbe 0x1dbc4458aa11126) (w 0x2234562882b15f6 0x122005c00d0e52 0x15440f686e1038a 0x1d9c0cb884700ae)) (q (w 0x20ac50489950cee 0xc342008baa808f 0x18457d876f03d2 0xd1c77c40578bbe) (w 0x38541e481a9057e 0x251c0a288d30b46 0x2b14415876f188e 0x360c33480051b0e)))) (q (q (q (w 0x65c54d84050bbe 0xf5402e899915f6 0xea41fb8aec8353 0x113c1c98477044a) (w 0x6040d48401086e 0x224c42e80571c5a 0x222c4188a431542 0x2a6c20280051b0e)) (q (w 0x11c02e8999032e 0x2b14581876f0016 0x114394888d15f6 0x3400c80d50c82) (w 0x946a2400b87aa 0x8ac3c087d9080e 0x311c41b81ef0466 0x2b14423882b09f2))) (q (q (w 0x65c54d8ae10bbe 0x3c40a4402595f6 0x10040ea8483008f 0x2cfc04a4057861a) (w 0x3c44f581490886 0x6043ec814d1a8a 0x311c01281ef13f2 0x224c42e8acf00ae)) (q (w 0x144ed882b0ede 0x19a454d8ac5108e 0x65c5708a1d1792 0x223457d8a0f133e) (w 0x64006800b0e52 0x592005c04501aa 0x1efc4328dab0376 0x27da00cc06108aa)))))) (q (q (q (q (q (w 0x185441280190fd6 0x1d4c20c859d02a2 0x3e2c50a811d15fe 0x224c42e888d11e6) (w 0x288c394888b1542 0x1e200cc3d5141a 0x27dc6d5869f186a 0x31b4375402587aa)) (q (w 0x3afc3424045986a 0x1004022829080af 0x1ca44458aa1004a 0x18ea012c3d513ee) (w 0x2c845528aff02a2 0x27dc0128a1b129a 0x386c00c888d11e6 0x2a84511889310ba))) (q (q (w 0x28342ef87291116 0x187a012c3d503c6 0x8aa06ac38d157a 0x19143428837123e) (w 0x23cc228845510d6 0x64457d8a0d0bbe 0xdea08ec3d50332 0xc8c19083950d12)) (q (w 0x234c2d189c70eaa 0x17f20b2c3d5053e 0x20dc65180a9091a 0x191402a840b103e) (w 0xcf422a811d0f5e 0x23cc0c5819102ca 0x20d457d8a0d0bbe 0x1561ea86e90c82)))) (q (q (q (w 0x1154435822b00ad 0x15e1ea88f308a2 0x7dc1ce84d513b1 0x5244e3875503f6) (w 0x51446985a302ca 0x2344334849500ae 0x2bec02a8a7b0c02 0x386c521888d1606)) (q (w 0x2a84449885d00c2 0x28342ef87291116 0x76c1ea86e90c82 0x1561ea80d513d2) (w 0x253459088a915fd 0x6401280551436 0x288c449885d1c36 0x177c394888b1542))) (q (q (w 0x2c1ea81e3141a 0x661ea800d1366 0x1fac7bf83e91a2d 0x22ac7908a7a804b) (w 0x940ff8e0b0316 0x15606a829f0646 0x238c4d58211140d 0x285a02bc019001a)) (q (w 0x1c0a054c9b507da 0x168c60f87551a56 0x34cc054835f128e 0x1dec09685230726) (w 0x207c39d8405047a 0x2a843b78e5914f6 0x222c57d8ac510ba 0x1ca42b9888d1126))))) (q (q (q (q (w 0x345eb805717aa 0x1c202bc0190a82 0x2a62798c35174a 0x47615e810502cd) (w 0x5bc1bb80a10ba9 0x241a050cc4d0b26 0x2c4be872902d2 0x640068a0f00ae)) (q (w 0x10e41fb824e82cb 0x1bac234800f1cde 0x2fca0b3c4830226 0x1843d187450b82) (w 0x6a65628d230bbe 0x22340d483691ae1 0x222c550889310ba 0x8f42ff41a98e52))) (q (q (w 0x12ca0dbc6830e76 0xf8a0ddc72902d2 0x26ec191807506fa 0x272a0e2c29f139a) (w 0x89405941d58d26 0x2ce388882709e2 0xe540e281d50142 0x168c46986eb0eaa)) (q (w 0x311c0f48745028a 0x5a414f81a90376 0x217403088311486 0x6dc4458aa11126) (w 0x1ca44468afb158a 0x5a474041bb8bbe 0x59c53241c58e52 0x10040ed81c5000a)))) (q (q (q (w 0x2bec3b781bb061a 0x34394888d02d2 0x15c005829f0032 0x35425c416582ca) (w 0x59e4c3854913f2 0x2a0b4c4ff0c95 0x15e0b2805702ce 0xf2470a8ddb057d)) (q (w 0x5960a285a311a6 0x1f7414586ed0ada 0x151418081ef13de 0x216c0f1804902d6) (w 0x222c5218aa11126 0x361c4158afb0ede 0x1cec0968a0f000a 0x1ca44468ac50cee))) (q (q (w 0x1261ea8a090ece 0x194413786970139 0x23f43eb83f907fa 0x255437a869f0516) (w 0x1b7c01784870bba 0x1cec09680490aa2 0x283c50386770ece 0x224c42d81e31412)) (q (w 0x2b14415888b1542 0x1dbc1f680051b0e 0xf54394888d15f6 0x146c0b28946805f) (w 0x2bec3b781e9188e 0x146c38ac51056 0x1261ea85df00c2 0x2bb20b2c05d04fd))))))) (q (q (q (q (q (q (w 0xea41fc83f70406 0x10dc2278477044a 0x124186840102ca 0x224c42e805d1422) (w 0x222c4188a431542 0x1dbc1f680051b0e 0xbc394888d15f6 0x12943bd404987aa)) (q (w 0x1cec40f8191025a 0x19dc3b380f515c2 0x2234562882b15f6 0x28720b2c5df0e52) (w 0x1dbc01781650092 0x3834394888d15f6 0x34005801900ae 0x152c4be400b87aa))) (q (q (w 0x24e4503401993c2 0x238c394888d07da 0x1292017c3d5141a 0xb4c0a38363031a) (w 0x2d444580410e36 0x1ca41ea8a1511e6 0x2c0c5e48b990ce6 0x285401785df15f6)) (q (w 0x2cec1ea899d1b02 0x2c00683b71776 0x554303404187aa 0x1061ea800b0082) (w 0xa9c1b28bbf12dd 0x12649e854912ea 0x3604024893d0255 0x36042a0802f0072)))) (q (q (q (w 0x15e0aa80788093 0xedc02080390092 0x9a020c00b001a 0xa9c01e402789f2) (w 0x9c5e1403d87aa 0xf541db803d016a 0x2c00683b7005e 0x150c33b80f4804f)) (q (w 0x20dc1668f76807b 0x3d7c2ff83b7158a 0x39541ea8afb0bbe 0x5944f984f9007a) (w 0xbc05a8afb0ede 0x2c020800d076e 0x275201ecb3b004e 0x2bec002876f02ca))) (q (q (w 0xf42da8e111676 0x2c1db802f004e 0x2b7a005c041001a 0xff4120400d8a62) (w 0x10243448638804f 0x31140df823a805f 0x1f4c0c8817c807b 0x177c11983010c8a)) (q (w 0x107c0074041854a 0x87c101806d07f2 0x44c6d8838306ae 0x1664007402f805e) (w 0x1261868113005e 0xafc0a4807501e1 0x5340508503167e 0x140c59f86eb0496))))) (q (q (q (q (w 0x2af402240758142 0x1a0c21940458c3e 0x9bc1fd802681eb 0x9e281802f0226) (w 0x2672017c3d513b1 0xf5434a412b87aa 0x5961ea869a828f 0x27a20b3c3d513ed)) (q (w 0xf54511417d87aa 0x6ee1ea8a0c831b 0x26120dfc3d51435 0xf544d941c587aa) (w 0x52e1ea814a83ab 0x28520edc3d5138d 0xf5447941e987aa 0x7ee1ea88fc83ef))) (q (q (w 0x3f62108c3d50875 0xf547af423187aa 0x93e1ea8fa88477 0x3e2a0c9c3d50325) (w 0xf54706425387aa 0x9861ea8e1484bb 0x38b2131c3d506f5 0xf546ca427787aa)) (q (w 0xa361ea8e688513 0x3822148c3d51299 0xf546c342a387aa 0xb361ea8498857f) (w 0x38e2169c3d50b01 0x2f216dc153035e 0xd341a98edf04de 0x17bc44d801d0c42)))) (q (q (q (w 0x1914115879e803b 0x17f41198191080e 0x2f64288b850bfe 0xaf46dc81051be9) (w 0xcbc1fc8c1285c3 0x6ac0a942fb844a 0x24dc1d082f28613 0xa1a179c6ad0ada)) (q (w 0x1f6417986ed1862 0x13e401c813e850f 0x191424f8dc885e7 0x14f2190c2a71a92) (w 0x9c2ea846915b6 0x9e2818401086e 0x386c2e08bf308ad 0x1442c88ad00c2))) (q (q (w 0x18422943258bbe 0x2174193c8ad11d2 0x1c743ce88370fe6 0x2cc44748456865b) (w 0x1042a787ed115a 0xa942d58137065a 0xc94168807502a6 0x5642bb80f503da)) (q (w 0x53c34086830c82 0x4d42ef814b0cee 0x1e7c3fa8168864b 0x2c8c451889d0322) (w 0x564168807b054e 0xc9a03dc13d0296 0xcb402087ed10b2 0x7b42d582a50bbe)))))) (q (q (q (q (q (w 0x311c193c1370083 0x4d4320814b02b2 0xcb603a81530662 0x7b40c88b690005) (w 0x13fc44f8453009e 0x1e7c55080610a02 0x22743f187ef176a 0xa942d5832d1146)) (q (w 0xc9403d807502a6 0x4f40ac81350bbe 0x9c34086830c82 0x2c0a58677029e) (w 0x168c13384568007 0x1d543a98ae301ea 0x58c3e288ad0aee 0x3d60cb80051646))) (q (q (w 0x7475183d70ba9 0x2c47538f7f104e 0xb4400ecd8500d2 0x17bc360815d01ea) (w 0x9c001834f012e 0x5643348677029e 0x140c005813d0296 0xc8440f81688007)) (q (w 0x644428879f0fea 0x22740308e1b0332 0x21644568c831146 0xa9c00283651c62) (w 0x25c0ae40b18bbe 0x2c46418135032e 0x140c0a5815906ca 0x15dc19340b18c82)))) (q (q (q (w 0x19040a581590aea 0x227c03086ba81eb 0x1fbc5da8aa10bfe 0x227428084ff10a2) (w 0x3d439c8d491146 0x177c0a982a50b56 0x52c1b5813500ea 0x7203ac0b105a2)) (q (w 0xd3c04b85ef0d82 0x2c416880a100ea 0x140c005813d004e 0x2adc0a9401d8006) (w 0x5cc6a78219113a 0xb0409e814b05a2 0x140c0944027829e 0x2c628183c080eb))) (q (q (w 0x215432281b10f35 0xa940cb85ff1d86 0x1424712812481eb 0x85407a8651013a) (w 0xc040f682330fa6 0x140c2b985750aee 0x27619882570c82 0x1eb40f784890f29)) (q (w 0xb5c44f87170da2 0x2a8440885ff19ce 0x21443f187ef10b6 0x1ce445188a5113a) (w 0xa940da809d06da 0xd7c60e80b102a6 0x1d40ae81971906 0x95c013833104de))))) (q (q (q (q (w 0x740a78193069e 0x52c0ac800306d6 0x140c00582c1027a 0x21645c881348007) (w 0x52c0ab83ed115a 0x1b1200ec13d02b2 0x10dc2b78665046a 0xc240ae40278802)) (q (w 0x320c44e8197156e 0x4f40a583651c62 0x7aa03ac5030016 0x189c3a480bd10ce) (w 0xdb40638908813b 0x340c44f839f013a 0x4dc0a18153054a 0xdac28181f30356))) (q (q (w 0x52c1f688ad0fda 0x9bc013813d02b2 0xd3c005807505a2 0x4dc2ba86b280eb) (w 0x214c1b688a516e6 0x65c5e981431906 0x9c03a815d01c6 0xdac10086e9003a)) (q (w 0x55c1f687c503ca 0x2c09e81590296 0x65c1b68c82804f 0x1f5c337828b03de) (w 0x18bc3bb84530286 0x167425a815104b6 0x2e8c65686ed12aa 0x9c0a7819307b6)))) (q (q (q (w 0xdac1f68875115a 0x56400181e502ae 0x2c160813d0296 0x5dc1ce804e8007) (w 0x34640c184fb09fa 0x49c3ef87f5175e 0xa9c0ac85511a5e 0x52c09e82d106ca)) (q (w 0x9c2318d54804f 0x16b438884f1082e 0x1e4c20d869f0c1a 0x19a414f861f0286) (w 0xd9415386810d06 0x22b470d85df1972 0x124168800510b2 0x2c0a5813d0802))) (q (q (w 0x2ebc296860c80eb 0x2c8c3ef8755004e 0x5740cb88fb02c6 0x22b465c8e1b00ea) (w 0xb44153800510b2 0x177c09e84010092 0x2c0a586810d06 0x379435c85c0804f)) (q (w 0x1ec15388030aee 0x4f40a5815905a2 0x1d627c859f0bbe 0x159203dc61f00f1) (w 0x5bc375804b1f22 0x13cc6db8c6d18f6 0xf9c03c809d9b8e 0x8ac5f5871c8163)))))))) (q (q (q (q (q (w 0x1ec0ae81970162 0x15cc39b85770466 0x19a409a85df02b2 0x13e40a586810d06) (w 0xdd426840c7827e 0x2eb207acea3053a 0x1f8c62b88110e62 0xdb462388a3113a)) (q (w 0x3d4058822b0466 0xaa41558153074e 0x167c0a58159054a 0x5740cb813f09f2) (w 0xd7c442855c8163 0xfc02f87b502a6 0x65c05887b1106e 0x1d4063807b02ba))) (q (q (w 0x1a04013859f09f2 0x4f40a586690d06 0x177c3748641027e 0xcfa013c00b026a) (w 0x102c23a87d101fa 0x17f427d84fd0286 0x21443cf87f50366 0x227465c8e1b0322)) (q (w 0x21644568c831146 0xa9c00283651c62 0x52c1b585df02b2 0x17e2008048807f) (w 0x1041f2832302a5 0x3134090816f06ee 0x56414f807b026e 0xb4402f814b06d6)))) (q (q (q (w 0x190409a8027007e 0x106005813f027a 0x8ac3a3841d1cd5 0x8cc45c88f91c36) (w 0x2a8453e8831175e 0x3b0c641884d06da 0x1040ae81971792 0x52c1b585df02b2)) (q (w 0xfc168805f09f2 0x4f43208135004e 0x342a020c00b027e 0x1ce435388a30912) (w 0x167c27c80410aea 0x9c01f82d100be 0x4f40a581350bbe 0x9e320800b027e))) (q (q (w 0x58c3ef87f51679 0x19840ae820911f6 0x17bc0a586690336 0xb6c077403f8d82) (w 0x65c0ae86270356 0x1fb401f8c830316 0x17c168800506ca 0x2c09e814b09b2)) (q (w 0x66c0478078807f 0x1af2020c14b0cd2 0x1c611815302c6 0x1e09e814b06ca) (w 0x18ac389834b1899 0x1d6360829f0c4e 0xb4403a80e300f1 0xfc2cf8041000e))))) (q (q (q (w 0x9e005813f004e 0x37f40118e5d09bd 0xd7478e809f0546 0x227c019403f8bde) (w 0x10042b4803e8067 0x1f3c081403f861a 0x22e43cf85c50bd2 0xcc0a9803f09f2)) (q (w 0x1fd42d28d8b0322 0x1fb44568c8310a2 0xd940bd88a3113a 0x5cc1538d4f000a) (w 0x190409f815905a2 0x19dc1b5805d0326 0xb040018027029e 0xce005814b027a))) (q (q (w 0x120c2b482fb0029 0x1062f7830d0802 0x1d66d58c010ad9 0x21443f7885b050d) (w 0x1ef403a88af1162 0xb4c2ba857703de 0x78c4628153054a 0xdac2f7805d02b2)) (q (w 0x1ee0a5814f0cee 0x9a436880091cd5 0x204443a85a51172 0x213457d8aa11062) (w 0x19dc38c822b0bfe 0x4c4f90b3e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,188421),(1,139652406607928),(2,229256563482677),(3,596756921043035927002277986363),(4,4427231505763690739193501740542964945110990852),(5,12080586808),(6,767559398163400250955231846438),(7,990907380299677786),(8,1053968765165699183),(9,17114521783),(10,13825851550),(11,93392545056452468608761875),(12,126457259958374),(13,734173611150237787),(14,8634112172619945992312),(16,1148550410560585886),(17,1040435979809530006),(18,8892389107651224985769),(19,8892389107100260753464),(20,594282251772249043400117379253),(22,945895610935841346584558051418),(23,12483264570),(24,17114292407),(25,1144043510452092984),(26,1062978718233084015),(27,17113776214),(28,17114734807),(29,1044962122311327945),(30,6288175920189858475852600642519087),(31,594282251772244526056527437914),(32,129208119943258),(33,130307631521961),(34,132506923376809),(35,72846488553456568376819870),(36,1085496717578035290),(37,1376393),(38,1638537),(39,36270652577777240387076114),(40,8892402629997462479049),(41,1058457525413044379),(42,484602138316584779571245909849749123809383),(43,140203907530921),(44,1842014031989407748),(45,112162334195881),(46,69827377897575),(47,132506923262042),(48,14094924830806597451855),(49,1085498367852339401),(50,104466155479210),(51,8523364151435506139315),(52,72846562340419668203036763),(54,13691617436),(55,23576378033471526839533598),(56,8892267502764704694441),(57,8855486597460204495008),(58,118488824206725254409281591),(59,115465624213969845684224041),(60,1753288),(61,326710123002176765928636664816314297548853),(62,5152326321276437761903502184808539),(63,106664775925909),(64,1058445429308670101),(66,115461787755116711727906910),(68,140202095337641),(69,102266796179507),(70,33854018603831621241389086),(72,14429814932),(73,115462412607660),(74,108208232837426736717086790),(75,8892389116448459079849),(76,8855283933276875825312),(77,128656283213930),(78,4888645093211473667203989610447016),(80,1085497818096525499),(81,115462211207324),(82,963871487609348259),(84,108207753091484127723315298),(85,126033542186047456325828627),(86,968384433018544307),(87,15906521293),(89,72846562344939210950533296),(90,2089050),(91,1080963974248136761),(92,14967005335),(93,66498668621144953944506458),(94,69953158846806324796224751074602614788),(95,4523507243426900333519524429250708),(98,19940002152909658126813678543464284181),(100,120959769419938),(101,918840988759589026),(102,229261395722338),(103,13020618931),(105,815246651652620424),(106,1085496717242605737),(109,109964183380130),(112,235234602431854789055859638276),(113,132506654941352),(114,1638524),(115,968380584794800279),(116,77076954046240843734728855),(117,100066498166935),(118,117658684211351),(120,128108541313192),(121,1040453574143320233),(123,1040449724912951465),(124,102816485294239),(128,102816485286052),(129,52178243255090629814032643203130474515),(130,100617260753065),(131,8892393622246639665310),(132,1085471976418877609),(134,963872586918969395),(135,131957033582760),(136,99517749108905),(137,1085496715363180634),(138,933477516467655690684717408312),(139,102816485318825),(140,945856012896276417818991091803),(141,873801142919979098),(142,968382784086663337),(143,1728674),(145,13490290850),(146,131957033337000),(149,11275305000),(151,8892402629445827387555),(152,1896075923175432265),(153,131957033582792),(154,15436021862),(155,983064),(157,130306960507064),(158,12080578612),(159,14362280022),(160,8560113508450185797768),(161,13422755912),(163,16108069098),(164,1085497268340850846),(165,1015928),(166,1085496717242605755),(167,16107110512),(169,12214796342),(170,140203907424425),(171,15704457322),(172,983045),(173,14362312825),(174,11275272232),(175,8707921672961913077850),(176,8855473075662380572712),(178,130307833036972),(179,14362312790),(181,4612231016110814240824),(190,13422788680),(191,842272647664648340),(192,14160961622),(194,12618469245762616877138),(195,8892393622247512080545),(198,17046683772),(199,10920724719606218145827),(201,139654084739192),(202,195720250761257),(205,1085494515131719789),(206,1085479673134489769),(210,855785096552456355),(211,94569275629730),(212,314474553374925533617156718596),(213,1085494516071694505),(214,968380585264734377),(218,38387563989156953713926185),(219,1711563579859943469),(221,15436054630),(223,16107143280),(224,93695551441256352714137625),(225,172884214037722246071604999626678025388036),(226,1015832),(227,7527145379918016315512),(233,8892393595856011739300),(234,12080611380),(237,12214829110),(238,8523359625288574517302),(239,4665513812750333788452296886345887),(240,596758434229916222437499134114),(242,15704457325),(243,11476992165),(244,15704490090),(246,1747438439814627332),(247,1769956437951479812),(248,89463204123841691059011609),(250,1040444775902650537),(251,1015813),(252,13208949749344904347686),(253,8855509141299683492042),(255,8892159402627806052516),(256,15704457315),(257,13020651699),(258,70124486750208470048587912),(262,1053941276972236857),(264,15906717853),(265,8781708649256080195674),(267,71333560175305834697695396),(268,1058472920454979753),(273,15237848374478392541266),(280,837769594772881471),(281,1783467236833591300),(283,14161297498),(284,117661166960761),(285,16108044397),(287,112163206635689),(288,999914579554418778),(289,1603402427716698215),(290,842272647731691668),(291,16174915744),(293,1071986469458370723),(295,108207494967663788335030396),(297,1053968765165731951),(300,7221122197631046786033854966964372),(302,1144046262183952436),(303,1342104577746755623),(304,1144046262183968822),(305,1067465274625032368),(306,13208440772759499907141),(308,210015244501039),(309,846779546632339631),(310,1148522370866520241),(311,13825990843),(312,122059884953756),(313,100067035119783),(315,1144046262184230998),(316,1035932929870848162),(317,1085497266528444583),(319,131955757621360),(321,264946674236677399775751061508),(322,2576175541247758906271572494196740),(324,1080990367828926536),(325,14094681636423095124008),(326,139654084739096),(327,8671010164369006223542),(328,1144046262183493743),(330,17114587310),(333,1085498367852478669),(336,98967321255976),(337,16108069021),(348,127007687352483),(349,140200014946470),(351,1144046262184001594),(352,17046683768),(353,1058448727910678691),(354,13020602547),(357,15532703504998559531061),(358,1878103307315519541),(360,12483231802),(361,326710122900616150295621674408792226717746),(368,968387182133174441),(369,990895834018422949),(374,321265605030111418931814123033826539511898),(376,1035941177416278213),(377,1148550404184432723),(380,1148550410157858974),(382,102266661453881),(383,69823399110542519138967730),(386,71939794188743397942329500),(389,12215287865),(390,1728602),(392,1085497817156591772),(405,15436791910),(411,948299853193923863182257569851),(415,6369414459848786694579663816376346),(416,132503433552041),(419,1062952328142102692),(420,918833841128571028),(423,15503909071),(424,927844889882189994),(425,1071983719337189542),(430,1040455772226904233),(437,563009330807742509),(448,1603410125640269892),(452,1085495068310757552),(453,132505916776608),(455,8892389092256921264297),(456,22971509232241996432949276),(461,103366375415956),(465,463044283272051745643356241956),(472,101167352119455),(475,17114234932),(479,140203907539131),(481,17114734775),(482,1144028117624897718),(483,945866435821330612),(485,314474551788383930695167729668),(486,8892402629995650343097),(488,118790096345335697382801426),(492,8892393620046274273449),(493,1080992561953177711),(495,1085479673134514357),(502,1878069771271315460),(506,14430134362),(507,129206375243866),(508,129206240960602),(510,129206509461594),(511,70126184003808730751205512),(512,1810522),(516,14832738394),(519,124258908389557),(527,14832345178),(528,120959299657890),(539,14967038042),(540,14966972506),(543,22971841336692315527544836),(546,140195786039347),(550,14966579290),(553,213860246470686),(554,217708537167902),(555,215509513912350),(558,990907380635557978),(561,14765555733),(564,999920077649428570),(567,846779546229661850),(570,1787965338231652356),(572,927853687049044059),(573,9371950409822925733979),(574,14899822682),(575,1855551773201621045),(576,8560329682882506670243),(577,990907379293085786),(578,1144014369366941753),(583,14764515349),(589,1058449279075770522),(592,1080992561818959981),(593,1085495068377850032),(595,8117513259417108389978),(601,109963243364404),(603,65974523306025),(607,17114685655),(609,145657137991884338798340874955976585134084),(611,1080982122096296133),(612,945895605918218872143764873306),(613,72846340826357950729044137),(614,8671010159969147633827),(615,8670969634721139122266),(618,102816686727334),(621,14765252698),(624,4685981960857706684457),(626,109959216554009),(631,72846562326900073295118510),(634,36890438106233167523906686538524901532),(642,132507192058017),(643,1040442027123564713),(645,14832468058),(647,8892299027961089433764),(649,927844889882149018),(650,132504641413231),(663,124826276740063985788190775),(665,1769950939722170372),(667,579414578224627323080579235991),(668,945856013819046017100032434303),(672,15704498285),(678,117653516001333),(681,113945944534685603877838852),(683,92367097372725),(684,8670969634721139105882),(688,1040452473692020905),(691,33249445018061265269309482),(692,1058466872805679194),(694,1765480880501809182),(696,15385147566807392395317),(702,126036235554810600135753747),(703,17113743462),(706,4685981960859585994825),(707,131407411994782),(708,39216992813908486969379110500464689242),(709,999917328266600627),(715,108208269537226011607654473),(717,1071984270166532259),(722,1720444884227907663),(724,3505286745255513014302),(726,1071986469458436186),(728,71939794188743396801601717),(732,950362887817699497),(733,93695551328666362029875225),(734,1058470719619793077),(735,7158183478496469524629),(737,4132421980222996709406),(738,1765480878152605755),(740,1040446976201138371),(742,132505916743775),(745,1085494518219350191),(747,60150000970799032473778193407108415506),(748,1040449174016286883),(749,1085494517212569769),(756,216060678782980),(757,108207494967633548543713353),(758,990891435367874716),(762,116010826260649),(764,1603402427716698219),(773,8670915573931478237348),(776,14094456504273301127192),(779,520012608485546825750212538089488433618981),(780,195720317796387),(781,1080973869852786775),(782,70126220951342273325949111),(783,132506990485673),(789,1085498367919579305),(792,71032730672951778725888163),(794,8707921660866949849258),(795,8117513258315449270362),(798,1058472919515553882),(801,486442641329258546),(802,1787979085415464964),(807,57491017589530227767376192838092308498),(808,213861655527428),(809,71031550094847359164178591),(810,122609372348506),(811,1143983582705295413),(812,8671010156670679965865),(814,1058472920455127223),(818,14430027866),(821,8781708652006201696422),(823,13577312605488443662409),(826,98967321780281),(831,14021182889409192509485),(835,225328059175747842285173432324),(839,8523413693781193023670),(840,1040449723570733205),(844,8671010164369006182581),(852,8671010164367127126106),(855,8523364149235744694450),(856,13355929156956256428111),(867,628946084029451141942318932021),(871,1751948089373245444),(872,970660456792886996737064288286),(873,17114685671),(878,2089191),(879,107598382883825814625296388),(885,132507192090782),(910,237501088940082),(911,8855491115349254373432),(927,1144042955796766744),(930,567654465922341199449848743887566182514692),(934,93694961032856002720219161),(945,8338784108061866098851),(947,563016481458847800),(951,23892639749),(955,127008492937417),(956,208922913775708),(957,3431499763461975801860),(959,1603343596931948585),(961,102816485286051),(963,114855332398787750544638024),(971,126458199482470),(974,233103042428978),(975,231453774987314),(977,229256563843149),(988,1040456320841851048),(993,23576045938032805247467550),(996,132505916858575),(998,3186987),(999,3219755),(1002,2662699),(1005,122060556337311),(1009,3449141),(1010,1058461374173585557),(1012,3547445),(1013,14899929286),(1015,3449143),(1017,3547447),(1018,3383611),(1019,3416379),(1031,1612398075589779559),(1032,3383643),(1033,126456052408487),(1035,3252549),(1039,195719647174733),(1042,3219787),(1051,229254751731762),(1056,14094344349),(1058,1040452474631692470),(1060,102816686710948),(1064,3449189),(1065,3481957),(1069,3481969),(1070,3481959),(1074,3416427),(1076,3481963),(1085,11437373172956055117849),(1087,4686036005156035461182),(1091,14094366384452803477528),(1092,140203907711177),(1100,933443363427690749586840150057),(1101,103366643867802),(1103,115463853326510728799469599),(1107,1720444883556851791),(1108,14429184071),(1109,12080996517),(1113,8855491066420986871864),(1116,1720444882751512638),(1120,4464607518428148195369),(1122,127006143865001),(1124,122060556198073),(1126,933445176189055215596311224344),(1134,104465887043750),(1139,17114734803),(1146,6789217068525479542932),(1151,132505178398901),(1159,1085482421309481096),(1161,7896062250843532247191),(1163,1058472920119468213),(1164,846776247090700436),(1165,1058472920119435445),(1166,1058470169394167970),(1172,1071984270166769859),(1173,1058470170266607778),(1174,936859236700807304),(1176,17114292398),(1178,115461787683056913834795062),(1180,2089195),(1189,120960037855394),(1194,1657393389933281360),(1196,1040456321110311093),(1198,196828621234246),(1204,124258908299445),(1303,544989436484976690),(1304,13355951675504417628234),(1310,1720444884026351671),(1313,3383607),(1314,4464575970687882510377),(1316,1612350796187099174),(1320,93695551328666912121307177),(1321,93694961032856553415655449),(1324,120960709140681),(1326,71939757146614470708412578),(1327,591806371509156780774545195171),(1332,3383659),(1333,594249001847615632919595925564),(1335,16175046833),(1336,1630365194897940522),(1341,195720318345252),(1347,118211459940511),(1349,1085470876437389472),(1351,127008023060630),(1354,1085471975949017248),(1357,195719982514212),(1359,544996034964029478),(1360,3383679),(1368,2089175),(1369,17114521750),(1370,104465887043734),(1371,124829523920987902091657271),(1372,33249260510079333622497321),(1378,3416445),(1383,3481897),(1384,255045269985431156882185461785),(1386,102816686727318),(1388,227057674731582),(1392,1603350194404778020),(1393,210015244378174),(1405,3416421),(1406,13208377722364716834889),(1415,113262516822174),(1421,196819494158374),(1423,196819964190790),(1426,140200014946454),(1430,17114521790),(1434,3137917),(1435,98964167139369),(1439,118211594346655),(1443,118211393167510),(1451,127008828203157),(1465,208915598762076),(1467,107214598815895),(1470,13356212885382383886439),(1476,178125917454405),(1478,1035896640953155644),(1481,486442641329111076),(1482,210563725279268),(1483,242662544862056433569967185945),(1489,1720444884228071518),(1491,572019282264277054),(1495,227055728476210),(1497,9372026955617991974970),(1502,13208364209366475661353),(1503,32644797429120939409686569),(1512,855787295844262058),(1513,1603350194001715241),(1514,563016481123303480),(1515,15705358435),(1516,12215083159),(1523,130304879992992),(1526,14765711508),(1529,1720444882751307807),(1535,38387564232380472663433271),(1536,1720444882482815007),(1539,120960709165215),(1540,15772180658),(1541,11585127268431583174682),(1542,8523251547150365376681),(1543,13135541006139197554724),(1550,1058450378654703779),(1551,1720444883825385566),(1553,4686036004055584063548),(1557,129206710608035),(1562,132507124703401),(1564,13577312605488510738501),(1565,1085498367650930864),(1573,8670825501939333480621),(1574,132507057873052),(1582,118211460325536),(1586,1720444882952609847),(1587,13825851553),(1590,132505916743839),(1591,1603407919570575428),(1593,89462576903015238763577379),(1597,1035950524204638402),(1599,103366375415972),(1600,17114448063),(1601,4612172440176251281444),(1603,8892402629444485013660),(1605,1040449724912943267),(1606,100066833408057),(1607,101167217918109),(1609,8781713157803979694253),(1612,3023205),(1622,1720444884228071486),(1623,1720444884227596335),(1627,15385413319322950934635),(1630,11437553315291949621270),(1634,13208440772759499759657),(1635,8707921672961711882405),(1637,1720444883556589615),(1638,1878059874593038386),(1641,1720444882952609823),(1646,14093884491596361588791),(1650,70729171052474814881349786),(1655,1878059875398467634),(1658,14362935417),(1664,13691756725),(1668,1143983580423577623),(1681,208915598368813),(1682,1603350193733214249),(1686,52178243255081865064906414398525161498),(1696,995364245246672952),(1700,4612172461069388365874),(1701,8191322743263917785246),(1703,1711436585461309493),(1704,14093884491596361850967),(1711,117659824758836),(1714,17114521779),(1715,8781690619463602692265),(1716,13624737989),(1721,1711436585461309485),(1722,1711498158917771317),(1728,17114734827),(1733,1720444884227678255),(1735,115463853326510728799469615),(1739,8781690615065019236521),(1741,34156102471260893316792361),(1749,1720444884026613847),(1752,13691756731),(1754,23891640325),(1755,132505916743840),(1757,129208120172722),(1763,132506051117257),(1769,112162871140533),(1774,1085498367919587497),(1778,4685914397519326462002),(1782,842274297670394025),(1784,72846340749790159054356616),(1785,195721459228708),(1790,1040435979809603753),(1797,126457461932231),(1805,1720571878760570927),(1807,1148518522240180390),(1812,1080990362929963032),(1816,1711436585125765173),(1819,15168364722),(1820,11437553315291949621286),(1822,11437247068867953737750),(1824,132507192058014),(1828,131405465313438),(1829,140200350449823),(1830,115457101728133599696740407),(1831,1144016572014116915),(1832,918837140133249183),(1834,17114685623),(1836,195720318345284),(1839,1080966173539803194),(1842,13355938164705535516714),(1857,88255385108873683681992741),(1861,14430101705),(1873,1810604),(1875,8892402629447102455981),(1877,999917326991343765),(1882,1071984270166909123),(1884,571996610391582624346675658916),(1885,103915929772194),(1886,1085494517682479270),(1889,3984938117768413618217),(1891,8560329699924802691240),(1899,1044949476249747624),(1914,1040456322922389687),(1917,1040432131183288470),(1920,6789190041979778793608),(1926,7674777890300112691336),(1927,117659958976566),(1934,13825990839),(1937,8523323606392395554974),(1940,13135162773048992120900),(1945,824258248886730900),(1958,112162468438180),(1961,102265185853589),(1962,918834941445562517),(1969,1144024264971591767),(1972,6936804533563976687785),(1977,1148518522240229545),(1979,1711499815500619836),(1980,120960239263929),(1982,122059750891705),(1983,14967038126),(1985,120956212158550),(1988,117660227412026),(1992,112713432350856),(1993,1085478024404041864),(1994,122059750891709),(2007,139646433435735),(2008,139652339056761),(2021,13577366650333441122352),(2023,963880279540703287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474094 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364061801705ad 0x8cc0048b930ca2 0x13e41b581ef03da 0x2633b8c8306da) (w 0x7ec036810b0b0d 0x14c09b8009090e 0x226c1aa80fb043e 0x17bc0ac83a7057a)) (q (w 0x65c641835f0662 0x53c33b807b02ba 0xe8406240098296 0x303c16b82f50b0a) (w 0x37c42887e30fde 0x1d43288819115e 0x15d40f781ed00b2 0x3b0c16985e50bc6))) (q (q (w 0x240a982a5036a 0x5740cb8c8306da 0xcc02084f900f6 0x64c33b85ef06d6) (w 0x52c0ac8027029e 0xc09f82c1027a 0x17340a140098016 0x55c09a85eb183e)) (q (w 0x14bc2ed8152802f 0x65c3cf8dc702ba 0x320c451889d0b3a 0xa9c1b28e31000e) (w 0x13ba013c13d0296 0x36c412483951b2e 0x30ec0a9816510f6 0x189c0d5862b026e)))) (q (q (q (w 0xce005813d053e 0x13a029c3a717a1 0x13ec27e85c318e6 0x14c0a98ec31802) (w 0x193435b86b50412 0x2dcc3bd848b0c8e 0x214c1af8a69114a 0x65c5e98c83109a)) (q (w 0x120c720803302ba 0x100400b802705a2 0x7941b58201061a 0x22b442c87ed0f8a) (w 0x5640a5815707da 0x5e374800b027a 0xaac40882830c9d 0x2e4c426836d0552))) (q (q (w 0x5740cb8bd31906 0x1ad400382d10066 0x36ac134869f0022 0x5c2cf84f91172) (w 0x1fb40f2836b0402 0x52c0ab83ed115a 0x1e005813d02b2 0x1dfc4268a690991)) (q (w 0x32bc22987d70516 0x1bb418684010b4e 0xf6c6a88ba30b4a 0x21d44568007029e) (w 0x7940ab836b07da 0x564001813f0012 0x2c160813d0296 0xec40768eba8007))))) (q (q (q (q (w 0x3c740ff830307ba 0x46a003c29f0646 0x72400a8ce508ba 0x2615e8483039a) (w 0x134c626892d0139 0x371c0b7804b08f6 0x5e2798db718da 0xe9c170842f0359)) (q (w 0x172c27a4027823a 0xce124837517ce 0x132a027cea70609 0x39240034075857a) (w 0xa9c1ca8de4800f 0x303409f85dd0802 0xd74283856105a2 0x1ee462832301ee))) (q (q (w 0x111405a82f30f3d 0xc6c0813d0402 0xefc03c408f8016 0x23c4518e3105a2) (w 0x79409e814b02aa 0x23e00580031b02 0x13e416883bf027d 0x65c5df8b9306ca)) (q (w 0x27622280b50296 0x4f404e808f02b9 0xc6c081e50402 0x2c001857f0016) (w 0xff41018512811f 0x276089824107f2 0x2a1a04fc1cf1be1 0x3942058c16d09e6)))) (q (q (q (w 0x5b412385d514de 0x3cc76b40c38b6e 0x2732062c4f3085a 0x31e49a8dab147a) (w 0x10942148f1d0359 0x9f4254826281b3 0x187c74580a90dce 0x2a614f80d5186a)) (q (w 0x22ac4528d750cc5 0x6bc02a81fd10a6 0x9420c8e0b1636 0x9614f83b10dd6) (w 0xbf418c897d038a 0x19d401382cd10b2 0x23c183830b009a 0x8341328b8c80ab))) (q (q (w 0x2164054897700aa 0x177c17e82cd06ca 0x7144be8675004e 0xc2c32b83070632) (w 0x9440b24055811e 0x36428780710952 0x1c627980d50c3e 0x23c18586750966)) (q (w 0x134012405580aa 0xbf4002885900e2 0x23c183830b004e 0xc540ae814b003a) (w 0x4d4047813d026e 0x1d4200ec0550582 0x964568cf50a2a 0x25fc33486eb0165)))))) (q (q (q (q (q (w 0xb341f68571074e 0xc1c2ab829f0762 0x9e18c88c3038a 0x16742cf84011b8d) (w 0x177c013802519ea 0xc642ab89790616 0xc644be8987011e 0x746af801d011e)) (q (w 0xa7c1d88006804b 0x1e04783070616 0x13e42cf83950985 0xe242b984010276) (w 0xbf41538365000e 0x187c319807502ae 0xc2c1838045186a 0xa7c09f81590296))) (q (q (w 0x23c09b831502ba 0xb042ef8079027a 0x1e012801d026a 0x1c04783c30615) (w 0x2cdc25b813c800f 0xc2c0d582a1003b 0x1562003c007011e 0xc64005402587ea)) (q (w 0x169c6694027838a 0x2c18c898080ab 0x52038c007135e 0x2cb203ac4830ad2) (w 0x382c23e408f875a 0xc2c21b866501b2 0x5e43e140a98aae 0x1694294860f0c12)))) (q (q (q (w 0x22b43a88ccb00aa 0x2ecc13b800510b2 0xbbc00380a90d4a 0x2c18b80710616) (w 0x2c18c8987016a 0x17403840a9816a 0xc346f680748167 0x2426a40758802)) (q (w 0xc1c186840100ea 0xc2c0548557074e 0x4c4c340098016 0x2ebc23f40138632) (w 0x276c72785df0cee 0x155c2a684f90112 0xc2c05980130012 0x261a009c0710016))) (q (q (w 0xb3c5c94075811e 0xb2c451873b0592 0x27e427c85df0cee 0x4c05980750062) (w 0x2c18583190012 0xedc12e400980e2 0x25f2004c0070012 0x2c00489ab0632)) (q (w 0x4e06c853a8013 0x26004802703a9 0xa4c75c8ebb07b9 0xbfc00a81a50e42) (w 0xd3c2818b3f1e3a 0x19d4013c00903a2 0x1c600583070616 0x30e203ac61b13e5))))) (q (q (q (q (w 0x2264f88f290d46 0x40a054c39d17e5 0xd9405e83d10bca 0x180a059c7cf10a2) (w 0x66475182d9091e 0x64430c40bd845a 0x2f405980ff067e 0xfc05486d10f9e)) (q (w 0x1f8c3fa80890c82 0x228c44e8d8b10a2 0x19dc6a78875115a 0x4344ee800506ca) (w 0x1d417788db03ba 0x2260038009118a 0x22b45d785271745 0x14153889d0bc2))) (q (q (w 0x8ec4e5878713c6 0x359a059c545000e 0x37f4011869f030a 0x20cc45683950ea2) (w 0x19dc00283651846 0x167c2a288c51396 0x224059803f09f2 0x1b1c2ab88c500ea)) (q (w 0xc2c03880070012 0x8e0388d5f0016 0x26d44fc86c71ec5 0x24038800b0046) (w 0x9c11c4023800e 0xc1c18586c70aae 0x1c01181d50016 0x2600486dd0012)))) (q (q (q (w 0x55a005c21b06b1 0x16d425f87eb101e 0xb542b984628047 0x228c20287e90e82) (w 0x13e43cf86430e3a 0xd9442c8023027e 0x177c05a82a7000a 0xa011c14b0cee)) (q (w 0x1f545c440279272 0x1a842b38a3104be 0x9c0ab81f90b2e 0x190c42c819910d2) (w 0x13e441b8b930f3a 0x23c0a9813f054a 0x19dc01182d10062 0x53c09e814b0bbe))) (q (q (w 0x4d400180b5000e 0xdd462540238012 0xc36e8022804f 0x4e2da80128007) (w 0x387c20283c7019d 0x292427c81af0c86 0x4d42ef8013027e 0x55c05a814f0cee)) (q (w 0x1442c8e55088a 0x52c09e803105a2 0x740ae81a5023e 0x1c0c983b3060e) (w 0x4e001830b0012 0x7342da8b3f1a95 0x13457e8205027e 0x47c00981430266))))))) (q (q (q (q (q (q (w 0x216400e815d034a 0xc40ab82d1000a 0x52c0c983b31caa 0xc1c003814f027a) (w 0x2409a80030616 0x14ec4568538800f 0xb442188303000a 0x1c8415e80cf03b2)) (q (w 0x2cfc78e82ff002a 0x4f40a58503069e 0xc1858007060e 0x1e2002c0090582) (w 0x4f400e815d00f6 0xb0400380030616 0x1c36e8009000a 0x7fa002c2c70007))) (q (q (w 0xb140f083f9198e 0x16f414f87251856 0x2962003c0030652 0x3d4c23440098812) (w 0x8fa009c437167e 0x10dc23e802507f2 0xe0200ec0030802 0x101400e80238a82)) (q (w 0x2bec28184010a32 0x2a7a00ec729111a 0x35a40d78813006a 0x15040c5861f03fe) (w 0x101472c86010cd2 0x2bec14f83290bbe 0xd60018729111a 0xe1433481871515)))) (q (q (q (w 0x15cc7518bd50ef2 0x2b1401ac0350a32 0x1ca414f8341111a 0xfe00182bf13a2) (w 0x542c784e30ba1 0xad4082805b1efe 0x1c60018503167e 0x6a42818ab7137d)) (q (w 0x1c4281803f003a 0x223457d876f1116 0xa7c01a401d8e52 0xc394888d158a) (w 0x19dc2b98242806b 0xd450e403f8ece 0x2bec00e8a0f007e 0x1c42818729111a))) (q (q (w 0x1c4472481fe803b 0x2bc171816d0f92 0x42454a84f10b1e 0xa7c1948503033a) (w 0x3a8c2f640358006 0x1d600181a3033e 0x227c41b81bd01c1 0x76c1568c651c72)) (q (w 0x290c665806100e2 0x224c445885d1542 0x7dc2928729111a 0x6ec0c685df005e) (w 0x4c7c1401d803a 0x4e28185250802 0x1bac0a4805101e1 0x1dc4e98051989a))))) (q (q (q (q (w 0x210415f89d1131a 0x2a84449885d0a06 0x6a2038c0031116 0x1ca44468afb0ede) (w 0x32dc0288a0680ef 0x1c42a980771412 0x2bec3b78841063a 0xad400e8729111a)) (q (w 0xc0098503167e 0x32dc0288a1680ef 0x2cfc15a8841063a 0xfc50e80030a06) (w 0x2bec2818077141e 0x14600e8729111a 0x68410e85f703bd 0x24c064858b1ea6))) (q (q (w 0x11f40128d6908d2 0x3e0c28c84050046 0x140c2928401086e 0x8e001888d15f6) (w 0x25d42e181f11395 0x6e469281450162 0x26dc3748e1b114e 0xafc4e8898d00e2)) (q (w 0x2174567888d15f6 0x8c4458aa11126 0x115c6668532804b 0x363c04681b101ae) (w 0x28f471c8cbd0b42 0x26fc04288cd055a 0x154c05481a9132a 0x2a842928023004a)))) (q (q (q (w 0x2bec3b7888b1486 0x14400e8729111a 0x11540c784748047 0x13041f880a70b86) (w 0xbdc5de8837072e 0x6e46928a51007a 0x25401f82ad0bbe 0x283c4e489db133e)) (q (w 0x290c3b780510046 0x222c57d8acf10ba 0x140c394888d1126 0x9ec7bf4023803a) (w 0xf7c03580af04e2 0xc74281884111ba 0x3d32012c00311fe 0x352c138858f0342))) (q (q (w 0x3c741d785b30f92 0x140c4208b3f004a 0x22a43a840258006 0x6340dd8291163e) (w 0x222c550889310ba 0x1462a5817c807b 0xf639480250079 0x76c11882ad1489)) (q (w 0xbc0c6812b007a 0x7600e80230376 0x6dc5ea877b0e75 0x223457d85df158a) (w 0x41c2a040238e52 0x23fc18e83b10cd2 0x227c2d4403d8006 0x290c6328d8f15c6)))))) (q (q (q (q (q (w 0x1c61cc82ad1542 0x133a03bc01d1f11 0xe5478e87550b3a 0x54226847c80f7) (w 0xf41ef829707ee 0xc342008569063a 0x1ec13f80030a82 0x150402e830d0802)) (q (w 0x1e8c4458aa10046 0x223457d876f0352 0xf603b801d0e52 0xfdc253825905d1) (w 0x176001830d0812 0xcac00e803d1f61 0x324001403d803a 0x1c603889ba80f7))) (q (q (w 0x302c4b9854b1371 0x1d141b4873d024e 0x30ac03d807100aa 0x18403b80230a82) (w 0x2174550876f036e 0x2bec56287f70f46 0x1ca444688931116 0x100400e803d0bbe)) (q (w 0x743cb8003061a 0x1dbc0d48f888047 0x8c394888d15f6 0x8e00e8797003a) (w 0xd7c39e8127067d 0x1a0450e800703da 0x37cc57086690a82 0x1edc3e88e8314f6)))) (q (q (q (w 0x340de86cf08ea 0x13dc27e84f909f6 0x20dc521899f036e 0x226457d8ac50fee) (w 0xab4394888d1116 0x27e44ed89c90bbe 0x740118a0f11ee 0x740ad8005007a)) (q (w 0x233c2a989c2801b 0xc1fc82ec803b 0x140db843e8047 0x2bec4738242807b) (w 0x1ca45ea888d0ae6 0x1560068d810a82 0x35944878f9505c9 0x13403a80350b6a))) (q (q (w 0x239c0aa884100f2 0x1d02030c0030652 0x3df447a407186d2 0xbe40108eab01d6) (w 0x9c41c2829d1c96 0xf0c2da8ab31aca 0x8600188e71082 0x117c2e586f70ec1)) (q (w 0x9341f084f30a32 0x210405183851112 0xb9203bc00311ce 0xa542118f7d058a) (w 0x3e4c03b83b51902 0xe14444825109e6 0xc47388410146 0x216030800c80ef))))) (q (q (q (q (w 0x15404280210655 0x152401b4021801a 0x15600681c5006f 0x15240b340218042) (w 0x28c05c85d0810b 0x22ca044c58f09da 0x395413683dd06be 0x236001831d0766)) (q (w 0x320420c895d0ec1 0x27cc2da8e8b0fd6 0x3450489810a92 0x24e010889310ba) (w 0x1d9c39d85770079 0x2b144e88e5f0bbe 0x1ca44468afb0ede 0x8400680b502d6))) (q (q (w 0xab427b8a2e812b 0x29e4b985df007e 0x2bec2a48181007d 0x140c01f40a9911a) (w 0x29a058c88d15f6 0x223404a8afb0152 0x8404687290126 0x30405540a7801a)) (q (w 0x1944175868701ae 0x303c517818b0bc6 0x5c440b82c50c8a 0x1ec0f68233003e) (w 0x1cec2b9857706be 0x26fc33b8767055a 0x2546b980a712fa 0x2d421e809302d6)))) (q (q (q (w 0x1dbc562800d011a 0x84394888d15f6 0x2ac44f9408d8006 0x1e2049c9e50a8a) (w 0x8404987290162 0x23400c800d011a 0xc18f80a4801b 0x3600680548033)) (q (w 0xc07180430c3d 0x3142e98f7e8043 0x141454540558c4a 0x32046c003186a) (w 0x20c23d40938042 0x109c22d4083810e 0x1ec799807f0a2e 0xc18e82b50902))) (q (q (w 0x11642e78072810f 0x145c1c28f4d084e 0x3ccc751858f00fe 0x197404385d900f6) (w 0xd74025831d0126 0x1ce001800d0bde 0x17bc03584090b11 0x18f42074087861a)) (q (w 0xc00685ef061a 0x72c52f859a812b 0x13b44a58075095a 0x16c647858f082a) (w 0xc31683290bde 0xa6432d8254814b 0x17244948075070a 0xb1442080a3084e)))))))) (q (q (q (q (q (q (q (w 0x3431680a50e46 0x1b5c64940a58006 0x21040518b7708f2 0x3a2c7c88f7f0b6e) (w 0x10b43bb8503151e 0x465e40a78006 0x9fc7c4801d0aa6 0x222c52180a71f62)) (q (w 0x34052804b0e52 0x604a80730126 0x1ea00ec5531f11 0x4c2ec8bd50ae6) (w 0x40068541063a 0x350406440138006 0x1c7a04ac0031916 0x2542008519080a))) (q (q (w 0x1504049830d0026 0x38da009c001001a 0x29600182b51dea 0x3bec044c3850111) (w 0x17c43dc8959047e 0x2942ec811f0e4a 0xc15a831d191e 0x1c7c01581c2814f)) (q (w 0x1f400686051e1e 0xac14240a9800a 0x1f47d880a90e3e 0x150400980a7012a) (w 0x140008093001a 0x38f468489f88003 0x6bc7c48f0f1c72 0x28c10e81a10312)))) (q (q (q (w 0x15cc3548a4300f6 0x2f5448d82c51116 0x51c2f7863d0e52 0x24c006830d0546) (w 0x4e00180010cd2 0x24c0008073028d 0x3ec400e827e8057 0x15cc57d88451b6a)) (q (w 0x343948bd5111a 0x4c00086690126 0x600686dd0056 0x1962009c91b0005) (w 0x18aa00ec003063e 0xae00186c10086 0x2ea039c067047d 0xb141fc8023070e))) (q (q (w 0x140c04b40238006 0x24ac139835280fb 0x17bc15c891b0cc2 0x1f436080030a06) (w 0x344048407d801a 0xc03e8c4d0d16 0x3c0203ec00100f2 0x131c6038015039e)) (q (w 0xd3c1948519009a 0xc281884100ea 0x86428186988123 0x3ad204ac003001a) (w 0x3b1c6dd40978daa 0x25403e8001024a 0x39a03ec003001a 0x187455a82ff012e))))) (q (q (q (q (w 0x17bc18e84810052 0x6411440298006 0x1b5403584710cc6 0xad40fa810500b6) (w 0x1e200cc0030086 0x36d203ec00100fa 0x37cc04d40958cee 0x25e0018c7f0316)) (q (w 0x2fb406d80670d21 0x400685030572 0x25c03c80030ae6 0x2bec562873b06be) (w 0x15043948bd5111a 0xa000c00100fa 0x15dc038406792d2 0x1f636e800c80e3))) (q (q (w 0x19a04bc8410005 0x392033c5d9023e 0x4a049c0010126 0x2bec0168013861a) (w 0x21940c6888b1542 0x340df8729111a 0x59a053c0010126 0x1a7c0d7866b0a56)) (q (w 0x319451e8e39197a 0x3401680a703b6 0x219457d818d005e 0x222c5218aa1111a) (w 0x404981bf0e52 0x7a432e815a814f 0x222c550818d0232 0x404981bf0e52)))) (q (q (q (w 0x59a054c00d014e 0x7a434f81af0cd6 0x337451e8e391172 0x29c05481db0462) (w 0x1ca44458aa11486 0x6fc0c6802f001a 0x492006c0010126 0xc15a80290432)) (q (w 0x400680e48053 0x2b4001400180fa 0x9d43448262801b 0xa7c52e82130cbe) (w 0xc16283f90e42 0x25d418989b6805f 0x1f24178851880fb 0x10dc20086651b8e))) (q (q (w 0x91c11f409387ea 0x9e4587801f02da 0x1d401a81ff078a 0xc14f85031082) (w 0x41838025006b 0x267c18d8986814f 0x29c0128c8c8153 0xd0400140a78002)) (q (w 0x2bc00f823e8157 0x2b6001861f00f6 0x2b2058c0a719e9 0x319a056c401061a) (w 0x67454583c504fa 0x26fa059c0031a02 0x2c205cc97d0626 0x20c37340b1815a)))))) (q (q (q (q (q (w 0x2cc25183890ba2 0x13cc61a8633008a 0x2c467a8045853e 0x1952041c0a70156) (w 0x10547aa40b18872 0xc3403d85190a3a 0xe6a05dc0030802 0x31ec7c88d011eaa)) (q (w 0xc6e3807b003e 0x145c786807e817b 0x3d341cd8f1d0342 0x3a8c2c7838507be) (w 0x2f600188ff017a 0x20c02580a7060e 0x323405380790002 0x1c42041c0010106))) (q (q (w 0x712053c6eb189a 0x1aba062c12b0636 0x176a064c003056a 0xc0e881f51d7a) (w 0x940108078819f 0xc4c0e240d58106 0xc443ed40d783b6 0x3dfc3608e410422)) (q (w 0x27c10387130e2a 0xa7c02a804d121e 0x20c00083070c4e 0x3540008c8d0006) (w 0x136c59a80c680ab 0x12ac34f8e410e76 0x187c61a835f1a02 0x236001819b011a)))) (q (q (q (w 0x2cc255816d0715 0x243c38987151c82 0x121406b808d009a 0x20c0008627053e) (w 0x3234001805501aa 0xa3202ac0d50002 0x8fa041c2610626 0xc021863d010e)) (q (w 0xd2420f8022811b 0x10c2f7808700b6 0x5044a5409f8006 0x163c0518133009a) (w 0x17d4647805b00d6 0x402a82b5060e 0x20c00040c78006 0x27aa041c0c700aa))) (q (q (w 0x1f400040c78512 0x1ac051807880fb 0x1ae2fa8c8f00b6 0xad40008307069e) (w 0x356001808303ea 0x34422858f00b5 0x23439f40d98006 0x15405b87530c22)) (q (w 0xe64189808301b2 0x406a848500fa 0x246400f85be81bf 0x1cec2b9835f00f6) (w 0x3c3a00fc0030e72 0x7c44e8aa101be 0x20c33b830701b2 0x35406b8055016e))))) (q (q (q (q (w 0x1cc7b440d98002 0x244751858f070a 0x33d4039c0030a06 0x154000830701b2) (w 0x582041c0d50106 0x2460628e290636 0x262064c34f0191 0x3d34213892d0b9e)) (q (w 0x1ec051858f070a 0xc08f82b5191e 0x3ccc03f8cf50133 0xc1c04880c90bb2) (w 0x323402580a900aa 0x15600180830002 0x6947b980e91649 0x418385f50766))) (q (q (w 0x20e0018055056a 0xad4000830700d5 0x9c2035c0030106 0x3f3c00040838b6a) (w 0x186030805481ab 0x3594420811104e1 0xc02a85030b6a 0x1ec0b8839081b3)) (q (w 0x15cc2bb85751ae6 0x2ebc5c98d49113a 0xc4c156897909f2 0x19dc02a80b50002) (w 0x36478780d5000a 0x35c03e80b70bbe 0x78c00080610172 0x18602a86dd00d6)))) (q (q (q (w 0xf7409c80891a01 0x2c94183826d07c6 0x1840008c8d0766 0x20a035c00300aa) (w 0x4e41c280790a06 0x1ac13683e307ba 0x464683b3060e 0x6001805500c2)) (q (w 0x57a02ac09511d5 0x126c2fb8dd30d12 0x1860018113044e 0xa035c3290005) (w 0x684001407d833e 0x22616f80028107 0xa04ac3730005 0xb9c00140b7856e))) (q (q (w 0x35617580028173 0xa06bc2e50005 0xb7400140d9856a 0x346068800281bf) (w 0xa070c31d0005 0x23d400140e39092 0x39e615800281cb 0xa074cc8f0005)) (q (w 0x71c00140eb9a02 0x3be1c7800281db 0xa079ccb70005 0x1421f40d381a6) (w 0x3de122800281eb 0xa07ec0050721 0x16c00140ff822e 0x10e021800280b7))))))) (q (q (q (q (q (q (w 0xa081c9590005 0x1fc0014105858a 0x41e763800280ff 0xa085c7b90005) (w 0x31fc00140f981f2 0x4060808002821b 0xa088c23f0005 0x19400141178576)) (q (w 0x47615c800280cb 0xa090cb570005 0xf6400141278f06 0x4ce0bf80028253) (w 0xa09cc4210005 0x424001413b8fca 0x4f64a580028213 0xa040c0810005))) (q (q (w 0x24740014141922e 0x36e06d8002828b 0xa065c0cb0005 0x182c00141518b62) (w 0x57e2dc800282ab 0xa0b0c6910005 0x14dc00141638746 0x59600281c28007)) (q (w 0x1c92002c0050509 0x18da0b4c0b7061a 0x3de07b850b061a 0x5ae2d183a10ea9) (w 0x49c08080810265 0x1d2040c00101de 0x2dc035810101d2 0x1462077c00100eb)))) (q (q (q (w 0x1ca42b9888d019a 0x102409e40cd97aa 0x5b60518cf48203 0x1920b7c54904ed) (w 0x18d20b8c3a9044a 0x4f403d806d043e 0x89c07c86ea82e7 0x3446268173190e)) (q (w 0x149400085191f06 0x79c08641738a06 0x11a029c09500a6 0x19a4023c0c3029a) (w 0x32340b9857317aa 0x53600080ef00a6 0x18404e813b017d 0x302404a830d0226))) (q (q (w 0x194a030c001016e 0x27604a80f90756 0x4bc14d868b0195 0x15cc00b80f10292) (w 0x27400a86eb00c2 0x5c405b80531812 0x13141e640618002 0x4cc0f380270cc6)) (q (w 0x47c03f815501ca 0x1845ea86690496 0x302404e86eb002a 0x5c404a80b7029a) (w 0x3bc0008053191a 0x11e050804680c3 0x9bc1ad8bd9168d 0x25c0518027043e))))) (q (q (q (q (w 0xa3405b854b018e 0x14c2818001012a 0x5bc03080ef0002 0x332030c061051a) (w 0x15040778053191a 0x286000806117ae 0x140c05040bf861a 0x167c55088868143)) (q (w 0x1ca40c0888b0a92 0x2f464640c7819a 0x602065c04b060e 0x32c06680c71f5e) (w 0x3bc05080790656 0x2fc0308bd70a82 0x9bc00d800a8143 0x147c212842900fe))) (q (q (w 0x28c06180951f26 0x3de4032400b812e 0x244054401b8a2e 0x6dc40f80f48123) (w 0x223457d8ac50ede 0x22cc5ea8729025a 0x15045eb80a10122 0x3bc000833100c2)) (q (w 0x4198803c80c3 0x2f5c6c085410e76 0x2d45ea85770aea 0x22345628afb0ede) (w 0x40188c8d0e52 0x1846c0854101de 0x47c0d38154807b 0x2541d68c1d004e)))) (q (q (q (w 0x332048c001016e 0x2dc71b85030bba 0x10141ff40a18002 0x1e41958e59007e) (w 0x18201fc0a104fe 0xfa048c0ef0122 0x223457d810f0096 0xf42a08c8d0e52)) (q (w 0x24400080610062 0x344027403d81de 0x544125826f0266 0x4bc034403f9d4e) (w 0x3442b981330092 0xfc3348c4d17aa 0x3a9c0158053191a 0x401e85ef0d82))) (q (q (w 0x25402181288057 0x46c07b403f8002 0x5a40b0811d0be2 0x26a024c503016e) (w 0x22342b98afb0bf2 0x94646872917aa 0x8401f85410a06 0xac0108079007a)) (q (w 0x10401e402b807a 0x5944c5403f8002 0x15413f8c8d000a 0x3234394888d15f6) (w 0x16015803d0c0a 0x1334161808906a1 0x51411381d70bb2 0x405b8dbb0bde)))))) (q (q (q (q (q (w 0x13c0028fb0809f 0x2dc6dd803f01de 0xa01fc03d0002 0x2a3c00485f11b62) (w 0x12408e8169014a 0x16a004c30d0002 0x13e05b81270202 0x14c00040558002)) (q (w 0x38c05888c880c3 0x28c04183470ec6 0x1e403d80970be6 0x15cc004830d0002) (w 0x15045ea803d028e 0xac02a8061191a 0x127409e4009807e 0x1fc20984310806))) (q (q (w 0x49c02d81030172 0x140c05b809500d6 0x5b202ac03d0002 0x1ac07f80e902be) (w 0x15400080b7012a 0x15cc0b08bec80ab 0x2dc0298c8d17aa 0xfc2a0803d0002)) (q (w 0x79c489406980aa 0x38408683a715aa 0x6da041c001012a 0x178407a8afb158a) (w 0x285c44685770aea 0x1ca45ea88b311ee 0x1a40418c8d000a 0xfc2a0800900aa)))) (q (q (q (w 0x1601580010662 0x2dc03e81cb0c61 0x2c423440098bde 0xf2015c0b708de) (w 0x59a002c0050dba 0x40e28549008e 0x21201ec0050102 0x405b803d1b76)) (q (w 0x76a01ec005038a 0x3140298a9f0372 0x40dd80ef0256 0xf405a818d04a6) (w 0x1174137403f800a 0xac09381090236 0xae04a830d0802 0x9407080bd0471))) (q (q (w 0x1fa02ac0ef0096 0x19a406a82550436 0x104454d8e590316 0x28c005829d080a) (w 0x59c0c0817d012e 0x216457d85490a96 0x3bc0258055049e 0xf40e280b7031a)) (q (w 0x25401f80050376 0x140e280370002 0x71401080508017 0x76a005c00b000a) (w 0xde09580531182 0x6ec14885df009e 0xb201ec0b50002 0x222c57d88651542))))) (q (q (q (q (w 0x13c0628729111a 0x2d40c6803d0082 0x1400581bf0002 0xa4403a8036805b) (w 0x6ec2ef800b0002 0x23c0ad4037800a 0xde0008005006e 0x7a408a811902f9)) (q (w 0x15240b38181051e 0x184394888b1542 0x40c680ef018a 0x1400581bf038a) (w 0xdc36e8037005a 0x562002c14b0003 0x1fd4605400b8002 0x17407d835f109a))) (q (q (w 0xfdc344800f000e 0x54c168805b0812 0x1e000806b061a 0x3e04980bb00f1) (w 0xbc01186890165 0x57403580070e42 0x39c03d814315a2 0x100418681350bbe)) (q (w 0x22c0a9813f026e 0x404982c1001e 0x16746e38078800f 0x50c056815c8047) (w 0x22bc3f781310382 0x55c00880231c9a 0x3c0a9808b000e 0x1004160813505a2)))) (q (q (q (w 0x4049813f026e 0x8241ca8064800f 0x21943f98e650e9a 0x6e4662885910c2) (w 0x440ae805302a6 0x17c015815703ca 0x24c09b813f000e 0x1e00082c1026a)) (q (w 0x3e012806b0069 0x3c40f882810e19 0x1a7c62680630286 0x21746628bbd02ae) (w 0x6e42dd87f1159e 0x25c1cc800f02ba 0x9428181530116 0xb4409a85df0582))) (q (q (w 0x1e2007c001026e 0x1c00780ab008a 0x38405e84e48047 0x4025813f026e) (w 0x22c1cc8b968057 0x8c0ae802b02a6 0x4dc007813f09f2 0x1c09a85df0582)) (q (w 0x3172007c00105a2 0xcc13783cf09d6 0x1464751858f03a6 0x62c202820901ae) (w 0x21946f98c6f0c92 0x25c662885915f6 0x55c0f2801102a6 0x11c01280c30a06))))))))) (q (q (q (q (q (q (w 0x57404a80b70bbe 0x8e0008005026a 0x164c04e829d014d 0x2dc00b8c091d46) (w 0xe84037401789e6 0x349432486b10e9a 0xabc57d88650fe6 0x331455c885910c2)) (q (w 0x5c0ab81e50022 0x54c0dc85470286 0x8c09f84f90056 0xcc42ef82c1026e) (w 0x1c007807502ba 0x1e0008005026a 0x15c003400f8072 0x6c0454011801e))) (q (q (w 0x190c08280ed01ae 0x1044075824904a2 0x1dc05780a3080a 0x50c2798889012e) (w 0x4dc008804b0a8e 0x55c2f381e511ce 0x4fc27c81351b02 0x1c1e180b5001e)) (q (w 0x13c405940078002 0x33c0218ddd0e2a 0x3e0038627053e 0x384012810b00cd) (w 0x1a3a007c00f000e 0x140c08e80db0be2 0x1e400780070042 0xa007c0070042)))) (q (q (q (w 0x5a408e8a8f0be2 0xe28181410092 0x462188b770a7d 0x4406d822100c9) (w 0x140c061826f002a 0x840078025069e 0x1c0108079000e 0x3c36e8006801f)) (q (w 0x3e38c85fc800f 0x460038001029d 0x5600380010325 0x2ac400a40179272) (w 0xacc15885d68037 0x2b144328cef00e2 0xb440d781f910b2 0x179c2508031022e))) (q (q (w 0x4d400b81570d42 0x2d400d813f09f2 0x1c0028001002a 0x119407e40218022) (w 0x83c10580711462 0x159c5c9889d10ce 0xb4404582230f3e 0x55c35085e70942)) (q (w 0x4fc27c8135002e 0x8400a80b50036 0x1c00080050022 0x25413589308047) (w 0x78c0358023016e 0x21945be4023802a 0x22c42c83ad00ca 0x1a842f38d9b177a))))) (q (q (q (q (w 0x96008800102a6 0x84012802302b9 0x2d400d813f09f2 0x5c0ab84a1002a) (w 0x140008007026a 0x4433b8004802b 0x1040468014802f 0x184c103401b802a)) (q (w 0x37c2d6829901a6 0x34402d811100da 0x10c04f804d010e 0x6c00a830d00d6) (w 0x2411b81408037 0x62004c0150036 0x54003801d0052 0x22b4562801e8033))) (q (q (w 0x1403580171172 0x6c01d813e8037 0x18b400482c10bde 0x1e2004c001002a) (w 0xe64035800900e6 0xb44160801902a6 0x1d400a80070002 0x11a2004c0150da6)) (q (w 0x30438b85e90afa 0x147436f856d0b3a 0x1cec51e8c651802 0x2b1445784010e72) (w 0x32f43f687ef15f6 0x240ae80dd061e 0xc3400981530cee 0x18f40828dbb027e)))) (q (q (q (w 0x400280110016 0x4c0458137002a 0x5400082d10582 0x39404c807e8027) (w 0x197407085d90096 0x54003800901b2 0x140c00687248033 0x34b2006c0150bde)) (q (w 0x7b43fb86870f9a 0x22b42f185e506ce 0x379461185770aea 0x4fc2cf82d31172) (w 0x22c1cc84e1001a 0x17bc320801902a6 0xb0433b800902ba 0x14005801305a2))) (q (q (w 0x5400880070002 0x240838dba801b 0x240928079002a 0x104006c00d000e) (w 0x30740914013802a 0x6604a80b7004e 0x1fbc202800f14a5 0x139c457884d08b2)) (q (w 0x9bc45c8ad90856 0x54c1878019072a 0x57402981370096 0x4fc2cf86770012) (w 0x4c00680b71b76 0x4400080150582 0x2dc6dd8079000a 0x543698015001a)))))) (q (q (q (q (q (w 0x2400081568013 0x5407080c8801b 0x4e41f3846a801f 0x17141e5882514d6) (w 0x22b42ec866f195a 0x1614079840110ea 0x3c09f80bb0286 0x36416083db01c2)) (q (w 0x1c00680170402 0x440058015000a 0x416880090002 0x354427c83368027) (w 0x80416083db027e 0x4002800d0022 0x4c00780070012 0x14a007c00105a2))) (q (q (w 0x3e0078015118a 0x20a423584b117fd 0x3ddc691836900b2 0x2e9c56283f30916) (w 0xe64456833710fe 0x54c16083db19ba 0x340038201001e 0x2c00b80110002)) (q (w 0x3df2009c009000a 0x3c8c3b180b109ce 0x35c051807b042e 0x25406a80d10242) (w 0xc342008483016e 0x58c0c58079002a 0x51c00782c10006 0x4c16880950402)))) (q (q (q (w 0x400b8009001a 0xe00a80070022 0xcdc43f8555174d 0xb041ed8cdd0732) (w 0x804001800f02a6 0x5c002800d0022 0x4e00380010012 0x4fc11e8b951aa1)) (q (w 0x15dc2ba884501ea 0x8045b98f770ae6 0x4c00782c10006 0x40088017001a) (w 0x1c00280150016 0x185c6f940198012 0x216c4348aa1032a 0x228c452889d10a2))) (q (q (w 0xb0403a815d0032 0x44006801305a2 0x5e0008005002e 0x3d433f8c99036d) (w 0x2dcc7bb85770aea 0x80400182c107b6 0x2c00880050026 0x40068009000e)) (q (w 0x1374117806e8017 0x29c40b5875302ea 0x2a846f989551f96 0x2274428885b10d2) (w 0x50c00588a3114a 0x54c16083db002e 0x440098003001e 0x40038005001a))))) (q (w 0x1b7400a40018012 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h76 h96 h106 h112 h114 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1000,Z4137,Z1000,Z1000⟩,(R u65 Z1682 65),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3837,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R Z1900 u69 69),(R u50 Z2770 50)⟩,⟨⟨Z596,(R Z3944 u76 76),Z596,Z596⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2895⟩,⟨⟨(R u65 Z824 65),(R Z4028 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R u112 Z2358 112),Z3352⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1041,Z4166,Z1041,Z1041⟩,Z1768,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3875,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,(R u70 Z1944 70),Z2807⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1405,(R (R u106 Z2168 106) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z876,Z4048,Z876,Z876⟩,Z1553,Z2396,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3743,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u44 Z1801 44),Z2700⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,(R u121 Z1258 121),(R u7 Z1977 7),Z2833⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R (R Z2221 u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z919,Z4072,Z919,Z919⟩,Z1576,Z2422,Z3505⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3792,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),Z1852,(R Z2748 u125 125)⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,Z1307,(R Z2033 u48 48),Z2855⟩,⟨⟨(R u71 Z729 71),Z4008,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R Z2301 u61 61),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z950,Z4107,Z950,Z950⟩,(R (R u96 Z1637 96) u128 128),(R u57 (R u50 Z2493 50) 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z4154,Z1004,Z1004⟩,(R u50 Z1699 50),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1187 u32 32),(R u6 Z1912 6),Z2782⟩,⟨⟨(R Z604 u5 5),Z3948,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1377,(R u121 (R u106 Z2100 106) 121),Z2904⟩,⟨⟨Z840,Z4032,Z840,Z840⟩,(R u96 Z1520 96),(R u106 Z2362 106),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3670,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1777,Z2681⟩,⟨⟨(R u1 Z385 1),Z3880,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2813⟩,⟨⟨(R u6 Z650 6),Z3972,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1412 96),(R u44 Z2175 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z895 u114 114),Z4054,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1562 96),(R Z2404 u48 48),Z3437⟩⟩,⟨⟨⟨Z163,Z3757,Z163,Z163⟩,(R u70 Z1093 70),Z1812,(R Z2722 u61 61)⟩,⟨⟨(R Z443 u42 42),Z3906,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1270,(R u71 Z1993 71),Z2837⟩,⟨⟨(R u7 Z700 7),Z3988,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,(R u44 Z2233 44),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z926,Z4076,Z926,Z926⟩,(R u96 Z1615 96),Z2434,Z3512⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),Z1869,Z2753⟩,⟨⟨Z519,Z3930,Z519,Z519⟩,(R Z1319 u122 122),Z2043,Z2859⟩,⟨⟨(R u96 Z768 96),Z4012,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1491,(R Z2323 u125 125),Z3319⟩,⟨⟨Z963,Z4111,Z963,Z963⟩,(R u1 Z1644 1),(R u57 Z2502 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u106 Z1721 106),Z2623⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3861,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1193,(R u6 Z1920 6),Z2793⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1384,(R u121 Z2107 121),(R Z2909 u128 128)⟩,⟨⟨(R u50 Z854 50),Z4038,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1526,(R u112 (R u106 Z2367 106) 112),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),Z1786,Z2691⟩,⟨⟨(R u65 Z402 65),Z3884,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2818⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2185,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z900,Z4060,Z900,Z900⟩,(R u96 Z1566 96),(R u112 Z2412 112),Z3477⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3778,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1832,Z2729⟩,⟨⟨(R u106 Z466 106),Z3910,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1286,(R u71 Z2000 71),Z2841⟩,⟨⟨(R u7 Z706 7),Z3996,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2278,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z933,Z4084,Z933,Z933⟩,(R u96 Z1621 96),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3521⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3825,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),Z1881,(R u50 Z2758 50)⟩,⟨⟨Z529,Z3934,Z529,Z529⟩,Z1339,(R u112 Z2051 112),(R Z2883 u64 64)⟩,⟨⟨Z792,(R Z4016 u76 76),Z792,Z792⟩,(R Z1505 u32 32),(R Z2328 u125 125),Z3325⟩,⟨⟨(R Z976 u52 52),Z4127,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),(R u121 Z2528 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z4162,Z1034,Z1034⟩,Z1746,(R Z2641 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3866,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1200 96),(R u70 Z1935 70),(R Z2802 u114 114)⟩,⟨⟨Z622,Z3960,Z622,Z622⟩,Z1391,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u50 Z863 50),Z4044,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1547,(R u106 Z2372 106),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),Z1796,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z409 65),Z3897,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2823⟩,⟨⟨(R u70 Z673 70),(R Z3980 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,Z2214,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z907,Z4065,Z907,Z907⟩,Z1571,(R u112 Z2416 112),Z3489⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R Z1847 u108 108),Z2739⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,(R Z1294 u58 58),Z2005,Z2846⟩,⟨⟨(R u71 Z721 71),Z4004,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2287,Z3257⟩,⟨⟨Z942,Z4088,Z942,Z942⟩,(R u96 Z1630 96),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3546⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3829,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),Z1889,(R u50 Z2765 50)⟩,⟨⟨Z548,Z3938,Z548,Z548⟩,(R Z1347 u59 59),(R u57 Z2076 57),Z2888⟩,⟨⟨(R u1 Z808 1),(R Z4022 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1511 96),(R (R Z2351 u42 42) u48 48),Z3333⟩,⟨⟨Z990,Z4131,Z990,Z990⟩,(R u65 Z1673 65),(R Z2537 u114 114),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,Z1687,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R Z1901 u69 69),(R u50 Z2771 50)⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,(R Z1373 u123 123),(R u121 (R u106 Z2093 106) 121),Z2897⟩,⟨⟨(R u65 Z830 65),(R Z4029 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R u112 Z2359 112),Z3372⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z1043,Z4167,Z1043,Z1043⟩,Z1773,Z2678⟩,⟨⟨(R u1 Z377 1),Z3876,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1216,(R u70 Z1946 70),Z2808⟩,⟨⟨(R u6 Z638 6),Z3969,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1406 96),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,(R Z1555 u32 32),Z2398,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z1803,Z2706⟩,⟨⟨Z424,(R Z3903 u76 76),Z424,Z424⟩,(R u121 Z1260 121),(R u7 Z1978 7),Z2834⟩,⟨⟨Z682,Z3985,Z682,Z682⟩,(R Z1454 u61 61),(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z921,Z4073,Z921,Z921⟩,Z1578,Z2424,Z3508⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3801,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),Z1857,(R Z2750 u125 125)⟩,⟨⟨Z500,Z3927,Z500,Z500⟩,Z1312,(R u112 Z2039 112),Z2856⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R Z2302 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z951,Z4108,Z951,Z951⟩,(R (R u96 Z1638 96) u128 128),(R u57 (R u50 Z2496 50) 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1013,Z4155,Z1013,Z1013⟩,(R u50 Z1705 50),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z315,Z3858,Z315,Z315⟩,(R Z1189 u32 32),(R u6 Z1914 6),Z2783⟩,⟨⟨Z609,Z3949,Z609,Z609⟩,Z1378,(R u121 Z2102 121),(R Z2906 u128 128)⟩,⟨⟨Z845,Z4033,Z845,Z845⟩,(R u96 Z1522 96),Z2363,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),Z1778,Z2682⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,(R u57 Z1226 57),(R u70 Z1951 70),Z2814⟩,⟨⟨(R u6 Z651 6),Z3973,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1414 96),(R u44 Z2177 44),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z896 u114 114),Z4057,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1563 96),(R u112 Z2409 112),Z3441⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3763,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u70 Z1095 70),(R Z1822 u52 52),(R Z2724 u61 61)⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,Z1271,(R u71 Z1994 71),Z2838⟩,⟨⟨(R u7 Z701 7),Z3991,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u44 Z2243 44),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z928,Z4078,Z928,Z928⟩,(R u96 Z1616 96),(R u112 Z2465 112),Z3515⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u50 Z2754 50)⟩,⟨⟨(R Z521 u76 76),Z3931,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1320 u122 122),(R u112 Z2045 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4013,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1499,(R Z2325 u125 125),Z3320⟩,⟨⟨(R Z973 u52 52),Z4112,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),(R u57 Z2503 57),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1724 106),Z2627⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3862,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1194 96),(R u6 Z1923 6),Z2794⟩,⟨⟨Z616,Z3955,Z616,Z616⟩,Z1385,(R u121 Z2109 121),(R Z2910 u128 128)⟩,⟨⟨Z856,Z4039,Z856,Z856⟩,Z1532,(R u112 (R u106 Z2368 106) 112),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1065 6),Z1789,Z2692⟩,⟨⟨(R u65 Z403 65),Z3886,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2819⟩,⟨⟨(R u70 Z667 70),Z3977,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R Z2196 u59 59),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,(R u96 Z1567 96),(R u112 Z2413 112),Z3479⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3780,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1837,Z2730⟩,⟨⟨(R Z468 u76 76),Z3911,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2843⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2280,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z935,Z4085,Z935,Z935⟩,(R u96 Z1624 96),(R u112 (R Z2483 u108 108) 112),Z3524⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3826,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),Z1883,(R u50 Z2759 50)⟩,⟨⟨(R u44 Z531 44),Z3935,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1344 u59 59),(R u112 Z2054 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z4017 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1508 96),Z2329,Z3327⟩,⟨⟨(R Z977 u52 52),Z4128,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1658 1),(R u121 Z2529 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4163,Z1035,Z1035⟩,Z1754,(R Z2642 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3868,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1202,(R u70 Z1938 70),(R Z2804 u114 114)⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,Z1395,(R (R u106 Z2165 106) u108 108),(R u57 Z2928 57)⟩,⟨⟨Z866,Z4045,Z866,Z866⟩,Z1549,(R u106 Z2374 106),Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),Z1798,(R Z2696 u114 114)⟩,⟨⟨(R u65 Z411 65),Z3898,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2824⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1440,(R (R Z2217 u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z911,Z4067,Z911,Z911⟩,Z1572,(R u112 Z2418 112),Z3491⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3787,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R Z1849 u108 108),Z2742⟩,⟨⟨Z480,Z3919,Z480,Z480⟩,(R Z1295 u58 58),Z2011,Z2847⟩,⟨⟨(R u71 Z723 71),Z4005,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R Z2297 u61 61),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z945,Z4089,Z945,Z945⟩,(R u96 Z1634 96),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3547⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3830,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),Z1890,(R u50 Z2766 50)⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,Z1365,(R u57 Z2078 57),Z2889⟩,⟨⟨(R u1 Z811 1),(R Z4023 u76 76),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R (R Z2355 u42 42) u48 48),Z3335⟩,⟨⟨Z992,Z4134,Z992,Z992⟩,(R u65 Z1676 65),(R u50 Z2548 50),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z4139,Z1002,Z1002⟩,Z1693,Z2594⟩,⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R Z1902 u69 69),Z2777⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1374 u123 123),(R u121 (R u106 Z2096 106) 121),Z2898⟩,⟨⟨(R u65 Z832 65),(R Z4030 u76 76),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1518 96),(R u106 Z2360 106),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3663,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1774,Z2679⟩,⟨⟨(R u1 Z379 1),Z3877,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1220 57),(R u70 Z1947 70),Z2811⟩,⟨⟨(R u6 Z641 6),Z3970,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1408 96),Z2170,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z892,Z4051,Z892,Z892⟩,(R Z1558 u32 32),Z2399,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R u44 Z1804 44),Z2713⟩,⟨⟨Z427,(R Z3904 u76 76),Z427,Z427⟩,(R u121 Z1261 121),(R u71 Z1988 71),Z2835⟩,⟨⟨Z686,Z3986,Z686,Z686⟩,Z1457,(R u44 Z2231 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z924,Z4074,Z924,Z924⟩,Z1586,Z2425,Z3509⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3803,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),Z1860,(R Z2751 u125 125)⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,(R Z1317 u122 122),Z2040,Z2857⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2315,Z3317⟩,⟨⟨Z952,Z4109,Z952,Z952⟩,(R (R u96 Z1639 96) u128 128),(R u57 (R u50 Z2497 50) 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3611,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,(R Z1715 u42 42),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3859,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u6 Z1915 6),Z2787⟩,⟨⟨Z610,Z3950,Z610,Z610⟩,Z1379,(R u121 Z2104 121),(R Z2907 u128 128)⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,(R u96 Z1523 96),Z2365,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,Z1780,Z2683⟩,⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),Z1952,Z2815⟩,⟨⟨(R u6 Z653 6),Z3974,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2181,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z897 u114 114),Z4058,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1564 96),(R u112 Z2410 112),Z3443⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3775,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u70 Z1099 70),Z1828,(R Z2725 u61 61)⟩,⟨⟨(R u106 Z454 106),Z3908,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1274,(R u71 Z1997 71),Z2839⟩,⟨⟨(R u7 Z703 7),Z3992,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z929,Z4080,Z929,Z929⟩,(R u96 Z1618 96),(R u112 Z2470 112),Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R Z1875 u5 5),Z2755⟩,⟨⟨(R Z522 u76 76),Z3932,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1321 u122 122),(R u112 Z2048 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4014,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1500,(R Z2326 u125 125),Z3321⟩,⟨⟨(R Z974 u52 52),Z4123,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),(R u57 Z2505 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1028 u5 5),Z4160,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u106 Z1730 106),Z2630⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3863,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,(R u6 Z1924 6),(R Z2800 u114 114)⟩,⟨⟨Z618,Z3956,Z618,Z618⟩,Z1389,(R u106 Z2150 106),(R Z2911 u128 128)⟩,⟨⟨(R u50 Z858 50),Z4042,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1534,(R u112 Z2369 112),Z3386⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,(R u6 Z1067 6),Z1794,Z2693⟩,⟨⟨(R u65 Z405 65),Z3895,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1246 121),(R u7 Z1967 7),Z2820⟩,⟨⟨(R u70 Z668 70),Z3978,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2209,Z3158⟩,⟨⟨Z903,Z4062,Z903,Z903⟩,(R u96 Z1569 96),(R u112 Z2414 112),Z3486⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3783,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,Z1841,Z2736⟩,⟨⟨Z474,Z3912,Z474,Z474⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2844⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2281,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z937,Z4086,Z937,Z937⟩,(R u96 Z1625 96),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3525⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3827,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1150 71),Z1884,(R u50 Z2760 50)⟩,⟨⟨(R u44 Z537 44),Z3936,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1345 u59 59),Z2060,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z4018 u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1509 96),Z2337,Z3328⟩,⟨⟨Z978,Z4129,Z978,Z978⟩,(R u1 Z1659 1),(R u121 Z2531 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z4164,Z1037,Z1037⟩,Z1760,(R Z2644 u123 123)⟩,⟨⟨Z368,Z3873,Z368,Z368⟩,(R u96 Z1204 96),(R u70 Z1940 70),(R Z2805 u114 114)⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1402 96),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z872,Z4046,Z872,Z872⟩,Z1550,Z2382,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),Z1799,(R Z2697 u114 114)⟩,⟨⟨(R u65 Z412 65),Z3900,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1255 121),(R u7 Z1974 7),Z2829⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R (R Z2219 u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z913,Z4068,Z913,Z913⟩,Z1573,Z2419,Z3500⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3789,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R Z1850 u108 108),Z2745⟩,⟨⟨Z484,Z3920,Z484,Z484⟩,Z1303,Z2017,Z2849⟩,⟨⟨(R u71 Z726 71),Z4006,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R Z2299 u61 61),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z947,Z4103,Z947,Z947⟩,(R (R u96 Z1635 96) u128 128),Z2488,Z3550⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3833,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),Z1892,Z2767⟩,⟨⟨Z583,Z3942,Z583,Z583⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2891⟩,⟨⟨Z814,(R Z4026 u76 76),Z814,Z814⟩,Z1513,(R u112 (R u106 Z2356 106) 112),Z3339⟩,⟨⟨Z998,Z4135,Z998,Z998⟩,(R u65 Z1679 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z4153,Z1003,Z1003⟩,(R u50 Z1696 50),Z2607⟩,⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u32 32),Z1905,Z2781⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u121 (R u106 Z2098 106) 121),Z2901⟩,⟨⟨(R u65 Z837 65),(R Z4031 u76 76),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1519 96),(R u106 Z2361 106),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3668,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z1775,Z2680⟩,⟨⟨(R u1 Z383 1),Z3879,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2812⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1410,(R u44 Z2171 44),Z3052⟩,⟨⟨(R Z894 u114 114),Z4053,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1561 96),Z2401,Z3425⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u70 Z1091 70),(R u44 Z1810 44),(R Z2721 u61 61)⟩,⟨⟨Z433,Z3905,Z433,Z433⟩,Z1269,(R u71 Z1991 71),Z2836⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R u44 Z2232 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z925,Z4075,Z925,Z925⟩,(R u96 Z1614 96),Z2427,Z3510⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3805,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),Z1866,(R Z2752 u125 125)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,(R Z1318 u122 122),(R u112 Z2042 112),Z2858⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,Z1490,Z2317,Z3318⟩,⟨⟨Z953,Z4110,Z953,Z953⟩,Z1640,(R u57 Z2499 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,Z4157,Z1022,Z1022⟩,Z1720,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3860,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1191 96),(R u6 Z1918 6),Z2788⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,Z1383,(R u121 Z2106 121),Z2908⟩,⟨⟨(R u50 Z849 50),Z4036,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1525,(R u112 (R u106 Z2366 106) 112),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),Z1783,Z2690⟩,⟨⟨(R u65 Z399 65),Z3883,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),Z1958,Z2817⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),Z2183,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z898,Z4059,Z898,Z898⟩,(R u96 Z1565 96),(R u112 Z2411 112),Z3446⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3776,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1831,(R Z2726 u61 61)⟩,⟨⟨(R u106 Z457 106),Z3909,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1280,(R u71 Z1999 71),Z2840⟩,⟨⟨(R u7 Z704 7),Z3995,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2277,Z3231⟩,⟨⟨Z931,Z4081,Z931,Z931⟩,(R u96 Z1619 96),(R u112 Z2476 112),Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3824,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),Z1880,Z2756⟩,⟨⟨(R Z525 u76 76),Z3933,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1322,Z2049,(R Z2882 u52 52)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),(R Z4015 u76 76),(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R Z1502 u32 32),(R Z2327 u125 125),Z3322⟩,⟨⟨(R Z975 u52 52),Z4126,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),(R u121 Z2525 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z4161,Z1032,Z1032⟩,(R Z1742 u114 114),Z2639⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3864,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1198 96),(R u6 Z1925 6),(R Z2801 u114 114)⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,Z1390,(R u106 Z2161 106),(R u57 Z2926 57)⟩,⟨⟨(R u50 Z860 50),Z4043,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1546,(R u112 Z2371 112),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1795,(R Z2694 u114 114)⟩,⟨⟨(R u65 Z408 65),Z3896,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2821⟩,⟨⟨(R u70 Z670 70),(R Z3979 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2211,Z3178⟩,⟨⟨Z905,Z4063,Z905,Z905⟩,(R u96 Z1570 96),(R u112 Z2415 112),Z3488⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R Z1846 u108 108),Z2738⟩,⟨⟨Z477,Z3915,Z477,Z477⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2845⟩,⟨⟨(R u71 Z720 71),Z4003,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z939,Z4087,Z939,Z939⟩,(R u96 Z1627 96),(R (R u112 Z2485 112) u128 128),Z3545⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3828,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),Z1886,(R u50 Z2764 50)⟩,⟨⟨(R u44 Z543 44),Z3937,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1346 u59 59),Z2064,Z2886⟩,⟨⟨(R u1 Z804 1),(R Z4020 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1510 96),Z2339,Z3331⟩,⟨⟨Z981,Z4130,Z981,Z981⟩,(R u65 Z1670 65),(R u121 Z2532 121),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z4165,Z1039,Z1039⟩,Z1763,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3874,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1207 96),(R u70 Z1941 70),Z2806⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z873,Z4047,Z873,Z873⟩,Z1552,Z2394,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),Z1800,(R Z2699 u114 114)⟩,⟨⟨Z417,Z3901,Z417,Z417⟩,(R u121 Z1257 121),(R u7 Z1976 7),Z2832⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R (R Z2220 u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z916,Z4071,Z916,Z916⟩,Z1575,Z2421,Z3501⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3791,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R Z1851 u108 108),(R Z2747 u125 125)⟩,⟨⟨Z490,Z3921,Z490,Z490⟩,Z1306,Z2023,Z2850⟩,⟨⟨(R u71 Z727 71),Z4007,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R Z2300 u61 61),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z949,Z4104,Z949,Z949⟩,(R (R u96 Z1636 96) u128 128),(R u57 (R u50 Z2490 50) 57),Z3563⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3835,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,Z1895,Z2768⟩,⟨⟨Z590,(R Z3943 u76 76),Z590,Z590⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2892⟩,⟨⟨(R u65 Z821 65),(R Z4027 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R u112 Z2357 112),Z3341⟩,⟨⟨Z999,Z4136,Z999,Z999⟩,(R u65 Z1681 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3599⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
