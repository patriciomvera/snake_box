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
private def s2474094 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (lf 129204361732267) (lf 118211393167559) (lf 1117024664621220008)) (node (node (lf 1302663) (lf 14362386518) (lf 1302663) (lf 1302663)) (lf 16174686381) (lf 8707854109071898132676) (lf 110621361574202983892762670)) (node (node (lf 50029725442067) (lf 16644186232) (lf 50029725442067) (lf 50029725442067)) (lf 12416639157) (lf 6376054855) (lf 69826438225983)) (node (node (lf 3557105701) (lf 131956025983066) (lf 3557105701) (lf 3557105701)) (lf 69823216705583) (lf 14967038111) (lf 3309867))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 44535120437257) (lf 1071986469458690250)) (node (node (lf 1812111379) (lf 1187975) (lf 1812111379) (lf 1812111379)) (lf 12148170915) (lf 13893198023) (lf 140203773452463)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 23086432328) (lf 3227907)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 843875) (lf 3473719))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 12147925139) (lf 15436144742) (lf 12147925139) (lf 12147925139)) (lf 11363464596172608782356) (lf 16174948559) (lf 132506789224625)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 1810525) (lf 3293453)) (node (lf 127005875364007) (lf 4765294659) (lf 195720318304324) (lf 3195205))) (node (node (node (lf 1679493) (lf 3539327) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 7315497035) (lf 1957999)) (node (node (lf 12282224791) (lf 12215001142) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835849238) (lf 14698602707) (lf 25233924152)) (node (node (lf 6644097059) (lf 119860189937736) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 16980353181) (lf 3490079)) (node (lf 128104984289445) (lf 112713432342723) (lf 1071984270166999206) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 127007486173379) (lf 59930565173323)) (node (node (lf 1695903) (lf 15436128358) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 6376005711) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 17046839422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515703) (lf 47834326425623) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 128658296356966) (lf 99517145063587) (lf 99517145063587)) (lf 11732412989545260630046) (lf 122610245099679) (lf 3244337))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (lf 11611234469) (lf 128107132035269) (lf 1071985919098699946)) (node (node (lf 3422773267) (lf 12080701492) (lf 3422773267) (lf 3422773267)) (lf 12282388627) (lf 16040714439) (lf 1974385)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 51133398278171) (lf 3350935)) (node (lf 56628540203047) (lf 140200551833775) (lf 7181492323) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468971) (lf 129206375243971) (lf 139104396091627)) (node (node (lf 1286293) (lf 16107233392) (lf 1286293) (lf 1286293)) (lf 103915996995733) (lf 16174948553) (lf 1085498367919390896)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 1567320846287601692) (lf 3244303)) (node (lf 8486322024707295297670) (lf 5570650179) (lf 1892455) (lf 3211591))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 7315497029) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 14698569875) (lf 68726792364093)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (lf 12685058221) (lf 69825364451415) (lf 3195173)) (node (lf 8560118009301034123428) (lf 918844288368394372) (lf 136905372803303) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 8486430125394151096454) (lf 13355938164705535279146)) (node (node (lf 139273) (lf 16107217008) (lf 139273) (lf 139273)) (lf 3959873587) (lf 7449731147) (lf 140203907735759)) (node (node (lf 102814874558611) (lf 109962437656616) (lf 102814874558611) (lf 102814874558611)) (lf 1515701) (lf 122060220809414) (lf 17114710206)) (node (node (lf 774711505958748292) (lf 139653412798566) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325087) (lf 14967087313) (lf 3375413))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 1044945627757707400) (lf 62129722712141)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 62127843434569) (lf 1657386792661942320)) (node (node (lf 12684861595) (lf 131953475846196) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 12765570287955624935450) (lf 3547567)) (node (lf 96218610196643) (lf 12685090993) (lf 15772475619) (lf 3178813))) (node (node (node (lf 368669) (lf 3473789) (lf 368669) (lf 368669)) (lf 11879702699) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 30238650327059) (lf 16912539772) (lf 30238650327059) (lf 30238650327059)) (lf 846776247694688404) (lf 5839151171) (lf 811059)) (node (node (lf 14966579355) (lf 119859250413626) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 14832853149) (lf 3473683)) (node (lf 26940786647049) (lf 15235326147) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 253959) (lf 12080021509) (lf 253959) (lf 253959)) (lf 11216124826914660876304) (lf 14832738507) (lf 69826572574767)) (node (node (lf 101165137297544) (lf 14630920282) (lf 101165137297544) (lf 101165137297544)) (lf 855785096552431766) (lf 14765670596) (lf 1711436585126035516)) (node (node (lf 15235113123) (lf 126458199326806) (lf 15235113123) (lf 15235113123)) (lf 16980091037) (lf 69825364418591) (lf 3309863)) (node (lf 1400875) (lf 56630687899719) (lf 128108608430249) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 4899528773) (lf 131407546245291)) (node (node (lf 1450129) (lf 16912523388) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 14027448523) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 128654135607336) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 999917328870719638) (lf 3162371)) (node (node (lf 1368103) (lf 139653681234026) (lf 1368103) (lf 1368103)) (lf 17114325175) (lf 14899970256) (lf 3522869))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (lf 15906349229) (lf 50033081294923) (lf 8389533805)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 33538930286629) (lf 14027448525) (lf 132507192074449)) (node (node (lf 14832607389) (lf 102266795671606) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 999920078253867210) (lf 3178765)) (node (lf 127005338443943) (lf 12752224432) (lf 15772442787) (lf 3162431))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 1053962173263995074) (lf 1135039063399415980)) (node (node (lf 10256777044239291965446) (lf 11275477032) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 34638441930775) (lf 1761491) (lf 1859763)) (node (node (lf 999903581552459926) (lf 136351925076026) (lf 999903581552459926) (lf 999903581552459926)) (lf 12685107381) (lf 1810637) (lf 3227927)) (node (lf 10920724719606218145800) (lf 4899512387) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 647199) (lf 12483338298) (lf 647199) (lf 647199)) (lf 132503030849705) (lf 15906513101) (lf 69826438324271)) (node (node (lf 12349259912) (lf 15704662122) (lf 12349259912) (lf 12349259912)) (lf 66524279136309) (lf 14765555860) (lf 16980345020)) (node (node (lf 2751766563) (lf 138552827412566) (lf 2751766563) (lf 2751766563)) (lf 1564735) (lf 17114587355) (lf 3522857)) (node (lf 10994520702001000833058) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3539301) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 127007486189767) (lf 1925227)) (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 16174686377) (lf 1695823) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 16912449553) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 6376054807) (lf 210015244632158)) (node (node (lf 3557138469) (lf 136354072559706) (lf 3557138469) (lf 3557138469)) (lf 69823216705567) (lf 17114587343) (lf 3326251))) (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (lf 7315234853) (lf 12101424440460528091144) (lf 1071986469458690218)) (node (node (lf 5570207763) (lf 11274616839) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 14966972619) (lf 8855513644349823500462)) (node (node (lf 4093878299) (lf 100067638165556) (lf 4093878299) (lf 4093878299)) (lf 34638576115755) (lf 1794139) (lf 3260675)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 876643) (lf 3522871))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 12175328513094859710530) (lf 8389501005)) (node (node (lf 1220755) (lf 15704342535) (lf 1220755) (lf 1220755)) (lf 11363446580124630417428) (lf 14027432137) (lf 1085498367919587536)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 68725718605901) (lf 3326221)) (node (lf 6715398561535624495238) (lf 5033730115) (lf 195720318304292) (lf 3227973))) (node (node (node (lf 1417373) (lf 1089543) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 5436448837) (lf 62129856929895)) (node (node (lf 14429708439) (lf 12482723857) (lf 14429708439) (lf 14429708439)) (lf 11437260579116744491030) (lf 14430134467) (lf 2040040)) (node (node (lf 3422904355) (lf 126457259802696) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 16980353229) (lf 3359011)) (node (lf 128105521160357) (lf 13490495683) (lf 1044962122311188646) (lf 3227993)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 127008023044291) (lf 61030076801067)) (node (node (lf 1695919) (lf 15704342533) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 7449747535) (lf 140203907735783)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622839) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (node (lf 99517413499043) (lf 131956831289446) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3309873))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 128106595131529) (lf 1941613)) (node (node (lf 5570256915) (lf 12214255623) (lf 5570256915) (lf 5570256915)) (lf 12550824099) (lf 16040845519) (lf 1657386792662171728)) (node (node (lf 6241361941) (lf 119858847760436) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 52232909905947) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 140200551833759) (lf 6913024067) (lf 3391803))) (node (node (node (lf 237585) (lf 3391869) (lf 237585) (lf 237585)) (lf 4228243495) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 1482901) (lf 16643981319) (lf 1482901) (lf 1482901)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 1085498367650955440)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 1810651) (lf 3260687)) (node (lf 1384489) (lf 6644392003) (lf 61029808365607) (lf 3227975))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 7315628109) (lf 62129856897103)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 14832787605) (lf 208915598770268)) (node (node (lf 15235063971) (lf 138551887888456) (lf 15235063971) (lf 15235063971)) (lf 12685058205) (lf 69825364451407) (lf 3227941)) (node (lf 8560118005452542083208) (lf 1630279) (lf 132506789404873) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 8486466157489704943750) (lf 13355929156955920744490)) (node (node (lf 401425) (lf 16643981317) (lf 401425) (lf 401425)) (lf 3691405347) (lf 6375989319) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 16711622837) (lf 122060220809366) (lf 17114579134)) (node (node (lf 810740302977712260) (lf 131957099724906) (lf 810740302977712260) (lf 810740302977712260)) (lf 17114325179) (lf 14899970256) (lf 3391797))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (lf 15906250925) (lf 1044949476249747592) (lf 8389501035)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 33538930286643) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 12765561280206010400794) (lf 3383707)) (node (lf 100616656707747) (lf 104466222612656) (lf 15504007363) (lf 3195197))) (node (node (node (lf 630813) (lf 3506557) (lf 630813) (lf 630813)) (lf 11879702695) (lf 129207314768067) (lf 139104396091597)) (node (node (lf 47832446984211) (lf 17046683655) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 5839151123) (lf 679987)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 14832853197) (lf 3490067)) (node (lf 10920724719606218145828) (lf 13624729795) (lf 1612345298024710182) (lf 3293515))) (node (node (node (lf 385031) (lf 12080685108) (lf 385031) (lf 385031)) (lf 11879702701) (lf 15906480331) (lf 69826438324327)) (node (node (lf 10067542152) (lf 15435874321) (lf 10067542152) (lf 10067542152)) (lf 855784546461073558) (lf 14765670548) (lf 1711436585126035516)) (node (node (lf 8338730055520019054755) (lf 128657222615126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 12913148743045081579550) (lf 3408169)) (node (lf 58827831877675) (lf 56630687883331) (lf 136905372803273) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 40136939708425) (lf 130307900137643)) (node (node (lf 1712273) (lf 17046683653) (lf 1712273) (lf 1712273)) (lf 92484965266054652776169490) (lf 14027448519) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 2039993) (lf 8120885321) (lf 3187075)) (node (node (lf 30239321546787) (lf 136355548954736) (lf 30239321546787) (lf 30239321546787)) (lf 17114325167) (lf 1818832) (lf 3359031))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 58829979623499) (lf 7584194637)) (node (node (lf 29139004465171) (lf 14630469639) (lf 29139004465171) (lf 29139004465171)) (lf 33538930286613) (lf 132505178595533) (lf 132507192074417)) (node (node (lf 990895282651873428) (lf 109963377180726) (lf 990895282651873428) (lf 990895282651873428)) (lf 855787295844221098) (lf 999920078253867162) (lf 3195149)) (node (lf 127005875314855) (lf 12752191664) (lf 1053968771877191842) (lf 3277119))) (node (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 1679437) (lf 1080994218401956012)) (node (node (lf 10671546515) (lf 12080021521) (lf 10671546515) (lf 10671546515)) (lf 11437260579666835947558) (lf 1794259) (lf 1728691)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 12685107373) (lf 2072797) (lf 3162395)) (node (lf 10920724719606218129416) (lf 5167947843) (lf 131407277777063) (lf 3342673))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 14832738501) (lf 69826438291535)) (node (node (lf 12349243528) (lf 16107044881) (lf 12349243528) (lf 12349243528)) (lf 66524279136297) (lf 1761367) (lf 139104060407996)) (node (node (lf 3557072931) (lf 139652339056726) (lf 3557072931) (lf 3557072931)) (lf 34638576148527) (lf 14967070879) (lf 3162411)) (node (lf 10994736874783114616866) (lf 113812943986883) (lf 1117024664621465800) (lf 3375461))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 127008023060679) (lf 61030211084363)) (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 5436465227) (lf 140203907735787)) (node (node (lf 50031738740763) (lf 16912621692) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 52232641470535) (lf 210015244632126)) (node (node (lf 88253503491431971867082756) (lf 138553095848026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672815) (lf 17114587295) (lf 3178801))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (lf 7315365933) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 16040714443) (lf 9372026984762097385646)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 52233044189211) (lf 3293443)) (node (node (lf 56628003266595) (lf 139654889193596) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 811075) (lf 3178809))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154468903) (lf 113813212455107) (lf 8389500973)) (node (node (lf 12147925139) (lf 15704580202) (lf 12147925139) (lf 12147925139)) (lf 11363464594523139899412) (lf 132505178579145) (lf 1085498367919587504)) (node (node (lf 4228112407) (lf 131953610063926) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 68725718605853) (lf 3162383)) (node (lf 8486285992611741450374) (lf 5033746499) (lf 195719646969892) (lf 3342661))) (node (node (node (lf 1679517) (lf 1106053) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 6241787981) (lf 69826572574827)) (node (node (lf 14429905047) (lf 12483436602) (lf 14429905047) (lf 14429905047)) (lf 101717107859607) (lf 14430134419) (lf 2039992)) (node (node (lf 87650737709102135901454371) (lf 128656283091016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 16980353181) (lf 3522851)) (node (lf 128104447385737) (lf 13758931139) (lf 1071984270166769830) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 127008023109831) (lf 13355938164705535475786)) (node (node (lf 927837191354318982) (lf 15704563818) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 5302214727) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 12416639145) (lf 118211661586583) (lf 140203773386943)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 140202699579551) (lf 3326257))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 1044949476249747652) (lf 7584194667)) (node (node (lf 82814444134824463330082835) (lf 12214919222) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824083) (lf 8781650092566125297862) (lf 1657386792662171696)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3449251)) (node (lf 88859811084653856798556166) (lf 9371806279240076607646) (lf 6913024035) (lf 3440955))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (lf 7449468967) (lf 120410416439491) (lf 132507057873069)) (node (node (lf 12147990677) (lf 16644104312) (lf 12147990677) (lf 12147990677)) (lf 846777897163571348) (lf 1728595) (lf 1085497268139327664)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 14832853197) (lf 3293455)) (node (lf 26940786663461) (lf 13356277955) (lf 61029808136231) (lf 3457353))) (node (node (node (lf 385041) (lf 11274616837) (lf 385041) (lf 385041)) (lf 11215841098488869093392) (lf 14027432139) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 14362484822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530070) (lf 14161584277) (lf 208915598770236)) (node (node (lf 11476983971) (lf 139651399532616) (lf 11476983971) (lf 11476983971)) (lf 16980091061) (lf 69825364451359) (lf 3211559)) (node (lf 8560118009301034123400) (lf 56629748359235) (lf 132506789404841) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1646665) (lf 13355938164155175485482)) (node (node (lf 663569) (lf 16644087928) (lf 663569) (lf 663569)) (lf 3691405331) (lf 7449731143) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 118211594469526) (lf 140203706269886)) (node (node (lf 810742502000967812) (lf 136355146301546) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819292335) (lf 14899970256) (lf 3424565))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 12684992677) (lf 1044949476249731208) (lf 7315742797)) (node (node (lf 14161207443) (lf 13422878792) (lf 14161207443) (lf 14161207443)) (lf 31339638579237) (lf 12396576851988690042896) (lf 132507192107217)) (node (node (lf 12684861589) (lf 138550545711156) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 12765570287405265141786) (lf 3211529)) (node (lf 127004935774371) (lf 104466222612656) (lf 15504007331) (lf 3277117))) (node (node (node (lf 630829) (lf 3539325) (lf 630829) (lf 630829)) (lf 12819243183) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 17046757502) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 6107586627) (lf 203416228479026)) (node (node (lf 14966579351) (lf 128655343566906) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 16980353243) (lf 3227925)) (node (lf 10920688686960707141640) (lf 8338874188302428700867) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 647175) (lf 12214255621) (lf 647175) (lf 647175)) (lf 132503030849709) (lf 14027432133) (lf 61030076833839)) (node (node (lf 12349259924) (lf 15436226662) (lf 12349259924) (lf 12349259924)) (lf 1515577) (lf 14094467220) (lf 16980476124)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 14967070935) (lf 3424553)) (node (lf 58827831894059) (lf 56630687948871) (lf 136905372803241) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 5436416071) (lf 131407411962027)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 14966989007) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 23086153800) (lf 3195139)) (node (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 1802448) (lf 3408183))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 58829979639883) (lf 7584194605)) (node (node (lf 1243008891726479364) (lf 14630838362) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 31339638464533) (lf 14027448521) (lf 132507191877809)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 990912328639266970) (lf 3244301)) (node (lf 127005338427555) (lf 12617973936) (lf 7315677221) (lf 3350935))) (node (node (node (lf 1286277) (lf 3441023) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 5167996997) (lf 1135037413930401964)) (node (node (lf 12282159251) (lf 12080783412) (lf 12282159251) (lf 12282159251)) (lf 11437260579666835947542) (lf 1728707) (lf 15168323762)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 12685107357) (lf 1810589) (lf 3195163)) (node (lf 97318121824421) (lf 5167980613) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 11879686313) (lf 15906480325) (lf 69826438291503)) (node (node (lf 1269787) (lf 16107315312) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 6376054867) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 126458467762266) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 14967038159) (lf 3195179)) (node (lf 10994736881380318609451) (lf 118210990497987) (lf 1117024664621465768) (lf 3391845))))) (node (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 118211393151171) (lf 61030211084331)) (node (node (lf 1433759) (lf 15435874309) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 5436465223) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 17046683665) (lf 50031738707987) (lf 50031738707987)) (lf 12416639145) (lf 52232641470487) (lf 210015244501054)) (node (node (lf 95119098552483) (lf 139652607492186) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 122610245099727) (lf 3211569))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (lf 11879686315) (lf 128107132035271) (lf 1062978719843958954)) (node (node (lf 5570224147) (lf 12080021511) (lf 5570224147) (lf 5570224147)) (lf 12282388643) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 6241394717) (lf 109963242962996) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 51133398278219) (lf 3326211)) (node (lf 56628540137507) (lf 140200551866527) (lf 811043) (lf 3277113))) (node (node (node (lf 13490266249) (lf 3219847) (lf 13490266249) (lf 13490266249)) (lf 4228243499) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 12147990677) (lf 16107044871) (lf 12147990677) (lf 12147990677)) (lf 11363464596172608667668) (lf 16174948557) (lf 8892402629997261095088)) (node (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 1567303803656044572) (lf 3211535)) (node (lf 8486322024707362447494) (lf 5570617411) (lf 195720318058532) (lf 3162439))) (node (node (node (lf 1679533) (lf 139269) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 6241755205) (lf 62129856929871)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 14698569923) (lf 2072701)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 1826911) (lf 3178789)) (node (lf 6789194545579406164104) (lf 13758963909) (lf 1071983720075411622) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 7896134315035445444742) (lf 13355938164705535475754)) (node (node (lf 1187857) (lf 16107044869) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 6375989323) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 122609976533143) (lf 17114710238)) (node (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325103) (lf 9371950412022486253726) (lf 3277107))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 936859236700815496) (lf 68727060930667)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 10537361557) (lf 128654940913716) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 12765570287955625000986) (lf 3482023)) (node (lf 88859811120685952352403462) (lf 12819341489) (lf 7181459523) (lf 3522875))) (node (node (node (lf 630801) (lf 3441021) (lf 630801) (lf 630801)) (lf 7449600047) (lf 129206509461699) (lf 139104127639757)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 6107619411) (lf 811091)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 16980353243) (lf 3326223)) (node (lf 31339370061861) (lf 13624713411) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 13758980293) (lf 69826572574799)) (node (node (lf 12416376981) (lf 14630469649) (lf 12416376981) (lf 12416376981)) (lf 828762948696850582) (lf 14832672917) (lf 208915598639164)) (node (node (lf 12013854883) (lf 119861129461846) (lf 12013854883) (lf 12013854883)) (lf 16980091053) (lf 69825364418639) (lf 3227943)) (node (lf 8560118009301034107016) (lf 56630151028807) (lf 136904835915977) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 44535120453701) (lf 131407546245323)) (node (node (lf 1187977) (lf 16912449541) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 7449862223) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 1515689) (lf 122060220711062) (lf 140203706269886)) (node (node (lf 810742502202318980) (lf 138554169589866) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819292319) (lf 1818844) (lf 3473717))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 15906218149) (lf 1663051) (lf 7315742765)) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 114912858317001) (lf 132507192107185)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 122610245001371) (lf 3227913)) (node (lf 100617059377319) (lf 12752224440) (lf 15772442819) (lf 3309885))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 1053955576194228418) (lf 1135039063399416012)) (node (node (lf 10256777031044682629126) (lf 11274616849) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638441930791) (lf 6107586579) (lf 1859795)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 14832853149) (lf 3277077)) (node (lf 10920724715757726105608) (lf 1613893) (lf 128108608643271) (lf 3178833))) (node (node (node (lf 385055) (lf 12214902838) (lf 385055) (lf 385055)) (lf 11879702697) (lf 14832771277) (lf 69826438324303)) (node (node (lf 101165137297544) (lf 15704342545) (lf 101165137297544) (lf 101165137297544)) (lf 31339772813353) (lf 120960373522580) (lf 16980476092)) (node (node (lf 29139809902627) (lf 136353804124246) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 14967070927) (lf 3457321)) (node (lf 58827831861283) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3342687)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 5436416069) (lf 129207851638955)) (node (node (lf 1543675923) (lf 139271) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 16040730831) (lf 140203773452495)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 23086432342) (lf 3219847)) (node (node (lf 30239724216359) (lf 139654083887216) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 1859683) (lf 3424567))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 1243022086335799300) (lf 15435874311) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 11363464596172608782372) (lf 132505178595529) (lf 132507057660081)) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 999919527894007962) (lf 3260685)) (node (lf 127005875298467) (lf 1597507) (lf 7315431461) (lf 3547567))) (node (node (node (lf 1417349) (lf 3473791) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 6241755211) (lf 1135039063399170220)) (node (node (lf 14429642899) (lf 12214255633) (lf 14429642899) (lf 14429642899)) (lf 11437233557518980268054) (lf 1728659) (lf 2039929)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 16980091067) (lf 16980353229) (lf 3277083)) (node (lf 128104984289447) (lf 11953832472922519257092) (lf 1071984270166999238) (lf 3408215))) (node (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 132503030833321) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 32437673631771) (lf 16643981329) (lf 32437673631771) (lf 32437673631771)) (lf 1405189058262908968) (lf 5839151175) (lf 2089087)) (node (node (lf 3020234789) (lf 128657491050586) (lf 3020234789) (lf 3020234789)) (lf 69823216705591) (lf 17114587351) (lf 3244331)) (node (lf 102816082665643) (lf 127007083520195) (lf 1117020816129196200) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269e08d800d00d1 0x26a649d851b1279 0x178a4d5c189059d 0x39428a49ad8376) (w 0x26c60da85e2935f 0x18824d9c30d01f1 0x20e24dac3d1079e 0x1b54370882b10b2)) (q (w 0x26e6396884e936f 0x1d1c03d49bb8dd6 0x1c744238746937b 0x6a44dfc00b00f6) (w 0x101428849c1834e 0x27161bf87049387 0xcf24d6c6d91359 0x1a24e3c29f06b2))) (q (q (w 0x1e6a328c6510c9e 0xb6c41c879b90b2 0x1c6442287389393 0x2a4e5c00b00ae) (w 0x198c2e847198e32 0x1cee38f873a939b 0x1d1e3a389cf80ae 0x18a411c847300d1)) (q (w 0x16c436e49d18c46 0x27560d182da93a7 0x14ea400c72f1001 0x20a440549d78232) (w 0x276e426883a93b3 0x11cc37a49dd8ffa 0x11cc116806893bf 0x278e131808c93c3)))) (q (q (q (w 0x2124408c8591021 0x168c319860c93cb 0x27a6341862893cf 0x27ae2d1862d0c1d) (w 0x278a4f6c20f0c51 0x136428949e38952 0x1c742d2800a93df 0x11c44ef471f8e3e)) (q (w 0x27c61b4806893bf 0x20124f9c5a10b85 0xd2c15f49f590b2 0x276c3c949f78516) (w 0x27e626c851493b7 0x178a3e5c8370f95 0x20fc42e49fb880a 0x27fe18586e493fb))) (q (q (w 0x1dba3d4c7330f51 0x20a4420476f906e 0x280e2d085c49403 0x281641d872b0ffa) (w 0x2092503c3ef0b9d 0x1ac4504c83d107e 0x28364fa88389417 0x20e4507c85910ad)) (q (w 0x13c2509c7051423 0x20043cb4a158ab6 0x21343c982c2942f 0xdbc0344a199076) (w 0x1e6639887989437 0x287626d854b0a75 0x1dda50fc2830779 0x15fc2894a019402))))) (q (q (q (q (w 0xbb2511c4d91443 0x144a512c29d0602 0x1cac4034a278ace 0x28ae1c989c69453) (w 0x144a516c5670e0d 0x21344254a2f8b02 0x28ce2b186f49463 0x1dda51ac68b0e21)) (q (w 0x27642e84a378e5e 0x27642e94a399082 0x1ccc41086ac9477 0xa941764a3d90ae) (w 0x290614183ba947f 0x27ca521c66f0e05 0x211c3ae4a458c72 0x1c1c24b87048ebb))) (q (q (w 0x1cb441e86e0948f 0x292e41c86e09493 0x1d6a526c8570e66 0x2934383475b908a) (w 0x2946396883c949f 0x145a529c3e709e1 0x27f43824a55880a 0x1b843348a1294af)) (q (w 0x296632a80689427 0x144a52dc84d0ff9 0x29343814a5d8aea 0x2986426879294bf) (w 0x1b9250cca190dc1 0x122c3814a638626 0x299e2f486e294cb 0x1dca534c25f0119)))) (q (q (q (w 0x6ec2f04a6b94b6 0x28fe1c68a3e94db 0x29be2d086690ba1 0xfc4538c5a10ba5) (w 0x29d62d085ce94e7 0x26e43ca4a778cd2 0x29ee1cc8a2494f3 0x280a52cc65314b1)) (q (w 0x1bba53ec029004e 0x15fc3894a7f94f2 0x2a0e50787fa9503 0x1c0a3bac83f0ee9) (w 0x1cc43bc4a858cf6 0x1de61b686f88e63 0x292c399880514e1 0x2a2614482c2950f))) (q (q (w 0x221a545c6390dd5 0x138452e4a8d94fa 0x2a3e36c862294bb 0x1d3a548c34b0651) (w 0x1fdc394c07b0e52 0xa7c1ac82ca8e9f 0x2a4e1878a1e8fef 0x299254ac30f1481)) (q (w 0x18e43764a658912 0x2a661f885ce952f 0x211c3d94a9b8b52 0x1d2c40d87ba8f67) (w 0x1fea1c4c07b0712 0x21643ee47bb93ea 0x2a7618d86e48fbb 0x283c4244a9f9126)))))) (q (q (q (q (q (w 0x1b92551c6eb1543 0x20ec3704aa585ea 0x1782554c72b154f 0xbba555c59f0332) (w 0x6642f34aad837e 0x1e4e5548792955f 0x15f4554c4010a2d 0x1f3641487cc9563)) (q (w 0xbba559c6db05d9 0x32c07a4ab58366 0x2ae63308702956f 0x1cbc55dc8410dc1) (w 0x1dde0eb872f8eee 0xb3255ec57d0b25 0xc5c07c4abf86da 0x2b0e1cc87129583))) (q (q (w 0x2b1634884bf0d95 0x278a563c09b0b35 0x2b263878713073a 0x1782565c30705d5) (w 0x286a566c68f037a 0x6ec0f64a1b86e2 0x1ccc42b89c4959f 0x2962568c6ef1092)) (q (w 0x2b4e37c86f70aca 0x2b4c50d86531465 0x2b5626d853a9467 0xb960b382e5059d) (w 0x20723e7c8450f9d 0x1ec33f874d0fea 0x17044dd87fe95af 0x2b6e1cc83ba95b3)))) (q (q (q (w 0x18cc3754add91c2 0xde41a283b895bf 0x1c6638d871895c3 0x15a38dc9bb1079) (w 0xbe456e47398e72 0x1184220483d8132 0xb7230ac6150c1e 0x1d1c03d49bb8512)) (q (w 0x1c76423871c8e8f 0x2b762d1862d0b81 0x295e16d8a570f3d 0x174a571c6330dd9) (w 0xd145714ae58346 0x134438c4ae785a2 0x2bae1ee85c095d3 0x1ffa576c6730ba1))) (q (q (w 0x73435649b99372 0x2bc64dc8ae295df 0x170a579c6730b9d 0x215c3998af58ff6) (w 0x2be62d185c295ef 0x20ec39587fd0b85 0x199457b87028ffb 0x2bee0df85e295ef)) (q (w 0x2bda57ec1bf0bcd 0x1c0a57bc5a30c5a 0x15042cc4aff8cca 0x2c0e0c082c29603) (w 0xf5c582c1811405 0x1ccc41586d4960f 0x16840d385d09613 0x2c3607280f89617))))) (q (q (q (q (w 0x3e2587c5b10c41 0x2022588c0e50612 0x2c5642e8b13907e 0x20b23cfc83f0f3d) (w 0x68c36a85d11452 0x2c5e0d185d09453 0x170258cc6e11201 0x21743814b1b8c56)) (q (w 0x27ca404c8090e5a 0xf5c27a4b1d8302 0xde43884b1f8172 0x2c8e152833a9643) (w 0x173a4f6c5b913d9 0x23d2592c6630b52 0x2bfc33488f913a6 0x23d43158b1c964f))) (q (q (w 0x26437185e90d92 0xde41dd4b298136 0x212439988570e0e 0x292a595c0991516) (w 0x2c9c3814b2d85ea 0x2c9e596873310ae 0x1bbc524ca49109d 0x2374472834b165b)) (q (w 0xbd4593829d054a 0x13642b385411656 0x24144ff89011212 0x1b82593c57f0ab6) (w 0x18ac3644b2b8e36 0x1c0c3758661165f 0x1ccc39588571096 0x264598c8391076)))) (q (q (q (w 0x24242b385410136 0x23f42bf855b120a 0x2a843814b27964e 0x2c6259ac6eb1667) (w 0x1bba58ccb2713fe 0xd143838b279542 0x2641dd83bd06f2 0x159c2a08b1905ea)) (q (w 0x15fc484855b120a 0x2cde06580fa9633 0x25c17a82f911ba 0x2cee14f833c9673) (w 0x215c59ec8591041 0x2b9259fc6ab10af 0x18e438d4ae58b42 0x2cc4370471b8dc2))) (q (q (w 0x23f2598c09b0132 0x2cc65988b418e36 0x150417a831b1202 0x156c48289090ace) (w 0x2ce45984b438afe 0x241448485670a82 0x2c64470857f0ab6 0x242437289009213)) (q (w 0x152c2c749099686 0x1f6484807f00fa 0x1fe2f585a111e9 0x2c66395884b0dd5) (w 0x1b2c03f851b11d1 0x23e203fc09b0132 0x1a2c34288f50b52 0x28ac472407f80fe))))))) (q (q (q (q (q (q (w 0x3f4144829111ba 0x1f9c415852f0daa 0xeea03fc4cf00fe 0x2641cc882b8612) (w 0x1fc2bc88f091f3 0x1fe2b388490e66 0x1bbc03f831b1201 0x2641dd83b9068a)) (q (w 0x28ae47c88e1120a 0x1ffc18c8b2911b1 0x213c03f872d1202 0x18ac1a583bd0de6) (w 0xe4c36488e506ee 0x16446e8a2b0e1a 0x241404d809900b6 0x236202cc8f911c2))) (q (q (w 0x146c17d88e90bee 0x68c539405b8dc2 0x17cc47a88d911d2 0x16c48085e90bea) (w 0x1ccc39588051076 0x18ac37888491096 0x1c341a286cb0d92 0x16418883bb077a)) (q (w 0x26c04c88f911c2 0x21243754059920a 0x16202dc8050e66 0x1f448488ed0a82) (w 0xbd441e40598ab6 0x1bba03ec8dd00fa 0x1645a0407f8696 0x15042ad890500fa)))) (q (q (q (w 0x32c18880fa80b3 0x16602c809700fb 0x16602c8a9d1201 0x17022faca7f057d) (w 0x150438d46f18c72 0x1cb64f2860e8e57 0x270a399c62f0dd5 0x1984364483d89b2)) (q (w 0x20a440585ce91cb 0x1d263a4807a9017 0x29d2476c62d15f1 0x136428848f587e2) (w 0x209e414882691f3 0x1882482c40b0a21 0x6d42f049098cc2 0x28ae4048a7693cb))) (q (q (w 0x1b5438189fd105d 0x2c0a4fec5a10cd2 0xfac47c4a738512 0x2c0e1bc870494ff) (w 0x1c12594c61f0685 0x18e43554ae195c2 0x1e8e3df87a29663 0x16e31c805b14ed)) (q (w 0x1ffa405c80b10bd 0xa9436e47ff907e 0x1aac58c88229673 0x2d062d086f09633) (w 0xafa5a1c3a305e5 0xc427b4b458516 0x1eec2e04b47805a 0xf3c22b47bb8b9e))))) (q (q (q (q (w 0x2d2650b82be88af 0x26223a2c8450e89 0x2c725a5c5a10b46 0x1c4a5a4c1811692) (w 0x13642794b4d8b1a 0xa2c1448938969f 0xb401884f496a3 0x9e434986ca96a7)) (q (w 0x1a4c1d2871096ab 0x29a601f8a6896af 0xbb2416c82d0da9 0x1a25acc39701c2) (w 0xafa5adc55f0ac2 0x202c3824b5d93b6 0x16d457d480b8da2 0x2d7e59f89c495f7))) (q (q (w 0x2d861c385710e0d 0x8e409889df00d1 0x1be45b1cad50a72 0x196a5b2c4db0aaa) (w 0xbca5b3c06500c6 0xdfc1944b69837e 0x6ec1754b6b8522 0x171c2d283de96db)) (q (w 0x21143e34b6f8b86 0x195c03386588f8f 0xcec09889d08caf 0x28c441146598686) (w 0x2dce3568b718dda 0x1b2a5bac5a10ba1 0x2cf44024b778992 0x2cf60238ac0900b)))) (q (q (q (w 0x1c0a5bcc3fd0a21 0x83c19d4b7b8ace 0x2dfe339870296fb 0xcea5c0c4c30b29) (w 0x2a843764b838452 0x2e161f585de9543 0x2e1e0b7816d0675 0x652245c48b0d65)) (q (w 0x211c3e04b8982d2 0x2e2e1a2833a8f83 0x2e36120823f05b5 0xcea3e1c8370f85) (w 0x1cec3c34a8f951e 0x2a39dc26d00ae 0x17dc5bb471d8e3a 0x2dc43554b8f8506))) (q (q (w 0x2e4620f86aa96e3 0x2e4e36284790d95 0x2a5a5cac62f0dd9 0x1d02425c84d1096) (w 0x18823a0c0570fea 0x4ac1604b978942 0x93c12682da9733 0x2e761a986ee9737)) (q (w 0x1a23a2c74500f5 0x16625cfc64b0c9a 0x21344094ba1898e 0x1e5641f87949027) (w 0x205a5d1c04701f5 0x138428848179052 0x16c434b86209053 0x11943554ba588a2)))))) (q (q (q (q (q (w 0x2ea620b86aa974f 0x2eae362849f0d99 0x2eb6255849d0d95 0x2c0a324c6490ded) (w 0x10342f34b03949a 0x2ec61528b6c975f 0x63a22bc46f08ad 0xbc0c9418f805e)) (q (w 0x64601781908327 0xfa20cac02f0329 0xfc0e243e98062 0x72601f81c8838b) (w 0x3b20cbc02f032d 0xfc0e140ed807a 0x71e01f81c68387 0xa124f1c04113c5))) (q (q (w 0x26c26540998132 0x12601d8048850b 0x103a208c0410821 0x104209440f8082) (w 0x132e1148b888827 0x11205fc025017d 0x25425a40238046 0xf7e01483de808b)) (q (w 0xfda1fcc03907f1 0xdc0d743f78072 0x6ae01b81aa835f 0x3620d6c0370359) (w 0x9c0c240d9806a 0x9b6049826c830b 0x9c205ec0250179 0x16c44f442718126)))) (q (q (q (w 0x9be049826e896b 0x2b3206bc03501ad 0xc245ac49e98b6a 0x2d661538b68959b) (w 0xb925b4c6631535 0x10456442e5854e 0x270601b89c09593 0x2a3ddc5a10f75)) (q (w 0x1c8c00547218e42 0x1c96392800a8e47 0x15a005c7270015 0x1cf402b47278e7e) (w 0x15e3a180568e7b 0x1ea39fc74b00f5 0x1d44056407b8e9a 0x2b63a980ac8e87))) (q (q (w 0x5920a5c7610295 0x1d940b2474b8ec6 0xa6e3c7829a82cb 0x1b523a6c8310da9) (w 0x20cc36a4751905e 0x1b5641a86d48ea7 0x1faa3b0c7f90fc1 0x1fe405647638ff2)) (q (w 0x52e3fc814a815b 0x5923b2c7bf0f5d 0x21643f341658f7e 0x1d2e42c874a8f1f) (w 0x1fa23d5c84d0f55 0x213441647af909a 0x1d4641f87508f7f 0x1ee23bdc8450ef5))))) (q (q (q (q (w 0x211c3b447b9908a 0x1df6423877c8ed3 0x1fba3e8c8470fa1 0x20dc39b47e1908e) (w 0x1d5641b87548e6f 0x1daa3acc8370eb1 0x20dc3f1476b906e 0x1c8641b87208fc7)) (q (w 0x1c9a391c81b0e45 0x206c39f47279036 0x1f4e3fa87d28e7f 0x1ea392c7f50e49) (w 0x1ef43c1407b8fea 0x1e363de878c8f07 0x15a005c7bd0015 0xf400f40578f7a))) (q (q (w 0x216042801e807b 0x7a01dc03b003d 0x10400f403f807e 0x206040801e8083) (w 0x7a041c083003d 0x22f400f47bd9142 0x1fa6458801e8fcf 0x7a3f5c8a5003d)) (q (w 0x22a400f47ef9182 0x1fe645a801e8feb 0x7a40dc8c5003d 0x233400f482d91aa) (w 0x20c6468801e905f 0x7a419c8ad003d 0x232400f48359172 0x4e009808c803f)))) (q (q (q (w 0x23200ac0150119 0x21940464017802e 0x2440198022811b 0x12601580488047) (w 0xea265c02f0995 0x21ac3de403b8056 0x236435808c8f7b 0x1fa23f3c8850fcd)) (q (w 0x21bc3f547e990f2 0x1fbe44487ee8fd7 0x1fe23fac8730fe9 0x223440d47f990fa) (w 0x20b644e882c9037 0x20c2417c895105d 0x21dc41948319132 0x20d644088349067))) (q (q (w 0x27ca00fc891003d 0x8a40c7483782fe 0x18841168628831f 0xb3411a8190907f) (w 0x6044fb4845859e 0x63e0b4818e908f 0x2136310883f0cbd 0x174c284c50905bd)) (q (w 0xfc2f348598f7e 0x19408d48658082 0xbc2440c53d109a 0xabe157803d007e) (w 0x18e44238a790dd9 0xf9442648858696 0x89c3114889879e 0xbb244cc0990466)))))))) (q (q (q (q (q (q (q (w 0x137c36e48a181d2 0x4dc27848a58546 0x2214499413789ea 0x122454c91d12b2) (w 0xa840c84097812e 0x177a456c2cd05a6 0xf9c21748b18b66 0x2644572894a916b)) (q (w 0xdfc38348b99242 0x18e43198992917b 0x23162d185c09183 0x23265a586330b81) (w 0x46a466c8c51331 0x198c30648d182a2 0x251457f894291ab 0x18cc4cc4ae5917a))) (q (q (w 0x2bb2466c8cd1713 0x129c2094aed8b52 0x10401e85149767 0x2ede2f585de976b) (w 0x2ee6314883f0421 0x188a5ddcb9f0c41 0x268a5dec20f173e 0x2efe4a38959117a)) (q (w 0xb325e0c6331285 0x19625e1c0cd06d6 0x8043124bc5841e 0x2f1e14882da8403) (w 0x2f2648582f91219 0x2f2417d82fd1245 0x26fa5e5c6e11793 0x1d744de4bcd8b4e)))) (q (q (q (w 0x2f362d28bcc979f 0x216a5e8c5a10f7d 0x1d643a44bd38f7e 0x1be41b8865097ab) (w 0x2f3c0844bd78dea 0x2f6614587be979f 0x168c4be869512fd 0x543f34bdb8b42)) (q (w 0x23c647880170026 0x158c3288a1b0ded 0x14d22b2cbd70aca 0x1d5439e4bd7814a) (w 0x272e08389ca97bb 0x26525efc5a30f7d 0x2f8644a89010aca 0x1d1a5f1c2fd0dc1))) (q (q (w 0x15925f2c3830702 0x23a64b2887d11d2 0x1c0a5f3c4a9081d 0xdfc16e4be990b6) (w 0x2fb63e7873897d7 0x4144df4bef8886 0x2bb25f8c4d709aa 0x56c0d74bf38346)) (q (w 0xafa5fac1db03b2 0xbb20bec34702fa 0x19cc52f434781ca 0x6840ce89be97ef) (w 0x2fee26a87be97f3 0x3942894bfd8b5e 0xb0a600c4d917ff 0x296c53085c5163e))))) (q (q (q (q (w 0x23cc45f8746963f 0x30161c187069807 0x301e32380571031 0x3d2604c4d70e41) (w 0xa2c0be4c0b81ca 0x2712606c2fd02fb 0x1a0c2ef4c0f8cca 0x136c2aa84f29823)) (q (w 0x234605888d09827 0x4d403489df0a7a 0x136c5a38b651826 0x155437c86f50472) (w 0x2d962518456968f 0x1bd260ac6510ded 0x13da5b1c6f916c6 0x277c23e853d11a2))) (q (q (w 0x171a468c3711436 0x20ec52d8c178302 0x6043c98b449833 0x306e37c83450f27) (w 0x307600b8013007d 0x2c2260fc5b10c45 0x2f5406b4c21899a 0x74a5eac2dd1736)) (q (w 0x2652611c243049a 0x24c0ed4c258b46 0x103460e4c278122 0x101428a4c29837e) (w 0x2bd2616c0e51857 0x30be2d18af59612 0x1c1c513c0cf144d 0x30c63ce885b05ba)))) (q (q (q (w 0xeea619c16d0421 0x169c38f4c3584ce 0x30de3e889bc8e3f 0x30e649786651261) (w 0x30ee49886691259 0x2d8a61ec5a3125d 0x1bd437c84db11a2 0x7ec19548d18aaa)) (q (w 0x182e30581fa96c7 0x42a61fc2fd0f25 0xb0439380a10ebe 0x26320bec28b02fa) (w 0xa043664c418ce6 0x31160c082c49887 0x2f2623c9b90dd9 0x544174bdd97ba))) (q (q (w 0x5cc04381c69893 0x312e00a87ea838f 0x31362a387270fe1 0x42a0bec14102f9) (w 0x2a627c13f014a 0x110c3ea8057113e 0x314e26c84f498a3 0x283c19485250e0d)) (q (w 0x315641d88390f56 0x4c00b80150fe9 0x2f343a848dd91ba 0x14b408383250922) (w 0x213c424878f0a5e 0x68c4e486e0979b 0x315e32286ec9393 0xa445f54c59869a)))))) (q (q (q (q (q (w 0x316e322883697d7 0x31761c183811379 0xc9a62fcc4f16d5 0x86e1a686ed0436) (w 0x318642089d90ba9 0x318e0fd815f03ad 0x2e62632c1fb0659 0x2acc5ff4c678692)) (q (w 0xa2c6334ab381ca 0xdc0c081d698cf 0x7042f34c698066 0x31b60a8853c98d7) (w 0x14d21fcc3f90a15 0x14ba637c52f08be 0x18c43554c718206 0x2c1c27846318966))) (q (q (w 0x31ce5f189a0960f 0x14e25e6c4cf1799 0x114c4408c6d98da 0xf3421283e89103) (w 0x1efc2668b1e98eb 0x31de2a084f2963f 0x2a5a63cc64307bd 0x5dc0fd4c7b8696)) (q (w 0x307c4794c7d8656 0x7ec3c0874111ee 0x307e0f886610ce2 0x31fe01280270589) (w 0x320613586410d59 0x5f64fb817d18f9 0x1fa63eca790581 0x22041574c8394f2)))) (q (q (q (w 0x16c436e82a9054e 0x19843348919122e 0x246c437870315fe 0x212c42d42af89b6) (w 0x220613686b29097 0x14f2642c34b1095 0xa2c0be4c8788de 0x5f63a087810696)) (q (w 0xd2c644c84b0e0d 0x32362d089909917 0x30fa647c4d909e1 0x5fc5b74c918696) (w 0xfa2649c7c1139e 0x325e1e78c9588de 0x6742e84c9989e2 0x2bbc4f94c9b8b5a))) (q (q (w 0x1bb2577ca6f0c72 0x32761a686418c82 0xd1464fc2670765 0x12bc3c98ca18d62) (w 0x15a44c2854b0b2a 0x1c041bc82fd0ace 0x328e1bf89490612 0xc246518ab312f1)) (q (w 0x159c1bc837f1292 0x20f44bc4ca3904e 0x604631832c994b 0x8c2a58ad501fa) (w 0x26f44c287370efa 0xa2c2b885690e92 0x240c4678567082a 0x2682631cc0d05fa))))) (q (q (q (q (w 0x25e2653c96b0a36 0x25241848ca7161a 0x20e45078097117a 0x32841604b0d98e6) (w 0x3ec2ca80b9095e 0x1c044a483090a96 0x2984145837906fe 0x32862b489850ace)) (q (w 0x1654228844b0509 0x265c26d854b0a72 0x261465087050cca 0x159c17e899d0ad2) (w 0x329e46889809943 0x2d6c654c4c30b39 0xc241db836f1436 0x23f41bc837f128a))) (q (q (w 0x267417e8a4f1122 0x156c60d4a4f9336 0x260c2678bde9837 0x240444a8be111a2) (w 0x2f841eb8adc97bf 0x25dc655c55b191e 0x306e17e8c1a995b 0x2f845ef885b15fd)) (q (w 0x2f7e60d831d0516 0xdc44e882511131 0xedc4c685b10776 0x198433489950612) (w 0x1c0c57f8bbf06f2 0x226648088950e0e 0x2efe2a785750b2d 0x21743ff8bdf1959)))) (q (q (q (w 0x226618e8c1b1132 0x8c1848c3517e9 0x19bc3a487370ede 0xe0c1c089490cd2) (w 0x1c1c45e870306f2 0x210441c8a37141e 0x240c4d08c7305fa 0x10545278899119e)) (q (w 0xc742b48ca68e6f 0x262a448c89111fa 0x323c41e83d7160a 0x16a43df48998ab6) (w 0x75c11f826e91fb 0x296c44c4a4f83b6 0xbf44488975154e 0x22662b3899b133a))) (q (q (w 0x1be2582c6650e09 0x11544264bdf8ab6 0x130c28884e109c6 0x25e42cd8405097a) (w 0x265c4c785b118c6 0x198433286690ce2 0x306c6518705148e 0x29843d58a37141e)) (q (w 0x1b8441d88411072 0x260a5fac56705fa 0x240444a856911a2 0x12bc41186aa9837) (w 0x164c332862d14b6 0x25dc2ad8be11956 0x22645fa89a11836 0x1cde18e87370ace))))))) (q (q (q (q (q (q (w 0x22664b3851b1335 0x251444c8b1112e9 0x20e45078097117a 0x22664cd82fd0dc2) (w 0xb0c05c855b169d 0x25d417e828b0302 0x20ec53088991122 0x266c4ce82fd0dc2)) (q (w 0x26c02c859c9123 0xc42ad84f880b3 0x164563409b805a 0x2bfc28d88e880b3) (w 0xbf43708839141e 0x25cc5888ae49133 0x1b8441c8a0f15fe 0x26c2b248e985fa))) (q (q (w 0x22644748ac780b2 0x60457b8be1012e 0xbdc58889469133 0x2b9618483b691d3) (w 0x1c1257bc181184d 0x306e1c08bf58ce2 0x30d604a80930d61 0x1d32631c55b0b2d)) (q (w 0x159c6314ca39002 0x145a44cc899194f 0xb7414280cf0936 0x166c4a4847706fe) (w 0x32844bc8b110b2e 0x159c413879b141e 0xbf441d88411072 0x22644d08c73161a)))) (q (q (q (w 0x1cdc04b828b1122 0x21742d187508e6f 0x245448c84cf15fe 0x21bc46c88d10aca) (w 0x2bfa448c28b063a 0x246444ccadd1506 0x156c647856507ae 0x30722b2c86f11b2)) (q (w 0x244a468c5810afa 0x329c48d88910aca 0x24422b2c737123e 0x19a44c447378a36) (w 0x23b2448c70315fe 0x2a742b248d98302 0x167424e82848acb 0x128420748ed8b2e))) (q (q (w 0x1d3c2b94b0d87a6 0x136c2a584f28ae7 0x302e1848c0a8e9f 0x2152639cc911335) (w 0x1e3c2964ca18eca 0x15145f24ca79092 0xa2c6224cab8a86 0x10542904c458696)) (q (w 0x311405c80fb0092 0x1c0c33787490fc6 0xd2c42583810706 0x23fc465890105ea) (w 0x2a5a290c88505fa 0xd2c290879910aa 0x1594639834b1912 0x1f8e2a0807e8a43))))) (q (q (q (q (w 0x181e19386070e09 0x5f43bd852516c5 0x31fc3808c350e72 0x5f6633828b0696) (w 0xc9c3828669183d 0x18fc317817702fa 0xafc60d8c670c56 0x1fc3768c9d18fe)) (q (w 0x29843d58827141e 0x20ec42088391462 0xd2c14582fd0dc2 0x5f418e88a882fb) (w 0x12bc598484b98e6 0x159c4c1854b0b2a 0x31ec42888270e02 0x25dc2b48c7302fa))) (q (q (w 0x251c42582f51566 0x5f42b3837906fe 0x218460d488598e6 0xca44e78765137a) (w 0x327429285430a8a 0x15ac1a5828b00fe 0x3f450e48618ada 0x31ec42487a90652)) (q (w 0x159c1a5828b1306 0x52454cc7302fa 0x138c28b882f0802 0x1241cb839509ca) (w 0x23a45598bff01ca 0x251c454856912ee 0x221442582f505ee 0x31cc0be89010ace)))) (q (q (q (w 0x74a0bec5650a42 0x18e4359452182be 0x221604a80931097 0x181e3d6885d0c0d) (w 0x3132454c9ff11bd 0x2184194863f024a 0x1eac03f86ed193a 0x21861a5828b1462)) (q (w 0x31ea0beca9d02f9 0x31ec48d48e99492 0x2c4428d89129493 0x2dba5b1c0971222) (w 0x245465585430306 0x1b9c18e8541055e 0xdfc486837910da 0x1c0c3378c5d0f82))) (q (q (w 0x246c31c88a311ae 0xabe2a582ae983f 0x307c1578bcd1229 0x1f945b184150a3a) (w 0x283c381866f0e52 0x292442788490ffe 0x21b446b86e7063a 0xe041c183791146)) (q (w 0x23a417a837f121a 0x246a157c91d1236 0x16542578b710c72 0x15a448a891b0a96) (w 0x23a417a8ab31226 0x24341bc891b0696 0xabc380856706fe 0xdfc48689ff123a)))))) (q (q (q (q (q (w 0x15a450e8914855f 0x1b845e48c011226 0x21243d4832901fa 0x159c430883b18f6) (w 0xd2c1458c850e0e 0x1476451886d11ae 0x23a60ae821703f5 0x1e044748aa513ed)) (q (w 0xc9c194814300f6 0x213c42487950f52 0x1c14523866518f6 0x322c430885b1836) (w 0xd2c145851d123a 0x1476451886d11ae 0x1472430c9db0581 0x15940be891b055e))) (q (q (w 0x14765888978855f 0x25222b2c2810d91 0x28cc48149db95ca 0x276a047c869011e) (w 0xdfc1bc834517be 0x26824edc2fd0f26 0x276c44a89011466 0xc2407d4901855e)) (q (w 0x28ce263859c93b7 0x167407d84c90091 0x8c41bb8139026a 0x1c0a024c3090776) (w 0x28cc50d4a498ad6 0xf5c2784b6380b2 0x156c04d8b62979b 0x252260fcbdf16c7)))) (q (q (q (w 0x240460f837f13fe 0x130455e4901855e 0xb401884f8957b 0x31ce17a83b6988b) (w 0x31cc3c98ae5128d 0x24041a5837f06f2 0x2b9634185e08f27 0x16461f8049128d)) (q (w 0x1e4c1a5837f06f2 0xabc18e89010dce 0x5400b803c8093 0x24062ad85928f27) (w 0x27325dcc6d91771 0x2f0c4f849cd8b52 0x31ce0a489bc93e3 0x16d440d4c7f8926))) (q (q (w 0x2b242884c858b66 0x29bc40286ac9593 0x19a431c824b0482 0xf5c2a08c8e900b) (w 0x1ffc51885c10dd6 0x30d447588251046 0x31fa644c5a10c72 0xf740968805139e)) (q (w 0x1bac37687050442 0x283c4f985c114fa 0x208c41087ff1462 0x19a42d08639104a) (w 0x10743554c8b8072 0x19a431c8c8b195b 0x32261f886691912 0x1ffc4138ba90b81))))) (q (q (q (q (w 0x3224381885d10be 0x2ea633485a10c72 0x119c11f812d0e75 0x1bb461a86ad0442) (w 0x29f45378aef0dd6 0x28c441389f30b82 0x216c42f87ff1626 0x19a42d0863910ba)) (q (w 0x124c231804494fb 0x1bac232804488c7 0x118c2e0880110a2 0x30d435587450fae) (w 0x20140a485a10c72 0x124c5d480390e0a 0x118e3348a7d0e06 0x201623387c107bd))) (q (q (w 0x20143e4850107ed 0x28c42e086eb0782 0x118c41288230ffe 0x168431c8ba90926) (w 0xf063348a7d0e06 0x29943ed841f0089 0x1aac096822100ae 0x20944f986ed186a)) (q (w 0xa42338a5b1462 0x1eec02d88071626 0x19a453e83c10b9e 0x1efa02dc6390b42) (w 0x315a1e0c5a7051a 0x16c4608446386a2 0x169c14687508f93 0x15ac2308bee8fb7)))) (q (q (q (w 0x14bc29983cb0c12 0x17021e5c7af0f7e 0x11741ef46099946 0x29f623c859c900b) (w 0x2bbe2e186d1057d 0x1f625d4c7ff0f2a 0x7e25f7c0451926 0x1b82122c24502be)) (q (w 0x315e3558c119412 0x322619e822b0685 0x104a645c7ff0b81 0x13242194413879a) (w 0x328e089853c9927 0xd941b3847d00d1 0x2d1c2aa86f90dea 0xdcc1ba8068968f))) (q (q (w 0xfcc1fa89be86e7 0x194031865c86eb 0x32c606582cc995f 0x2d4a57cc18315f1) (w 0x128c29e4b538db6 0x32d658488489967 0x2b2265bc84f0dd9 0x1c6265cc6db0afe)) (q (w 0x3c265dc5a50b4e 0x1ff437040f182a6 0x10d265ec1810ffb 0x8343114cbf8992) (w 0xe145cd87049983 0xac17a80fa9987 0xac07d4cc5805a 0xe541784cc7805a))))))))) (q (q (q (q (q (q (q (q (w 0xac4ed4cc9836e 0x160c0464ccb805a 0x333e12b8098999b 0x28a633185a91451) (w 0x1b8413382f503cd 0x209441c886f0d5a 0xbc3a88b091452 0x334631685a90056)) (q (w 0x1f9c2678ac91069 0x44007800d0a7e 0x3344564c4cd10d6 0xe4c43c89a70522) (w 0x198443b886b00ba 0x1fbc00f84a50956 0x3c44681c9001a 0x18402f869f0022))) (q (q (w 0x17e046869b0d22 0x21cc030c3590675 0x3414882890fd2 0x21ae5a98011001e) (w 0x234255805f0e25 0x99c20b86ae80bf 0x7ac2fc81e710fa 0x209440383190b9e)) (q (w 0x1d443df860910de 0x16a4015802f1452 0x21e4148802b8c5a 0x46a20bc7130726) (w 0x105c3898ac90726 0x21dc02e805f112a 0x7c25284ab0cc2 0x4400687ef0d22)))) (q (q (q (w 0x2234007869f0392 0x1fa202ec08d0d36 0x34148886b0726 0xb3a02fc011001e) (w 0xd7c19d408d8626 0x28e437043138726 0x1b7220bc1a305f6 0x22522fccb53099a)) (q (w 0x7c43b8cd10056 0x44006800f0fde 0x16ec2fc805f0cc2 0x4434e888d001e) (w 0x1a4c12e86a104c2 0x232015c87700ba 0x1765a9802d005e 0x17e1ce85850e25))) (q (q (w 0x1ed41aa402b8056 0xac387408d8e4e 0xe6c1ce8ccc8b77 0xae01587108bf3) (w 0xaa357c3c30881 0x3112015c5bb0bf2 0x140c5ea45bb8a82 0x291c194809f027e)) (q (w 0x283c3d482dd117a 0x2b4442788490f3e 0x21a443185bb00fe 0x27e1a5837f0522) (w 0x1d1423581250e71 0x86c03f86ed028e 0x291c16e8b9b0652 0x1ea44278705117a))))) (q (q (q (q (w 0x1e443ca8a0f0f36 0xd2c662809f0582 0xa4443488630042 0x20d204fc89d06fe) (w 0x159c28180cf13de 0x283c3cd88bd05ba 0xa44008800f001a 0x22746628a4b06fe)) (q (w 0x225209fc8770056 0x27c439813f00ba 0x17643c802b10ee 0x20c204fc31b198d) (w 0x44007800d0136 0x4fe18b8cc68137 0x1ed202ec05d0135 0x13da10dc3570e4e))) (q (q (w 0xd44320431b89b6 0x1f9c2a5831a8bf3 0x3405e80a30796 0xb4008800f0042) (w 0x1d5416188690062 0x21a437586430e7a 0xa2453082bf06a6 0x20ec51884630042)) (q (w 0x422018c2f90dc2 0x16ec018831b8142 0xd4c161831d0eb6 0x1b8441d8a61057e) (w 0xc617c81810512 0x305c1e5c4670dd5 0x51c38345bb8c86 0xc4320c38705ba)))) (q (q (q (w 0xafc1a985bb0e72 0x2984507879b08c6 0x20ec41c8a5b1462 0xa2443480210dc2) (w 0x14d2010c18105f2 0x8404d40318922 0x3c006813f0fd6 0x21dc015889d0022)) (q (w 0x19944f5400d80ba 0x21cc1ac82d0801f 0x2d4c016802f001a 0x27c44a400d80ba) (w 0x291c2b9400d801a 0x1dbc0d640118e0e 0xae24985ce8043 0x1e22016c5830e1d))) (q (q (w 0x1db40d5402f8ede 0x26e2a086ea80bb 0x297204fc25f0389 0x39451f413f81ca) (w 0x18823c4c309038b 0x1c1a3dac5390956 0xe8c38847e78ad2 0x21a626086c290c7)) (q (w 0x21ae1ec85a50b89 0x2a12437c6730e09 0x15b438348738ade 0x21e635a859890ef) (w 0x1c4243ec56915fd 0x1a64660488d8d2a 0x320c4fb48958b62 0x36665800c913b)))))) (q (q (q (q (q (w 0xb0a4d3c30705e1 0x1fa251cc17b051a 0xa2414588331686 0x3401f803d050e) (w 0xc1c1c68bb094bb 0x2d0e2d885e69593 0x198433488650fdd 0x31162448c7296a7)) (q (w 0xbe41448b5d0dc1 0x31ce099811c96bb 0x2d4a641c36d17bd 0x8a41084b53801a) (w 0x331e2ad86f4998b 0x1152665c6610bcd 0x294c32d4ccd88de 0x1c0a529c2390db6))) (q (q (w 0x146c3fc4cd18ad2 0x13cc09a86f899a7 0x1be266ac6db0ab6 0x335452c865114a6) (w 0x1ef4278847d07d2 0x342ad8cc70db6 0x294e23e83e88f7b 0x4ce09c8133067d)) (q (w 0x2742328c00d0ca1 0x3403449d1801a 0x278600689e080d3 0x296250dc00d1435) (w 0x345694a59801a 0x2e7e0068b9e95a7 0x2d6a32cc00d0cb1 0x344324b5b801a)))) (q (q (q (w 0x106006804090cb 0xfa5dac00d1769 0x34042403f801a 0xf6006803c810b) (w 0x2eea040c00d0101 0x340414bbb801a 0x2f160068bc48107 0x30725dec00d1779)) (q (w 0x346144c1d801a 0x30560068c149853 0x23423c9c00d0f25 0x341b948d1801a) (w 0x27c600689f086e7 0x24ba006c00d168d 0x32cc56a4b478cc6 0x33408e4cb389b6))) (q (q (w 0x19845574cd5818a 0x2abe1bf89c505b6 0x335e37089dd15b9 0x336601480270b8d) (w 0x197a66dc4c90b39 0x177c2f381c30bda 0xa7c5dc847307a6 0x16c41508865053a)) (q (w 0x152c5a74cdd8546 0x338614186cc99bf 0x5400980171065 0xe6c38848e191c2) (w 0x1c4a672c6a119c7 0x190c5754ce7873a 0x33a60dc85e095d7 0x13242c94ceb8bda))))) (q (q (q (q (w 0x1bd41b38a5899db 0x4945e74cef8df2 0x2f3e29a852d0282 0x2d6c52c83650ded) (w 0x12b2678ccef0ac2 0x32c2256c68d0afa 0x13546044cf3853e 0x11fc09c80689813)) (q (w 0x33de2de87be99eb 0x1bbc31f834f0e71 0x9045fa4cf98dd6 0xd841b1806897eb) (w 0x33ee14f82cb06c7 0x325267ec20f0c4d 0x1b4c28449b5936a 0x3256316860c8a13))) (q (q (w 0x1b1267fc3710ca1 0x1dc40d54d018506 0x10cc20984349a07 0x171436882c28827) (w 0x341e06584f29a0b 0x3ec07c80af01d9 0xa6e391829a9a13 0x1c261c286710e11)) (q (w 0x1f9a391cb870385 0x294a5e9c4cf17a6 0xf441f44d0b87a2 0x343e08c853c9a1b) (w 0x170a56cc63915b1 0x27742e24d118c66 0x345622985389a27 0x2db24ebc4e913ad)))) (q (q (q (w 0xe143824d17860e 0x1a943114d198ce2 0x15142a189ce9a37 0x347e1e984109a3b) (w 0x7bc0f681670329 0x348e31e87389a43 0xb2a692c1670321 0x2b8c2e1834502ea)) (q (w 0x1c12693c6330b46 0x17ac3e44b27964e 0x92c5ba4d29880a 0x1d14695c67d0e0a) (w 0x34be1cc8aca9a5b 0x34c62d3815b0b85 0x13c2699c28905bd 0xe4c3884d3587c6))) (q (q (w 0x296c5308aee9a6f 0x34e60d982ea95df 0x2d3a55dc8011575 0x83c3114d3b8196) (w 0x29ee0728a7a9a7b 0x2ee20c8c1690321 0x5bc0e14bb987a6 0x88410f81d282df)) (q (w 0x35061a586ec9a7f 0x32c6a1c315059d 0x351e00d811a9a8b 0xa74072830505dd) (w 0x352e26c86dc9a93 0xbaa6a6c37f178d 0x1be26a7c3010732 0x5460e4d5186be))))))) (q (q (q (q (q (q (w 0x29a602c8a68983b 0x5400980170fdd 0x126c21a4d5380b2 0x16c46424d558862) (w 0x33160b48cc4990b 0x30ca68fc4a11a3d 0xf0c4024c3384b2 0x33261838cc8900b)) (q (w 0x31fa67ec5b919f9 0x2546224c7f8072 0x33ae3478cea988b 0x3252579c5a915e5) (w 0x221c6014c958b46 0x22261e888889807 0x2fe265ec2fd1979 0xac41574bf9806e))) (q (q (w 0xdd601c8374855f 0x1220bec6ff02f9 0x2545f740498396 0x164097806897df) (w 0x228615488a09aaf 0x232257cc63715f1 0x1bfc15748c98c06 0x5f60e5817c855f)) (q (w 0x2aba024c2b10091 0x1a144ba4aaf8522 0x3566319863912e6 0x144a60ec0591839) (w 0x98460e4d5b81d6 0x357e02381ec9abb 0x20c26b0c15313c5 0x16400a80170026)))) (q (q (q (w 0x359634e87109ac7 0x162c6b3c69b0e1d 0x35ae1d48d649ad3 0x144a6b6c1b705d5) (w 0x2d1c4964d6f81c6 0x16842e04b479262 0x16400987929ae3 0x1c4c6b0870e9ae7)) (q (w 0x2cc08d4d7580b2 0x32d665a86ea9aef 0x35e649282911245 0x14b4127849115ad) (w 0x283c3c787070e06 0xfc433987ba9af7 0x1c1c0a2850a8f77 0x129c5344d7d8ae2))) (q (q (w 0x2cce5998ade9aff 0x2b2a084c0a90211 0x16c4984d81836e 0x36e06d80809b07) (w 0x36161bf829105c5 0x14ea6c3c85b1389 0x202087c10f0aa2 0x286c37d40e781ce)) (q (w 0x1b0c14084c716b6 0xef26c4c0590d8a 0xe6c46e4d8b8502 0x17dc3664d8d873a) (w 0x3646348870e9b1f 0x14cc29681430635 0x364e28d89288637 0x36560d181a70309))))) (q (q (q (q (w 0x357a6cbcd93124d 0x19cc4974d5f8bee 0x366e20088f89b33 0x28b26cec1130681) (w 0x15b42a34d9f86f2 0x1c9c4e787f1137a 0x170c575812d0442 0x2b8c3198adf0cf2)) (q (w 0x130425647f18b46 0x5346bb44ad881a 0xab415587f49aef 0x27ee2f889fa9b43) (w 0x164225810f00d1 0x742278212821f 0x12841e984549b47 0xc6618c86e49b4b))) (q (q (w 0x18942dc825b0421 0x5c3f44da78c42 0x1fa602c80150026 0x189c310825d0421) (w 0x36ae2a9853c9b53 0x1a26d6cb1516e9 0x36be02c85590aba 0x22c46d8c2610385)) (q (w 0x17826d9c6d90bc6 0x16417785e31ac2 0x16400b8c4a9ac3 0x16432886229897) (w 0x31c18888ac9b6b 0x8e411b82d2915b 0xd8e02c83629b6f 0x165c2cd84770509)))) (q (q (q (w 0x36ee36882de9b73 0x36f623e847f09ed 0x36fe3888d5d05e5 0x312602c80171891) (w 0x34420cac2350329 0x3fc3a44d118b46 0x62401e40ff8e7a 0x1b6c26e84df059e)) (q (w 0x155c2a980689b83 0x100c2f2455380b2 0xafa2abc5eb0d1a 0x370e0c189f3044a) (w 0xd0419d814f18e5 0x3716112808c98e7 0x2742328c0590ca1 0x16403449d180b2))) (q (q (w 0x278e02c89e280d3 0x286a4f0c05913c1 0x16452c4a1b80b2 0x2b4e02c8ad294b3) (w 0x19625cfc059173d 0x1645ad465980b2 0x5e02c801696b7 0x52009c0590025)) (q (w 0x1645dd401580b2 0x2f1602c8bc49777 0x30a25dec0591779 0x16465c4c2980b2) (w 0x305602c8c149973 0x23423c9c0590f25 0x1641b948d180b2 0x27c602c89f086e7)))))) (q (q (q (q (q (w 0x33ba006c0590019 0x1646784cef80b2 0x33ee02c8cfa99e3 0x33fa67ac05919e9) (w 0x291c56b405980b2 0xd646794cff8e0a 0x59c3fb4cf385ea 0xe3417547f785ea)) (q (w 0x20d436d87f71b8f 0xbd426c84df09ba 0x244c0d98dc68fef 0x1b6c3fb892905fa) (w 0x136426f84dd106a 0x33cc49447f785ea 0x13643fb893d05f2 0x18cc39647f78dc2))) (q (q (w 0x25e2396c5a315c6 0x25d43198cf399e2 0x168c0f889eb0c1e 0x137441a820f12e6) (w 0xb426e4c4d909be 0x24a41bc8b3b19aa 0x1fc40c083450e0e 0x21fc36d8d1115c6)) (q (w 0x136c0b488eb116e 0x257c2f689130cee 0x17842f5840f0112 0x25c42f3866512ea) (w 0x5b410789730ce6 0x136426f84dd106a 0x25d467986d70cc2 0x28c452d8dc90cca)))) (q (q (q (w 0x20e4507883b1026 0x20d410789730fee 0x5a626c84df09ba 0x25ec1c986610e21) (w 0x25d44f584d902d2 0x20ec4098b5b19de 0x25cc10181f10fee 0x137c26e8835041e)) (q (w 0x160c00a47f189b2 0x1984388870f074e 0x1fc44bc86330c1e 0x25cc2d1816912f6) (w 0x20d40f88209041e 0x204c26c84df09ba 0x520b4c7f71076 0xcec0a783a5005a))) (q (q (w 0xe9657183450682 0x27b422a84a30e1d 0xe944b986230c96 0x2e2a1d2c6db0dae) (w 0x356400a86ed074e 0x1b6c1d286910d26 0xd141c9833a874b 0xe944ba86390dda)) (q (w 0x137441a84db0db6 0x20ec51884d909be 0x25e21d2c1690fee 0x5a436d83a50626) (w 0x15ac69643a589b2 0x1c1438189710292 0x188c39c86610d06 0x18ac32286430a8a))))) (q (q (q (q (w 0x2b8c37686ef12e6 0x1fc647588b710fe 0x1c1c59dc5670b2d 0x31cc19d83791717) (w 0x33c44bc87f1068a 0x28c426f86db0dae 0x283c42089d91076 0x25bc0b487f71072)) (q (w 0x13641d2897b09b6 0x188c563865e98e7 0x18c330866512e6 0xde408e870500ca) (w 0x1b5c1a0833b029e 0x136c4bd84df0db6 0x25e266ac4d912ea 0x33541a2835f152e))) (q (q (w 0x5a41d28c7312ea 0x283c41d8a3109b2 0x1a20b4c7f71072 0xd6c03443a586ca) (w 0x1a8438847f786ba 0x33562d489b698e7 0x1de2679c0cb059d 0x137441a818b16b6)) (q (w 0x25ca3bcc4d909be 0x1bd4563862b185e 0x24a41458175099a 0x13640b4894f0ef2) (w 0x2b1c4b947798ab6 0x20ec3df85a3185f 0x1334494828b0dc2 0x34b626c8169129e)))) (q (q (q (w 0x19943a6881713d5 0x7c44bd8c2f0b46 0x6cc56581730732 0xbf417c8913127a) (w 0x1b5c494828b1a5a 0x137441a86db099a 0x25d40b4894f09be 0x30be26c8779183e)) (q (w 0xdb416884eb0df1 0x1de636d8779185e 0x55c2c1839b0029 0x52617c70f0e22) (w 0xc04658420b8416 0x35041a289291a5b 0x253c36d86390dda 0x13643bc897902d2))) (q (q (w 0x25cc2d489709ab3 0x161400a869d18e6 0x26dc61787130956 0x13346ac893d0522) (w 0x253c26f84dd106a 0x25ca6e4c4d902d2 0x1a7c34d897119aa 0x24f400a8291185e)) (q (w 0x37241cd8399073a 0x137c26e8835099a 0x335626c8169129e 0x1a4c348805f0029) (w 0x33544ba8c2f985e 0x136426f84dd106a 0x1374617883499ab 0x26aa617c4d909be)))))))) (q (q (q (q (q (q (q (w 0xbec49489130196 0x137441a86db05f2 0x26ae17a84d909be 0x25d44d58d591279) (w 0x30be26c8cd5185e 0xbf449480cb05c9 0xbac17681b31226 0x26ac49e839919ab)) (q (w 0x213c52886e105ea 0x137441a86db185e 0x24a2617c4d909be 0x59c0d982af19e6) (w 0x137c26e88350db6 0x30bc4bd8169129e 0x13644d5893d05ea 0x100c66587049ab3))) (q (q (w 0x35844248601141e 0x16c31c89710dda 0x32c406583451b82 0x1de44bc86df0dae) (w 0x13643548c2f12f6 0x1b6c175837905de 0x358402d89709b83 0x15143a341e583ca)) (q (w 0x3274377856d0a86 0x216c42a8c1b0e0e 0xb1242ac7ab0eca 0x18e405c86ed14f2) (w 0x5cc0ba81e501f6 0xabc42a832703e2 0x3704494834b0516 0xe5c1ca80150906)))) (q (q (q (w 0x24f46ac82eb06f2 0x1b6c36b82f51356 0x20d447588b710fe 0x5a44a784df09ba) (w 0x1de44bc84db12de 0x1aa426c8c2f12f6 0x26f468e8cf883cb 0x1c1c523856d0e8a)) (q (w 0x306c41d8a31193a 0x33e242ac839141e 0xe0c64e8cab0e8a 0x29e43378a4894f3) (w 0x28c45078c1b10aa 0x1b8242ac83b1072 0x22dc43f885503ca 0x253c26d896f11d6))) (q (q (w 0x25ec3bc897902d2 0x33520f2c4d9185e 0x137c26e88350db6 0x13644d5893d05ea) (w 0x1b6c0b38cf29493 0xbd426f84dd106a 0x15042ce4a7989b2 0x27c437784bb193b)) (q (w 0x25e436d8cb1068a 0xbd40f289750ef2 0x137441a8397002a 0x24f4524839509be) (w 0x1672655c4d91356 0x1fc2a08cd58982 0x5a44a78cab1252 0x7944ba877912f2))))) (q (q (q (q (w 0x137441a8397002a 0x24f4524839509be 0x166a655c4d91356 0x34762b38cf98982) (w 0x32ac4248a0f0e0e 0x7944ba8c2f12f6 0x20d41cb801506f2 0x29241ca84df09ba)) (q (w 0x32ae26c89ab127a 0x204c3a883210c1d 0x1b82190c85d10b6 0x1244944cab9956) (w 0xbac56583011226 0x1c144e28379127a 0x31526acc97b0dbe 0xd2c145807f0092))) (q (q (w 0x2b2c18089131252 0x20ec518897b05d6 0xa2c62a807e9597 0x315641d8a310696) (w 0xe5c3838d1d0029 0x1b6c5658379072a 0x1b7c26f84dd106a 0x136c4b78169129e)) (q (w 0x30bc4bd877912f2 0x283c26c81e512ea 0x33fa565ccab1072 0x2e6c3df85cb0b46) (w 0xa441bf864105b6 0x13346ac8acb127a 0x253c47588b70db6 0x794617897b02d2)))) (q (q (q (w 0x1e6c507883b09b2 0x2e822e5ccab1072 0xb2c16789f109d6 0x159c494893d0602) (w 0x1b6c3838c55178e 0x6643cd81e512ea 0x20e450785cb02ce 0x25e4617897b1956)) (q (w 0x25bc0b4894f0ef2 0x137c26e883509b6 0xd143f844eb89b2 0x12449483010596) (w 0xdfc49e81b31226 0x172c0b6816709d6 0x136c4b786db0dae 0x1b7c26f84dd106a))) (q (q (w 0x1de44bc8169129e 0x7944ba8c2f12f6 0x276441d8a3109b2 0x32ac41c8a0f1082) (w 0x315453c892883cb 0x292449e83791596 0x25ec65581e51356 0x253c3bc8979185e)) (q (w 0x136426d896f02d2 0x17845f385e282d3 0x13ae329837283cb 0x2bb22e5c55d173d) (w 0xdca3bcc6731012 0x13ac37b86f50ac6 0x20fc619437395a6 0x1a2275c6d70c52)))))) (q (q (q (q (q (w 0x2b5429c81130896 0xdac1b480688ac7 0x20260dd82ee8fe3 0x2d5c38886911ae5) (w 0x27c61848a3e9357 0x189431081710421 0x29e612980989493 0x43a565c31701e9)) (q (w 0x209c359410f8af6 0x2f9e04b80f895a7 0x262617cdaf09e5 0x16cc01e4c55845e) (w 0x30a428c4cab8b6a 0xc0c40445198382 0x5441a4d1d853a 0x10241ac0170026))) (q (q (w 0x3566205840d0026 0x370614e830316d9 0x1cf26e4c68b0e29 0x1a5c6b9476b8ed6) (w 0x546ac4dcb8d32 0xe546b982ee9b9b 0xe5c534829d0602 0x55c13180149b9f)) (q (w 0x5c4164dd18956 0x12ac1318dd38026 0x9543644dd582ae 0x37666b08d169baf) (w 0x20226edc38d0679 0x102c2f34ddd860e 0xe5c1ca8dcc9bbf 0x37446ea4dcd881a)))) (q (q (q (w 0x375620580409ba3 0x26b26f0c0e105e1 0xbc26f1c5f107fe 0xc241784de5836e) (w 0xeac4f14de781ca 0x39428b8a810e1e 0x350465083289bd3 0x296c46c4deb8696)) (q (w 0x40c4e54ded9076 0x314e0658c529397 0x10346f7c0e31ae5 0xb4a6f8c5110a26) (w 0x5a46834df3831a 0x37de23d87f09beb 0x136c65984570a79 0x37ee1ca83ba9bf3))) (q (q (w 0x11ec2ce4dfd84ee 0x546e94dff88ea 0x68433a85d09ba7 0xdec1be89bc8ceb) (w 0x34562738d1486f7 0x28365ba8a0d0dc1 0x3806032806706ed 0x380e0a680b301d9)) (q (w 0x38160a9814d0685 0x2eea6cec3631b39 0xb6a703c0690896 0x11946264e099382) (w 0x383637586ab1c17 0xbd417c82ef11c1 0x199464287ee9c1f 0x249a5a9cb530cd2))))) (q (q (q (q (w 0x2b744b94c858a36 0x22644cb4e1192ea 0x14e2709c99d134a 0x2a0c2e04e158aee) (w 0x136c70a4a838e0e 0x14dc24c85929c2f 0x1b7270bccb31c2e 0x1de44c74e198556)) (q (w 0x265270dc9a5132e 0x344c3704c419882 0x38761888cb09a27 0x144270cc5b51c31) (w 0xc041654425884a 0x1bf2710c7f11c3f 0x16a42e84e239436 0x267456e89969c4b))) (q (q (w 0x389e097811a95bb 0x24ca714c05b12ad 0x96c3114e2b82fa 0x18b44ce4e2d84c6) (w 0x5ca717c8c1132e 0x16e47164e318412 0x38ce28d897a9c5b 0x646fc8e2709e5)) (q (w 0x38b6716808709b6 0x2b560ab814f15a9 0x385c56a8e2d0029 0x38d628d89789c5b) (w 0xe3c00a4e3792d6 0x385e7168e1715aa 0x266a716c4750d91 0x23043764e3980b6)))) (q (q (q (w 0x2a443b286d49c77 0x2c60588e268ecb 0x2afa422c3011089 0x64c11d4a91853a) (w 0x2c426d84f29c4f 0x263a71ecdf9029e 0x13ca71fc9970ce6 0x101c0204e418162)) (q (w 0x144c47c8d7301d2 0x168c3198a82880f 0x24da541cd631036 0x1eea721c94b05f2) (w 0x25a44bb898d0c66 0x24b23ddc9951342 0xa741674d999b32 0x25b428d89a29c8b))) (q (q (w 0xf940344e4792f6 0x115c1e780849c93 0x374c00b8a829c97 0xe4c2b383d70aee) (w 0x1bf47258539071e 0x38f46fc8119065e 0x385c1bc84db15aa 0x38f658a8af29507)) (q (w 0x2564499828b0651 0x247c0be89349c9b 0x30e661c89369c9f 0x2472727ce4f12b5) (w 0x38ae4ac89a31c56 0x1b826f5c28b1bd5 0x343a728c9a31c86 0x4c2518d0f89d2))))))) (q (q (q (q (q (q (w 0x275c72585388947 0x98c1008da69c97 0x268471c898c8403 0x10a42ce4da79346) (w 0x98c10089b51c73 0x390429d42019506 0x34346d449b589b6 0x14f408d806500c6)) (q (w 0x2b5426d8e39192e 0x32ca08dce171506 0x136c08d80131c82 0x14f208dc20115aa) (w 0x188431286d7066e 0x325c21485928403 0x46a659c4db0a72 0x15e46594da9871e))) (q (q (w 0x2a645da88349c83 0x354c385885d1626 0x189c3fc859f0b62 0x12ac6e88337002e) (w 0x325c100853d0cc2 0x128c2b384db06f2 0xbd407c420195aa 0x1c1c42e8a510dc2)) (q (w 0xf404285671892 0x16c6a947f9905a 0x1fe42f985ef003e 0xf8c042882d1062) (w 0x385c1bc82010856 0x32cc6d484a31506 0x8067208ad50236 0xd9c1978c8700d1)))) (q (q (q (w 0x136c10086fd06ca 0xd8c168411b8236 0xcbe04583ac8403 0xb321b3c1bb0bcd) (w 0x98c6eb442b8602 0x17ce3f882cc8bdf 0x39123fcc29d1089 0xa747104845860a)) (q (w 0xcbe044832e9507 0x2a664988733125d 0x2b5615082a31769 0x24ca4e4c2fb1391) (w 0x35ca643c95900fe 0xa7c1004cb382a6 0x36a615581928403 0x1b7415682ab1769))) (q (q (w 0x375e2fb83e89ba3 0x1bc64cf86f11349 0x46a6d4c29f1b51 0x19cc4c9411b8a96) (w 0x19944c44e179316 0x115a70bce170cd2 0x26d629c89b50112 0x24d2710c27b0d91)) (q (w 0x11ec29c4e418302 0x2312722cc9707d2 0x2522729c9431782 0xbca72ac95b06fe) (w 0x1e4e0098793183a 0x336a72bc68f1c41 0x5440584e598a96 0x304e6fc8c1302a3))))) (q (q (q (q (w 0x2c3a6bccb511af1 0x396e64b85ff0d06 0x397629c81510a79 0x188a502ca050dc1) (w 0xcaa72fc5b90416 0x129422b4e618696 0x37e40a884f288af 0x16c4a249b5936a)) (q (w 0x399628d896c9cc7 0xb2a733c57511f1 0x115c29c4e69831a 0x1e4a22bc5790e2e) (w 0x1fc49847179b02 0x2d0400f407f92ae 0x4c6b18d53002a 0x24c417c82c08f27))) (q (q (w 0x32343784b41928a 0x61e0c381e68de3 0x3236310825d0c4d 0x1b82057c0af0079) (w 0xa444a3486190c2 0x1dae3b581849cd7 0x1c52736c131076d 0x91c0fd4e6f8d0a)) (q (w 0x3852195c32b0652 0x8c41bb4e1588a2 0xf401f89a69ce3 0x39d6139823a9ce7) (w 0xf23dac4510f69 0xabc49840b38166 0x15d42124e7792ae 0x3bc179442589c2)))) (q (q (q (w 0x15d429c40ef85d6 0x3846b94e7989c2 0x242c58b89229cf7 0x39fe33485d49cfb) (w 0x397271cc54b1c71 0x152c26d8e39192e 0x704175474f8e9e 0x39764d489469c73)) (q (w 0x3a063108c8d0d49 0x25c2741c6851c0d 0x52742c9630a36 0x34ac3a34e319c62) (w 0x2bc657888c89d0f 0x38ea744c1750b8d 0x15e47254e8b9462 0x3a3e26d8d069d1b))) (q (q (w 0x3872748ca5f1059 0x802749c29f06b2 0x13bc2a983631706 0x46c14f8e8f08f6) (w 0x83c1a142018e9e 0x306631c8c189707 0x20b2720ce41123d 0x226600f881b1132)) (q (w 0x16d471881bd0029 0x3a562bb8e8f8556 0xf5c72585671131 0x129c25585e69133) (w 0x115c70c88989d2f 0x1d3c08d8df90232 0xbf4689489989b6 0x206c3f585a30302)))))) (q (q (q (q (q (w 0x344e1eb882f0fea 0x24644a1818116b9 0x3a526fcc995125e 0x344c1f48067032e) (w 0x31b410085ed1a1e 0x22642f58e45192e 0x297a44cc4db0e9e 0x46c4464d1396a6)) (q (w 0xbf460c86e0911b 0x1fd400f87eb1062 0x297a418c9d7105e 0x20b43f58b5305fa) (w 0x1fae41787f5003e 0x1fac60cc2ad0db9 0x8041eb88310ace 0x22343a785b109b6))) (q (q (w 0x383c52f47eb9132 0xf441686610672 0x159c41787f5007e 0x343c63686210c4e) (w 0x325c1f48e451b56 0x136c10087eb0be2 0x1d3c44a85b1174a 0x1bf23f5c899111a)) (q (w 0x136c3a7856306ca 0x30643de86dc9063 0x16c426d874f0fd6 0x17b472d47eb9132) (w 0x45c1a1488d8bd6 0x1fac155820f002a 0x22645d28895111a 0x20ca3f5c74f0236)))) (q (q (q (w 0xfc17a82f905e2 0x44c0344833807a 0x223629c853b08de 0x22663a784db1d19) (w 0x20cc44c8bf71059 0x20bc3fa87ef1036 0x392c2b38b651a1e 0x136c3a782010236)) (q (w 0x2bc44d0481b8fd6 0x46c22b4899932a 0x1a4c710445789b6 0x80c1ad833a974b) (w 0x2fde155888d911a 0x233460cce170e05 0x213c42487ff141e 0x8242bb8014919b))) (q (q (w 0x38ec1a282098676 0xaac1eb8e13119a 0xf9c03448cd8ace 0x17ec63688cd06ca) (w 0x2fdc5b2853d0226 0x46c3f5881b08ae 0x38c21b2c74f09b6 0xd9437e4dab8aee)) (q (w 0x2fdc5b28c6d119a 0x1d3c40d84db0236 0x22321b2c7eb08ae 0x206c15584db0236) (w 0x28cc034488d8e9e 0x2d9429e811306b6 0x63c0b88daa919b 0x46c466833b170e))))) (q (q (q (q (w 0x31b41b2881b0556 0x1d3c26d888d16ca 0x2bc44d241718402 0xbd41dd418f9332) (w 0x1984578ca5f119b 0x22640c78b878d92 0x46c1eb83450506 0x115c44685670fd6)) (q (w 0xd940b88dd708ea 0x206c155811b0412 0x1d3c4468b6518da 0xd943a78cf109b6) (w 0x36a435d823a82e3 0x17f41ad833b151e 0x158c10387eb0236 0x8260b8874f09b6))) (q (q (w 0x20c4198abb0f25 0xcec1558da1105e 0x81c1048dd706b6 0x20c42378451022e) (w 0x275c29c853b0ac6 0x1d3c100811b07ae 0x8260b887eb09b6 0x2e0a05bc155016d)) (q (w 0xcd431343658556 0x20cc68944578a7a 0x3684417801f105a 0x3a0429b833d055a) (w 0x20c68d45638ace 0x297a198c2ad0662 0x7c41688330cd2 0x1aee41787f50fde)))) (q (q (q (w 0x4d435d80b70945 0xd0c103820d00d2 0xd943da85670662 0x17fa05bc4570a6e) (w 0x2df2198c7eb19b6 0x2ae46e944a38556 0x1b223f7ce831c0e 0x1b6419d861d0506)) (q (w 0x1b8441c8a0f0fde 0x1fd404180851066 0x11d46878c6d105e 0x375c032806708de) (w 0x80408d84a30662 0x159c0b884db0e9e 0x14dc594461d8412 0x14dc1b247ef8db2))) (q (q (w 0x1a14748453799fa 0xcd441986250cc2 0x343c29e882f0fea 0x18741988dd708de) (w 0x14dc2b384db0402 0x46c3a781710412 0x8042bc85628663 0x46c3a782090a6e)) (q (w 0x136c3da87eb0662 0x15e435d433582e2 0x80419a87ef1a1e 0x5c410485370ace) (w 0x1fac198811b0e9e 0x11bc2bc80b6866b 0x1bd43c940b788ae 0x20cc370883b14b6)))))))))) (q (q (q (q (q (w 0x20bc3fa8083010a 0x2dc3f78d0f18da 0x82429b8331066a 0x1d3c100811b07ae) (w 0x2a740b887eb09b6 0x1ed46468016816f 0xed20b8c4e718da 0x2e1c3dd41e383c6)) (q (w 0x78c11d806908ea 0xf5c19983391c8e 0x1a2100c5ff04f2 0x8260ff825d1c5a) (w 0x63c5c384750fed 0x82419d83451132 0xf5c2ff82790402 0x139c29e81130236))) (q (q (w 0x2dc1e783d102e2 0x9d43fb823a831f 0x17dc034819303fe 0x15d400b818f07c2) (w 0x44c2b3801d0aee 0xf3c273853d18da 0x12ac364418f816e 0xf941b14201893a)) (q (w 0x5c13c82090676 0xa7c08d85ff0aee 0x89c10080168663 0x1a41b1833b03fe) (w 0x63c14f833107c2 0x14f463681130236 0x63e05b83cf09ce 0xcec152816f1d2d)))) (q (q (q (w 0x5be00b8201044e 0x5bc13a82090475 0x740c98e4907a2 0x9d419986dc84eb) (w 0x44c1e885ed0236 0x139c1e78c6d0a7a 0x84a13ac18f016e 0x8220b7c01d02de)) (q (w 0xf4419d816f04a2 0x17b413a829f06b2 0x44c636811b031e 0xf440b884e70a7a) (w 0x9920b7c0b7079e 0x146c4b5418f836e 0x7fe0ff8e748413 0x78c0ff427586b6))) (q (q (w 0x46c13e8577002e 0xf9403483e30c02 0x5bc1f287f70226 0xf3c273853d18da) (w 0xe9208dc579016e 0x44c08d86fd07ca 0x2dc1e784e70a7a 0xf440b889b48237)) (q (w 0x2dc08d84e7079e 0x5be31989548237 0xf3c273811b0a71 0x168c4cb40b7816e) (w 0x2de54e80b68237 0xed20f1c27b0771 0x24620ffc33b04a2 0x24ba128c8c5182e))))) (q (w 0x1702128c251118a 0x15ec00b43319696 0x2ccc49743338aee 0x2de2a580b6866b) (w 0x19cc7f7067d 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,16980336837),(7,1630372891680661546),(8,7748194932568920649095976520384518),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,14647174186978827886626),(17,17717329929),(21,13208364209366475989071),(22,17114710223),(23,2498855),(24,104576178997238185388007450),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,1513254010252525640),(36,76775939702581303783628841),(43,15089778950057228369924),(44,139104127639741),(45,69827377897575),(46,14462490573459618586658),(47,2089119),(48,855786745685754026),(52,13691617436),(61,14942214005766452543494),(62,1482888),(63,114856808138313647308800092),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,188185324230183448801647394820),(71,16174252049),(75,13423149193),(76,1080961229026328744),(77,208922041360492),(79,1035932928931324066),(86,129660319644891343849947155),(87,106663500767381),(88,102265185853589),(89,106663500800151),(91,129758010237125),(94,151734483853330),(95,151736094523413),(107,1252047977422446610),(108,1252047979033116695),(109,106663500832919),(115,968380583385489559),(118,963870386419851410),(119,855784546461073557),(120,860288694569042056),(127,65798368007487139863547262943834980356),(132,10404224894390134603803),(135,8670956118424228823199),(141,138554169589859),(153,995399983804268701),(155,14094467229),(159,14698602679),(165,129660762420795607546544150),(168,122608030015637),(178,130869835760325128897200163),(180,14160961622),(183,1053944575775580218),(184,71335294344912241560207555),(190,8855247873136459685929),(194,10773132750418941878306),(195,55617081735402543207702664),(199,71938096854073946102120617),(200,94569476980901),(201,98967322140834),(202,103915929772194),(203,98967590600869),(213,10846928735012546469922),(214,10847144907794660253730),(215,10847144912193109418018),(225,819750800968704162),(226,118210050850999),(227,4665513812750333788452296886345887),(228,1035927981531652258),(241,132503903371439),(242,70126220951341722899071142),(255,7010609527556261953711),(256,1085497267535339696),(260,1135017065582633047),(261,1058459173606678686),(269,307032101584110996091390001156),(290,1342104577746755623),(296,13135135721761327120452),(310,1369121227842879528),(311,1369155862660497452),(312,1369155862660481064),(314,1062952328142102692),(322,1080978823360118984),(333,1338782651207984607975840436764676),(343,1080956278068961333),(370,6752323574330410852500),(393,1148557005751206058),(396,2039977),(397,7018411948854286449054533474811925),(400,948295319537619351837998555195),(405,6369414459848786694579663816376346),(407,1144028117624897718),(408,1603410125640269892),(409,122610244935854),(410,579410344733476632120747851828),(412,918838790138970266),(419,968378385838825650),(433,112162871140533),(434,1058450378587398298),(435,8781690634857772146857),(441,16980517045),(442,2089303612203088261587729672962052),(445,118477608298068373619736582),(452,193137688850243785514731831302),(480,229253677752355),(485,1711436585125912645),(495,1459208065542299714),(500,112163609419970),(507,12027664488512367419458),(508,56831109137904124992277285376623132694),(515,67103316034420153043402910),(519,963883583378350274),(520,1035941177416278210),(521,70126184003807081819349128),(523,4464607518428148195369),(530,1049459124130619589),(533,846777347407757460),(561,208915598319661),(581,13577312606038266601520),(593,1058450378654703779),(598,1085494518219399370),(602,1085496718316355754),(613,12080996517),(629,8781708641010212880551),(644,93694961127440391994794022),(652,571995401465880107155968999574),(654,1135007720539127894),(656,89462576903015238763577379),(681,14832853164),(683,1085494517682479270),(690,1085498367919390893),(697,235235811468354868127023104006),(733,14021128846211247677481),(741,132507057873117),(759,1085497266528575663),(761,918835491201499284),(762,37782326334113491792052260),(764,1711436585461260333),(771,1039908020416364322709259640882),(772,486442641329258546),(773,90069069184355891866329122),(778,7343049350197241128486661276581930),(792,13577312605488443662409),(800,115463853326510728799469599),(804,139104396075196),(808,139104127639708),(811,138554573168874),(812,71939757254703061325463722),(826,13208350698567593484329),(855,12175256455500821782597),(874,237501088940082),(888,107603770026730503929839684),(900,14093884491595489140783),(907,7600914342914796363934),(908,14351864145614343290884),(909,563016481458847800),(910,14499438098204019703812),(911,1769969080590188548),(912,14647012050793696116740),(913,57430913249739798144680103),(914,14942159955973048942596),(915,14794631044877875544068),(916,15089787958356128956422),(917,995364245246713912),(918,563010433741979690),(919,19932323896),(920,3547433),(921,1711436585461702748),(923,900812292571717672),(924,14315015698961427202052),(925,188181697009966716149051817988),(926,14610163604140780027908),(927,14794640053176776130566),(928,14942204997467551956996),(929,128149162370373057381564435),(930,14351918195407746891782),(931,1582216129875072045039775274549252),(932,14610172612439680614406),(933,124825206662251983023669283),(934,233103042428978),(936,231453774987314),(937,235302065684530),(938,3252501),(940,3252503),(941,3186971),(942,3219739),(944,3514711),(945,3514715),(946,309514631529470910843974991898),(948,3219749),(949,1541591888941272553707278082113540),(951,3252519),(954,3449129),(955,4464364289959383040008),(956,572015983461122086),(957,3186987),(958,3219755),(961,3350827),(964,14429937847),(966,3350833),(967,3383643),(970,3449141),(972,3547445),(973,3383607),(975,3449143),(977,3547447),(980,3383611),(981,3416379),(983,3416411),(985,3219773),(988,3187007),(990,1139517370366443666),(991,229254751731762),(992,3219781),(993,3252549),(995,3187015),(996,1085496718383702214),(997,3252551),(998,3481929),(999,3187019),(1000,3219787),(1001,3318091),(1005,231452701007907),(1006,3383639),(1008,3219805),(1009,1711489362824749109),(1011,1720444882751512638),(1012,927843789497942074),(1016,13691756725),(1019,13691756731),(1020,824258248886730900),(1022,544994935116857380),(1023,3449189),(1024,3481957),(1026,178125917454405),(1028,8523224525002509721750),(1029,4685968447310783823923),(1032,3383659),(1033,3416427),(1035,3481963),(1043,3481969),(1044,122060489285830),(1045,12752183472),(1050,963883581633183830),(1051,1603340847884378153),(1054,127008492937417),(1055,1071985919098699949),(1058,100617461989524),(1059,11363757331797856657449),(1061,1657393389933035568),(1062,76171182144862937689981130),(1066,7646782895129759473395760938139652),(1067,3137905),(1068,69293271150480804985867245676449382438),(1072,4464382312605236477972),(1073,140203705983159),(1074,8781690634857503539346),(1076,1085498367919587535),(1077,195717969240100),(1079,1720444883825385534),(1081,1720444883556819023),(1083,1720444882751307807),(1084,1085498917742428380),(1086,14093884491596361850967),(1088,911215751445781187544700256296),(1090,202318529044497),(1092,9298240007917838835907),(1096,14094366441079263076446),(1098,1062978720179380399),(1102,4612100382032457539620),(1104,968378385838825619),(1106,15168086163),(1108,16710549521),(1110,846776247292067997),(1112,1071984270166769859),(1114,936861435925414024),(1116,108208232837426736717086790),(1118,1720444882952609847),(1120,131957099831405),(1122,195720318378052),(1124,1603407919570575428),(1126,12752126009),(1128,1004420926081917090),(1130,109411956125732189210689610),(1132,1603343596931948585),(1134,927840490963058740),(1136,927841590474686518),(1138,1085497266528452719),(1140,1342130966160039973),(1142,131956160954568),(1144,981897980142665818),(1146,1612349146651091017),(1148,14899929286),(1150,1878059875398467634),(1152,16980361424),(1154,1040453574143393987),(1156,1062978719843958895),(1235,855784545857093782),(1236,963880283634868278),(1237,9408924949568222904471),(1238,8560329690579088072873),(1239,118211594469559),(1240,8560329705973257412771),(1241,100616656568456),(1243,544989436484976690),(1244,3121509),(1245,11437260579666835972118),(1246,14462598659850004201478),(1247,1582191371073917402547305542893572),(1248,2089281327771555914135819929124868),(1249,1040453574143393993),(1250,1720444884026351671),(1251,104466155479194),(1252,4464575970687882510377),(1253,15121510078609214046209153087049875460),(1254,1612350796187099174),(1255,14499483139698522718212),(1256,8781708649255677542556),(1257,129208120131762),(1258,93695551328666912121307177),(1260,3481959),(1261,12282134664),(1262,3088741),(1263,16980222155),(1264,130305752391836),(1265,131404995747998),(1266,8781695141208057520291),(1267,1630371791967707210),(1268,1085495069048692899),(1269,1630365194897940522),(1270,1071985917487964323),(1271,14899929238),(1272,12550856854),(1273,195720318345252),(1274,3383655),(1275,11363757331797856657444),(1276,14430027926),(1277,8523413693780588830886),(1278,4685981958111276711986),(1279,2039991),(1280,3088681),(1281,195719982514212),(1282,544992184324522020),(1283,13208364209366475857993),(1284,3088753),(1285,1697919189308276784),(1286,544996034964029478),(1287,3383679),(1288,3137913),(1289,4686017992406457630776),(1290,16980263108),(1291,2924853),(1292,4464364296557258113044),(1293,16980213949),(1294,14899962010),(1295,132503769120937),(1296,140202162667670),(1297,17114521750),(1298,104465887043734),(1299,118211593625623),(1300,34156102471260893316792361),(1301,4685981961960171487302),(1302,210021687222334),(1303,118211594150038),(1304,3416445),(1305,16175038669),(1306,140203907670206),(1307,3481897),(1308,1387139475112747028),(1309,1914086473058533414),(1310,1724940787072729136),(1311,102816686727318),(1312,132503903338665),(1313,1720444884227965007),(1314,1603350194404778020),(1315,210015244378174),(1316,71939794188730202393526444),(1317,27649843256),(1318,25703686200),(1319,752757008528485587979675664392),(1320,3449209),(1321,130305551278274),(1322,1040453574143320214),(1323,38387453335714659312222246),(1324,139104396091548),(1325,3416421),(1326,9408713264989821378611),(1327,572023680512278584),(1328,3416373),(1329,2039989),(1330,210015244394575),(1331,16712081639),(1332,113262516822174),(1333,2924841),(1334,8781695141208057634985),(1335,1612358493171146790),(1336,196819494158374),(1337,11363446581224343412756),(1338,196819964190790),(1339,1612358493171146822),(1340,1080961228892078247),(1341,140202162446517),(1342,15906603213),(1343,14899929159),(1344,17114521790),(1345,112162468438180),(1346,1720444883556876367),(1347,544992184458739750),(1348,11363446581224343371796),(1349,208915598811228),(1350,23892639749),(1351,71939794188723605458084010),(1352,1139511873076895892),(1353,132503769096361),(1354,132503903314089),(1355,208915598811196),(1356,114856808354486429422420020),(1357,13208364211565834723401),(1358,249),(1359,983045),(1360,210564866211900),(1361,210564866211932),(1362,2039865),(1363,27918278712),(1364,999917328669417622),(1365,1071984270165958695),(1366,8523224525002509672598),(1367,7748648061243099940566988172492855),(1368,118211393167510),(1369,999917327528427703),(1370,6789226075724801400982),(1371,12349513878),(1374,132505916858575),(1375,1139511872942653588),(1376,11342626952),(1377,17114579127),(1378,9408924972659309617328),(1379,2072811),(1380,127006143865001),(1381,11342626964),(1382,12282380447),(1383,70126220762173494508462216),(1384,38388006954229444257472567),(1385,1914091971287842864),(1386,968389381626175667),(1387,2271904730338006148787891343589382),(1388,563012082405703748),(1389,140200082071728),(1390,13135216819544397938756),(1391,208915598762076),(1392,1720471823202500669),(1393,208915598762044),(1394,8892389116999288766630),(1395,114854631386475358013333611),(1396,117571246064808974679588868),(1397,1603350193397932105),(1398,1612358492768493606),(1399,15385070979222629425188),(1400,7010555451371156258910),(1401,1612358492768493638),(1402,486442641329111076),(1403,1333096279584350225),(1404,195720250826797),(1405,1044962120432017571),(1406,8781690634857772146851),(1407,1720444884228071518),(1408,14899871837),(1409,860257355937202232),(1410,1720444884228071486),(1411,13135072687854855823401),(1412,227055728476210),(1413,1612349146650828835),(1414,117661368910023),(1415,1071986469458731210),(1416,14429905032),(1417,3449191),(1418,3137895),(1419,13208364209366475661353),(1420,4612194985665668808784),(1421,195728975347780),(1422,1603340847884443689),(1423,15385025941027131113508),(1424,17114710079),(1425,855787295844262058),(1426,1612350796187099206),(1427,4686036005154961473596),(1429,563016481123303480),(1430,563016480049299512),(1431,1085498366040080493),(1432,1657393389933281360),(1433,4686036005155968368732),(1434,4686036005156035477596),(1435,12349513864),(1436,124258908332215),(1437,1802335),(1438,13490266262),(1439,1724940787072729168),(1440,6247576424156337638436999453360148),(1441,1071985919434211494),(1442,11363464597822077575204),(1443,8855491124149307170868),(1444,32644797429120939409686569),(1445,15705358435),(1446,140202162503839),(1447,14765711508),(1448,102266795630643),(1449,7158066364011812626543),(1450,9408924972659376513193),(1451,140203907309743),(1452,1040435979809480854),(1453,16980353196),(1454,544968543952085028),(1455,38387564232380472663433271),(1456,1720444882482815007),(1457,16980517053),(1459,131957302050973),(1460,13208377722364716834889),(1461,11585127268431583174682),(1462,8523251547150365376681),(1463,107606351922292306368299012),(1464,4612194985665668710460),(1465,4612194985665668546608),(1466,196819964190758),(1467,1085498367650898096),(1468,999917328870744259),(1469,210021687222382),(1471,1720444883825385566),(1472,122060556312777),(1474,1071984270166999111),(1476,1144042956669296749),(1477,210021485895742),(1478,11437233557518980358191),(1479,132507124703401),(1480,13577312605488510738501),(1481,1085498367650930864),(1482,1711436585461702716),(1483,8781713157805590569159),(1484,93090719474970923953963037),(1485,11437481256048577101871),(1486,1711436584051974173),(1487,132507057873052),(1488,132506051117261),(1489,110513268007060),(1490,1148550411970019503),(1491,13577312605488510902349),(1492,15532644931812305838116),(1493,1085497268139319472),(1494,1085495068512084144),(1495,8781690634858913194150),(1496,8523251548799699968169),(1497,1035950524204638402),(1498,968389381626019986),(1499,8892402627248079315142),(1500,589330490434425815846331203746),(1501,8892402629447102578844),(1502,72846562340430663319314588),(1503,16980336855),(1504,1053942376752324662),(1505,101167217918109),(1506,71939757254703061325463715),(1507,11437260581316170539046),(1508,819754099503210553),(1509,1693453527530406009),(1510,14765670469),(1511,3858156880637391879129872562009310750438457350),(1512,229255087276082),(1513,4685914397519326462002),(1514,3456766605433942619774236396823993001365864454),(1515,104575551794423932041486355),(1516,1878054926186668085),(1517,1148549311249539162),(1518,22971214012268776406515716),(1519,2072764),(1520,139104864895082),(1521,206716306628649),(1522,21103076649220553042591711637287256068),(1523,109963512184982),(1524,228706942304350),(1525,11437553315291949621270),(1526,12212086874558538317828),(1527,7220805238432106194649495996956676),(1528,15121652085187000624538223610226065412),(1529,13208440772759499759657),(1530,1720444884227596335),(1532,2089281327771039405301756061679620),(1533,1878054926790713394),(1534,1878059874593038386),(1535,122060220809399),(1536,14899929271),(1537,569483248557709473859642834972),(1538,1720444882952609823),(1539,2515296122368746694291070814126084),(1540,14647124667723489001476),(1541,14429905044),(1542,11363739317399145783337),(1543,14093884491596361588791),(1544,24764162104),(1545,76473192171275469251453114),(1546,139103993036956),(1547,1603340845535633449),(1548,14094393464882962882654),(1549,1720444884227678255),(1550,113261375971486),(1551,2072817),(1552,227063311908914),(1553,10920972421984172711972),(1554,136355146301539),(1555,1333096278779002897),(1556,69823399079013472785457310),(1557,1040449725517078678),(1558,1040449725517078711),(1559,14094270612),(1560,1030031100196445177233518551090),(1561,102266125508775),(1562,202317723713553),(1563,12212095882857438904326),(1564,9372026982009962094644),(1565,8855473082259450224692),(1566,128654940856372),(1567,544968544220520489),(1568,9150639029325103300719),(1569,1085497268139327661),(1570,14462675240287337824262),(1571,196271215050812),(1572,9150512897751291936888),(1573,7600842277073078861864),(1574,28110846062271158846357508),(1575,1270064574820999191),(1576,17613853160288775911932482322849480708),(1577,14430011573),(1578,1080961229026295973),(1579,4464621033075992297528),(1580,208915598368813),(1581,1603350193733214249),(1582,118479416146543790858043398),(1583,6369374852115496924540640952549399),(1584,1697917539570991142),(1585,2072798),(1586,52178243255081865064906414398525161498),(1587,11363613216609780801565),(1588,1333096279584350215),(1589,8781690634857772146863),(1591,12765570287405265166362),(1592,104575551798932480008347677),(1593,140203236245679),(1594,128106796474565),(1595,14094073949),(1596,11954053169645426876482),(1597,1711436585461309493),(1598,14056689230934203318292),(1599,14462675234789779685392),(1600,13577366650333440614441),(1601,2072757),(1602,900818889641484340),(1603,114857103286218826661691484),(1604,855786745484386458),(1605,231454446207044),(1606,1062978719843958959),(1607,14765711556),(1608,563016477834649641),(1609,1085495067035615368),(1610,1630365194897940554),(1611,13624737989),(1612,120960373579976),(1613,1612349146650714147),(1614,1704029),(1615,104466222612529),(1616,3121467),(1617,8117553796212875288733),(1618,9298199466722817179734),(1619,14056842373115293614154),(1620,14765629641),(1621,127008827957394),(1622,13577312605488510738503),(1623,138554371817629),(1624,103366442524850),(1625,113262516879511),(1626,4612172461069388365874),(1627,230905831325756),(1628,17114521779),(1629,1751954682080706564),(1630,544994935116832809),(1631,1085495067035598984),(1632,8781713157805590405295),(1633,115463853326510728799469615),(1634,102266259726501),(1635,2072812),(1636,100617059377302),(1637,1040455772025438319),(1638,981897982089142466),(1639,1080995314088116392),(1640,1720444884026613847),(1641,7379571416881771257943),(1642,16175038671),(1643,544997684500004920),(1644,23891640325),(1645,16175038665),(1646,5111756551216446610158013136617644),(1647,14698602644),(1648,1085497268139327657),(1649,17114710191),(1650,17114652847),(1651,17114579103),(1652,8781695141208057569449),(1653,1085494518957334697),(1654,132506051117257),(1655,139104395952315),(1657,101167217918116),(1658,130306960498860),(1659,1878060973500547109),(1660,16175055055),(1661,918837140670292132),(1662,1062978718233223331),(1663,63473212942080005790860637184259653638),(1664,1085498367919587497),(1665,14905212431228647825442),(1666,107605761446326966176481300),(1667,14765670581),(1668,963871487542149256),(1669,130307363242181),(1670,124808261599429),(1672,195721459228708),(1674,1058467972988494019),(1675,1040435979809603753),(1676,1720444884227645487),(1678,1040432131384615062),(1679,126457461932231),(1680,70124486750212318741995656),(1681,117269973957713831009583108),(1682,94569275646117),(1683,114861087773932101982724203),(1684,1085496718316462281),(1685,1720571878760570927),(1686,103366375415986),(1687,1148518522240180390),(1688,195720317820963),(1689,11437233557519181594646),(1690,120960373563587),(1691,17114710203),(1692,7010591510958326489251),(1693,14765711541),(1694,8781713157805590405283),(1695,10920747242002669969446),(1696,1711436585125765173),(1697,815249400431673492),(1698,99517749076132),(1699,878304192523108507),(1700,118209782390950),(1701,15168364722),(1702,11437553315291949621286),(1703,1148518522441580710),(1704,16980345019),(1705,1035941175671111782),(1706,1044948926493917320),(1707,112161730027669),(1708,8523364145386782736542),(1709,999917328870596767),(1710,131405465313438),(1711,8892235968219987648678),(1712,574474002033287802400930152614),(1713,1135020367473262716),(1714,140203504681135),(1715,140203504943311),(1716,140203504885967),(1717,140203504623791),(1718,7010591510958326538409),(1719,122060220809375),(1720,195720318345284),(1721,113261375897751),(1722,140202632339607),(1723,102265051635863),(1724,102266796671027),(1725,4605276765550311644441555680910001317462802438),(1726,115465033918148490453106719),(1727,1004412131129745566),(1728,855784546461147305),(1729,8855247873140889280564),(1730,11437553315291882373142),(1731,1873567271356948535),(1732,1139543212849725672),(1733,132503769120941),(1734,1148531167496405044),(1735,8892393607402762928297),(1736,140203907596495),(1737,963869284424556596),(1738,88255385108873683681992741),(1739,963880283500650548),(1740,8634112153374935605300),(1741,122060220784841),(1742,66196215737755668879589533),(1743,210021687746687),(1745,7637866384454172639403),(1746,119860459299015),(1747,9372081032906099441784),(1750,210563859537958),(1751,1810604),(1752,1076460377775333538),(1753,574474001000288147571924598946),(1754,9335124487216131555484),(1755,1067454278904684692),(1756,131956295188680),(1757,11437427212853048557590),(1758,130306222432404),(1759,77076621914775524683792534),(1760,1040435979809628329),(1761,107605761603952953134563373),(1762,269893900405549592242462785540),(1763,842274297670418598),(1764,1148550411634589886),(1765,1076489519061254295),(1766,1040449724778799287),(1767,113262516953269),(1768,1017931727380168891),(1769,1144027566728003710),(1770,1040449724778561682),(1772,574474002033256276653447127206),(1773,846779546565230746),(1774,1040432131183288470),(1775,8781690634858913095846),(1776,855785096552431775),(1777,8523301092793580413097),(1778,7010591510958125162646),(1779,118210252169382),(1780,140202632470711),(1781,4612172441275964235802),(1782,1697919189106729001),(1783,118211325837463),(1784,1040453574143393966),(1785,6936804533563641110676),(1786,120958426751062),(1787,121509256863925),(1788,74962034712087604405026876),(1789,101167352119471),(1790,101167352111273),(1791,1679557),(1792,1135019818724311220),(1793,117659959255191),(1794,842270998262964375),(1796,3456755715068729765043245875887660757487321092),(1797,28110846084789156983209988),(1798,517290344743213578749265218826975355994116),(1799,4178617137600627886631051141259317),(1800,13135162773048992120900),(1802,1058466873409683663),(1803,1080992568865448047),(1805,76776087758510867172016166),(1806,12617949362),(1807,846777347407757476),(1809,139104060408012),(1810,1612349146919657510),(1811,584364524697841972512619298978),(1812,8855274894738653503546),(1813,76775940211555689762717816),(1815,138554573144173),(1817,1144031961552986185),(1818,1135024762164027465),(1819,1135024767264325753),(1820,8523251547150365376687),(1821,1711499815500619836),(1822,1724948483452756038),(1823,9298212981914779746415),(1824,1135006073419169829),(1825,9371765743541136859193),(1830,777501304935034428973220593690),(1831,76171181910645516604006524),(1832,13873095594086592053374),(1833,13135135722857952739382),(1834,9297996782744386895935),(1835,1085497268072218799),(1836,16175030473),(1838,1117010368755318838),(1839,8781713157804248031390),(1840,94905288791508336031121434),(1841,8855256880340144021558),(1842,1144024264971591767),(1843,14698602694),(1844,6936804533563976687785),(1845,1116992771199557683),(1846,104465953955995),(1847,1148550411903025342),(1848,9298010295745849467036),(1849,7158192485145163088018),(1851,8855274923878597517424),(1852,120960977658058),(1853,113261980008599),(1854,886420080894709274208111444020),(1855,13208440776058034765862),(1858,1035945575462150246),(1859,4259929638372363518329334689455885696635027460),(1860,195724143591492),(1861,1878133001713328188),(1863,8523323606392395554974),(1865,1532085),(1867,1040455773703495846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474094,get4 s2474094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a1d2c22b0c4d 0x38921e8c041007a 0x45c29f43e18346 0x265222bc4e7002e) (w 0x1d2a237c98d15e6 0x5de0bb828d033a 0x14de3a2878504dd 0x158e26d854b09e1)) (q (w 0x330230ec38f03c5 0x104428846bb8d12 0x4c66988348dfb 0x31223a5c015002e) (w 0x28c45ca474f8026 0x1ed61f58b248f27 0x1c123ddc55309ed 0x45c00a47eb9546))) (q (q (w 0x1fbe155834304ca 0x1fd61d0839f0029 0x1b2225dc4bb0d91 0xfc44bc481b8d22) (w 0xa946ed482d92d6 0xd6c116833a905f 0x20ce70b87049063 0xd0430d84db0a79)) (q (w 0x22363fb882e8c37 0x226626d854b1a0d 0x26d61a5828b064d 0x1eee26d80cd0f75) (w 0x275e49382f91275 0x14e429f85511aed 0x138441485131a3e 0x16ac2e7453f8aea)))) (q (q (q (w 0x2a8e06e803c9053 0xbb255cc81710bd 0x373c1da4abb9b9e 0x131c36084c10fe2) (w 0x2bb44c94b298602 0xc843c94b659316 0x32b4592432190b6 0x213c4288b13104e)) (q (w 0x60468847938cc6 0x2e0e264859a96fb 0xf7a5c3c5530b25 0x39642ff43df8f8a) (w 0x312605b84f097ef 0x31b614e830105d5 0x32b652d8a311a4d 0x3306233812d1899))) (q (q (w 0x4b42468bed0d5d 0x2b8c4f384670442 0x1ffc5998d111192 0x216c4098a3110ba) (w 0x123c357448d8e06 0x80c1cf87ee9667 0x64611481908407 0x158c1eb8b1b016d)) (q (w 0x1fbe41d8a5b0453 0x2c6e01c80370ba5 0x296c32183cb1ae1 0x153424043cb9462) (w 0x1a2240c64b0896 0x11ac2e04bed840e 0x68433e8b7499a7 0x192c05b848099e3))))) (q (q (q (q (w 0x90412581d28903 0x2fb2687cc230e0a 0x2fb619e833b0226 0xee2689c363053e) (w 0x121c2e74d1b871e 0x312e0098c4a890f 0x349e33d83f50b9d 0x2f162dc82ab1789)) (q (w 0x12343818b1508dd 0x265433988ff1126 0xd8c30d446f931a 0x63411d4363853e) (w 0x8ee1b0827f040e 0xd8614f8d9d00d1 0xf461e880df0a25 0x13c230dc3170779))) (q (q (w 0x152c2cb4d9d89b6 0x8ea6d4c5671b43 0x26e4231423b8c9a 0x131c2404dab95f2) (w 0x375e1838a408903 0xd8c05b4ddb928e 0xd8403483370f76 0x312219bc5531a26)) (q (w 0x8ec2a983370c96 0x1fdc5f6423b89b6 0x275c152838d066f 0xd843f786e086c3) (w 0x17dc4b185a10902 0x8a211dcbf70476 0x375c49d43618ffe 0x253438388bd06f2)))) (q (q (q (w 0xd8442e43638bee 0x258c2d0836306c3 0x36a45fb823b0bee 0x325c6518b9e8477) (w 0x136c2a58d9d016e 0x26a205bcbf70bee 0x14fc4a788bd1bae 0x1c1c1bc85f70a36)) (q (w 0x39e464b856286c7 0xd8c5fb44818a96 0x8ee05b8da90476 0x120474285a10451) (w 0x17dc11d885d0ffe 0xde46ed422997ee 0x25641b08707117a 0x36a44c685a1016e))) (q (q (w 0x34e205bcbf70452 0x17dc2404229854e 0x123471e423b97ee 0x25941b1c6730e06) (w 0xd8a240c87b11ce 0x146c4b9887f11d6 0x8ec71b8e850902 0x2fdc2fb8da9016e)) (q (w 0x11bc4d0423b8a46 0x148c6d480b70476 0x253c14589288477 0x8a44508e7286c7) (w 0x326429c446f860e 0x12362aa8cee8903 0x136c5fb85f70901 0x3672240c23b0aaa)))))) (q (q (q (q (q (w 0x1554240848d1826 0x346a05bc23b016e 0xa2c584423b8fee 0x12360ab83b88903) (w 0x36844d185751c65 0x2dc5fb85f712da 0x28e05180bc816f 0x14fe4ba805b12f1)) (q (w 0x5ca2a9cb7915a9 0x83c0b945558b72 0x21ee17c89ba8f77 0x158a3f7c5a10fdd) (w 0x6c41014425884a 0x2bc6bb8e0304fa 0x4bc6ab814d1ae6 0x109402380fb01f2))) (q (q (w 0x345450e85390896 0x136c3308e171c2a 0x158a0d8c2f50a96 0xde419b420387ce) (w 0xacc40589571c76 0x1efc49882870516 0x173c40388991462 0x109429f850109fa)) (q (w 0x1fbc37081b10406 0x80e02d85a10ace 0x9dc13284cb03cd 0x35cc19bc395036e) (w 0x226402380f91a12 0x6c470a85750af6 0x152c26d86611c2e 0xd8438141b185ea)))) (q (q (q (w 0x1fbc37081b106c3 0x369c2fd85fd0406 0x158a0d8c5a1016e 0x159c2a585950852) (w 0xd8405b85fb0407 0x16840d8899d0cd2 0xccc68a41b1816e 0x3e41d980af04ee)) (q (w 0x2f1418b804701f6 0xd144a9866106f2 0x1c0c44887070a82 0x283c37586ed1a82) (w 0x18e441d88391462 0xd86496898f1316 0x385c70a83371aa5 0x4b470643378cc2))) (q (q (w 0x209c37586ed08c6 0x1c0c42d885f1462 0x11c07c80e1066e 0xbe426d854b1282) (w 0x24b41b086e105ea 0x263c31c82031132 0x6c447988871316 0x369c2fd85fd0a46)) (q (w 0x37dc70e41b1816e 0x2b52101cc531a0e 0x80e629820307c6 0x313219bc5411a0d) (w 0x1bb4375835308ce 0x33021b0c1831462 0x28c437686eb0442 0x18e444d89070a46))))) (q (q (q (q (w 0x20ec52d8a450de2 0x26944c880b7133e 0xd8452244258362 0x241c2918a5b0de2) (w 0x269431c89911136 0x355a1b0c937133e 0x116c19d83b3044e 0x31341c682a5105e)) (q (w 0x1bac4ae834506a6 0x241c6a084630dda 0x19b402e44299136 0x134453885cf0e3a) (w 0xad43a884ff09a6 0x213c3ff8a4502f6 0x1684469889b0852 0xd8440382f50c72))) (q (q (w 0x11c09f80fb12f6 0x226449b8e5105f2 0x148c21286e105ea 0x369c2fe81cb0bf6) (w 0x269405b899f1322 0x8c40f3405d8362 0x37f46b9413f846a 0x2efc2bb857b1a12)) (q (w 0x11c2a78ac10b2e 0x2f645f441b1862e 0x9640b681c886c3 0x17ec0d885fc884b) (w 0x1e2a02ec05d016e 0x8fc35640b78fa6 0x2764413866d16ea 0x10a606f803c8363)))) (q (q (q (w 0x5c62db845302e1 0x1c422a7c3170775 0xbf442346f18752 0x202e3498ce28fdf) (w 0xbec0d1829110b1 0x1e6c42089d91076 0x11f427848599072 0x23741a587e89123)) (q (w 0x1a4c1cd87148fd3 0x1fe545807e9133 0x17ca450c27d0765 0x62416945f3861e) (w 0x37bc289493b861e 0x2de05b826c9353 0x23524ddc15301f1 0x3f419648d58b52))) (q (q (w 0x253428d894e943b 0x2de62d0892c95ab 0x28725dfc46719a5 0xe743a74a1d83e2) (w 0xbdc4994be98736 0x2fde6cc893697db 0x2c62609ce2912b9 0x11fc32f4b198c72)) (q (w 0x267433489a49893 0x97e12f81c89947 0x24ba660ce77133d 0x33143134cd38c5a) (w 0x134c5744ce3991a 0x33be5a587be95d3 0x33d2689c0a10655 0xf3c6664cf58472))))))) (q (q (q (q (q (q (w 0x1abe22e86ae999b 0x2a4268ac08b1b45 0x11745994a918602 0x2ef62dc8bbc9667) (w 0x37a2614c1c11851 0x13ec6fa4d1b8afe 0x36761838dfc9a73 0x398257ec5b515f9)) (q (w 0x19542b24da38516 0x5de2d681768cab 0x154a101c4d90405 0x746d945538db6) (w 0x19d62d486748b5b 0x22b20bec2b102f9 0x136420348ad80c6 0x7fe1c781fe880f))) (q (q (w 0x12229bc0930a6d 0x307470740498dfe 0x2dbe66c8b6e983b 0x38225f7ccd917dd) (w 0x35616e80d501a6 0x24121b5c36b1159 0x35cc60e48ad89c6 0xc863178320920b)) (q (w 0x307631e818313e5 0x1c3a6d4c8170e99 0xe6c6b24db3893e 0x376e609895a9acb) (w 0x25226f2c30d1bc9 0x19845e24de99cc6 0x37be383870306f2 0x20a21d3c3a70e25)))) (q (q (q (w 0xa94175482987e6 0x322664482129beb 0x1bba262c4c50d99 0x39455a4c7d98fa) (w 0xa941cf8d6c956b 0x37de0758d729adb 0x14526fec633125d 0x23dc3a34e0781be)) (q (w 0x197a3a3c88b1186 0x24d2704c06500c6 0x360e49689371b06 0x2502706c3930e25) (w 0x25c26f4c94b1bd2 0x376c4a94e0f8a7e 0x196610686589bb7 0x183a550caa10e0d))) (q (q (w 0x19845934e138b52 0x38863fb83b69c33 0x178a716c49b0b35 0x177a254c5e10952) (w 0x177a718c4a50942 0x16b271ec5e31aba 0x103428845ad87fe 0xfc02085e29c8b)) (q (w 0x183455c8704807f 0x2ae6332862d0b46 0x38f453489e30bc1 0x139c274803e93c7) (w 0x102620483d49c8f 0x128625284a115f9 0x188a724c16d0bc1 0x1782725c2070c9a))))) (q (q (q (q (w 0xd0a728c25904ba 0x12ac2ef4c899912 0x27a400a44a7894e 0x396e34c862893d3) (w 0x165a674c69919d1 0x158a2bcc54b0af2 0x342c314400d801a 0x27645384563992e)) (q (w 0x325c2b186249a17 0x398e31c8b709cc3 0xcea739c1b90bc9 0x18cc4d04e758fee) (w 0x9cc1d94e77932a 0x32f448f427386b6 0x39c41dd4e79926a 0xd2c4c74e71876e))) (q (q (w 0x32c1694e81925a 0x3a361ff83d49d07 0x254a3c1c7830f89 0xd2c4ab4e819d02) (w 0x164a748c99d1262 0x29d44c74e95897a 0x63e13c818e9d33 0x3a6e46d8af711ad)) (q (w 0x1202739c5f11ce5 0x103c2f34e9d8b46 0x6163b481849d3f 0x24c23b4c1a916e9) (w 0x24a25bac94505f2 0x762750c93d05f2 0x5b40e14ea38346 0x19b633687689d4b)))) (q (q (q (w 0x1bc23b4c3d3081d 0x3a2c41d4ea78d26 0x2aac16d4e8b8dc2 0xe8c3894aab8f7e) (w 0x384e0f88e129d53 0x248a755c6651929 0x1442756c9391a82 0xd9a510ca211aea)) (q (w 0xbc13643678db2 0x56c11f821d035a 0x33411b8068805f 0x56e14f82cd19f6) (w 0x8fe24f84ab0b35 0x5d4671859f0b89 0x1cf46048c4c99f7 0x2efc15b83530f7e))) (q (q (w 0x28c42d18adf15c6 0x296c688817b15f2 0x3abe00d80ec9aeb 0x1a2707ce0f12f5) (w 0x7b2758c7f11be6 0x2e8a759c1b904ee 0x17275ac3170196 0xfec217405d8af2)) (q (w 0x26344e6899487f7 0xf9c27c4eb79336 0x3aee0b484f09d73 0xfb61f683ef137d) (w 0x348a4fdc1bb13f5 0x39a40344d238c76 0x2614319897e9cd3 0x2e265c489a49d7b)))))) (q (q (q (q (q (w 0xc9a5e0cbc11291 0x2ea465b4ebf83ea 0x1bac4dc8c169753 0x23bc2bc89069373) (w 0xf3c1d28068996f 0x33d409c85b708f6 0x3b060b484f2874b 0x14526d8cdb10bc5)) (q (w 0x3b0e2538e3d02aa 0x3b1628781551c79 0x38c06f89e90079 0x2e062ac8b80807b) (w 0x18e03182071b69 0x10ca6dac51b1d75 0xec3a584c90bd6 0x5400b80130082))) (q (q (w 0x10401d8c929d77 0x324e00a80170026 0x35cc64989f90e95 0x5400b80130082) (w 0x35cc4fc4c938e9e 0x5400b80130082 0xbf40c08a049d8f 0x3b1c3a585f71896)) (q (w 0x28161eb8d0711ba 0xec6b984ef01e5 0x3b1e00a80170026 0x3b1c50284ed01e5) (w 0x54009803b1ae6 0x10ba276cd53002e 0x13645da4a058992 0xec2768a050e96)))) (q (q (q (w 0x5400b80130082 0x3aea276cc930e9e 0x1046b984ed13f2 0x1d3c00a80170026) (w 0xec6b980f889db 0xbd400a80170026 0xec6b98ac093f3 0x281600b80150026)) (q (w 0x15042ad871b1ac5 0x29cc4704bb59a0e 0x3cc53083090172 0x281441d8c4b01f2) (w 0x35cc5da88dd0dc2 0x5c276801f0076 0x1d3c4fc80150026 0x22d626188b491c3))) (q (q (w 0x2f7c2ad82390de9 0x1fa41c9833c93f3 0x241452e8861068a 0x4c05c80cb11ba) (w 0x358c0798017002a 0x35cc08e806913f2 0x1d2c45a84db0db6 0x5c470803b0082)) (q (w 0x1063a780150026 0x2372079c0c901e5 0xbd448280f70196 0x1c0c42e8a510dc2) (w 0x1046e9856916a6 0x20d426d88f101e6 0x7c3a7803b1ae6 0x54009801709da))))) (q (q (q (q (w 0x238426c88e10db6 0x17dc2194013953a 0x19f42e840158992 0xa3c3908bf90e92) (w 0x175200bc6d1051a 0x7e542867b0926 0xee17d81a31a99 0xafc09482250435)) (q (w 0xe745a640418586 0x86e6b28d690026 0x21404180810025 0x1be42b08c148107) (w 0xeae1d58012810b 0x359400985831acd 0x41c195443380be 0x13b618b8a408927))) (q (q (w 0x93e381824f0e0d 0xd401b8d331155 0x16342c580128e97 0xafc0948bdc8b1b) (w 0x1d3e0bd80051472 0x2faa00ac0470029 0x141c5f547e9944e 0x141e507879b117a)) (q (w 0x283c3cd87e91179 0x20d62bf87148fd3 0x1a246ec5a1136d 0xc141a348e1819a) (w 0x23c62d88bba860b 0x2eda482c5b115c9 0x286c1db49b78806 0x2f240d18a8693f3)))) (q (q (q (w 0x4a502c9231216 0x2412513c68f0d1a 0x2e5c5a14a398bda 0x43e0878da49483) (w 0x29763fb83910771 0x16c46d28e47021d 0x21c52e8210821f 0x29ce2d88cea8423)) (q (w 0x16c42f081b50421 0x29cc009864d1726 0x1a0c36584c10d8a 0x43c3e442118bda) (w 0x1a0c2d88629021f 0x84451c81b50c9a 0x1b2c2608a730026 0x17b434186c51726))) (q (q (w 0x28e66d7859c8423 0x11b40874a738d7e 0x16c453986210d86 0x9fc2f681b50d06) (w 0x131c361410f8422 0x43c2f04a738c96 0x43e34185ed0b62 0x43c00984c11471)) (q (w 0x43e108827f04f2 0x192c363846d11e1 0x2192108c68300ca 0x13dc0c484df09ba) (w 0x197c66e847d1a86 0xc3c6db85b11892 0x31d427b42798bda 0x2d6c55f86db0bce)))))))) (q (q (q (q (q (q (q (w 0x9fe6db85b10c9e 0x13dc26e84d91d3d 0x9fc624865f08fa 0x16c404586990372) (w 0x17c42f6830f1b6e 0x350c0c4808084ff 0x4c45286db09ba 0x9e423e869709ee)) (q (w 0x36dc2d88c490cbe 0x2b1c13f85ed061e 0x4ec0a783b28103 0x178c34b81dd1aba) (w 0x13dc1f183cd0ac6 0x1b6c15187bd198a 0x2afc169893b02b6 0x194402c864f16b6))) (q (q (w 0x2041878db70b62 0x197c3418cdc80b3 0x4ee1878db70be6 0x13746a18189007d) (w 0x4ea01fc6db09be 0xfc67480591b7a 0x177a01fc5b10102 0x32c01f40598c2e)) (q (w 0x20636d84f0807f 0x2d9c09dc0cb1d61 0x56e23f8080829f 0x53e187847d029d) (w 0x53c5b3815b0275 0x53e01f830f183e 0xfc657830f0275 0x32c27b415b829e)))) (q (q (q (w 0x56e36d815b08fe 0x56c23e8caf0275 0xfe187803f029e 0xc3c5e187f11cd1) (w 0x53e26e84f08277 0xfc09d847d08fe 0x373c6e0415b8106 0x53e0a7808283bb)) (q (w 0x31606284df09ed 0x9e62f6828303d1 0x17c42078e970b25 0x13c426c85e10bce) (w 0x5cc13c86570c32 0x740da81890b6a 0x31423c830f02b6 0xfc09d847d08fe))) (q (q (w 0x5ce332899a82b7 0xdb41658189029d 0x11f423f80c502b6 0xfe187803f0276) (w 0x31627484e70105 0x53e034827d0c35 0x25e20adc1e10779 0xe4400941e18ad2)) (q (w 0xb4e34c801284ff 0x55468443cd8d2e 0x11cc6d2805889cf 0x129c71e40598b62) (w 0x13a63168c56894f 0x336066855d09e5 0x158e28a8ec50a21 0x16cc2058ec30a21))))) (q (q (q (q (w 0x185e2c085948be7 0x6f4105869904c9 0xf8c21641bd8026 0xe6c009426587fe) (w 0x2fea30cc39d085b 0xe0438245ab8b56 0x19a466843818cfa 0x25ac02d89628c9f)) (q (w 0x26b440446c792ce 0x32409c84f28f7b 0x22960ab801290cb 0x139627284e30105) (w 0x2eba478c5b11a95 0x33d443c49ad8d2e 0x28e614f834090f3 0xf6e38e83db139d))) (q (q (w 0x2afe2d085a70359 0x121e33584870d55 0x4a335cca70dd5 0x792344c6870d12) (w 0x37820f2c01d0b6a 0x3746554ae5861a 0x17b45b688091ac2 0xab404140dd8376)) (q (w 0x160c2c28012855b 0xa8415180829013 0x2d4e0818328969b 0x177a5b3c36d0df5) (w 0x95c0094b939b62 0x2b0c02f87110b06 0x202456145838732 0x2ebe13d8dfa972f)))) (q (q (q (w 0x2f9a5dac36f1b15 0x335400980e119b6 0x2ed45ad4bb7975e 0x1304100859a976b) (w 0xeec67a83970026 0x2edc6d78281077a 0xabc4874bb7975e 0x2eee1cc838d1242)) (q (w 0x2eec1578df5121d 0x2f74388892097bb 0x2eec1188ccf14f2 0x2edc5dd83bb076e) (w 0x29e41754bb79216 0x89c19d4a79854a 0x29e615283b314f2 0x2ede17a8bb71791))) (q (q (w 0x29625ddc6331231 0xe6c1dd4bdd86d6 0x2e5a5fcc27b17cf 0x15b45994bfb9d4e) (w 0x7e43c087d300f6 0xa2c49b47d3891e 0xe741dc4c1592ba 0x1c440ab870e9897)) (q (w 0x26ae0aa89aa9927 0x2e4a653c55f1435 0xa8e14e82a31baa 0x4a5c9c0eb0a2d) (w 0x3642657c69b0d3a 0x98c009458b8b16 0x337620588b099ab 0x33ae2d985b50105)))))) (q (q (q (q (q (w 0xa8636c82a10545 0x29fa151cc470b8d 0x2dfc5798a7f8ace 0x129c174851895e7) (w 0xba66e683970bc6 0x146667585d71c0d 0x2bd206fc0df1955 0x21122ebc2890302)) (q (w 0x7c29b45e38196 0x216c0e9864119e2 0x68c3b9879d100e 0x22245298620803f) (w 0x13645104845992e 0x288612a8c549113 0x311e1758253172d 0x28f2156c2ab0559))) (q (q (w 0xeda134cc1b04d2 0x4a510c3bd1442 0x165a1d3c58d074e 0x11c4d9449d893a) (w 0x28f66b58b969367 0x472076c01901d9 0x6c08e40198032 0x27604e80828037)) (q (w 0x20a05ac0b50105 0x137c041411d8552 0x46608c80828553 0x20a060c0c10105) (w 0x3a404140c38186 0x45608a808281d3 0x472041c1110105 0x13741544111854e)))) (q (q (q (w 0xaa62bc8bda823b 0x2c3a26fcde30221 0xa741824b0f8d2a 0x17ce27185f2860b) (w 0x12255ac2a71569 0x16842434bdb8dbe 0x31560aa8dca890f 0x1c743a4837b1d7d)) (q (w 0x26d21bdc2910e42 0x13c2650cd411942 0x16d40574cab9b5e 0x5ec1ed4ceb8b66) (w 0xf6e38f85c30b82 0x1c0a678c8090e25 0x332e2b3850f1996 0xee26a1c3cb1d0d))) (q (q (w 0x1664255848d19aa 0x2f362668bcc99ab 0x142a444c57f1111 0x10147334d4b819e) (w 0x290e2b78a429aa7 0x1bb26b3c5670b35 0x28c43df8a45056e 0x13e26b5c5a114b6)) (q (w 0x362e1eb8d738172 0x34026c8cc170586 0x2e645964db18bda 0x2e6614482f906a6) (w 0x1902503c67b140d 0x21826dbc2f90512 0x256449c8d7905f2 0xbaa6dec925153a))))) (q (q (q (q (w 0x19ec0154dc19ac2 0x60c2e3402b950a 0x6a542c7391a46 0x62691c0b3029a) (w 0x34da691cd23029a 0x12fc3614dd38d16 0x202438a4dd58bd6 0x378e3f883b69bc3)) (q (w 0x298c4b58e351ced 0x358a6fdc0971622 0x1a446f04e0797f2 0xe645668e070116) (w 0x381e71782f5053a 0x263c75e85690ef1 0x18ac6ea86c300ba 0x38d671784bf132e))) (q (q (w 0x32c271ec4ab1705 0x6641758e47875e 0x18ac71e86c91c6a 0x2e2417a8a63053a) (w 0x38d64bc8e2f097e 0x1de40cc8e4705e1 0x263c02e8ebd0ad2 0x18ac6ea86c30d92)) (q (w 0xbd4531829d132e 0x25e471784bf1712 0x381c0728e34897f 0x38f425f47799bf6) (w 0x375470d44bf9c5e 0x2aa40cc85670956 0x18ac3bc84bf1a92 0x12fe7038dfb1c5e)))) (q (q (q (w 0x2aea3bccdcf0609 0xe5c0094abb853a 0x2ebc6b14dd5872a 0xbd425f8abb01c2) (w 0x298c73b44bf9c5e 0x247c25f8bc105f6 0xbf43728e76897f 0xbd448f84bf126a)) (q (w 0x2aee3198964897f 0x37f417e8aa51ced 0x298c6b1c4bf1776 0x381e31989729bf7) (w 0xf9c70dcdaf09f1 0x32c71ac3690fe2 0x146c55d8cb11c7b 0x2eec17d8bc1053a))) (q (q (w 0x12fc6b18dfb1cee 0x391e25f8e0705ea 0x2eac1008aa90bfd 0x2aa41d782ca9553) (w 0x59c3bc80e5053a 0x391c6a48305013e 0x2f0417a8e2f0c56 0x2eec6fd8e7705f6)) (q (w 0x145204fcd63097e 0xebc25d416789ca 0x146c70342cb8fe2 0x373c1658cb08977) (w 0x2b3451382f50c56 0xbec5e08d63053a 0x12fc5dd8dfb1cee 0x2aea165ce2f013e))))))) (q (q (q (q (q (q (w 0x2a8c2d989b70a36 0xbac7038013037e 0xb2c1828a251c72 0xa7404f8acd144e) (w 0x37ec73b82fb1782 0xbd425f8bbb1ac6 0x15945c3409f9c5e 0x1d1a165c4c10aee)) (q (w 0xf2182c6330c8a 0x139201ec40b081a 0x129a25fc6d71362 0x145428880e301be) (w 0x9ec36240df897e 0x3722253ca270026 0x21a42534779873a 0x3c41db44a7944e))) (q (q (w 0x31e18887f1018e 0x2cb2078c2811b5d 0x2eac3534869813e 0x22c455146a78d8a) (w 0x23042f58afb144e 0x27a455148b181c2 0x22c420183ff01c2 0xbb2458c8c10bd6)) (q (w 0xc2408888b11baa 0x132413248b19576 0x2aec45888c10bd6 0x99404484a684cb) (w 0x23043158abb0bd6 0x299c3738e770a36 0x299c46042659182 0xbcc17a8b029163)))) (q (q (q (w 0x3ac33085dd05de 0x39dc51382651c0e 0x23043458b891162 0x16045c945dd8dce) (w 0x230451382651c0e 0x102c08885dc9363 0x17764d882651c0e 0x3942ee8afd02cd)) (q (w 0x15f42c0801282cf 0x95612a80128bbb 0x28ba4d8cdcd02cd 0x26c40758b5909ca) (w 0x30a407282f2936f 0x59c2058111136e 0x99470341679362 0x604687416782ce))) (q (q (w 0xdfc11d816e84cb 0x9ec0b38bc1148e 0x27c3708839141e 0x395c26386e70bda) (w 0x378a4d8c8c10c56 0xc145cc8dfd0622 0x18ac72b84c71362 0x8f40b38bc10c86)) (q (w 0x27c370883b14c2 0x26c637388c10bda 0xee24dbc8c319fd 0x37f472b84c70fe2) (w 0x283c3cd89b11b6e 0x2f0431586e11072 0x1b9c2f6809f02ce 0x12ea4d8c8c104f6))))) (q (q (q (q (w 0x1a3c2f58abb106a 0x26c45c444bb9182 0x26da25dc6e70976 0xc14025834f0c0e) (w 0x291c0b782910c82 0x20e45288a0f0f36 0xe3c1cd8b890dc2 0x1aa411e84bb06f2)) (q (w 0x59c5e085c90c86 0x1b9c46085ed013e 0x14bc1e48c50847b 0x57c06881470a62) (w 0x2f1c16e86e9069e 0x1ebc3cd8329065a 0xa4441d88390f56 0x3af4370810500f2))) (q (q (w 0x190c09e83ad0af2 0x5bc1bc86e71782 0x2d4a03cc6451116 0x4c2418747069e) (w 0x1b9c2bc839d1d7a 0x34632283790c86 0x67c0688cff1711 0x230c47b8079178e)) (q (w 0x1aa40b782910c66 0x1eac0b38bc10b92 0x20e43cd8a0f1076 0x1b9c04f823d0dc2) (w 0xde446085ed1776 0xa247498dfc80f3 0xb2c75e40d19986 0x1b9c460862b0ada)))) (q (q (q (w 0x23dc06889b6828f 0x59c5e085c90d52 0xde438381470f36 0x2e241c88a270026) (w 0x20e450780791ba6 0x1b9c04f823d0dc2 0x1e631988c10bda 0x12b422c84710b25)) (q (w 0x159c2b48e07115a 0x230426086e71d7a 0x133c2568e06828f 0x48c298852f086e) (w 0xe1c1828545165a 0x2e240a3824f0e0e 0x59c5e086431bc2 0x20e4507883b0f5e))) (q (q (w 0x17b404f823d0dc2 0x120c3738ebd00f2 0x5ba0a3c8c10d1a 0x346661829101a2) (w 0xd141dc86c10b35 0x3441828545165a 0x159c6e48b890ad6 0x283c0b38bc10c86)) (q (w 0x27c37088390f36 0x3af403c88c10bda 0x51c009813d0dce 0x230c61b4459847a) (w 0xf2424886050886 0x2cb409185310a5e 0x35ea238c04b0a8a 0xa243a786e91812)))))) (q (q (q (q (q (w 0x1cf47498dfd1bf2 0x1d433b888b0c8a 0x5bc238830500de 0x1aa41278a5f117a) (w 0x59c5e085c90c86 0x20ec3d78a610dbe 0x27c3708839141e 0x1b9c75e88c10bda)) (q (w 0x8f40a38013027a 0x1a2c6f0407588b2 0x1b9c11e80751712 0x115a03ac0791182) (w 0xab42f383d30666 0xd1419e87230db2 0x22408b89c71bf2 0x297c33080790dbe))) (q (q (w 0x20e450788bd02de 0x17b404f823d0dc2 0x2e240b38bc11182 0x51e03a86e70af2) (w 0x51c009848315ad 0x172435488c311ee 0xe1c52f879b01a2 0x1b8441c8a0f0e0e)) (q (w 0x23042f6809f047a 0x2f0403a85791712 0x51e31986e702ce 0x381a199c117138d) (w 0xb0c2b780b919be 0xa241a98181060a 0x5bc1998dfd1bf2 0x1aa409e89b706fe)))) (q (q (q (w 0x298436f85c90c86 0x2e2406880791076 0x283c3cd80750af2 0x2eec04f86e11072) (w 0x59c5e088c10bda 0x18cc47b81470dce 0x289c165801280f3 0x18ac11e807500f2)) (q (w 0x18ac25380759182 0x16143bc40799182 0x84c2da8e48828f 0x5bc3fb810d067e) (w 0x34467f837906fe 0x283c3cd81471712 0x230c47b86e11072 0x131c140863300d2))) (q (q (w 0x340436186c5013e 0x172446086a90c56 0x1d437381671782 0x34603c813d010e) (w 0x84e35e84c714b9 0x1c0c0b785670b36 0x198441c8a0f138a 0x27c370416f9182)) (q (w 0x23043458b8902de 0x59c5e0807901a2 0x5a46b740d18dce 0x2aec28d8e070b02) (w 0x34414186cd0992 0x230403c80750c56 0x1e6404870e80eb 0x1b9c03a88b11ced))))) (q (q (q (q (w 0x34651d87a080eb 0x1b120b3c4c11035 0x2e9434984c90bfe 0x8f66d7859682df) (w 0x1fc4165c2f91bf9 0x17bc52884c70dc2 0x1c1c5e0801310ba 0x186c1bc8dd502ae)) (q (w 0x159c14184ed0402 0x1b9c5c4862b1182 0x4c0aa80f2860b 0x1b14140827b00d2) (w 0x132426085ff012e 0x15946d740f3898e 0x1984079859d0667 0x2e24182809f14be))) (q (q (w 0x1d42b386df0dce 0x5ba079c62b1182 0x202413d839b09da 0x1b7c03a862b01e6) (w 0xd1443440f39182 0x4c1ce8c4b09da 0x150411e82811132 0x3cc2cb859b0982)) (q (w 0xee2182c6e71182 0x1b14353834504c6 0x1b9c04f85ff165a 0x1d436f88c10c56) (w 0x2f041658b2c813f 0x186c6ea83450fe2 0x1304182809f09da 0x166c03382810a82)))) (q (q (q (w 0x3cc5c1823d0b2e 0x2e7204fc8c10dce 0xc1c6b640f38a8a 0xa0c2648d8e8597) (w 0x3de06180f6860b 0x27c22bca9d1ced 0x202470644598dce 0x173a248cb5708e3)) (q (w 0x356a126c5d3049a 0x366c4d444ad8b02 0x16cc07444bb8b1a 0x4c7028b588a63) (w 0x33f410784a10fea 0xa9459c8895023a 0xbd461844a18b62 0x248c1bf86e509b2))) (q (q (w 0x28c418e89ff1af2 0x1b6c6ea83468adf 0x2c4404b8c2b1562 0x1b845e582f501ca) (w 0x1bfc6c1856f1266 0x108a1a3c84f14a2 0xfac2e386b303a2 0x313473384670966)) (q (w 0x296c41387cd1256 0x21c441d884110aa 0x15be31c88db114e 0x249c2b78b111795) (w 0x2f2a2b7c90b012e 0x354c4958855185a 0x21c449984d90ade 0x1bfc6c188db114e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb41a78a8b18b2 0x2a7449883470c72 0x15be6398cf0868f 0xb60168c930859) (w 0x98c659442d8e22 0x164c23a84f08b0b 0x36e223ac0691b5e 0x18162bf85111c5a)) (q (w 0x1462303c5b11ba1 0x3c4cb45198dae 0x15ac52f400f933a 0x136c36e468d8cde) (w 0x2f40028d128d1f 0x2f61888ab6800b 0x8c404c8ccf0de1 0xe64184882b076e))) (q (q (w 0x33242be80128133 0x394118c4ad1802 0x1af62f88ace8d4f 0x4c45081b7027d) (w 0x5a435346e59baa 0x1bc64ff899b12ea 0x25fa391cca3131d 0xb323bcc9810cca)) (q (w 0x21c2c742cd8182 0xe7c00947f58116 0x11521d0c33b0742 0x12963118627094a) (w 0x16b614e85ad1699 0x26f2313c2ad0db9 0x41c4e5871f0872 0x4d403444398b4a)))) (q (q (q (w 0x16e42524869846a 0x30c27a44a5803a 0x24ac0be89509163 0x139425648c1922a) (w 0x38e473d82ec9363 0x271e61084f0936f 0x387a4f4ca090d65 0xd2419549ff853a)) (q (w 0x28be2f6805c9413 0x4a51dc8950025 0x33d42f7423b8476 0x2aa613d83bd0776) (w 0x5da558c5451659 0x31dc377417783ee 0x2ade518834b09b6 0x2d3a55dc5bd1a81))) (q (q (w 0x1efc26788eb0fc6 0x298414589f71576 0x1f8e5188ab711de 0x23ac55bc51b11cd) (w 0xbe446f8c0b1746 0x1fbc46b87e305ea 0x359403c47e394c2 0x7a203cc05f0d12)) (q (w 0x5c451780c30366 0x28be3bf832a82e3 0x5c447785291812 0x150447d87bf0506) (w 0x18ac22c86390b7a 0x28c46a086ef15c6 0x1b7c44f88670f56 0x5d417a87ef11ae))))) (q (q (q (q (w 0x237c02682c502f6 0x1f8c05c82c105f2 0x5c6530834b0516 0x23fa3f1ca3118f5) (w 0x11620b8c171153a 0x2c8419348678c06 0x368a44fc62503e2 0x2aee2948c0902ba)) (q (w 0x2edc4a1839909d9 0xac44ca82fd05f2 0x1a145fc8de0959f 0x9ec18b816e95af) (w 0xb42b78de115ae 0x129a0b7ca9d0d0a 0x2aec67785ed028e 0x150c2a281830e7a))) (q (q (w 0x1fbc37989f71232 0x25fc461888b159e 0xa2c0b7899508b2 0x1eac5308a310696) (w 0x5be2bc8a9d02e2 0x15be4658893137d 0x3502445cbf91011 0x5ba4dfca3110ce)) (q (w 0x28c46a0862b10ce 0x4e424f859882df 0x5bc6b28e3a8273 0x38ea24fc34b1462) (w 0x5be1a58a3102de 0x10b402f869b0025 0x10b20b7c49f02de 0x23a44da449f8d2a)))) (q (q (q (w 0xa2c55d8cf68d37 0xd2c3778d410f56 0x1e0400248679462 0x118c39387410eae) (w 0x940b887ab0516 0x1bbc0958d4108d6 0xd2c1628a310696 0x350422c860314c2)) (q (w 0x2eda002c28b1462 0x27de15882fd09da 0x2eac3658bad10f1 0x2aee1de88798982) (w 0x1cf2567c11d185d 0x9c0b8854510ce 0x88c1a586ef08d6 0x2b5e0028a311a82))) (q (q (w 0x14a400189bf0655 0x1e043d58c4d15ae 0x16f43df82230e82 0xd2c3778d4108d6) (w 0x5c400280271462 0x134439240038516 0xcac3df878109a6 0x1eac5188ae30b7a)) (q (w 0x1bc40ae8223004e 0x4ac0928b411b46 0x1eac530828b189a 0x14111802702e2) (w 0x35041a586ef08d6 0x5bc1588cc11462 0x2b5c3f188c7063a 0x1a6a294c7e3118e)))))) (q (q (q (q (q (w 0x2ac08580770282 0x1eac1458ae30656 0x1d043c087270ebe 0x1bbc2358171004e) (w 0x28c46a082230696 0xde44fb410b800a 0xc0928c670652 0xd2c14586ef0a52)) (q (w 0x14a63d58a611462 0xca417a83791ce1 0xc7408f812518ce 0xd2c373828b0562) (w 0x1efa34dc7ab14c2 0x16f417f82c10146 0x2984145837f0302 0x1a6c39387a70eae))) (q (q (w 0x11ac11181710a52 0x28c46a0834b0dde 0x1efa378c005004e 0xa2c2de88670216) (w 0x5c439e8a9d1196 0x11ac0028223004e 0x28c46a0834b0dde 0x1a6c37889b502ba)) (q (w 0x1eac518834b0dde 0x1782002c529000a 0xde46eb410b9852 0x49463383291c86) (w 0xd2c14582b10dde 0x268c3d58a611462 0x1f8c002899f153a 0x2482001c00302de)))) (q (q (q (w 0x144d180030fde 0xe5308a9d02de 0x187c22587f70681 0x16dc2dc81190db2) (w 0x57435d801282bb 0xc441de415d88a2 0x29c424a83f68447 0x4ea1fbcc9b033a)) (q (w 0xa742154529969a 0x16f606084f28857 0x187e27b83d719f5 0x1a6e4d28e3f1d31) (w 0x5a235dcbf504d9 0x113c31046f18a36 0x6fc0e080c10026 0xbba060c5b10bb6))) (q (q (w 0x113e2d885e71b96 0x176e0e580cb1d35 0x179c2888c550a29 0x13d228ac5b10816) (w 0x146c473875787c6 0x1b6c5a6851511d6 0x1fbe18882ce8f4f 0x6640ba85db0f4e)) (q (w 0x24474d81d9184e 0x23aa2edc1cb0126 0x17ac473851b1a92 0x219e0758dca8f4f) (w 0x1b844208a370bb5 0x212e42589028bb7 0x188c37a822b16b5 0x30d435986610c56))))) (q (q (q (q (w 0x240c0428093012a 0x3a6c3ba8825110a 0x23fc2f488fb0b62 0x23fc53181cb0bb6) (w 0x176e55280858bb6 0xa7437683451a59 0x25c06089da8bd3 0x23ec2f587a7173e)) (q (w 0x17a442888270d66 0xa745668093012a 0x276c0608e968bd3 0x2ebc04b859b0026) (w 0x18e447d85eb1652 0x2b342d885e90c56 0x237c46d836b053a 0x176c47f82fb05fa))) (q (q (w 0x240c04282f50396 0x1cbc57b4085958e 0x176e47f82fd0183 0x309a2f4c1991209) (w 0xbf4397c6e11402 0x221604289048f4f 0x604049809103a9 0x2e7c0898058937f)) (q (w 0x238c1a084b50c46 0x6644df877302e2 0x2b1c48185b1110a 0x166042868311b6) (w 0x26fc47180030ee5 0x12d41e98199055a 0x2b1c48187c9120a 0xd744e84341810a)))) (q (q (q (w 0x12d63b9817111c6 0x16425a85e9137d 0x240c04285b10682 0x16634188db158e) (w 0x28c4376862b0941 0x24140cc89bf0ee6 0x2145638903068a 0x3944619816d0386)) (q (w 0x2142d881cb120a 0xd0602c88db0456 0xc2c51f8e6d1a45 0x20bc5f188ff0d1e) (w 0x28dc42085b1071a 0x1dcc0b888e3054a 0x2144828199137e 0x5b40e18ac71206))) (q (q (w 0x16c40e589051ca2 0xd0402c88db010a 0x5b64f486e080b3 0x237c2548dd51be9) (w 0x238c17a82f70332 0x1dd40b88af703aa 0x24c04888251046 0x236c0c080850b62)) (q (w 0x18e43598ac71206 0x24c04a805911f6 0x32c202ccac71206 0x16b406583111c6a) (w 0x1f604b807c82e3 0x1ac447d417182e2 0x24c04a86610d06 0x2140b880588617))))))) (q (q (q (q (q (q (w 0x28c457340598396 0x1ac3a386e11076 0x1bc027806d0096 0xdb41684085809a) (w 0x32c02c80851206 0x21417a8cf2810b 0x5c653188fe810b 0xbdc4544085810a)) (q (w 0x2bdc53588d885a3 0x2a742ed434191f6 0x21604284a191b6 0x24c04a862f02d9) (w 0x2df45358c268953 0xbaa25ac2fd0302 0xbec0cc88df1baa 0x24461381d505ea))) (q (q (w 0x155c47345ad8126 0x241c582851b11f6 0x16b41bc839911d6 0x66446f82eb1a92) (w 0x309c0ea82f505f6 0x1fec4018a0f0e62 0x24425a8d1111b6 0x5d402c87470126)) (q (w 0x12c54e88ff010a 0x13c035806d00de 0x32c54844b5809a 0x5d439782fb11be) (w 0x240c54e88ff010a 0x1e9c46d44b5896a 0x23fc0428175096a 0xa7446f4085953a)))) (q (q (q (w 0x12d617e82fb11b6 0x21425a82d111fd 0x236c25a817085a3 0x23ea042c08505a2) (w 0x1bdc3158bdd02da 0x5b6049809506da 0x28c457183451d05 0x1cbc37081751076)) (q (w 0x1b4025806b0e8e 0x214026806f009e 0x5b448142d180b2 0xc4404281cb05a2) (w 0x299c1a0416d82e2 0x12c03580590e8e 0x134037804f00da 0x176c0b688db010a))) (q (q (w 0x3a8a02cc16d11b6 0x300c049809105ee 0x1bc025804f00b2 0x216035806d009a) (w 0x5b60ec81a311bd 0x5b20b8cc830941 0x23dc4208a3d146e 0x24c04884a90dc2)) (q (w 0x12c02780591806 0x1ac036804d00de 0x237a0b6ca9d11fe 0x72c0b682fb0132) (w 0x241c3548a9d11fe 0x38320b6c1711206 0xe8c15282f31356 0x76447188df0332))))) (q (q (q (q (w 0x24417e8c91010a 0x241c54e88ff0126 0x210451b816d11f6 0xb4614e8d4e810b) (w 0x7640cc81a311be 0x16460180930122 0x134037804b009e 0x28dc483806b00da)) (q (w 0xd0604288db1082 0x6640ea81750bc5 0xd0417d88df05a2 0x210451b808511b6) (w 0x2a7447f80930122 0x2ebc4044085920e 0xbd417d88df1586 0x23ec48380850dc2))) (q (q (w 0x21654e88ff02da 0x240a0b6cc1f11f5 0x23fa042c08502e2 0x236a060ca9d0182) (w 0x30d2060c0c106e6 0x75633481719822 0x300c54e88ff11f6 0x1bc025804f00b2)) (q (w 0x214035806d009a 0x297c2b38c008683 0x7640d188df11d6 0x2143708841146e) (w 0x24c0488a9d11fe 0x12c02780591806 0x1ac036804d00de 0x15a46d088ee86e7)))) (q (q (q (w 0x297c2b383730943 0xdce54e88ff010a 0x133c4738e5911dd 0xbc4067850b0a36) (w 0x1c046f388eb0612 0x66441c87dd06f2 0xdcc2e681a311be 0x1b844208a3703b2)) (q (w 0x2a7447f80850682 0x16460180930122 0x134037804b009e 0x12821b9c06b00da) (w 0x283c1b987070ace 0x2a7447f86e11072 0x32444714085810a 0x23ac6a481c511b6))) (q (q (w 0x237c0cc8309010a 0x210451b81d90346 0xd0406089030dc2 0x24c0488a9d11fe) (w 0x12c02780591806 0x1ac036804d00de 0x2161528dc680b3 0xbf446d80cb1815)) (q (w 0x23fc02c82fb11be 0x38d469640c1953a 0x146c06588e7038b 0x236c46f80c111d6) (w 0x16425a82fd05f6 0x300a02cca9d11fe 0x664403890714de 0x4fc3f18adb0d7a)))))) (q (q (q (q (q (w 0x1a448188e304fa 0x12c0268a1b0fee 0x1bc036806b009e 0x202060c05911ae) (w 0x61a09fc11107c6 0x1a4057827d0366 0x61a1a0c3e707c6 0x17c45d9418784fa)) (q (w 0x2e0426188b5086a 0x2bc0d9818700d2 0xd0427841878682 0x11c59e80fb0192) (w 0xfea1b9c05911ae 0xdcc6d786e5097a 0x3841a0818709ba 0x3ec17c80c911be))) (q (q (w 0x3ad40238b3d11b6 0x235c27d851b11ce 0x2c421a0c2f500b2 0x23ac02c88d7008e) (w 0x3ad446d43fb8682 0x235c1fd88df05f2 0x156475843fb80b2 0x236c0658d07019a)) (q (w 0x1bc435388df05f2 0xd0447583fb11ce 0xd0617a805911ae 0x35140c4818d159d) (w 0x62408e418d8196 0x2ee408841899a8a 0x179c5648d170452 0x2a521fdc5b10376)))) (q (q (q (w 0x20e4507870506f2 0x166423f881a8943 0x2fe41ce88090026 0x239459344a9898e) (w 0x2a4a25ac54108fe 0x63446b436d86da 0x27a22abc29d00b2 0x24c04a86e10c72)) (q (w 0xc1c06e45ad8682 0x23dc2d88a408b9b 0x1acc58286610c56 0x20e44138a0f186a) (w 0x173447d86e11082 0x235c04980950376 0x37541bc834100b2 0x23ba2e6c399120e))) (q (q (w 0x15f42bb88eb099e 0xc5ec89031202 0x284c47d8aa70982 0x241c2e68c030b42) (w 0xe341cc8dd511c6 0x155c46d834106f2 0x1ac036806f0096 0x235a2e6c04d009e)) (q (w 0x101a2edc0591bae 0x8a407581b711a2 0x16446b82ed05d6 0x13742ad83728453) (w 0x3242d681871206 0x239c0238b3d1746 0x23ec11488eb0a36 0x235c18385cd0bb6))))) (q (q (q (q (w 0x304450418780b2 0x23ec09b8daf0ab2 0x375c02383e3027e 0x155c46d851b11ce) (w 0x1b6c02c88d7060e 0x332446840c18222 0xc1c0728ab31bce 0x16446b80c111d6)) (q (w 0x1a9c47540c1854e 0xb9c59e88e70a36 0x1b6c02c88d70182 0xd0437040c1830e) (w 0x61e18b83b6826f 0x1b82041c08300d1 0x752114c6691416 0xc5c6af41d58682))) (q (q (w 0x8f413e854e85cf 0x2cf4684815502a6 0x5b2175c047062e 0x237c1a0837f1426) (w 0x18641dc416d8182 0xdce2fb8283158a 0x209c1b986b311f5 0x1bdc31581371082)) (q (w 0x24c04a816d120e 0x23da0b6c05911ae 0x19a43318907113e 0x1acc61a862b0cc2) (w 0x20ec42087ab104e 0xd0404980950dc2 0xdce06088df0522 0x17dc1418a590989)))) (q (q (q (w 0x235c4ef837311f6 0xd1450d837100b2 0x2714483416d82da 0x27c68086610d0a) (w 0x7a40ba89f30c56 0xc50788db061e 0x237c41d883914b6 0x16446b82830182)) (q (w 0x16b447d85f7026e 0x16446b816d1206 0xb9e14182e682db 0x241a1b9c05911ae) (w 0x1ac433086691a6e 0x23ec3708841104e 0x2540b688e306e6 0x16620b6c3410126))) (q (q (w 0x1a440098c4b19ea 0x20245c783050506 0x13162fb84c916aa 0x1d1c420862d15a5) (w 0x1342f085b10dc2 0x1ac027804b012a 0xd04049806f00da 0x235c0b688f30be2)) (q (w 0xd040b8416d80b2 0x23ec0b6866102e3 0xdce55b816d86e6 0xde402c84ed11ad) (w 0x1814114890689bb 0x24c04a84dd11f6 0x300c1b988eb0682 0x134037804b009e)))))))) (q (q (q (q (q (q (w 0x239c378806b00da 0x1564519422982da 0x35e40018c3089bb 0x1fc448188e311b6) (w 0xef426e8a1b0fee 0x241c0ea88fb0506 0xc5c06088df0682 0x4a0eac05911ae)) (q (w 0x2264071854f8982 0x15fc51186050b36 0x300c1b988eb03aa 0x134037804b009e) (w 0x239c378806b00da 0x9e20eac22902da 0x1d1c47d8d1102ea 0x134330830b02e2))) (q (q (w 0x1b4035804f0096 0x235c18b81d500de 0x209c41d8a5b00b2 0x16d445842299082) (w 0x8a450a89028617 0x108c1eb830b0bc2 0x5b44738091012a 0x37c1f585f302d2)) (q (w 0xdcc475805911ae 0x4dc42087cd03aa 0x209c563884a8123 0x1b84332884111ee) (w 0x23ec3028171120e 0x7540b480910bda 0x24c04a837311d6 0x5b41a0805911ae)))) (q (q (q (w 0x283c57086ec8123 0x4de41d88391462 0x18e447b8ac71205 0x24c04a86b30c5a) (w 0xd043708841104e 0x1b2c52e854e8127 0x84434180910372 0x16446b85ed0506)) (q (w 0x241c1bc8a34812b 0x2544718d4d178e 0x66406088df0682 0x1b8441c879b0122) (w 0x25604988fb0682 0xf3c6ab813309ed 0x192c5cf864d0c52 0x2a3c36c86db055a))) (q (q (w 0x24c47d833f0676 0x283433080c1084a 0x2440cc80951806 0x1b4037804b0682) (w 0x4ce026804f00d6 0x18940ae8ccd09e1 0x2cb432586d70a82 0xd143fb835d13a2)) (q (w 0x109404988fb0266 0x2f140e480870116 0x300c50686610182 0xd040488199012a) (w 0x1ac036806f0096 0x1922099c04d009e 0x4cc481415d86be 0x4ce04988fb02ba))))) (q (q (q (q (w 0x236c51c812f1275 0xb6c5de828906ba 0x235c099837904be 0x20e43cd88df00b2) (w 0x109404988fb0dc2 0x300c50686610182 0xd040488199012a 0x1ac036806f0096)) (q (w 0x241a097c04d009e 0x238c6a68bc71642 0x300c5068661025e 0x66406088df012a) (w 0x1b8441c879b0122 0x1ac036806f0096 0x2561a0804d009e 0x33c2678a2311d5))) (q (q (w 0xb7c3df8907196e 0xd0447182911a9a 0x2440cc80c111be 0x1bc02587470b46) (w 0x134027806b00da 0x235c14183b8825f 0x28c4571834500b2 0x1d1c41d809311f6)) (q (w 0x1bc02586e1012a 0x134027806b00da 0x24c47d808f0682 0x236c1ac82228097) (w 0x12c1bc82db0512 0x1e6c09780c111be 0x23ec141883b1072 0xd0437080950126)))) (q (q (q (w 0x24402c88d70332 0x12c18c88fe8097 0x2cf2025c05911ae 0x307c4c0404d81b6) (w 0x1662638a1a809f 0x454086844900d1 0x2b6a035c20f040e 0xc5c175823d04fa)) (q (w 0x2e0c36f85c90bfa 0x142c2b3856911a6 0x22cc538880d0ec2 0x17445d84cf0a36) (w 0xdc01a80390dbe 0x232a02ec4fb0b92 0x17602e806d953a 0x16c469406f8dc6))) (q (q (w 0x359c381408f8af2 0x132453a89d910be 0x234c01c851b1166 0x231c03788cb0af2) (w 0x2f8c4514091811e 0x21046838047114e 0x13242098a7113b2 0x13ec2e480370072)) (q (w 0x231c03788cb00ba 0x19cc4618e15011e 0x136c2bc88d30122 0x232c28d88b30a96) (w 0x34467406f80de 0xe4538406f80de 0x1324361408f806e 0x18e422c88c70d0a)))))) (q (q (q (q (q (w 0x331c46740918c56 0x229a048c62b0122 0xd1415982871962 0x1b8417a86ed0f7e) (w 0x24463188cf1462 0x159c2b488d30b42 0x27643b088410a16 0x22cc0478807101a)) (q (w 0x17401a80390a36 0x17603788bb099e 0x1b2037c56911a5 0x3184370405d80ba) (w 0x1b601b80390cd2 0x23e01b80391cfd 0x27643cd8dbb1635 0x22aa048c8411072))) (q (q (w 0x342a049c2fb17fe 0x20aa04ac0370072 0x4c6ea8de704a6 0x12b42be805d116e) (w 0x17445b81691802 0x4be1868ab48183 0x1fdc4538a931145 0x22bc37082f905f6)) (q (w 0xd43d088411b0a 0x287a099c8ab006e 0xbec45388a306b2 0x22bc37082f505f2) (w 0x2543d088411b0a 0x3044558037006a 0x361474988ae812b 0x203c17c87a3114e)))) (q (q (q (w 0x254463808f00da 0xdc01a80c11156 0x38340ff858c80db 0x2a02047c359053e) (w 0x203c3d182e306f2 0x17445b8037006a 0x1c4204ac06d11a6 0x1984060cd690c32)) (q (w 0x25459285d51186 0x229c04788af0522 0x234c01b803905f2 0x231c02e88b700da) (w 0xd4048409585ea 0x22ac04a86e1006e 0x234c02e88b71a36 0x33242c6409180da))) (q (q (w 0x30634280c0812b 0x25607280951585 0x314c52d83d71191 0xdb44678b1b100e) (w 0x25445582f9114e 0x30446185a90b92 0x229a04ac05d116e 0xbec17e88ab14f6)) (q (w 0x17445b80951146 0x2b0c753858c812b 0xb7c148838a82bb 0x9bc3c287b905c2) (w 0x1e8c0ec81d7043a 0xd458d880f0e62 0x1cc01b803300e2 0xa4404788ae80e3))))) (q (q (q (q (w 0xd43a582df114e 0x22ac02e88b7006e 0x1c4451831701a2 0x16a404a815d1156) (w 0x24435480c11186 0xdc01c806d11a6 0x2a74465805d116e 0x17c420280de80bb)) (q (w 0x17c425f89c280db 0x2bec2984071880a 0x17c418389fb0f7a 0x146c45b4073880a) (w 0x2a7446580e5011f 0x31a458f87728123 0x229c17e828b0302 0x2b1c46185a31906))) (q (q (w 0x232c2ad8d51115e 0xfc5b34095953a 0x228c2ad805d117e 0x2f3446240c1812a) (w 0x1e74068ca5b0f7e 0xdc01a82f905be 0x5762d18a9d1196 0x1be2068c5a301a1)) (q (w 0x5b62ad847d1436 0x5a4697806f0a15 0xe42788081099a 0x6ec54e88cb006a) (w 0x1f7c0b6805d117e 0x230c0ae88ab01a2 0x228c00688bb158e 0x304453828b012a)))) (q (q (q (w 0x18ac2ad8d51115e 0x1dda006c55b0dea 0x232c01b803305fa 0x22640094035953a) (w 0x51c2bf8e4500df 0x25626c805d117e 0x1bac0eb85bf0845 0x15045188a370f9a)) (q (w 0x1b84278883b1082 0xe447c809318ea 0x3446780370066 0x24e26c8a9d1196) (w 0x108c63587cd0265 0x13c41eb8d0d18ea 0x12bc26380930b22 0x232c01980391cae))) (q (w 0x25446984d9153a 0x129c2f688a3144e 0xe602e88bf1166 0x17445f857d1c89) (w 0xe4009409389b2 0x398126 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,229256563482677),(2,1878070871990951989),(5,15089733908562725355524),(6,2072583),(7,109417084915129651878133802),(8,7748194932568920649095976520384518),(9,13825851550),(10,132504641650857),(11,3992006271094770016178314993566865554625576964),(12,981874339568910491),(13,981891931754954907),(15,566250962322759596926608412179355490615302),(16,14647174186978827886626),(17,17717329929),(21,14094924830806597451855),(22,17114710207),(23,459394102711345189),(24,104576178997238185388007450),(26,29139809894407),(28,8892393611250986369031),(29,93696437038120666986373161),(30,8892375605649576878231),(31,130307631521961),(32,419248481291501684398401637844056799313924),(34,1513254010252525640),(36,9150157052351189786665),(37,17),(38,905330189072089247),(39,139102851563610),(43,15089778950057228369924),(44,139104395862205),(45,69827377897575),(46,843783),(47,2089119),(48,855786745685754026),(49,9335124487216131694765),(52,13691617436),(53,8670884048183659585691),(54,127008023060649),(55,1148550411030479006),(56,1040453574143320233),(57,1040449724912951465),(58,128658363621485),(60,17114734827),(61,14942214005766452543494),(62,13423255720),(63,14020606462196490149980),(64,14765555891),(65,7527145383217088184475),(66,102816686727334),(70,188185324230183448801647394820),(71,117655864942599),(72,100615447977991),(75,13423149193),(76,140203840168104),(77,208922041360492),(78,13020446739),(79,128651250049133),(81,151738174898197),(86,129660319644891343849947155),(87,106663500767381),(88,102265185853589),(89,106663500800151),(90,116011497177239),(91,1490718417781882920),(94,1482902),(95,151736094523413),(97,13020446869),(98,14698569890),(99,918833840457490568),(102,14094344349),(106,421967250557172199599835668075929242042372),(107,1252047977422446610),(108,1252047979033116695),(109,106663500832919),(110,8892371076209278599337),(111,1044962121572991145),(115,968380583385489559),(116,968380584794800279),(118,963870386755453079),(119,855784546461073557),(120,16175046833),(121,1711436583984865309),(123,873799493652496520),(127,65798368007487139863547262943834980356),(132,10404224894390134603803),(133,589329584920792353124570816670),(135,132506923622569),(136,13020618931),(138,873801142920011931),(140,986394983572717723),(141,138554169589859),(142,1728674),(151,118209782292643),(155,13909637734938796998764),(156,1076482370625314973),(157,112162334195881),(159,120959769436339),(163,140203907670175),(165,129660762420795607546544150),(167,112162803884188),(168,122608030015637),(173,1049442079619752101),(178,130869835760325128897200163),(179,1148550411970011312),(180,14160961622),(183,1878141240735129653),(185,9150665994297548857451),(187,124825538942345436901744675),(190,1080933733517140009),(194,14499375053308271304738),(195,12752224425),(196,116010624893097),(198,12148162729),(199,72846562137745039782396073),(200,11476992165),(201,98967322140834),(202,103915929772194),(203,98967590600869),(213,10846928735012546469922),(214,10847144907794660253730),(215,10847144912193109418018),(216,1914091971288031279),(222,71032915225967506482290846),(225,819750800968704162),(226,905324142563573908),(227,4665513812750333788452296886345887),(228,1035927981531652258),(238,1040444775902650537),(240,9298122853297181941851),(241,132503903371439),(242,8560329699376321839267),(255,846779546632339631),(256,1085497267535339696),(257,14430052533),(260,1135017065582633047),(261,1058459173606678686),(264,8892389116999288594608),(265,1085498915863093407),(269,17114685655),(273,12617949360),(280,968389380887879830),(285,927853685975154846),(286,1818796),(287,1958095),(290,1342104577746755623),(294,1612345298024710191),(295,210015244501039),(296,13135135721761327120452),(298,113262516904094),(306,115463336817676664797782057),(308,38387564232380471254048809),(310,1369121227842879528),(311,1369155862660497452),(312,1369155862660481064),(313,855786745887056045),(314,1062952328142102692),(316,8892371076208338976932),(319,113262516986030),(322,1080978823360118984),(333,1338782651207984607975840436764676),(336,8560329699924802691240),(337,563009331613106212),(340,140203772371034),(342,13020651699),(343,1080956278068961333),(357,102816619552937),(358,7158183478496469598370),(360,140200014946470),(361,1076489519061647518),(370,6752323574330410852500),(371,132504641413286),(372,70126220951342273325949111),(373,117661234544809),(386,132506990485673),(393,1148557005751206058),(397,7018411948854286449054533474811925),(400,948299853193923863182257569851),(405,6369414459848786694579663816376346),(407,1144028117624897718),(408,1603410125640269892),(409,1085498367919497424),(410,579410344733476632120747851828),(411,14094344285),(412,918838790138970266),(419,5111761496325482318194077258440756),(432,38387453497865138430500917),(433,963872586918969395),(434,1058450378587398298),(435,8781690619463602692265),(437,12148080797),(442,2089303612203088261587729672962052),(445,28683162828666156985474082927229408600369316020228),(448,1720444883556589615),(452,193137688850243785514731831302),(464,7600905337914900496554),(466,1058467421688979645),(467,1148536116305420462),(469,1148531167496429742),(480,229253677752355),(485,229256563843149),(486,131407411994782),(488,999917328870686882),(493,65305546098163960627262069445190795268),(495,1837510434241421378),(496,13208364211565834461225),(500,112163609419970),(502,17115291237433247915540746219387142148),(507,886463599383047497444481114147),(508,56831109137904124992277285376623132694),(509,589330491614994917466362462377),(515,8191322743263917785246),(516,69823804956935886315487427),(519,963883583378350274),(520,1035941177416278210),(523,4464607518428148195369),(532,118210520432791),(533,103366375415956),(534,2089198),(537,2089195),(540,1104010762571534303660703532665869193321693188),(551,581901641235950890175106957470),(555,138554169557101),(556,15704498285),(561,208915598319661),(567,968380585264734377),(568,17114292398),(570,122059884953756),(576,1860040527677186101),(579,13578415989046484197455),(581,13577312606038266601520),(582,122608164405407),(584,17114734779),(585,52178243255090629814032643203130474515),(590,14765662415),(591,17114685671),(592,13909930498604342960238),(593,1058450378654703779),(594,8707921668563799457955),(596,9408924957814828761264),(598,118211594346655),(602,4888607946849123287987092768407612),(605,1148536116573970606),(610,140203907424425),(613,12080996517),(622,1974477),(623,1040442027123564713),(626,14430134434),(627,8228211728362002112648),(628,4464621033075925188664),(629,8781708641010212880551),(630,16174792873),(643,124826276740063985788190775),(644,93694961127440391994794022),(650,8671010164369006289062),(652,128108608643287),(654,1135007720539127894),(656,89462576903015238763577379),(660,112163206635689),(667,33852800861986789043453958),(671,9298239994716450775126),(681,999917328266600627),(682,8670771448846790983843),(689,70126220951342273326072006),(690,1085498367919390893),(695,5030334710891531416292169246457872),(697,235235811468354868127023104006),(700,2089179),(705,17114259633),(706,131405465510039),(709,140203907539151),(710,140202699579566),(725,1878057675569782834),(733,14021128846211247677481),(734,990907379763028130),(741,132507057873117),(747,3984938117768413618217),(750,14967038126),(753,12282405028),(759,1085497266528575663),(761,127558852731075),(762,37782326334113491792052260),(764,1711436585461260333),(770,1148549860804935880),(771,8671010164369006280891),(772,486442641329258546),(773,90069069184355891866329122),(778,7343049350197241128486661276581930),(779,120960709165215),(780,17114448063),(781,12617908393),(782,132503769145519),(783,7221122197631046786033854966964372),(787,124258908389563),(792,13577312605488443662409),(800,115463853326510728799469599),(807,14093884491596093415511),(808,139104127639708),(810,1139543212849496237),(811,138554573168874),(812,71939757254703061325463727),(821,37782916783066031587999818),(822,1612350795918270511),(826,1612347497383321641),(836,132507192090782),(838,4686017992405652463672),(845,108208232936534519982293062),(851,118211594346665),(855,1486237360290619461),(861,115463631965613179963539496),(867,9298240003517442941000),(874,237501088940082),(882,62266468936226378519658632),(894,69521425950599287018160322),(900,14093884491595489140783),(907,7600914342914796363934),(908,14351864145614343290884),(909,563016481458847800),(910,14499438098204019703812),(911,1769969080590188548),(912,14647012050793696116740),(913,9372081028507380973679),(914,14942159955973048942596),(915,14794631044877875544068),(916,15089787958356128956422),(917,995364245246713912),(918,563010433741979690),(921,1711436585461702748),(923,900812292571717672),(924,14315015698961427202052),(925,188181697009966716149051817988),(926,14610163604140780027908),(927,14794640053176776130566),(928,14942204997467551956996),(929,128149162370373057381564435),(930,14351918195407746891782),(931,579387977797812130688010534940),(932,14610172612439680614406),(933,1396215943801511943),(934,233103042428978),(935,6247170341737602923058332694609924),(936,231453774987314),(937,235302065684530),(938,3252501),(939,115462211395732),(940,3252503),(941,3186971),(942,3219739),(945,3514715),(946,309514631529470910843974991898),(948,963883583579685063),(949,1541591888941272553707278082113540),(951,3252519),(956,8855491117548680634458),(957,3186987),(958,3219755),(961,2662699),(964,14429937847),(966,3350833),(967,3383643),(969,14056927950305380589641),(970,3449141),(972,3547445),(973,3383607),(975,3449143),(980,3383611),(981,3416379),(983,3416411),(985,3219773),(986,1612398075589779559),(988,3187007),(989,71032730672951778725888163),(991,229254751731762),(992,3219781),(993,3252549),(995,3187015),(996,1085496718383702214),(997,3252551),(998,3481929),(999,3187019),(1000,3219787),(1001,172879228499638258845803380607088704225286),(1005,231452701007907),(1006,3383639),(1008,3219805),(1009,1878069771674017845),(1011,1720444882751512638),(1012,124829523920987902091657271),(1013,4686036005156035461182),(1015,99517749035156),(1016,13691756725),(1018,1144036915530088623),(1019,13691756731),(1020,824258248886730900),(1022,544994935116857380),(1023,3449189),(1024,3481957),(1026,178125917454405),(1028,17114587310),(1029,17114734767),(1032,3383659),(1033,3416427),(1035,3481963),(1037,9408924974858400030896),(1043,3481969),(1044,1612349146651091011),(1045,12752183472),(1046,9298122893429356421191),(1047,103366643867802),(1048,1067457577842262189),(1049,14094393464882962882622),(1050,140203706212542),(1051,1603340847884378153),(1054,127008492937417),(1055,1071985919098699949),(1058,76171182144862937689948357),(1059,11363757331797856657449),(1062,76171182144862937689981130),(1066,7646782895129759473395760938139652),(1067,3137905),(1068,933443363427690749586840150057),(1072,4464382312605236477972),(1073,140203705983159),(1074,14094409885),(1075,8818602140153620652183),(1076,112162870960277),(1077,195717969240100),(1079,1720444883825385534),(1081,1720444883556819023),(1083,1720444882751307807),(1084,1085495067438194864),(1085,11437526295343385714710),(1086,14093884491596361850967),(1088,911215751445781187544700256296),(1092,2089175),(1093,140203907604664),(1094,112162736890010),(1096,130306893562061),(1098,1062978720179380399),(1102,4612100382032457539620),(1104,855787295642853545),(1106,122609372487854),(1110,127008492937411),(1114,112713432350856),(1116,108208232837426736717086790),(1118,1720444882952609847),(1120,72543592795062385859616858),(1122,195720318378052),(1126,12752126009),(1130,13355951675504417628234),(1132,1603343596931948585),(1134,544992185264046130),(1136,112162334146709),(1140,1342130966160039973),(1142,131956160954568),(1144,129208120172722),(1146,1612349146651091017),(1148,14899929286),(1150,1878059875398467634),(1154,1085496718383702182),(1156,1062978719843958895),(1235,855784545857093782),(1236,999917328870785198),(1238,8671010170416655884454),(1239,118211594469559),(1240,118209782235295),(1241,110513200898198),(1242,11585118262331840045098),(1243,8523323608043005337778),(1244,4612172457769242632233),(1245,105015709786248),(1246,14462598659850004201478),(1248,2089281327771555914135819929124868),(1249,1040453574143393993),(1250,1720444884026351671),(1251,1860107605537210418),(1252,4464575970687882510377),(1253,15121510078609214046209153087049875460),(1254,1612350796187099174),(1255,14499483139698522718212),(1257,129208120131762),(1258,93695551328666912121307177),(1259,7379517383580169338937),(1260,3481959),(1261,12282134664),(1262,3088741),(1264,130305752391836),(1265,8560329705973794463902),(1266,8781695141208057520291),(1267,1630371791967707210),(1269,1630365194897940522),(1270,1071985917487964323),(1271,14899929238),(1272,12550856854),(1273,195720318345252),(1274,3383655),(1275,1085471971921567797),(1276,139101912678584),(1278,4685981958111276711986),(1279,103366375415972),(1281,195719982514212),(1282,55012766377003427652223028),(1283,13208440770560141156425),(1284,52178243255080958149180773441946755098),(1286,544996034964029478),(1287,3383679),(1288,3137913),(1289,4686017992406457630776),(1291,2924853),(1292,4464364296557258113044),(1293,16980213949),(1294,11585325479042191155250),(1295,132503769120937),(1296,1080967277011337381),(1297,17114521750),(1298,104465887043734),(1299,132507192058014),(1300,34156102471260893316792361),(1301,4685981961960171487302),(1302,210021687222334),(1303,8032611661429480801512135193804826),(1304,3416445),(1305,16175038669),(1307,3481897),(1309,8707921675710759395486),(1310,17114685623),(1311,102816686727318),(1313,1720444884227907663),(1314,1603350194404778020),(1315,210015244378174),(1316,71939794188730202393526444),(1317,27649843256),(1318,25703686200),(1319,752757008528485587979675664392),(1320,3449209),(1321,130305551278274),(1322,1040453574143320214),(1323,38387453335714659312222246),(1324,139104396091548),(1325,3416421),(1326,112162736832671),(1327,572023680512278584),(1328,3416373),(1330,210015244394575),(1332,113262516822174),(1334,8781695141208057634985),(1336,196819494158374),(1337,1085498367852478669),(1338,196819964190790),(1339,1612358493171146822),(1340,72542559786405306744365224),(1342,15906603213),(1343,14429184071),(1344,17114521790),(1345,112162468438180),(1346,7870456373679777930733653311225860),(1347,544992184458739750),(1348,11363446581224343371796),(1349,208915598811228),(1350,23892639749),(1351,71939794188723605458084010),(1353,132503769096361),(1355,208915598811196),(1356,114856808354486429422420020),(1357,13208364211565834723401),(1358,249),(1359,983045),(1360,4686036004055584063548),(1361,106664910143639),(1363,27918278712),(1364,1085489020191309999),(1365,69292297416595456813086117321003950130),(1366,8523224525002509672598),(1367,7748648061243099940566988172492855),(1368,4612231004014105788445),(1372,572019282264277054),(1373,1085495067438153904),(1374,132505916858575),(1375,1324112719359836199),(1376,11342626952),(1377,17114579127),(1379,2072811),(1380,127006143865001),(1381,11342626964),(1382,12282380447),(1384,38388006954229444257472567),(1386,963880283903303738),(1388,563012082405703748),(1389,140200082071728),(1390,13135216819544397938756),(1391,208915598762076),(1393,208915598762044),(1394,855784545857093791),(1396,14351958748145626693636),(1397,1603350193397932105),(1398,1612358492768493606),(1399,15385070979222629425188),(1400,7010555451371156258910),(1401,14094924879186719760487),(1402,486442641329111076),(1404,195720250826797),(1406,1071983718196240547),(1407,1720444884228071518),(1408,14899871837),(1410,1720444884228071486),(1411,13135072687854855823401),(1412,227055728476210),(1413,1612349146650828835),(1414,117661368910023),(1415,1148547663124029642),(1416,14429905032),(1417,3449191),(1418,3137895),(1419,13208364209366475661353),(1420,563012083211010128),(1422,1603340847884443689),(1425,855787295844262058),(1427,4686036005154961473596),(1429,563016481123303480),(1430,563016480049299512),(1431,1085498366040080493),(1432,1657393389933281360),(1433,1486240109874995269),(1434,4686036005156035477596),(1435,12349513864),(1437,1802335),(1438,13490266262),(1439,1724940787072729168),(1441,1071985919434211494),(1442,11363464597822077575204),(1443,8855491124149307170868),(1444,32644797429120939409686569),(1445,15705358435),(1446,13020602547),(1448,102266795630643),(1451,140203907309743),(1453,16980353196),(1454,544968543952085028),(1455,38387564232380472663433271),(1456,1720444882482815007),(1457,16980517053),(1458,108207716346633456886612006),(1460,13208377722364716834889),(1461,11585127268431583174682),(1462,8523251547150365376681),(1463,13135541006139197554724),(1464,4612194985665668710460),(1465,4612194985665668546608),(1466,8855256909476933795897),(1467,1085498367650898096),(1468,126455917600820),(1469,210021687222382),(1470,1603350194001715241),(1471,1720444883825385566),(1472,14899847369),(1473,16175055049),(1474,1071984270166999111),(1477,210021485895742),(1478,11437233557518980358191),(1479,132507124703401),(1480,13577312605488510738501),(1482,1711436585461702716),(1483,17114259630),(1484,11363757365882650009629),(1485,11437481256048577101871),(1487,132507057873052),(1488,132506051117261),(1489,110513268007060),(1491,13577312605488510902349),(1492,4612172440176251281444),(1493,1085497268139319472),(1495,132503500677295),(1496,8523251548799699968169),(1498,139104395960504),(1499,810740300024061992),(1502,8892402629444485013660),(1503,195719647174733),(1505,101167217918109),(1506,1071985916682657955),(1507,11437260581316170539046),(1508,819754099503210553),(1511,3858156880637391879129872562009310750438457350),(1512,229255087276082),(1513,4685914397519326462002),(1514,3456766605433942619774236396823993001365864454),(1515,104575551794423932041486355),(1516,1878054926186668085),(1517,4686017964915714072617),(1519,2072764),(1520,139104864895082),(1521,206716306628649),(1522,21103076649220553042591711637287256068),(1523,140200082014383),(1524,1148554258247311480),(1525,11437553315291949621270),(1526,9150395774467387613225),(1527,881445951957044213214049804316),(1528,15121652085187000624538223610226065412),(1529,13208440772759499759657),(1530,1720444884227596335),(1531,9371999958213174616116),(1532,140203907285167),(1533,17114734775),(1534,1878059874593038386),(1535,122060220809399),(1538,1720444882952609823),(1539,2515296122368746694291070814126084),(1540,14647124667723489001476),(1542,11363739317399145783337),(1543,14093884491596361588791),(1545,9372026955617991974970),(1546,1144016572014116915),(1547,1603340845535633449),(1548,14094393464882962882654),(1549,1720444884227678255),(1550,1603343596663513133),(1551,2072817),(1553,10920972421984172711972),(1554,136355146301539),(1559,14094270612),(1564,9372026982009962094644),(1565,8855473082259450224692),(1566,128654940856372),(1567,544968544220520489),(1568,9150639029325103300719),(1569,1085497268139327661),(1570,14462675240287337824262),(1571,9408695262688423854257),(1572,1135039063399309484),(1574,28110846062271158846357508),(1575,1270064574820999191),(1577,14430011573),(1579,4464621033075992297528),(1580,208915598368813),(1581,1603350193733214249),(1582,118479416146543790858043398),(1583,6369374852115496924540640952549399),(1585,2072798),(1586,52178243255081865064906414398525161498),(1587,11363613216609780801565),(1588,1333096279584350215),(1589,8781690634857772146863),(1590,104465887043750),(1591,12765570287405265166362),(1592,104575551798932480008347677),(1596,11954053169645426876482),(1597,1711436585461309493),(1598,37782326334113491792052244),(1599,14462675234789779685392),(1600,13577366650333440614441),(1601,2072757),(1602,900818889641484340),(1603,114857103286218826661691484),(1604,70729171052474814881349786),(1605,231454446207044),(1606,1062978719843958959),(1607,14765711556),(1608,563016477834649641),(1610,1630365194897940554),(1611,13624737989),(1612,120960373579976),(1614,1704029),(1615,104466222612529),(1616,4612172441275964235818),(1618,9298199466722817179734),(1619,16980353213),(1620,14765629641),(1621,14094467244),(1622,15385413319322950934635),(1623,140203773485214),(1626,4612172461069388365874),(1628,17114521779),(1629,1751954682080706564),(1630,544994935116832809),(1631,1085495067035598984),(1632,9372026955621683495024),(1633,115463853326510728799469615),(1634,102266259726501),(1635,2072812),(1637,945856013819046017100032434303),(1640,1720444884026613847),(1641,1053941276435390516),(1642,1076481271180787888),(1643,544997684500004920),(1644,23891640325),(1645,16175038665),(1646,1071984270166909123),(1648,1085497268139327657),(1649,8707921672961711882405),(1650,17114652847),(1651,17114579103),(1652,8671014676765800259753),(1653,127008827957397),(1654,132506051117257),(1658,15906611389),(1660,16175055055),(1662,1062978718233223331),(1663,63473212942080005790860637184259653638),(1664,1085498367919587497),(1665,14905212431228647825442),(1666,107605761446326966176481300),(1667,14765670581),(1668,963871487542149256),(1670,124808261599429),(1671,115463336817676664395079716),(1672,195721459228708),(1674,932356736383549611),(1675,1040435979809603753),(1676,1720444884227645487),(1678,1040432131384615062),(1679,126457461932231),(1680,70124486750212318741995656),(1681,119857237680279),(1682,94569275646117),(1683,13208440770560141221967),(1684,1085496718316462281),(1685,1720571878760570927),(1686,103366375415986),(1688,195720317820963),(1689,11437233557519181594646),(1690,120960373563587),(1691,17114710203),(1692,120960708943993),(1693,14765711541),(1694,8781713157805590405283),(1695,10920747242002669969446),(1696,1711436585125765173),(1697,38094646352575030115476774174121510233378448785412),(1699,878304192523108507),(1701,12618253041643951898694),(1702,11437553315291949621286),(1706,1044948926493917320),(1707,112161730027669),(1708,8523364145386782736542),(1710,131405465313438),(1712,574474002033287802400930152614),(1715,1704031),(1717,126035128889809657284673589),(1718,842274297670394025),(1719,122060220809375),(1720,195720318345284),(1721,14765555733),(1722,126035128862757817111592964),(1723,102265051635863),(1724,102266796671027),(1725,4605276765550311644441555680910001317462802438),(1726,115465033918148490453106719),(1727,1004412131129745566),(1728,855784546461147305),(1729,9372081028507381432372),(1730,11437553315291882373142),(1731,1873567271356948535),(1732,1139543212849725672),(1733,14764515349),(1734,1148531167496405044),(1736,7221300456459099292929804736995364),(1737,963869284424556596),(1738,88255385108873683681992741),(1739,963880283500650548),(1740,8634112153374935605300),(1742,12282355881),(1743,210021687746687),(1745,11585118260682169860122),(1746,119860459299015),(1747,9372081032906099441784),(1748,199567937781810),(1749,68726657818669),(1750,210563859537958),(1751,1810604),(1752,1085498367919579305),(1753,140202632421583),(1754,120959433384009),(1755,115463853326546462927396895),(1756,131956295188680),(1758,6863008549512208138260),(1759,77076621914775524683792534),(1760,70126220951325229083672742),(1761,107605761603952953134563373),(1762,269893900405549592242462785540),(1764,1148550411634589886),(1765,1076489519061254295),(1770,13825990839),(1772,574474002033256276653447127206),(1773,9372081028507381481530),(1774,1040432131183288470),(1775,8781690634858913095846),(1776,140203706007726),(1777,112162938224821),(1778,855784546259771542),(1780,9372081028507381448758),(1781,4612172441275964235802),(1782,1697919189106729001),(1783,14094370921041806483550),(1784,1040453574143393966),(1785,6936804533563641110676),(1787,968387181864665239),(1791,1679557),(1792,1135019818724311220),(1793,117659959255191),(1794,842270998262964375),(1796,138554573168797),(1797,28110846084789156983209988),(1798,17114579131),(1799,9372081028507381710934),(1800,13135162773048992120900),(1801,13356212885382383886439),(1803,1080992568865448047),(1804,8818115693111492984892),(1805,13154746516),(1806,12617949362),(1808,112162938249400),(1809,139104060408012),(1810,1612349146919657510),(1811,584364524697841972512619298978),(1812,8855274894738653503546),(1813,76775940211555689762717816),(1815,138554573144173),(1816,1044962122311262411),(1817,1144031961552986185),(1819,1135024767264325753),(1820,8523251547150365376687),(1821,1711499815500619836),(1822,13490430133),(1823,9298212981914779746415),(1824,1135006073419169829),(1825,9371765743541136859193),(1826,1040453574143393999),(1829,8892402629447102455981),(1830,777501304935034428973220593690),(1831,76171181910645516604006524),(1833,13135135722857952739382),(1834,9297996782744386895935),(1837,8671010170415783207082),(1838,1117010368755318838),(1839,8781713157804248031390),(1840,1071985917353828522),(1841,563012083210911804),(1842,1144024264971591767),(1845,1116992771199557683),(1847,1148550411903025342),(1849,8781690621113876734121),(1850,918838790139035818),(1852,76168968220261088685293666),(1854,886420080894709274208111444020),(1856,9298194943330571042877),(1857,103366442524836),(1858,1035945575462150246),(1860,195724143591492),(1861,8855491066420986871864),(1862,69823804956933137469309123),(1863,8523323606392395554974),(1864,9298239979326844829757),(1865,1532085),(1866,122060556329161),(1868,13209003790334295916614),(1870,1860045475479511093),(1872,7896026217644036898873),(1874,819750801170038951),(1876,140202632241335),(1877,1630372891680661578),(1878,114854815871939288167710774),(1879,963877534856102039),(1880,7527100343922078220436),(1881,8560329682881969725576),(1882,13490364585),(1883,108208011521562439939194918),(1884,120960038019220),(1888,120956212158550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136401c85811add 0x22cc54e88cb011e 0xd60c080348073 0x22aa01cc039118d) (w 0x2a7446582f90d4e 0x2b243a5409389b2 0x20e4001879b115e 0x24c04ac6e11076)) (q (w 0x17445f80351146 0x2a74465800d119e 0xbf404988a2806b 0x341a049ca9d1196) (w 0x136401a88a70e56 0x2a74465800d119e 0x2cdc75880968183 0x229c06685590196))) (q (q (w 0x30417a84d9006a 0xd44538d070072 0x2a74465808f09b2 0xfc03e40359166) (w 0xd601a805d117e 0x1e6c3a5809113e1 0x324437088af1072 0x232c00688cf05fa)) (q (w 0x25445f4039953a 0x232c00688cf00ba 0x24c047407d953a 0x23e54e88cb00fa) (w 0x229c04780391145 0x232a01ac8b3006a 0x166a01cca9d0dc2 0x3ad4453408f891a)))) (q (q (q (w 0x341a03ec03500fa 0x28c400688cf0136 0x228c63488a71076 0xe44208a3700fa) (w 0x17ac3418b768123 0x22fc04f8639118e 0x233c54e88cb00ba 0x1fba006c035001a)) (q (w 0x3404886db0196 0x75c0ec817504ce 0xdc0198c69114e 0x228c01c8841146e) (w 0xa740e2400d80fa 0x3ad445182fb1156 0x232c00680350196 0x35840774033953a))) (q (q (w 0x2e8c26f81bb19d6 0x228c45585f1167a 0xcc45382fd05f2 0x2a74465805d117e) (w 0x3600682f5006a 0x13242cd8aa90bb9 0xef412a83b68067 0x32c3ab403580be)) (q (w 0x3aba01bcb4d0db6 0xd201cccb900be 0x10b407a823f0592 0xd65a683110072) (w 0xeda01cc88b1705 0xc44404839b1c7a 0x130c3f88e1c80bb 0xdc02e807d8b36))))) (q (q (q (q (w 0x30bc07680b480bb 0x2f41b481551d5e 0xdc10180cb1c3a 0x387203ec03700fa) (w 0x48c6274091806e 0x182a049c327065a 0x1efc5b5832d0432 0x1ec05380a50f02)) (q (w 0x330c320849717aa 0x271445e837f17d6 0x12c00687ab0522 0x1be2c5806e812b) (w 0x336a04dc0e301e9 0x26b416940338066 0x2967358958813f 0x2d66d788e109e5))) (q (q (w 0xa6a03ac0751655 0x12ac2c740c1801a 0x3b602589c081a3 0x273a077c04b0e71) (w 0x12c39e41238096 0x15e02580568267 0x1c9a0aec04b0e81 0x12c03d416d8096)) (q (w 0x12c39f407b801a 0x12c3944171801a 0x343a241c5801a 0x12c3a441d58096) (w 0x12c4de41d7801a 0x3438c41d9801a 0x8a600687208407 0x94e006804b17e1)))) (q (q (q (w 0x2a12ac00d0e39 0x34392400b801a 0xa6e0258c4c84bf 0xb26025800d17c9) (w 0xb4e006804b18b9 0xdd2170c00d0e3d 0x12c63f430b8096 0xc9e0068c448633)) (q (w 0x2f3a1a0c00d1811 0x35ea1b6c00d0096 0x37121b9c00d0096 0x3407f43758096) (w 0x3442a40ff8096 0x3465d43cf8096 0x3402589ca8827 0x12c0068cfe884b))) (q (q (w 0x12c00685728893 0x125e0068536891b 0x301a046c04b0119 0x12c39d44a78096) (w 0x14c60068ae8897f 0x1daa06ac04b01a9 0x12c02045378096 0x12c0068d748083)) (q (w 0x12c00680168a9f 0x3402583ec802f 0x155e025874e87db 0x15ce006804b0fa5) (w 0x163e025800d1a85 0xe26006804b0711 0xf6a00fc00d003d 0xdea1edc04b001a)))))) (q (q (q (q (q (w 0x421bdc00d0096 0x2a12008c00d0096 0x12c70545ad8096 0x3402584388b7f) (w 0x12e025856e801b 0x251a21cc20301dd 0x15be5e4891d17da 0x15522e6c0a51611)) (q (w 0x5cc4ca4555841e 0x268c506899082e7 0x17a622c86ea8bb7 0x265449782f91285) (w 0x182e096829a8bfb 0x2a740b946498442 0x14442068db882e7 0x249c6a0894c8ce7))) (q (q (w 0x1a465fa86ac8d1f 0x1a9e14f829d1ca9 0xeaa35eca111389 0x1d5409943a98752) (w 0x4740da81e48757 0x1b7e3e881d883cb 0x3a320c4c6db0311 0xc546f946e38b66)) (q (w 0x1bc614e8d2c862b 0x110a37bc7cf01dd 0x55c6bf46f98dbe 0x104400e81c88e33) (w 0x6aa044c089010e 0x1820e4c1d70ede 0x2e3425f4061853e 0x1c766d687048823)))) (q (q (q (w 0x1baa38fc66f03b1 0x129471347218c16 0x12960338281040e 0x13042638a5d0025) (w 0x24144be47258d92 0x2984322801e8e4f 0xa2417b82bf1692 0x19c413442f78302)) (q (w 0x211c50b8b7c84d3 0x1cbe1868ba28e53 0x10d61f384b70869 0x8be0f5822f03d9) (w 0x8bc0d98aa301ed 0x10d40348d5507c6 0x26ca07bc047061a 0x60450c443581c2))) (q (q (w 0x4cc1a087be896f 0x1b844ee85c68e63 0xc3455182ee8e73 0x1cf618b8ba28e77) (w 0x12da279c6d709e5 0x2c1ef44b785fa 0x1b44146828f0b8a 0x8e453e80688017)) (q (w 0x37621efc55b026a 0xc1c36bc4df0376 0x1cf6064873c8e7f 0x3523a0c3111d05) (w 0x20ec41c85ab0f36 0x16ae101876681ab 0x348a3a2c54301dd 0x1df40ec41318262))))) (q (q (q (q (w 0x96612c8ea48e93 0x67e338819f14ad 0xcf22aac1b30aa9 0x7cc21c474b822a) (w 0xa5c3a7c43f0876 0x2044584860d0c1e 0x1d861a782c88eaf 0x20ba3b5c75d03b1)) (q (w 0x109406040fd81fa 0x1dd607080f88183 0x5a3b4ce310ed1 0x66c04a401790d6) (w 0x1e6c507883b1a9a 0xa0c30d47779072 0x195632a8b5a8f43 0x131c2608dd51bc5))) (q (q (w 0x4bc27247a38602 0x1ef603d878a8f4f 0x4c1d78cf51035 0x15221cec39b073a) (w 0x24aa1d7c0570fe6 0x152641d87e3079e 0xe9e2c58b57074d 0x17022c5c29d13a5)) (q (w 0x9340e447d387b2 0x1d5a126c5a114e2 0x16f23abc7bf0532 0x5542ca45bd823a) (w 0x1eee15587ba8fc7 0xb6a3f7cd310359 0x75a3f9cd310526 0xe9c4c340218042)))) (q (q (q (w 0x3942728230901b 0xfec4be4231825e 0x13b44c087790cd2 0x1c0c383866106f2) (w 0xfee2b38809130e 0x1cf45c0822f00d1 0x2582117c0470be2 0x260c0dd822f0a36)) (q (w 0x203e118896f153a 0x16c13e8adb130d 0x1cf45c0898100d2 0x25f428d89611706) (w 0x25bc54e8983101e 0x36741fd480f8462 0x1bb21fdc85b101e 0x206e2e1880f8572))) (q (q (w 0x28c452d85a10c72 0x2ec44be84ed1302 0xfec0018951071a 0x24fc17a82fd122a) (w 0x24ac54e898305f2 0x1684015858e87f7 0x128633084a09097 0x1fc45498091012d)) (q (w 0xc5242ac4dd166e 0x63436d8c2f06d2 0x222e1fd88858196 0x25c3f88daf1951) (w 0x178c59b842b046a 0xbec49f842b8196 0xbd41fd888b122a 0x10aa17dca9d1306))))))) (q (q (q (q (q (q (w 0x1b844c1442b8602 0x320c4c2488b953a 0x8845df829a9133 0x2b7c451c12d113f) (w 0x220c5ca85a31a22 0x1b8441d8a3114b6 0x229e54e898305f6 0x220c38d88a30dd9)) (q (w 0x20ec5188a5b0c72 0x2a744c182fb0dc2 0x127c4be8a450b42 0x20ec52d88a712fe) (w 0x260c44c82fb0dc2 0x1a7c00948a3953a 0x17e2168ce500be 0x229e14e818d0855))) (q (q (w 0x1e6c5f580cf0179 0x261c17d86e11072 0x2a744c188991146 0x254205ec8a7127e) (w 0x1f205ec0bd1d26 0x17742cd48a385aa 0x22a63218122914f 0x2f44c0827b114d)) (q (w 0x4c06380689157 0x9ec14084c1098e 0x260414188a3012e 0x146c4c140c7817a) (w 0x31c455896f153a 0x2cba063c8a312c2 0xd143f886ed098e 0x31c111c2231147)))) (q (q (q (w 0x260c370883b1462 0x260444c82fb153a 0xc441db40c7817a 0x25441ac870506f2) (w 0x29340638661138a 0x226417d8a9d1306 0x31c215893e818f 0x12844518a92818f)) (q (w 0x20ec51880c70506 0xbec54e89830dc2 0x31e05e89811132 0x86c215c51b12dd) (w 0x31c4c384c512c2 0x2a744c180bd1302 0x2b8c3248d108943 0x28c4441897f0bd2))) (q (q (w 0x1b8441d8a5b15d6 0x192654e898305f6 0x258444c85a10942 0x26040638987098a) (w 0x17c4be44a1817a 0x128606389870942 0x4c3f8839b03c5 0x19220f1c4c1098e)) (q (w 0x17ac4b086498b46 0x25fc34588990d96 0x261c0a381e3093e 0x1fc605e8981018e) (w 0x20242cc854100e9 0x51c0f187f104f6 0xbec54e8983093e 0x260406389871132))))) (q (q (q (q (w 0x2f1c4a84075817a 0x25fa0a3c3790726 0x1c5473786611c4a 0x1a4c13d822283c7) (w 0x1e6c0a381e31012 0x210441c8a3113b2 0x25f40d186e11076 0x24fc250891500ea)) (q (w 0x260c063898717f6 0x260444c82fb153a 0x359c3834075817a 0x31e2168986817b) (w 0x16c4311822716b5 0x1de44c2897d0df6 0x1ac431586390cd2 0x1b8442088270d66))) (q (q (w 0x99c54e89831302 0x2c14563897e828f 0x26043708839141e 0x78e54e89830982) (w 0x6642f084270bcd 0x1b8441c879b05b6 0x2a744c1897f0b62 0x88e03a892b0512)) (q (w 0x12bc111866509d1 0x9fa111ca9d1306 0x88c4be4227871e 0x260c3548a13050a) (w 0x11e437d4223953a 0x88c027427f8abe 0x1dac627404f84fe 0x306c523887b0242)))) (q (q (q (w 0x283c3cd8b6b0c82 0x1b8441d88390f56 0x286c263898110c2 0x89c4a8804f068a) (w 0x78c6ea893f0512 0x2a744c180751256 0x13e016898706f2 0x48650d855f0b39)) (q (w 0x19444bf8a4d1609 0x260c032855f0df6 0x6ec49f41e3953a 0x23046d285e7155e) (w 0x2d6c031883f12a2 0x25fc2b385b10b32 0x283c3cd8b050e0e 0x284c4be81e30d52))) (q (q (w 0x18e54e898300ea 0x48454e89831496 0x13c016898706f2 0x260432a859c8243) (w 0x13e027812103c7 0xde441c8a0f0179 0x2f601689871116 0x126425c85b11099)) (q (w 0x254438282270ef2 0x222c41c8549141e 0x220c3548a1312fa 0x13c4c2837900ea) (w 0x2a744c1802d130e 0x146c0084121817a 0x1e7442d8db71986 0x24fc4a88b510006)))))) (q (q (q (q (q (w 0x13246ea822712c2 0x2f409089810982 0xb44c3804f130a 0x1d44958a9d1306) (w 0xdbc0a7402d86f2 0x13e2b08b5b0abe 0x3754027849d0b39 0xbf44c2893f122a)) (q (w 0x24ac01683fb05f2 0xb654e898300ea 0x2b940d989b10855 0x258415782770026) (w 0x12e4261898712a2 0xedc4fc858306be 0x1d449583091056 0x1aa40168a9d1306))) (q (q (w 0x4860a383b8817b 0xbe401688c106be 0x24ac54e8983127e 0x2844607414780ea) (w 0x2544524897f0dc2 0x9f423c846d06be 0xeec4fc83b704ee 0x24fc17c802d062e)) (q (w 0x260c0a380751256 0x1aa425780bd153a 0x222a05ec42d130e 0x34dc4a8414785f6) (w 0x24ac0a3883b02de 0x53e05e898500ea 0x12bc354802d0241 0x1bb41a2898705f6)))) (q (q (q (w 0x26140a7883b1462 0x2f44c28639017a 0x2f605e8985028e 0x117c24786f70881) (w 0x48630786110b5e 0x53e091832718ad 0xd4c0908247174e 0x2e543998b0515fe)) (q (w 0x204c4138a0f0bf2 0x20ec42088391462 0x18bc06381470ef2 0x1d4495888312fe) (w 0x2a744c182fb0d52 0x2e9c348814e818f 0xbec44187030e0a 0x182a090ca9d1306))) (q (q (w 0x16ec48a414f9106 0x16ec440416f9592 0x24fc6db807b0f16 0x25f40a7846502de) (w 0x484334866f0ce2 0x1d449586ed0dd6 0x28c452d8a9d1306 0x111c68a8082829f)) (q (w 0x834103806b0026 0x254431c814e80d7 0x15244138a0f0f36 0x51c41d88411072) (w 0x31a041c0751106 0xd4c54b40c78866 0x53c2fc8082829f 0x261c0a3883b1462))))) (q (q (q (q (w 0x20e03a892b018e 0x31e0418ac71309 0x1b841eb89c71071 0x2a744c185a319ae) (w 0xb44fc855f12fe 0xa2c0638083130a 0xc5c03a892b12a2 0x24546f686e0829f)) (q (w 0x260c03a892b029e 0x53e063897f153a 0xbf448a804f0b39 0x1d44958a9d1306) (w 0x13e0418985017a 0x91c2b9414f829e 0x204c0318c9513d6 0x5ec0c1883b1072))) (q (q (w 0x1ff466b86e114be 0x168c3168779009e 0xc741af842d130e 0x2614063897f029e) (w 0x24ac35480bd0106 0x13e54e898300ea 0x18e6c486c10771 0x18e03186bf0771)) (q (w 0x20e0278b631301 0x20c031804f03c5 0x18e016804f1302 0x2a744c18c9d1659) (w 0xd14031898505f6 0xc41d81468107 0x20c26387f712a2 0x13c4c080751256)))) (q (q (q (w 0x260a041c063130a 0x1d44958a9d17c6 0x16dc05982f2817b 0xa94417806b0c42) (w 0x17ac4be81a3127e 0x66425186c3151e 0x18ac3908aee8167 0xee413381d30166)) (q (w 0x25444bf85bb08c6 0x28c40018a3716fa 0x2f441d884114b6 0x13245c789150302) (w 0xb403a892b1106 0x2604031898505f6 0x182a059c083009e 0xa0c48a80bd8b76))) (q (q (w 0x18ac37686eb0772 0x20c2318a5b1106 0x26140a3883b1462 0xb4027898100c6) (w 0x179a063c0751256 0x1ac19e82ad07a6 0x74c2d881990c42 0xa0c48a85ff0302)) (q (w 0x2a7436186c904ce 0x1c9a0a7ca8f0946 0x74c49f82590346 0x43448a882f0302) (w 0x1a413382830d82 0x130426387250026 0x2a3c0a7820d040e 0x28dc04182fb018e)))))))) (q (q (q (q (q (q (q (w 0x20ec00189511082 0x13c4c080b3028e 0x24ac0318985005a 0x19244bf402d80ea) (w 0x2cc4b0802d009f 0xe22016c063130a 0x21bc5bf80638292 0x19d42d4802b17e6)) (q (w 0x524125848c8107 0xfbc4068a5f0e0a 0x2a6c71285cf12de 0xc4ec8a0f12a2) (w 0x24ac41d88411072 0x198454e898300ea 0x1b842d482fb005a 0x2ce17d8a9d1306))) (q (q (w 0x25fa063c2891985 0x1a2c342897d0166 0xac24640b3805a 0x5242d088f51a56) (w 0x1a0c027410d8e0a 0x2764507810d12fa 0x1b8452f88411072 0x198417d80b3130e)) (q (w 0x13e54e8983005a 0x388a059cba11c45 0x13c4c2855b1466 0x13c66d8960809f) (w 0xc145f18914821b 0x1d4495804f12c2 0x11620a3ca9d1306 0x36bc1ad86eb094a)))) (q (q (q (w 0x20ec518800312a2 0xc1403a892b028e 0x307c4c2804f12c2 0x260a027c10d0a82) (w 0x13c3158a9d1656 0x12ac009410d85f6 0x33520a3c26302ae 0x194c52c8a1b0ac2)) (q (w 0x260a0a7c6b50d6e 0xbec3308a9d14be 0xb4027814f130a 0x261c349880882df) (w 0x164c016856702de 0x53c4c2810d0a82 0x13e016804f0d6a 0x17e437683530241))) (q (q (w 0x20e45188827141e 0x2cac370883b1082 0x24ac17d8a9d1306 0x2604016866100ea) (w 0x6ec572410d809e 0xc2415289b68243 0x261431c810c829f 0x436027898118c6)) (q (w 0x5be086805f130d 0x121c0d880b70d5d 0x18b466b860d0d5a 0x2764413881311b2) (w 0x20ec52d8c1d1082 0x134c3df40b78dc2 0xfd414480ed03c7 0x25bc49f813d1052))))) (q (q (q (q (w 0x25fc10d8a3d195e 0xaa45068a75016e 0x1b8441d884113b2 0x198403a892b1106) (w 0x25f40868987005a 0x260454e898302de 0x2b0c49f416f809e 0x4344c3816f05f2)) (q (w 0x1d44958a9d1306 0x95c38688cc821b 0x2dc016810d1012 0x1a744be897f0b52) (w 0x1d449588090d42 0xb43308a9d1306 0x2de086804f1302 0x19842ee825715e1))) (q (q (w 0x261c0868567005a 0x5be54e8983016e 0xbf449f81211229 0x1b8454e898305f2) (w 0x1a94381885d14a2 0x24ac0b787f501a2 0x12ac2b3866100ea 0x2dc4c3802d021a)) (q (w 0x51c0278a9d1306 0xd0a016c02d021a 0x13e15283a10262 0x1d608e8d350b79) (w 0x1ba05bc7a717fd 0x202c2c6406f99ce 0x372c6ef406f80de 0x345c4d3811101d6)))) (q (q (q (w 0x16c40dd89ad1baa 0x436147822881a3 0x48627883d71ae1 0x6ac0af80090c29) (w 0xc2c14781e28263 0x5be2dc8d3c828f 0x6ae21f843b0871 0x25620f1ca9d1345)) (q (w 0x10742854223953a 0x95e15289d28497 0x1eea12ccdef1831 0x11fc448427f8b72) (w 0x56e0ad8a208553 0x32179c5790059 0x734017400d8b4e 0xd140ba89fe805f))) (q (q (w 0x41c08181aa839b 0x2a744498959132a 0x10fc21d80c085f7 0xe7c0c740a98152) (w 0x71440f40c1841a 0x188c0358620831f 0xd0e156874a80d7 0x2a744d0872d1329)) (q (w 0x246465e892e86df 0x1b8441d88130c1e 0x2024754439f9696 0x36fc12e804e8743) (w 0xe8c152857910c6 0x13e1d080870116 0x177a12eca9d1cb9 0x50c08443a18ed2)))))) (q (q (q (q (q (w 0x2ab2084c52d0a66 0x2a742ff40eb81d6 0xfbe54e86008747 0x26321faca9d0bf5) (w 0x2a7449943fb953a 0x10ae54e8976883b 0x268221cca9d12d1 0x2a744cd4499953a)) (q (w 0x128654e8946893b 0x2472252ca9d1329 0x2a745f044b9953a 0x12654e80488a67) (w 0x321a2a4ca9d1c55 0x2a74726455f953a 0x15e654e8da68ac3 0x3ada2c6ca9d17d1))) (q (q (w 0x2a7461245af953a 0x12e54e804a8b7b 0x1732052ca9d0149 0x2a742ed45cd953a) (w 0x15be54e856e8bb7 0x31022efca9d0bf9 0x1442d45fb953a 0xc341774005917a)) (q (w 0x1b6406e42ef81ca 0x18a206ec5ed14da 0x98c36c811107a6 0x6dc6f282ef04b6) (w 0x13945ff89af0bba 0x372072c0e5025e 0x97c68140dd944e 0x97e5db84b8825f)))) (q (q (q (w 0x78a177ce8507f5 0x275c21c430d9c86 0x17f6750842a87a7 0x33a22ffc5b11cb5) (w 0xe3c13946018b62 0x18462d889ac84e7 0x12ea30ac4d91c89 0x16c404f44bb89b2)) (q (w 0x19262d98dde813f 0x792328c5f10e7d 0xc4442a41e589b2 0x53e6ea814e8cab) (w 0x3aa155c2ab0aa9 0xe546c040eb854e 0x15562ee8406854f 0x145229bc0270a6d))) (q (q (w 0x44439d44e389c6 0xea61d48dbe8a2b 0x107233ace790931 0x1944764685940a) (w 0x1a4618386e48d17 0xd203fc31d00fd 0xd343b04035853a 0x1a761848a788d27)) (q (w 0x2f7a1edccd907b5 0xe140cf43df87be 0x31e17c80c6833f 0x311a000c0010aad) (w 0x241fb4557853a 0xbde02d82f687ef 0xb223bc4770969 0x138401644b589b6))))) (q (q (q (q (w 0x316062802c89b7 0xb2225c44b0059 0x161c016445388a6 0x1146228802c89c3) (w 0xb22a5c54b0059 0x1544016454d8a9a 0x15d62ba802c8aa3 0xb22bbc5770059)) (q (w 0x1624016457b8af6 0x45e08b802c8b0f 0xb2089c1130059 0x464016444d889a) (w 0x14ee29d802c8233 0xb229cc5390059 0x148c22a402d8a7a 0x6e291801a88ab))) (q (q (w 0x185200cc5230031 0x5bc03545238afa 0x14f61c6869c80d7 0x4221efc3df198d) (w 0xa3400041098da6 0x155e18085568003 0x9c2006c1050019 0x152c29c42718d76)) (q (w 0x21246a04589896a 0x29dc58a864e8c2b 0x2de2ee80b68c9f 0x1a762da81bf1b81) (w 0xc5c1de813501e9 0xc5c5f3880881eb 0x24a2350c80904ee 0x198421646a59502)))) (q (q (q (w 0x2de4350892d1cfa 0x21044ec871300be 0x7cc2d58d94885b 0x27344f98b0b09ae) (w 0x2d1c5fe87bf0c1e 0x24946bc892f19a6 0xe4c5bc892d158e 0x21c4179842d00be)) (q (w 0x204c52d86a91246 0x16ae42089d91076 0x30f43df84cf0d49 0x20ec2d58399158e) (w 0x33c1d446a185e6 0x49c0eb814b027a 0x1d5c19181f50452 0xc4c29789250532))) (q (q (w 0x85c21e843f0152 0x32542e181f102c6 0x21c4179862d0c1e 0x1ebc52d88431072) (w 0x1b44143883b1026 0x19842b382d50da6 0x2b0c1cc87110956 0x2a451e892e8153)) (q (w 0x2e5a054c6a10b56 0x26604c81279b3a 0x15bc1cd82771199 0x58e370841c8297) (w 0x1314493851b0839 0x13b467c8d8c83eb 0x7d60fa89290afe 0x107420a81690c09))))))) (q (q (q (q (q (q (w 0x12f42cd421789f6 0x15fc6c68217124e 0x85c21686e0842f 0x126c5804217883a) (w 0x127c34f85e71532 0x3540cc859f125a 0x35e42418bc70f7e 0xe4c6c68809124a)) (q (w 0x1e6c49a83790736 0x20e4054842d1462 0x21c449881631076 0xbcc49484cf1246) (w 0x133c51189288153 0xb740678c3d0f7e 0x24b206ac2f300f2 0x20d46e4866107c2))) (q (q (w 0xa1e03c892f0afe 0x24a42678c3d0f7d 0x242c06a8379050e 0x35e206ac2f300f2) (w 0x27643cd80d50922 0x58c41d88411072 0x2a206ac92303ea 0x8f2054c0d5042e)) (q (w 0x20242b788cd04fa 0x1c3a054c0a90296 0x36341cd8809047e 0x13b42b740a98152) (w 0x2645fd80a881ab 0x16dc31140998152 0x107c27440a988aa 0x1294317849c82c7)))) (q (q (q (w 0x85e1a0813283eb 0x54629c81510059 0xa1e2c384e10025 0x1282189c4370a71) (w 0xc8e1448223009e 0x2c2c69381a50261 0x9e2098c5a915da 0x331c22b41a5862e)) (q (w 0x1b6c29d42798c56 0xe6e08b857b067a 0xea626085770b31 0x2eac1f0c2270771) (w 0x9ec13086c8885b 0x10fe0dd89a684c3 0x115e2a6855100d1 0x16cc20584e507a9))) (q (q (w 0x46429d43d5803a 0x38e46fb82ec8937 0x2524027895a85db 0xac417e825e8957) (w 0x194c50d861a898b 0x13a61418ce109c3 0x2e0c00a871905cd 0x166a00ac56f01aa)) (q (w 0x29a413b81ed084e 0x3424200850f0026 0x11c17a8ac102a6 0x13bc21742e78ade) (w 0x56a213c0470b2a 0x56e0f681e710d2 0x12f4009827714d2 0x79e2b782f50986))))) (q (q (q (q (w 0x29a413b8dff02b5 0x10bc213857d0bba 0x54c68482e703ce 0x15bc02380fb1582) (w 0x2d6c2ce415385ea 0xffc0268d0882b7 0x136023806d036a 0x166c0aa85dd1a11)) (q (w 0xeea0f3c0471582 0x15bc17a81e704ee 0xdda0f3c01502a6 0xedc13e81350fee) (w 0x54c26189f9119a 0xbd400a81e701f6 0x24e209ac56f008e 0x12bc45341538006))) (q (q (w 0x209c28d86b30bfa 0x252431c86ed10a2 0x79e09a83d30942 0x7b612e85dd0b2d) (w 0x3e607c84e70b2d 0x1b12173ca971291 0x2ed467a89491c32 0x26a21ffc3450a82)) (q (w 0x17f42ee852303ca 0xf4c250856f0a36 0x22c4f14427826a 0x6540b588cd010e) (w 0x109c13b81b903d2 0x2e2a043c56f05ea 0x24e41ff800310b6 0xde430c8227061a)))) (q (q (q (w 0xbd44a489f710f2 0x15bc14184a11246 0x22c02c84e88117 0x37fc64740598ade) (w 0x329c09a825d0117 0x86c2fe416b9436 0xb9c3c985df0a36 0x5ac4a48de90c72)) (q (w 0x21c4a0805916ea 0xd1409a83d30942 0x19cc6cf88cc80b3 0x9f409a8605061a) (w 0x2422043c56f1b5e 0xa14598846d08f2 0x2524043859d095e 0x21245078851104e))) (q (q (w 0x17f40b485230a32 0xf4c1a282e70a36 0x21e35481350942 0x19940b5c41f1661) (w 0xc3404385df1ca6 0x146c2fe81690c0a 0x213c42887ff104e 0xd141e9894905ce)) (q (w 0x4d435483f50942 0x146c2fe408780b2 0x21c50d8ca70116 0x21e09a83d30942) (w 0x1864260839d0b31 0x2ca045c14b1012 0x131c19785ef114a 0xdc41af8a59194e)))))) (q (q (q (q (q (w 0xe3c0a940b39436 0xde438381ed10b6 0x420a9c9231676 0x146c19481430a56) (w 0x283c3d48b090e0e 0x212433e8d791272 0x11dc3778b270fee 0x2cc4a481530a82)) (q (w 0x27dc1bc808b061a 0xa0c2f689410b42 0xd1402c8087128a 0xf4c25089230ade) (w 0x112c29c4059826a 0x22e17a8a1e810f 0x24e20a9c0590ade 0x99c1c981e70696))) (q (q (w 0x1b9c0a5861b076e 0x164491856f05ea 0x52e250815316ea 0x52c4a4805917bd) (w 0xaf408080ac8297 0xa8c36786d105c2 0x4406c841f0b82 0x213c42987ff0a36)) (q (w 0x12cc09183530dda 0x76431c82710d66 0x75c3ac81d50f0a 0x2b63828671148e) (w 0x36bc06ccd730589 0x1e541eb85c30da2 0x60c42782a30ffe 0x40610a846306a2)))) (q (q (q (w 0x1bac00883530e89 0x208c518851b05ce 0x15bc0e581d5015a 0x252431c810110ea) (w 0x291c491813507a6 0x52c18687050ce2 0x2b6250815316ea 0x10a420682270945)) (q (w 0x22b449c85110a26 0x15b42fe8deb09b6 0x177c05685710286 0xc3402c8923160a) (w 0x252431c814b1bd2 0x159c250815316ea 0x89c2518428815b 0x148c2ef85130816))) (q (q (w 0x17f42a784d90a22 0x216c518851b1d5a 0x248c43a8567015a 0x37a402c813507a6) (w 0x2dd44a486390296 0x1aca056c4a102a6 0x148c20f8227193e 0x1ffc41385c71272)) (q (w 0x217442f82b90696 0x2b43838aa104ba 0xbd44a48de90c72 0x16409a83d31246) (w 0x54c5ba814b061a 0x2d6c0f640ad8942 0x2b430d827d04ee 0x2b602c81350ade))))) (q (q (q (q (w 0xeda080c5dd1be1 0xbd402c80ad06f2 0x2b62bb853880b3 0x115c062813588a2) (w 0x54e22886208297 0xdfc1d987f70445 0x8e430d419586f2 0x11e414241e784fa)) (q (w 0x169c0c285c683db 0x9c457583dd0f0e 0x323a0c2c21f097e 0x4c0dc864914a6) (w 0x18ac37585410c2e 0x181c492425d8a46 0x159c0dc88bd0c92 0x24dc30b85950026))) (q (q (w 0x79c62442858132 0x9744248a0f050a 0x17f426c852303da 0x360c32b86610a36) (w 0x15bc04c83d3126a 0x2282142c05905f2 0x33d462487eb06f2 0x27a15ec62b0a82)) (q (w 0x148c12e86171aba 0x146c35585fd095e 0x216c42f8a31104e 0x15bc31583d3126a) (w 0x228204fc05905f2 0x165423c865f0fee 0x27142b38379124a 0x195c04f87030e0a)))) (q (q (q (w 0x24d414282bd1b06 0x16417c8099126e 0x27e17a856f16ea 0x56c345847900d1) (w 0x15bc12ec1e716b6 0x114c016409f813e 0x196c23c815a850b 0x15bc563815b83ce)) (q (w 0x33d44508c48857b 0x34244dd81550b2e 0xb9e0368047167a 0x26404f82bd1b06) (w 0x1642b782f505f2 0x296c518881a813f 0x56e0ad86568653 0x56c56382e70af1))) (q (q (w 0xb9e2b7809f05ea 0x86c5638c4901f1 0xb9c02381e702b6 0x286a07cc56f05ea) (w 0x195a173cbdf0552 0x136417383718866 0xe7602f83fa85cf 0x16f43a689d916d2)) (q (w 0xa2424e8ac70a66 0x3e421c8059083a 0x27c173842b099e 0x1be2173c37105e6) (w 0x283c4268b6108b6 0x19c433785a5086e 0x32d433588490cc2 0x126424e86eb166a))))))))) (q (q (q (q (q (q (q (q (w 0xdc62b484cf0c06 0x10641a881830545 0xb640ea850b01de 0x1f9c5b08a430e12) (w 0x15a42678a0f0fba 0x12fc20f86b2876f 0xae42e3816b0ce2 0x212441084630dda)) (q (w 0x150c2a283b70ff6 0xa2424e8a9f06e2 0x19c4136416b8932 0x171c1ee860a876f) (w 0x118c37586ed0572 0x3621fac7fb1092 0x1e5410a83511892 0x18ac24c86eb109e))) (q (q (w 0x12c05d80ee81b3 0x169c05dca9f03aa 0x1ffc3ca85c3058a 0x3bc1a986ed109e) (w 0x3621ffc1d5153e 0xf641ff80510a8e 0x10e431583d707ba 0x3660ea87ed0932)) (q (w 0x48c41184b30d65 0xd441a98a5b04e2 0x18ac06c82a30b8e 0x76424c8439153e) (w 0x127452181d50f0a 0xb8c380824a81b3 0x92e36782e101a6 0x1d4426884d30095)))) (q (q (q (w 0x2dcc41386b30496 0x6b4138884f10a2 0xae40bd81830dda 0x7643c2876f01b2) (w 0x290c68c81d503ae 0x283c3cd87dd16c2 0x16c2d8816b07ea 0x18ac24c86570af2)) (q (w 0x10e4144849d153e 0x107407c842b057a 0xc342b781cb00b2 0x290a06cc09f05ce) (w 0x92e258866f167e 0x50c3ed874903f5 0x2a844278d19148e 0x31ec6f58ca110b6))) (q (q (w 0x89c11180030696 0x9f411c83b3032a 0xa8e315821500ce 0x13e4061820b0bfd) (w 0x11cc23e801307aa 0xa8c624865f0c2e 0xeca105c52303da 0x88c1a28277044e)) (q (w 0x185c63d86ed0026 0x2b64400854110a2 0x30a151c6cf0b82 0x1c1c2718379037a) (w 0x4c2b382770372 0x148c30b859509f2 0x148c0f682a2857b 0x97424c85790c12))))) (q (q (q (q (w 0x1274315856f05ea 0x27c02c841d0512 0xa8e06c82e701f2 0x1264301820b0939) (w 0x6d4272420b84ba 0x15f420686110a22 0x15bc17a820a84bb 0x3e404f841d00b2)) (q (w 0xf5606c82e7061a 0xfd6518880f0b8d 0xffe42e885b0ffe 0xfea1faca5b07e9) (w 0xa8c36785a107aa 0x85462442a3813e 0x216c35982bd04e2 0x1f94194878d1046))) (q (q (w 0x97428f86cf03da 0x18ac0e582f50416 0x15e424c84fb093a 0xa8c1eb841f158e) (w 0x27c21c841d00b2 0x3e417380d9061a 0x27e2b7815b0ade 0x17dc690823703dd)) (q (w 0xa0c27040d9808e 0x37c01e851281f3 0x13e412d8e60807b 0x1ad40648079075a) (w 0x1a432e87f702ae 0x33d426e823d0b3a 0x36427683bd03ce 0x27c07c82f50506)))) (q (q (q (w 0x88429b409f8ade 0x37e2e085c70b4e 0x189207cc09f198d 0x8ac1318459192e) (w 0x28c41bb85dd0dda 0x216c4328db50b2e 0x1c142fe81690a82 0x13743fb851b164e)) (q (w 0x3541de83d306f2 0x27c17a8283002a 0xbe404c8937126a 0x5607c856f00b2) (w 0x3565078b7b0b29 0x1bb45b88849095e 0x24d400a8b750c72 0xbe404c893701f2))) (q (q (w 0x9cc492415780b2 0x55c2a08daf15a2 0x24dc07c893505ea 0x55e02c82f90132) (w 0x24941bc835b0765 0x15046d78ad1164e 0x16542578e6282b7 0x36bc13e815a83db)) (q (w 0x17720adc099126e 0x146c2fe81ed02ae 0x24d40ad801516ea 0x15bc02c82f901f2) (w 0x12bc3f1415785ea 0x18e40368b711a12 0xf4c0238b3d1b06 0x24d417a815b02ae)))))) (q (q (q (q (q (w 0x15bc02c82f90132 0x5600a8b7501f2 0x1d420abc5dd1351 0x44083852b05c2) (w 0x22f4008c14303b2 0x35e4492837f16d6 0x5a42918157112a 0x283c3d4851b0bfa)) (q (w 0x18e4376884f1092 0x17c41e98ac7126a 0x30e461d86710cde 0x26449b809f16ea) (w 0x16417c88710ade 0x164447c4143802a 0x189464b8d1f191e 0x137443280690456))) (q (q (w 0x27c17a86c9077a 0x36642fb82830cc2 0x26449b81430bda 0x542b7805905f2) (w 0xf4c28d85fd02d2 0x50e2b781430bee 0x17f4291860102ad 0x30ec1e981e50a36)) (q (w 0x19840a18d011872 0x26449b809f002a 0x56e2b7805905f2 0x56c0f6c06d05d5) (w 0x24dc04f8d011876 0x15bc02c82f90132 0x560a180150cc2 0x22a0a1c2d70e09)))) (q (q (q (w 0x22e2b78015068a 0x360a0a1c1431c49 0xbe404c808b01f2 0x9f45ad40f980b2) (w 0xd140adc61b0df6 0x7be2b7809f002a 0x5541718199045d 0x11c59e8d09019e)) (q (w 0xbd4494851b07a6 0x26449b837f01f2 0x16417c82910ade 0x116c06f41558f3e) (w 0x15046da83d707d2 0x98c3248a8b0c72 0x55c13b81b90766 0x1364036852307a6))) (q (q (w 0x216c3ff8a3102aa 0xd140e582f510ba 0x24d41a7856f01f2 0xbe45ba801503de) (w 0x397c21440df80b2 0x1444289840b01c6 0x188a071c4d90a46 0x12d42a5853b143a)) (q (w 0x24a40aa87e70f5a 0x30e42b385b101c6 0x37c38288bd0cc2 0x24dc1bf80f9013e) (w 0x16414882f90132 0x26ec684408b8116 0x10c206fc04700da 0x6d402680db07c6))))) (q (q (q (q (w 0x380c19f84cb03d6 0x1b459e80df1a12 0xd1417a80470be2 0x24942b780f9002a) (w 0x13602c82f90116 0x1b611385231b25 0x36e026851b07a5 0x36c2fe81690201)) (q (w 0xbd403683b304ee 0x3e400a83450ade 0x16417c808b124a 0x54a00ac04d07a6) (w 0x1c7a026c5b10d2e 0x1fdc1a1406d8ce2 0x114c22582270026 0x16c40b7862108a2))) (q (q (w 0x15ec29c408b912a 0x323467e8013018a 0x13942f983d081b7 0x2c6424e40df8bba) (w 0x386a071c0150932 0x16b416283d70172 0x14410a8351043a 0x754356878b04da)) (q (w 0x1ffc3ca882700f6 0x213c4288385070e 0x12cc31c86eb0fd6 0x15bc0e580e30962) (w 0x16420e8289153e 0x5424c8439093a 0x35442440e3861a 0x1ef206ac4990bf2)))) (q (q (q (w 0x34643828271070e 0x1bb45b98849141e 0x1c0c193870481f3 0x107c1ff41019a32) (w 0x3e41a981230202 0x12bc25884b301aa 0x18e42a08439153e 0x1d0c11440d58932)) (q (w 0x182c099852505b2 0x1b3c2d387030e0a 0xca4507886b07ba 0x208441387ff07ea) (w 0xd441a988251046 0x2dc435582bb0572 0x15bc0e5863901aa 0x16420e8289153e))) (q (q (w 0x5424c8439093a 0x37a06ac0e3061a 0x18041d085e1036a 0x37e2d886210b62) (w 0x88c0ca81f11941 0x22c22581df0c46 0x10ac586816b0bce 0x127431c862105ea)) (q (w 0x72c21c84990b62 0x2254272815681c7 0x4442740f982de 0x31ec6f5885b1542) (w 0x88c1bf80030696 0x38c27d825d01f2 0x19bc1fd863901be 0x19840b986690ce2))))))) (q (q (q (q (q (q (w 0x27c2b7830d01aa 0x16420e8289153e 0x4600a8499093a 0xdf424084d706f5) (w 0x5ec1ec84251bd6 0x23146d5866715d6 0x127c2ef85bd1a22 0x441798a9f00b2)) (q (w 0x213c3ff84390696 0x18e46a088490f52 0x10741118499093a 0xbec6f540d5802a) (w 0xde44f38dab03ee 0x10cc1dd85df06de 0xbd406a8b7304ce 0x205c1a5801105e6))) (q (q (w 0x127431c8d4110a2 0x5420e82230932 0x12c1be8dea81ab 0x5ec1ec84d704a6) (w 0x16844f98d710b9a 0x3541fd866d090e 0x350442788490ffe 0x127454f80590c72)) (q (w 0x201c00882f30872 0x107411180031046 0xfb206ac0150932 0x2c2c2e885cf0352) (w 0xfec5b4842a81bf 0x38e1c9805f1502 0x177c2de8329100e 0x4406a8439083a)))) (q (q (q (w 0x5424c849d0c72 0x56c008c0110866 0x1bd206ac56f013e 0x4404f80d5194e) (w 0x35622882268023 0x329c2ce84c31435 0x15bc008809f02b6 0x1bfc0f685788203)) (q (w 0x5408080110ade 0x12ec13b8be68203 0x442b782f505d6 0x4600a810103c6) (w 0xca080c0031b0d 0x50a0a9c01105ea 0x16a4194880710b6 0x9e42ef841d00b2))) (q (q (w 0xc3400a85fb07f6 0x12641af815a8287 0x542b7809f0286 0x56c05984ec8287) (w 0x5404f856f0932 0x50c11181010022 0x5402c841d0bf6 0x16044f74101861a)) (q (w 0x340455d8a270b0a 0x50e2f6828309da 0x4020aac5b513c9 0x27c2b782f50286) (w 0x6a438e41018022 0x18820adc3850cfa 0x7a20b5c4530b6e 0x380443480890d72))))) (q (q (q (q (w 0xe4404d85170b36 0x1a2434385850b02 0x2262768a1f0506 0x41e26b81070ec9) (w 0x1d6407680d71b09 0x19f422a81d7077e 0x4140f880df0c4a 0x1e7454f8561136a)) (q (w 0x88c0018807140e 0x1d6406b4105883a 0x35e07681d71b0a 0x4c12d80a90c49) (w 0x135427d80d7027a 0x1dc33e80de8153 0x4143d687510152 0x13ec1448a9f020e))) (q (q (w 0x201c503879d06f2 0x168420e82230006 0x136c37e40778872 0x1fdc03b816b0aea) (w 0x22436484c70982 0xfec50f84ed068a 0x40456384990286 0x5404f82f5061a)) (q (w 0x15bc008828300b2 0x1de008806f02a6 0xa0c0b3858d09d9 0xc342b480048113) (w 0x16420e80110112 0x1dc215856f013e 0x13743fb4059802a 0x4417a8a1f0113)))) (q (q (q (w 0x5402c82230ade 0x286c25480b280b3 0x16424c8a1f09da 0x44141801505ea) (w 0xea411340598ade 0x1c2a054c54d1c02 0xde418686611676 0x1fdc111800310b6)) (q (w 0x2cc24c841d0152 0x287c02c82f309da 0x5400882f50ade 0x13e472f80c281af) (w 0x5ac1f485970af6 0x36c41fd88f50bf6 0xc3403b842b01ae 0xcbc04f83050872))) (q (q (w 0x1fdc1118003100e 0x2cc24c841d0152 0x287c02c82f309da 0x5400882f50ade) (w 0x462008c0590a96 0x56089816b177a 0x16670e86db1a0d 0x1b642dc85b70599)) (q (w 0x27b4032845480ef 0x14e200ec01d177a 0x278419f406588a2 0x159c676409f805a) (w 0x18343a7860e8153 0x2ce3018279153e 0x35e36983250a5d 0x1d442e182b50dc1)))))) (q (q (q (q (q (w 0x20aa06fc7ff14a2 0x2232076ccdb01e2 0x276c26e82811aae 0xfea078c38d1056) (w 0xe82080c5fb11ea 0x3ae2082cb0f0d2a 0x113405641078196 0x50e5b2899e815b)) (q (w 0x14e20a9c17f16dd 0x65625a81679932 0x5600a81170d11 0x51a0dac44b005a) (w 0x2e425b41b98782 0x255c74e899283bf 0x1dfc504813283d3 0x7ae1458341084a))) (q (q (w 0x126a086c28d0219 0x63c33f41ef818a 0x2afc0e583ee831f 0x82e16d87bf1556) (w 0x1a210ec57b0025 0x11ac359422b8226 0xa14088422f8966 0x177403842378db6)) (q (w 0x270a038c4051ce6 0x14140dc425b89b6 0x16c42f886d68373 0x13942ee89c284bb) (w 0x16c42028afd18d6 0x98c4338a5484c7 0x9de2028b4284e7 0x98c13986990bb9)))) (q (q (q (w 0x136c2ba851084c7 0x6600c836484e7 0xa1608b857b0a75 0x21c2151ccc30891) (w 0xa401280271a0a 0x143468e83ee804b 0x6fc57e82770bc2 0x170a013c5b109ca)) (q (w 0xa62d1863702fe 0x13ca0bfcda90c1d 0x4fc3288ddd19d6 0x3aac2b383128577) (w 0xa245e842bd95fe 0xb364a289311316 0x4a16bc51b12cd 0x196032853b022e))) (q (q (w 0xf3208bc4db050e 0x9e272802701d6 0x1232075cdd5136d 0xbb2143c1d70682) (w 0xf7c27c42d99baa 0x2f7c2ad8a1b08fa 0xe5c1dd42e3998e 0xe642c1882a85cf)) (q (w 0xbee28d896285d7 0x74a186c5a70b85 0xeac051417982f2 0x2d1416183dd0692) (w 0x296c53080290b8a 0x372051c1810b46 0x376141830705ce 0x96a173c35d07c1))))) (q (q (q (q (w 0x37425c425b8aea 0x2bf406289d28627 0x1340b5840f0222 0x31c132890c818b) (w 0x12043c8884684cb 0x18ac3308136864b 0x4de1828283171e 0x44e0898b9f0029)) (q (w 0xdb410183c51af9 0x3cc3f380ef0b1e 0xf2c00187af0ad2 0xf046958a3108c6) (w 0xcbe00085308653 0x2ea219fc4c10c31 0x3621a1c3510306 0xc8a06cc283062e))) (q (q (w 0x36418243238516 0x2ebc05b809681b3 0x5ec02540b79622 0x16d42d9851486a3) (w 0x4426286510376 0x4e609c86a28377 0xd7e050856d0a69 0x2cc21b2c4b70886)) (q (w 0xdbe0ec806d14ca 0xdee26485eb0d85 0x25c28d8b111251 0x1a0c1bd8385924e) (w 0x24c449a862b08b2 0x9ec009439185c6 0x4b444f85c284f7 0x150466d8384872f)))) (q (q (q (w 0x24c449a83911656 0xe1649880dd05c6 0x1acc0ed842117dd 0x296c110826b0b8e) (w 0x210451b88271076 0x150c04681db8dc2 0x1bb4096868d079e 0x18e4370883b1462)) (q (w 0x4fc4e9426b8e36 0x9ac38d84b50a82 0xe46171893510e2 0x7443308b850845) (w 0x119c1178b310e72 0x209c31c860b0b7e 0x4b437088410f9a 0x19bc0ed41d18e36))) (q (q (w 0xfbc0e880551902 0x167c61e8391124e 0x209c52d86a9072e 0x28c4376812d1082) (w 0x1c6c31c86e11076 0x24d4438890b04d6 0x74649b838505c6 0x24d41e78ac91249)) (q (w 0x249a0edc2e310e2 0x167c3598651030a 0x18e443883970b7e 0x24d41a681cb025a) (w 0xb8c56489251836 0xb8c49a86390dda 0x209c50781d103b6 0x210441c8a5b1462)))))))) (q (q (q (q (q (q (w 0xe1438d86e11076 0x6161718937126a 0x2fc3bb80f91b79 0x1d5428d89290a46) (w 0x151466d8133124e 0x21c449a85410dd2 0x1a0c315890b1246 0xdd205fc2e31262)) (q (w 0x3e449241d18eee 0x24a429181d1069e 0x24d41bd89270a36 0x24c4341862b10e2) (w 0x190c05f8b2d05c6 0x24dc49a84590c8a 0x242c37081851246 0x1ddc04640bf85c6))) (q (q (w 0x192406184f883a3 0x66413f83d70d06 0x65c2e38925125e 0x88462c80291a7e) (w 0x146c49481d1042a 0x150c2a28cdb124e 0x2fc59586ed0a82 0x248c49b8871126a)) (q (w 0x20ec5188a5b030a 0x242c3708841146e 0xa8a014c2e31262 0x35e405fc37f0c82) (w 0x18cc341808b124a 0x24d42e4862b08b2 0x24c43cd8a0f1246 0x1874009419785c6)))) (q (q (q (w 0x392c251839b0296 0x11241bc837f124a 0x168c3208cc30d06 0xe5c2cf86d1187a) (w 0x283c52d88710b92 0x150449888390f36 0x28c437683451656 0xb8c49a86e11076)) (q (w 0x6144918937032e 0xa601486e11072 0xd541bf809317d5 0x1f842a3805503f6) (w 0xdbc3ae877d0f66 0x1b442d185a70c82 0x296c0968639072e 0x1e6c42088270f56))) (q (q (w 0x52e41c8a0f1a32 0x1bb4438893704d6 0x1b8441d8a310c72 0xb8c49a871b1216) (w 0xa60c289230052 0x18ac22c86831a01 0xa42f6893503a3 0x1fcc0d641db85c6)) (q (w 0xa441bf8d4d1986 0x296c091808d0eda 0x20e43cd8a0f1076 0x1304173408d8dc2) (w 0x8443658069035b 0x3444492892f0d06 0x23410a822118b2 0x151452d8a310dda))))) (q (q (q (q (w 0x1b84595883b0a86 0xb8c43889350b92 0x248c49b828303b6 0xa42f681cb030a) (w 0xde41dc41db9262 0x168c3208cc30892 0x21c42e483970da2 0x20e43cd8a0f14b6)) (q (w 0x28c437683450dd6 0xb8c49a86e11076 0x248c3708839032e 0x63e24a818e832f) (w 0x76c4988283032d 0x65e0148185126e 0xb6c16f870117ad 0xb843b78443157e))) (q (q (w 0x19041b781d70fa2 0x1ab436786d10b4a 0x88410f8d110ffa 0x20ec3d78a5b0c72) (w 0x34643cd8841104e 0x150c3708839141e 0x1a342a1808d0e36 0x20ec51886ed025a)) (q (w 0x23638d86390dc2 0x20ec518814b0dd9 0x23438d86390dc2 0x248c01481cb032e) (w 0x24d44388937030a 0xb1a014c2e30b92 0x32fa046c12b025a 0x28c584412b8bd6)))) (q (q (q (w 0x25ac435810d0082 0x293c1eb80430256 0x4cc2d1878b0b8a 0x298452d84a702ba) (w 0x36ba021c2e3133a 0x17ac66d84c91886 0x25c28d851c8147 0x267431580a312d6)) (q (w 0xec4176412b85c6 0x22343928913088e 0x225428d8621105e 0x2444152838d00d6) (w 0x52e34185b1121e 0x9bc0e98001035d 0x52a0c2c1811a1e 0x1e2c0c2891b0146))) (q (q (w 0x190c001815d0ee2 0x4ac07984590c8a 0x298451b8a0f004a 0x210441c8a5b1462) (w 0xa42e486e11076 0x3e2095c2d50c56 0x1a0c72a80f98a46 0x146c4cb844912f2)) (q (w 0x28c021896b0c6a 0x210451b862b0b92 0x36dc063891f133a 0x89441c8a0f0f36) (w 0x29845448b5d0252 0xb8c4a486e11076 0x296c53080251c82 0x10e17186e11076)))))) (q (q (q (q (w 0x7641a0856b06e5 0x2d746db819b0dd2 0x29840c0818503a6 0x1e6c5078841146e) (w 0x1dc409186331072 0x5743c5826f0266 0x20ec51880f30c86 0x5620a5c6450dc2)) (q (w 0x244c32485dd01ce 0x246c05189110a36 0x70c1bc84830026 0x5bc035844903b2) (w 0x243c3418db7112a 0x48c0a5891b121a 0xc07982650b62 0x116431986450c86))) (q (q (w 0x283c3cd80250086 0x296c5188a61146e 0x4ac41d88411072 0x18ac01485c90dc2) (w 0x225c04683ae8087 0x9240fd406b85c6 0x2845ed832d0e0a 0x1e043db820306ae)) (q (w 0x4a444b815d01de 0x85470d412b85c6 0x15a4694897882b3 0x11741ee852d12d6) (w 0x4aa0cbc2e308ce 0x20ec3d5891f02b2 0x2e43708839141e 0x1ebc577819705c6)))) (q (w 0x169441d83d7096e 0x1b4408d85a30b4e 0x19d437087390d9e 0xa44ce891f1c82) (w 0xacc2e30086 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11363536653766646661155),(1,229256563482677),(2,4686035996356653801525),(5,881436280218391847012558733316),(6,245139633608178875969919213572),(7,109417084915129651878133802),(8,12215287865),(9,13825851550),(10,8892393622245230207066),(11,3992317973731060673122292000958510999651205124),(12,71031402507370224764026971),(13,878288799226093659),(14,72846562340419668203036763),(15,69122431924164989859205128439862730788),(16,30830486299436118354182174),(17,17717329929),(18,1603450804214628357),(19,594282251772249043400117379253),(20,9371986419922541936692),(21,14094924830806597451855),(22,990907380299677786),(23,56078381670437),(24,104576178997238185388007450),(25,132505581199544),(26,17114243251),(27,13490364595),(28,140203907424440),(29,93696437038120666986373161),(30,72846340961485183151390889),(31,130307631521961),(32,51177793126404014208789262432135839748),(33,42207674548498716213742511225075097656),(34,1513254010252525640),(36,571991791252185129),(37,36270652577777240387076114),(38,1062978720179544154),(39,17114292407),(43,1842014031989407748),(44,14765490357),(45,69827377897575),(46,17114407093),(47,2089191),(48,104466155479210),(49,3505232689414258737198),(50,71032583247635570348114010),(52,13691617436),(53,762608544331639004913815879716),(54,1765480880501809182),(55,17114734807),(56,1071983719337238697),(57,1040449724912951465),(58,120959769419938),(59,1058470719619793077),(60,17114734827),(61,222656339492894),(62,13490372789),(63,14020606458894264008763),(64,14765555891),(65,115465624213969845684224041),(66,102816686727334),(67,8670969634721139105882),(68,16174784699),(69,8781713157805925949530),(70,11363613214960311894045),(71,114361827197087),(72,13490421941),(73,777511577262194832877031866391),(74,8458710684609197477786517288443938),(75,13423149193),(76,17114234932),(77,118209849319572),(78,13020446739),(79,4807475833158347597092040224227418),(81,132506990731465),(82,102266796179507),(84,132505916743775),(86,990907380635557978),(87,106663500767381),(88,102265185853589),(89,60150000970799032473778193407108415506),(90,115462412607660),(91,1085485721119555767),(93,19940002152909658126813678543464284181),(94,63145550647115524624941551422867316740),(95,63476924660177488761593153445322743858),(96,72846562340409222574235817),(97,13020446869),(98,589330793994208437791870083162),(99,115463853326546462927396911),(102,14094344349),(104,1058472920454979753),(106,1058457525681610842),(107,104575551798932478733279283),(108,132504641503401),(109,584378731273521075714394644570),(110,132506654793897),(111,15532703504998559531061),(113,108208269537226011607654473),(114,129207046168745),(115,968380583385489559),(116,968380584794800279),(117,1040444775969775794),(118,132504641585335),(119,1747438439814627332),(120,132503702003848),(121,1711436583984865309),(122,96768365928598),(123,8560221605837298540700),(124,8781713157805926179003),(126,103366643867675),(127,980472087971674499862600310788),(128,108207494967633548543713353),(130,631420755329915880085661597896),(131,120960038019253),(132,856739739850376759401481920540),(133,589329584920792353124570816670),(134,1787965339506991108),(135,132506923622569),(136,13020618931),(137,1085496715363180634),(138,873801142920011931),(139,8670960624771561537626),(140,873801142919979098),(141,138554169589859),(142,1728674),(144,1603402427716698215),(145,1769956437951479812),(147,17114259625),(149,2341888160740360647402538241670304990552575146475762499605),(151,163424407381515613989675089924),(152,4036922220120091741518917294767021599110791203),(153,1783467236833591300),(154,1058466872805679194),(155,13909930509599459238013),(156,594283460808816682513609375901),(157,112162334195881),(159,120959769436339),(161,108208232882491324453748774),(163,69288098611140460453352136186829979652),(165,1416267481397000374743470892547175825000439812),(167,127007418966199),(168,8117513259417108389978),(169,107606351922292306368372777),(170,1071984270166532259),(171,118211594535086),(172,42207674548498716213756026971960860728),(173,69825901027375),(174,1823999633479925764),(177,36574175502957978675879992),(178,130869835760325128897200163),(179,999920077649805402),(180,14160961622),(181,1071986469458436186),(182,1805985234970443780),(183,1071986469458370723),(184,220457316237342),(185,1080992561953177711),(187,124825538942345436901744675),(188,10920724719606218145827),(190,1080933733517140009),(191,33249445018061265269309482),(194,285874473532362149585919012353902403383700310588751913),(195,12752224425),(196,14161453225),(198,12148162729),(199,33854018603831620771627038),(200,11476992165),(201,98967322140834),(202,122060556271706),(207,38387563989156953713926185),(210,1085494515132055716),(213,264946674236677399775751061508),(214,1085482421712191645),(216,1914091971288031279),(218,596758434229871177646676074586),(220,69288098611142878895368244446273716228),(221,8523301084543081455669),(222,71032915225967506482290846),(225,819750800968704162),(226,224855362748446),(227,4665513812750333788452296886345887),(228,23576045938032805247467550),(230,100617461145637),(232,8892375605646489264237),(234,213860246470686),(235,217708537167902),(236,215509513912350),(238,1040444775902650537),(239,671102868488863785),(240,9298122853297181941851),(241,17046683768),(242,1044962121304572073),(243,15906218153),(244,124830446366310417776132149),(245,427412266969547655196163672719884716097540),(246,127007083380905),(247,8191345267310241005658),(250,1080992561818959981),(255,846779546632339631),(256,1085497267535339696),(260,1135017065582633047),(261,38093843438654374718953128914679971847347213058094),(265,1085498915863093407),(267,27506124898046812728033284),(269,17114685655),(270,122609372348506),(273,12483231802),(275,13825990843),(276,1787965338231652356),(277,918837139864772698),(280,14429905065),(283,8670960607178838458458),(285,927853685975154846),(286,1818796),(287,1958095),(290,1342104577746755623),(293,4685981960859585994825),(294,886396200846194710691126198302),(295,210015244501039),(296,13135135721761327120452),(297,225330175238654026754770034692),(298,1769950939722170372),(299,1058472920119468215),(300,115461271246283196341411934),(301,127008023060570),(302,8671010156670679965865),(303,98967321255976),(304,1085497266528444583),(305,1058472920455127223),(308,4685981960857706684457),(310,1369121227842879528),(312,14094681636423095124008),(313,14430027866),(314,1062952328142102692),(315,8781708652006201696422),(316,15704457325),(317,132504977023134),(322,990907379293085786),(323,235234602431854789055859638276),(333,3431499763460834820100),(336,8560329699924802691240),(339,100617260753065),(340,15906521293),(341,8670811988390464225443),(342,13020651699),(343,1080956278068961333),(349,1040452473692020905),(350,945895605918218872143764873306),(356,314460346836157933512206548996),(357,102816619552937),(358,126039372167908453981749330),(360,140200014946470),(361,1765480878152605755),(363,1080973869852786775),(364,8523364149235744694450),(368,216060678782980),(369,253),(370,6752323574330410852500),(372,70126220951342273325949111),(373,2089143),(374,69823399110542519138967730),(375,126458200129638),(377,2089050),(379,38388006922686654344241193),(381,1035937873578999895),(386,132506990485673),(389,255041944849009797557095907332),(390,195720317796387),(393,1085494516071202856),(394,846776247359185044),(396,1765463285496799278),(397,7018411948854286449054533474811925),(400,948299853193923863182257569851),(401,140195786039347),(402,37782547794123217577615401),(403,1765463286167887918),(404,312071342920587289874291014981700164791044686250917892),(405,6369414459848786694579663816376346),(407,7890619933181898667603600509075460),(408,1603410125640269892),(409,1085498367919497424),(410,579410344733476632120747851828),(411,14094344285),(412,918838790138970266),(415,140203907489983),(416,1787979085415464964),(417,563009330807742509),(419,5111761496325482318194077258440756),(424,297129185917182685045858746386),(431,856692893937932671975084433427),(432,38387453497865138430500917),(433,963872586918969395),(434,2121220775477052195018410202387865968064717762748695699475),(435,8781690619463602692265),(437,12148080797),(438,57491017589530227767376192838092308498),(439,970660456792886996737064288286),(440,2810220605137759131983796124028102341980250162),(448,1720444883556589615),(452,2877975834164675854366),(459,107598382883825814625296388),(461,8117423179728046776410),(462,17113743462),(463,4746653354080422687793224968765482),(464,71939646596776410226450632),(465,128108541313192),(466,1058467421688979645),(467,140203907539131),(475,91883048272674323580682280),(485,229256563843149),(486,131407411994782),(487,113945944534685603877838852),(493,118790096345335697382801426),(500,112163609419970),(503,131957033337000),(507,108210888596563415215185955),(508,56831109137904124992277285376623132694),(509,15436021862),(515,8191322743263917785246),(516,69823804956935886315487427),(520,51509126438461276576852143461451923460),(521,213861655527428),(523,4464607518428148195369),(526,12080578612),(530,225328059175747842285173432324),(533,14362280022),(534,8892393620596030136496),(537,2089195),(538,110513200898207),(540,13422755912),(543,1040435979809530006),(548,945824577541351404649922805790),(549,129206375243866),(551,581901641235950890175106957470),(552,129206509461594),(553,129206240960602),(556,15704498285),(561,208915598319661),(567,968380585264734377),(568,17114292398),(570,122059884953756),(576,1860040527677186101),(581,13577312606038266601520),(584,17114734779),(585,52178243255090629814032643203130474515),(587,4132421980222996709406),(588,16912449656),(590,16107110512),(591,17114685671),(592,12214796342),(593,1058450378654703779),(594,15704457322),(595,307042983687591149205452980228),(597,1148556451766550582),(598,118211594346655),(602,1728602),(603,544964695325745172),(604,11275272232),(607,22971398560786952654913540),(610,92367097372725),(621,14430134362),(622,1974477),(623,1040442027123564713),(629,8781708641010212880551),(630,16174792873),(633,15235514516),(643,124826276740063985788190775),(644,93694961127440391994794022),(656,89462576903015238763577379),(657,15503909071),(660,112163206635689),(664,1751948089373245444),(667,22971509232241996432949276),(668,999920077649821786),(669,999920077649428570),(670,1080967277212786856),(671,9298239994716450775126),(676,9372026955621683495032),(677,1810522),(678,14832738394),(679,1878069771271315460),(680,14832345178),(681,999917328266600627),(682,968374536876867742),(683,1148522370866520241),(687,14020363264514386231388),(688,94907539839257717953232922),(689,70126220951342273326072006),(690,1085498367919390893),(697,2576101250941131395784070798860322),(698,14967038042),(699,14966972506),(700,1144052859925217400),(701,14966579290),(708,14899822682),(709,1058472920119435445),(711,567654465922341199449848743887566182514692),(727,13208949749344904347686),(733,14021128846211247677481),(734,15704457315),(735,3431499766209613889540),(741,132507057873117),(742,15237848374478392541266),(747,3984938117768413618217),(749,9371981886635362418726),(750,14967038126),(753,12282405028),(756,208922913775708),(761,127558852731075),(762,37782326334113491792052260),(764,1711436585461260333),(765,1053968765165699183),(767,1058472919582498986),(768,1058473471284469929),(772,486442641329258546),(773,3431499763461975801860),(778,1855551773201621045),(780,17114448063),(781,12617908393),(782,132503769145519),(783,7221122197631046786033854966964372),(787,124258908389563),(792,13577312605488443662409),(800,115463853326510728799469599),(807,4685981958111075426374),(808,1040455772226904233),(810,1974453),(812,71939757254703061325463727),(821,37782916783066031587999818),(826,9297969753449839820898),(834,6715425583129092997172),(836,132507192090782),(838,4686017992405652463672),(839,114855332398787750544638024),(840,7600882812219242561672),(841,314474551788383930695167729668),(845,108208232936534519982293062),(846,8560329682882506670243),(851,9297974263096982601791),(862,1697926885889499191),(867,9298240003517442941000),(874,237501088940082),(879,181974409265182),(881,8523341629039725543619),(888,12617965749),(907,7600914342914796363934),(909,563016481458847800),(913,9372081028507380973679),(914,8892402629994240934062),(916,4612167936026868097065),(917,995364245246713912),(919,110513200898196),(920,8458007468476313027856074497294340),(923,900812292571717672),(924,544994933103591460),(926,13490266269),(928,12617949348),(931,579387977797812130688010534940),(934,233103042428978),(936,231453774987314),(937,235302065684530),(941,3186971),(942,3219739),(945,3514715),(951,3252519),(954,101167351980168),(955,113945944359015529247596585),(957,3186987),(958,3219755),(961,2662699),(964,14429937847),(967,3383643),(970,3449141),(972,3547445),(973,3383607),(975,3449143),(976,16174776489),(977,132505178398901),(980,3383611),(981,3416379),(983,3416411),(986,1612398075589779559),(988,3187007),(990,167680758104094),(991,229254751731762),(992,3219781),(993,3252549),(995,3187015),(996,1085496718383702214),(997,3252551),(999,3187019),(1000,3219787),(1001,1603340847549063235),(1006,3383639),(1011,1720444882751512638),(1012,124829523920987902091657271),(1013,4686036005156035461182),(1015,107605245117662175701565479),(1017,107605835413450544845873187),(1019,13691756731),(1020,824258248886730900),(1023,3449189),(1024,3481957),(1026,178125917454405),(1028,17114587310),(1032,3383659),(1033,3416427),(1035,3481963),(1043,3481969),(1045,12752183472),(1046,9298122893429356421191),(1047,103366643867802),(1048,1067457577842262189),(1049,14094393464882962882622),(1051,1603340847884378153),(1054,127008492937417),(1058,76171182144862937689948357),(1059,11363757331797856657449),(1061,69293758047160790948467845551450456068),(1062,76171182144862937689981130),(1067,3137905),(1068,933443363427690749586840150057),(1077,195717969240100),(1081,1720444883556819023),(1083,1720444882751307807),(1085,11437526295343385714710),(1086,14093884491596361850967),(1090,1482921),(1092,2089175),(1094,112162736890010),(1098,1062978720179380399),(1102,4612100382032457539620),(1104,855787295642853545),(1108,14499703851815465615364),(1114,112713432350856),(1116,108208232837426736717086790),(1118,1720444882952609847),(1130,13355951675504417628234),(1132,1603343596931948585),(1134,544992185264046130),(1140,1342130966160039973),(1144,129208120172722),(1146,1612349146651091017),(1148,14899929286),(1150,1878059875398467634),(1241,110513200898198),(1242,11585118262331840045098),(1244,4612172457769242632233),(1250,1720444884026351671),(1252,4464575970687882510377),(1258,93695551328666912121307177),(1260,3481959),(1267,1630371791967707210),(1273,195720318345252),(1274,3383655),(1278,4685981958111276711986),(1279,103366375415972),(1281,195719982514212),(1286,544996034964029478),(1287,3383679),(1289,4686017992406457630776),(1298,104465887043734),(1299,132507192058014),(1300,34156102471260893316792361),(1301,4685981961960171487302),(1302,210021687222334),(1303,8032611661429480801512135193804826),(1304,3416445),(1307,3481897),(1309,8707921675710759395486),(1310,17114685623),(1311,102816686727318),(1313,1720444884227907663),(1314,1603350194404778020),(1315,210015244378174),(1319,752757008528485587979675664392),(1321,130305551278274),(1325,3416421),(1326,112162736832671),(1327,572023680512278584),(1328,3416373),(1336,196819494158374),(1337,1085498367852478669),(1338,196819964190790),(1339,1612358493171146822),(1343,14429184071),(1344,17114521790),(1345,112162468438180),(1347,544992184458739750),(1348,11363446581224343371796),(1350,23892639749),(1359,983045),(1360,4686036004055584063548),(1361,106664910143639),(1363,27918278712),(1368,4612231004014105788445),(1372,572019282264277054),(1374,132505916858575),(1380,127006143865001),(1381,11342626964),(1382,12282380447),(1386,963880283903303738),(1389,140200082071728),(1390,13135216819544397938756),(1391,208915598762076),(1397,1603350193397932105),(1399,15385070979222629425188),(1401,14094924879186719760487),(1402,486442641329111076),(1404,195720250826797),(1407,1720444884228071518),(1410,1720444884228071486),(1411,13135072687854855823401),(1412,227055728476210),(1414,117661368910023),(1416,14429905032),(1417,3449191),(1419,13208364209366475661353),(1422,1603340847884443689),(1425,855787295844262058),(1429,563016481123303480),(1430,563016480049299512),(1432,1657393389933281360),(1433,1486240109874995269),(1435,12349513864),(1438,13490266262),(1444,32644797429120939409686569),(1445,15705358435),(1446,13020602547),(1454,544968543952085028),(1455,38387564232380472663433271),(1456,1720444882482815007),(1462,8523251547150365376681),(1463,13135541006139197554724),(1465,4612194985665668546608),(1468,126455917600820),(1470,1603350194001715241),(1471,1720444883825385566),(1472,14899847369),(1473,16175055049),(1478,11437233557518980358191),(1480,13577312605488510738501),(1484,11363757365882650009629),(1485,11437481256048577101871),(1487,132507057873052),(1492,4612172440176251281444),(1495,132503500677295),(1503,195719647174733),(1505,101167217918109),(1506,1071985916682657955),(1513,4685914397519326462002),(1516,1878054926186668085),(1517,4686017964915714072617),(1525,11437553315291949621270),(1530,1720444884227596335),(1531,9371999958213174616116),(1532,140203907285167),(1533,17114734775),(1535,122060220809399),(1538,1720444882952609823),(1542,11363739317399145783337),(1543,14093884491596361588791),(1545,9372026955617991974970),(1546,1144016572014116915),(1547,1603340845535633449),(1548,14094393464882962882654),(1549,1720444884227678255),(1553,10920972421984172711972),(1559,14094270612),(1567,544968544220520489),(1577,14430011573),(1579,4464621033075992297528),(1580,208915598368813),(1581,1603350193733214249),(1583,6369374852115496924540640952549399),(1586,52178243255081865064906414398525161498),(1587,11363613216609780801565),(1590,104465887043750),(1591,12765570287405265166362),(1592,104575551798932480008347677),(1596,11954053169645426876482),(1597,1711436585461309493),(1598,37782326334113491792052244),(1602,900818889641484340),(1604,70729171052474814881349786),(1605,231454446207044),(1608,563016477834649641),(1611,13624737989),(1618,9298199466722817179734),(1621,14094467244),(1622,15385413319322950934635),(1623,140203773485214),(1626,4612172461069388365874),(1630,544994935116832809),(1632,9372026955621683495024),(1633,115463853326510728799469615),(1634,102266259726501),(1637,945856013819046017100032434303),(1640,1720444884026613847),(1644,23891640325),(1645,16175038665),(1646,1071984270166909123),(1649,8707921672961711882405),(1654,132506051117257),(1658,15906611389),(1660,16175055055),(1664,1085498367919587497),(1667,14765670581),(1670,124808261599429),(1671,115463336817676664395079716),(1672,195721459228708),(1675,1040435979809603753),(1679,126457461932231),(1682,94569275646117),(1683,13208440770560141221967),(1685,1720571878760570927),(1689,11437233557519181594646),(1690,120960373563587),(1692,120960708943993),(1693,14765711541),(1696,1711436585125765173),(1699,878304192523108507),(1701,12618253041643951898694),(1702,11437553315291949621286),(1708,8523364145386782736542),(1717,126035128889809657284673589),(1718,842274297670394025),(1720,195720318345284),(1721,14765555733),(1723,102265051635863),(1724,102266796671027),(1726,115465033918148490453106719),(1729,9372081028507381432372),(1733,14764515349),(1736,7221300456459099292929804736995364),(1738,88255385108873683681992741),(1739,963880283500650548),(1740,8634112153374935605300),(1742,12282355881),(1743,210021687746687),(1745,11585118260682169860122),(1751,1810604),(1752,1085498367919579305),(1753,140202632421583),(1755,115463853326546462927396895),(1756,131956295188680),(1761,107605761603952953134563373),(1770,13825990839),(1773,9372081028507381481530),(1776,140203706007726),(1777,112162938224821),(1780,9372081028507381448758),(1783,14094370921041806483550),(1794,842270998262964375),(1796,138554573168797),(1798,17114579131),(1799,9372081028507381710934),(1800,13135162773048992120900),(1801,13356212885382383886439),(1803,1080992568865448047),(1808,112162938249400),(1812,8855274894738653503546),(1815,138554573144173),(1817,1144031961552986185),(1819,1135024767264325753),(1821,1711499815500619836),(1823,9298212981914779746415),(1824,1135006073419169829),(1829,8892402629447102455981),(1831,76171181910645516604006524),(1834,9297996782744386895935),(1842,1144024264971591767),(1850,918838790139035818),(1854,886420080894709274208111444020),(1856,9298194943330571042877),(1860,195724143591492),(1861,8855491066420986871864),(1863,8523323606392395554974),(1864,9298239979326844829757),(1865,1532085),(1866,122060556329161),(1868,13209003790334295916614),(1877,1630372891680661578),(1878,114854815871939288167710774),(1881,8560329682881969725576),(1882,13490364585),(1888,120956212158550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2842b5803114bd 0x104c6db8a8903b2 0x32f40c28d0f0d9e 0x28dc3d78a610302) (w 0x20e43cd8a0f1082 0x1e2c3b880ef0246 0x150c518846302ba 0x1b8441d8a5b19b2)) (q (w 0x1772018cb2b0a8a 0xfa427c40a18c3a 0x164c20580af098e 0x7405085110a26) (w 0x146c0b489130a46 0x24643418cdb1222 0xd14018890f1236 0xc66c86ed0a9e))) (q (q (w 0x20ec2a08a5b1462 0x5642e486e11656 0xc6a00ec0290086 0x12dc15f83410dd2) (w 0x604435810d0002 0x4cc3d78a611922 0x118c079816d0ebe 0x20ec52d8a310b76)) (q (w 0x28c4b640438dc2 0x188421b889b0086 0x16c44cf86830c56 0x20ec52d8b7d1332) (w 0xb8c4d289210dc2 0xf5c6b984b682b3 0x1ce4368854102db 0x6040ac8cbd1656)))) (q (q (q (w 0xa400e89a51242 0x18740ab401d85c6 0x1b8435e895a82af 0x1b343308a270426) (w 0xb8c14185ed1a02 0x18ac06e894902b3 0x61600e82e3133a 0x25e42f98a5309e1)) (q (w 0x336c4b581e50a36 0x65e171899d0bda 0x75c0fc843d0c25 0x133c1a080950efe) (w 0x265c2e187bf02f6 0x36bc10a864d0236 0x267444b8159032e 0x20ec4098a5b0512))) (q (q (w 0x1e6c50780c71b6e 0xa40c282e31072 0x267400e80dd1292 0x352a04ac6e105c6) (w 0x17b40e8411b87d6 0x1bb41a2861a82b3 0x65e1418159030b 0x25d428d81ed12cd)) (q (w 0x102c6f780e6835f 0x76428885130ad6 0x225409180130bba 0x13c20e8c62b0c86) (w 0x297c3308071108a 0x150c09181d90ad6 0x148c0e886eb0a82 0x31c6db81af09b2))))) (q (q (q (q (w 0x264c56485b1128a 0x942a7819712ae 0x283c0018a6114b6 0x118c07988390f36) (w 0x74171883b1462 0x144a038c0950052 0x5546ac85dd01ce 0x17cc34187c90c02)) (q (w 0xd143d040958bda 0x3dc00940c78dda 0x11c0f68eb301c2 0x38618b873d167a) (w 0x20ea038c0710dc1 0x226c4d286e10a9e 0xb8c014810f1332 0x7600e8071133e))) (q (q (w 0xb8c2a58cdb1c6d 0x13dc6bc81de80e3 0x22c64b890f018a 0x11642d886830c42) (w 0x244a07bc4b50c56 0x1bb430585bb0e6e 0xc23180f70dd6 0x28c4530802500e2)) (q (w 0x336c370883b14b6 0x15ec03240258a96 0x1960458895079a 0x18ac375808d0535) (w 0x118c2dd899300ca 0x296c5188a610a9e 0x246c37081811076 0xa44ce888f1982)))) (q (q (q (w 0xb8c00e854b096a 0x22e2ba859680e3 0xa42a58071004a 0x19422c4025803a) (w 0xb8c71b40718c56 0x3dc2ba803c81ef 0x12d44ce85ed19b6 0x31a01ec2e30a96)) (q (w 0x31e370883b1462 0x18a20aac03d02b2 0x8b41e6811908a6 0x197c1cd84a3013e) (w 0x167c03283791c12 0x153c1cb89930892 0x116c1a28a5b0b92 0x1c437586ed0c16))) (q (q (w 0x118c447800312ae 0x330c6db82e31462 0x255c56489450512 0x20e40018a0f0f36) (w 0x152c25a86e11076 0x8201ec155007a 0xdfc6a68a470fe6 0x7401e80288043)) (q (w 0x8740f74025804a 0x1340b5889502de 0x1b440b6403d8d06 0x15d42a5819480e3) (w 0x28ea0aac25b013f 0x2f4595416d809a 0x43c31589210dda 0x118c4ae8999007a)))))) (q (q (q (q (q (w 0x296c51880030a9e 0xa42a586e11076 0x226c4cf89a5003a 0x14b200ec2e3004a) (w 0x25241e1826303c2 0x1b4c144800b0b8a 0x18f4020806b0da2 0xb8c44b84150c76)) (q (w 0x11743ad831a804b 0x8541ab812b0f62 0x4a427c85411b5e 0x16941eb84b70172) (w 0x2bbc36786d10b4e 0xabc0128675182e 0x1ebc3d58a610d52 0x265c7208839141e))) (q (q (w 0x296c014891f11b2 0xb8c00e86e11076 0x1acc0c083b6804b 0x1f0c0228b6f1662) (w 0x48c099878b0fb2 0x1c6c66c854302ba 0x209c52d868d0c72 0x28c42fc80f31082)) (q (w 0x9401ec6e11076 0x9620a801d0052 0x2bfc43e85671949 0x17c4070406b85c6) (w 0x42a012c025017b 0x3862d884ad079a 0x128c08a820d1ab1 0x2d741a2833d0676)))) (q (q (q (w 0x89c15680e11292 0x5a429185f30ac6 0xb8c2d8851b12f2 0x390472788d9132e) (w 0x296c01483ef123e 0x7435486e11076 0x42e171802512d6 0x265c56e866502c5)) (q (w 0xb8c41d8a5b0d52 0x39c1078e04821f 0xab42ee80130a26 0x1a2073c5f30c02) (w 0x3e470482a903ce 0x177447c40f985c6 0x39c07c86990bb2 0x25243f4895b01cf))) (q (q (w 0x25e40b4852301a2 0x43c08588390a36 0x1aa401286e112d6 0x12da085c2e3003a) (w 0x104c221874706be 0xf6468786cf0da2 0x24641288181197a 0x283c4208a370f5e)) (q (w 0x336407787cf1072 0x20ec51880f314b6 0xd940ea41158dc2 0x21ac36786d10826) (w 0x1ebc0c08cbd1a1e 0x20e45078841146e 0x1b8441d8a5b19b2 0x36dc48641298f9e))))) (q (q (q (q (w 0x148c2b1806d01c2 0x4a413889130d5a 0x4542d8851b02d2 0x153c09180ef0f0e) (w 0x1c6c01e8cd90a86 0x209c52d868d0c72 0x20e43cd8a0f1082 0x20ec51885f901e6)) (q (w 0x150c59540e18dc2 0xfbc07041158c7e 0x7435480250052 0x2b244a140258216) (w 0x2b2449e40e192aa 0x3e449c412b929e 0x36dc070812b01a2 0x9c4356866100da))) (q (q (w 0x146c09181690f0e 0x18e401e8cd90a9e 0x283c420882714b6 0x3cc00188390f36) (w 0x1b8441d8a310bf2 0x1aa408581150052 0x9601281cb003a 0x247c33a8071182d)) (q (w 0x265c0b6862b05c6 0x247c72788d9050a 0x296c35484b50052 0x152c00e86e11076) (w 0x25aa07cc2e3004a 0x3e617180f9017a 0x123c59981490dbd 0x3aac57f8b05048e)))) (q (q (q (w 0x1aa44cb8add001e 0x5341e6400f85c6 0x345c21f8237018a 0x59a026c04d1baa) (w 0x152c25a89790aea 0x3e420a851b05c6 0x119c12840c5804a 0x38ec2f48cd90c16)) (q (w 0x17e452d86a91c5e 0xb8c370883b1462 0x1144113883081f3 0x194156884d0cbe) (w 0x16ec62b890f0cc2 0x1bb4305845b08ca 0xabc31c871b19b2 0x28c42fc8a5b0d52))) (q (q (w 0xb8c2d886e11076 0x38241068d4680cb 0xf3400986210c52 0x2b429c802d0af6) (w 0x3e42d8806508a6 0x7435480290a96 0xb8c0628025096a 0x9c432087bc80cb)) (q (w 0x1acc07086710cde 0x153c36884651662 0x17e471d83970c16 0x209c507879b19b2) (w 0x20e452d8a310006 0x1c6c370883b1082 0xb8c3548e2f0396 0x314012801d0052))))))) (q (q (q (q (q (q (w 0xe5475640e180ca 0x2740098e8f037a 0x754209813d1b6e 0x21343c2845308a2) (w 0x19bc133827102ea 0x1acc2e386610ce2 0x16fc22d84671662 0x1bb41cb83530c16)) (q (w 0x283c3cd8cd90bf2 0x20e452d8a31104e 0x1c6c370883b1082 0x7435480290c72) (w 0x16c403281cb018a 0x96171802501c2 0x19660b80711979 0x2e6c25f848b0d01))) (q (q (w 0x1ab2038c15d103a 0x252c14480710822 0x172403289211592 0x153c38d85410c72) (w 0x21044138a5b1136 0x28c42fc88390f36 0x1b8441d800312ba 0xe2a032c2e3134a)) (q (w 0xb6c69987b9028a 0x2b24136894b0f0a 0x24843688243005e 0x2efc59886b30b8e) (w 0x19423284670b76 0x17e4376895d06a6 0x28c400188270f36 0x20ec420883914b6)))) (q (q (q (w 0x269431c871b0dc2 0x1724014801d004a 0xd2461f401d85c6 0xa64448978804b) (w 0x1204017c2890955 0x19641d88390f7e 0x1c64ab81e90c29 0x72032c2e300c9)) (q (w 0x23c513401d80be 0x36bc11c82330d96 0x17ac2648cdb0146 0x25342d18324811f) (w 0x133c28d891112ca 0x253c3948972818b 0x2f6c1c440e19226 0x297c3828b170292))) (q (q (w 0x26940158d2b1c7e 0x3e6171898f0b42 0x225c0128c0d094d 0x3b44a4402585c6) (w 0x5a085c2e30512 0x42c416896b1afa 0xac48f889712f2 0xb8c369898f0b42)) (q (w 0xa244a4838d0f12 0x944ad88970082 0x280c23486030d52 0x24d448f898f1c82) (w 0x18c52f401785c6 0x5f43918a13082e 0xac07c8017133a 0x276450787dd1a56))))) (q (q (q (q (w 0x210441c8a5b14c2 0x24d437086751076 0x263c2d089a5123e 0x80200bc2e3003a) (w 0x36bc6ea864d0502 0x965c18cdb01da 0x18e264833319b5 0x1a2207cccdb0b96)) (q (w 0x1934140806314ba 0x42e66d8daf0ab2 0x279c382831f0ae5 0x283c6b888370dda) (w 0x67452d8a311026 0xe7c41d88390342 0x36643708a0d14be 0x24dc496892f1216))) (q (q (w 0x24620a2c459003a 0x32f441d886d0a9e 0x51422c8b4b0dc2 0x28b20a2c017003a) (w 0x152c12a8ced05a6 0x53626784d109a6 0x283c5c18d9f01d9 0x242c3cd803b1246)) (q (w 0x24a43708839190a 0x7449689371b06 0x25c588416385c6 0x1364256868901f2) (w 0xec491816302cf 0x242c3cd8d83028a 0x7449686e11072 0x336a01dc2e3126e)))) (q (q (q (w 0xde407641638a96 0xa54149830a82db 0x5b4491868516c2 0x58c3f384cf0f7e) (w 0x283c41d8c8510e2 0x20e45078d2b1072 0x24dc370884113b2 0x1fdc05088f882db)) (q (w 0x39f41f5866114e6 0x42c0b383a30d0a 0x276400e892d16f2 0x24940b689291082) (w 0x2de449686e10076 0xb8c0a2801d1b06 0xc60a580308077 0x343c018816305dd))) (q (q (w 0x52e35489170302 0x133c3df828f0651 0x12d427841678b42 0x15dc13d416d8a96) (w 0x54344853b0d8a 0x59c0b64015850a 0x1f74507884113b2 0x280c1eb8a8d1072)) (q (w 0x65641d8a5b0302 0x20140a083410a69 0x1f1c3e1870707ee 0x212c07781330ada) (w 0x1ebc20a816d01e6 0xf5c1e58a3108c6 0x50652d81811406 0x3bc3e784430085)))))) (q (q (q (q (q (w 0x52021c46301e6 0x257c43580430a96 0x5a44a781410746 0x60458e862b032a) (w 0xac0018a310c06 0x52c1e585a113b2 0x20e45078a5b151a 0x1b8441d8841146e)) (q (w 0x59c0b18736802b 0x168401580151226 0x21044ec8a370296 0x2a3441c87dd141e) (w 0x56370883b14b6 0x42c6878031013d 0xc48b89530302 0x20e45078841146e))) (q (q (w 0x1b8441d8a5b151a 0x9ea018c0150d52 0x1a2436186c50982 0x165c079854a8087) (w 0x118c09e85810b1e 0xadc39841419462 0x1bb408f829b02f6 0x18ac5cf8b2b13e6)) (q (w 0x1a2407c83a30086 0x168401583cb0282 0x21044ec80150062 0x296c5468839141e) (w 0x1b8441d8a3108c6 0x4a401e4015803a 0x23414d80ef0d1a 0x18e438d81810b76)))) (q (q (q (w 0xc6231898b122e 0x59c25a854b160d 0x16840158a5b151a 0x155413a8caa81f3) (w 0x15b46f482590326 0x3cc425813d1b6e 0x376c5188463151a 0x168465e862b0006)) (q (w 0x296c0c08a0307ae 0x47e171805b1236 0x8341c7844b1ce9 0x15d408b80810a72) (w 0x383c0b4811f0a96 0x283c42089d901f2 0x376c41c87dd0f36 0x60450183d70006))) (q (q (w 0x54018805b1236 0x296c5188a61151a 0x180c01d86e11076 0xb8c00e8017028a) (w 0xf640118a4e802b 0x4cc08687350f0e 0x133c07987bf0246 0x168451885bb08c6)) (q (w 0x296c0c08a03148a 0xa141d180428047 0xc625a854b02c6 0x10c20d84ad1171) (w 0x42c52783a312da 0x48c4bd81690f0e 0x28dc01880f30046 0x118c546884113b2))))) (q (q (q (q (w 0x28c42dd800312ba 0x267c58e862b1406 0x26444908181148a 0x54370883b14b6) (w 0xec0a28017003a 0x33440988146802b 0xac0eb876f1026 0x5c47c8978802f)) (q (w 0x159c0a483190fa2 0x1a6c52f870507d6 0x20ec44b8e3f132e 0x20e4507884113b2) (w 0xb8c4c789a50dc2 0x8e1bc84ec802f 0xc617189790fce 0x82201dcdc30c8d))) (q (q (w 0x283c018854b19b6 0xb8c4bc86e11072 0x297c0a481b88063 0x26743918a771426) (w 0x20ec44b89790062 0x269442089d91a56 0x16843708839141e 0xc12018c2e3131e)) (q (w 0x432040ccdb0b96 0xd0432387bf0fa6 0x225c0e281d71032 0x5ec52d898f0b42) (w 0x252207cc2e30306 0x3961718db701ca 0x2f6408484610b81 0x14c1ee8bbf0f7e)))) (q (q (q (w 0x75c07c875f0682 0x225c0bd80e502e2 0x1ebc52d898f0b42 0x3e617186a90c06) (w 0x75c40c810d0075 0x3941718897038a 0x27cc2e2886b08d2 0x20ec5308a5b01f2)) (q (w 0x27640158d2b0f36 0x1b8441c8a0f1082 0x1aa4301898f0b42 0x2044b5809f05c6) (w 0x29fc52f403b85c6 0xec4ce872314ee 0x276469580170062 0x20e450789a51082))) (q (q (w 0x72c4c785a10dc2 0x7449a801505c6 0x3644b5401785c6 0x52018c2e30a36) (w 0xee00b8459018e 0x25b2044c0890f41 0x165a063c51b01b2 0x2e7c2ae835d0142)) (q (w 0xc044895281b3 0x5c00e892d002a 0x15dc225823a81cb 0xa14089853b005a) (w 0x1b84072883a81f3 0x163c164887681cb 0x31642d0802b0796 0xd3c55841099462)))))))) (q (q (q (q (q (q (q (w 0x21044ec883b0212 0x4263708839141e 0x191437682210b85 0x4240448924823f) (w 0x15b401187068253 0xac09480f30b1e 0x20e4507884113b2 0x20ec52d8a31023e)) (q (w 0x365a011c5a10dc2 0x2b52094c6e1026e 0x27c094800301f2 0x2a3401184b50a96) (w 0x1b8441d813714b6 0x541418017003a 0x2572011c0e50076 0x7aa07cc0030112))) (q (q (w 0x2c24575812989aa 0x1e5c3c888010f52 0x2e403482c1042a 0x33c0d38acb01ea) (w 0xde44ae887b05b6 0x2244a58d79068a 0x8c43d084dd09da 0x31c4bd808112da)) (q (w 0xa0c00b80f90f3a 0x168401d8603002a 0x8c49b889b01ca 0x25b404f8e328077) (w 0x8c01d854b19b6 0x37a416585548047 0x4f42b68db704b2 0x9c4356806d0077)))) (q (q (q (w 0x57409189710f16 0x72c01e81150a36 0x1e6c5078841104e 0x118c52d8a8d1072) (w 0x4b44c880031bb6 0x20ec51886390dda 0xb8c4c5871b0dc2 0x89c5e2809c807b)) (q (w 0x1e1422984510826 0x1acc3308271109a 0x16fc22d859f1662 0x4b401e829b072e) (w 0x262431c871b0dda 0x209c0e5898b1322 0x118c41c8a0f1082 0x153c0018ddb1462))) (q (q (w 0x1b8441d8a5b151a 0xec425403d85c6 0x2a340b380f30a7e 0x376c518846314b6) (w 0xb8c2d0802b0006 0x35f41f9810c8077 0x3bc099832f0f7e 0x21044ec8a611096)) (q (w 0x118c41c87dd141e 0x20ec1e585a11462 0x2b406d40818dc2 0x26cc55184530b6e) (w 0x5d428d82ab0d8e 0x1bb46f4808d0c56 0x2041a98b99165a 0x264c5308a311c1e))))) (q (q (q (q (w 0x296c546854f00b6 0x1b8441d80031bb6 0xab473a408185c6 0x8341c784530896) (w 0x2042ba81170a72 0x264c01d84b50a96 0x283c42089d900b6 0x376c41c87dd0f36)) (q (w 0x296c546854f0006 0xb8c01e86e11076 0x4b410b860a8077 0x29143768bbf02f6) (w 0x296c31c871b1ad6 0x1b8441d8a3108c6 0xec4cf40818b42 0x296c546803d0102))) (q (q (w 0x8c6c186e11076 0xb8c00e8015002e 0x153c2198988802b 0x263c44386e11076) (w 0x5dc10b401785c6 0x1b4c15f80410692 0x225c179883900ca 0x18d437082e3132e)) (q (w 0x296c5308b1d15f2 0x1e44cb80170b42 0x390455382e3123e 0xb8c00a801d0132) (w 0x15fc19f859a8047 0x8c018897909da 0x336a011c2e3002a 0x213c37980318a82)))) (q (q (q (w 0x1684145834b0ea2 0xe418489388077 0x31401d890f0bae 0xbcc26780790b42) (w 0x124407040398922 0x5c03780790072 0x33e201cc07908b2 0x13b45fc86191012)) (q (w 0x2640118039062e 0xa2011c015003a 0xa2c0174029899e 0xa446e402f85c6) (w 0xb8c04c802f05e6 0x5400e8099002e 0xb3431c8d6a8053 0x1efc15b8e3a805f))) (q (q (w 0x38bc2e180991462 0x28f41718a5b0b42 0x2044ba84cf005e 0x5c1798a5b151a) (w 0x54011801d0132 0x255a017caa70052 0x296c0018a8d0102 0xbc2bf8e0d154e)) (q (w 0x5404c80170052 0x2a1a00ac023003a 0x192c0da40178a12 0x6a42ed401d8a9a) (w 0x154401640239736 0x81c156806908a6 0x44c3fb8339067a 0x354016401d803a)))))) (q (q (q (q (q (w 0x7625a8113003a 0x155402180c10745 0x42c06c84d9095a 0x1364256868902de) (w 0x30c279402981b2 0xbe32288a8805b 0x247a01cc2e312b5 0xb8c1bb403b85c6)) (q (w 0x1061718978807b 0x2692032c2e312d5 0xb8c4c7408185c6 0x27e171899c811b) (w 0x1262060c2e31269 0xb8c4a440c585c6 0x3561718996818f 0x213206dc2e3112d))) (q (q (w 0xb8c72a40e185c6 0x3d61718e2e81cb 0x360a07cc2e30af1 0xb8c74c411385c6) (w 0x45e1718e90822b 0x383a096c2e31d01 0xb8c422413185c6 0x4f61718722826f)) (q (w 0x1a9a0a0c2e3068d 0xb8c704414585c6 0x52e1718dda828f 0x35320b1c2e306e1) (w 0x1d420b3c4a10332 0x5ec1ec8341021a 0x2bac2e185c10266 0x114c31341698ffe)))) (q (q (q (w 0x12820b6c20d0bfe 0xe1c16d417781ba 0x64e338806d0fde 0x64c3568b8d04d9) (w 0x1bc21541938f0e 0x94c517406f899e 0x6561458cb50682 0x762045c54b0115)) (q (w 0xac69582c910ee 0x1684001880710b6 0xbdc04484b8832f 0x65c11180290942) (w 0x2a7c3748545005e 0x18e424e86430c8a 0x4a20cbc3fb018a 0x21240bd87510f52))) (q (q (w 0x157c145889d109e 0x10740628a9f0446 0xe8c140842c833b 0xd140508089047a) (w 0x42e08580c50dde 0x135432080010095 0x1d44507802b09ae 0x21243ca879f1626)) (q (w 0xa240ad810b109e 0x65c0ce80290942 0x180c20e83fb0b42 0x22c32186450c56) (w 0x540628639093a 0x15b461181d88003 0x1c1c3828a47005e 0x1243b9885b0a8a))))) (q (q (q (q (w 0x42e0c08003113a 0x225472585dd0479 0x12e40858223032f 0x404a85b10d06) (w 0x18ac31c849d0116 0x5420e80c5153e 0x2efc094400189b2 0x1ffc3a887a9032a)) (q (w 0xac695818302f6 0x216c5d4884f1092 0xc1a58d41100e 0x282094c5a10516) (w 0x28626e85970fee 0xfec0c080950971 0x2a7c1a581291752 0x25630184d9018a))) (q (q (w 0x28611185410141 0x170c320802b06a1 0x1ffc3cf8b13141e 0x213c42484d709aa) (w 0x56c05086eb196a 0xa42d084a10512 0x25411180c507f6 0x16c434181968053)) (q (w 0x25411180d90052 0x400a841d0116 0x21243f484a08053 0x88c2a48c7b01a2) (w 0x12740f1841d018a 0x148c26c80e68117 0x28626c8256812b 0x200c1a0819b02c9)))) (q (q (q (w 0xa240c085c30bae 0x17cc69a83ee81b3 0x7f406c8413013a 0x57407781330f02) (w 0x13642a085430a8a 0x27618e81550c06 0x1d74091845d0635 0xb0c32086cf06de)) (q (w 0x283c3c785c3182e 0x1ffc3ca879f104e 0x1bac42788511092 0xa240cf809d06a6) (w 0xd1425180a10942 0x25425c81811752 0x554045831d044e 0xa424e80f90a46))) (q (q (w 0x31454f80010686 0x136400a81e3083a 0x201c57983fa8003 0x314252854f10b6) (w 0x12e2014c41d153e 0x21240c087e902ee 0x3141a58d411752 0x22e26c8015083a)) (q (w 0x22c04ac0890445 0xd140ab409d802a 0x27425c81811752 0xa4291808b0446) (w 0x1074062827909b2 0xd4c5d44029802a 0x18c413881230302 0x20f40ea84390f0a))))))) (q (q (q (q (q (q (w 0x12240a48241064e 0x2c143568b310ace 0x127407c817315fe 0x153c411885b0052) (w 0x413c84a50686 0x78c20e80c5153e 0xe0c0254001802a 0x158426884d302be)) (q (w 0x1e443d48b091b46 0x2a7c14d8c67024a 0x1074111834b0516 0x35cc63e4029818a) (w 0x1b2426383e90052 0xfc433085d302d6 0xa0c182843911ea 0xa2c32186450c56))) (q (q (w 0x34ac2d08d270696 0x88c001880710b6 0x31420e854b003a 0x14142e9408b802a) (w 0x1e4438380291612 0x6044238049113a 0x349c695808b0972 0xa2c001880710b6)) (q (w 0x10742a5801d0446 0x31432186450b42 0x19ec1644029802a 0xa2c1b0854517a6) (w 0x31454f8223033a 0x133c2b485a1083a 0x336c04b80f08117 0x12e417b84a1013b)))) (q (q (q (w 0xfec2a086e90112 0xd6c1dc40a1818a 0xe3404e8daf0502 0x14ba04ec2890942) (w 0x1d8c250834501fa 0x1d4c3df801f0bea 0x22425c8181013a 0x15a4267808b0142)) (q (w 0x31432286430052 0x1aa4301842b083a 0x7e00a83fb0b42 0x8a43bf80ff0655) (w 0x1344269843907ba 0x1d443d4814d0b82 0x349c695817b0ffe 0x216c5d4884f1092))) (q (q (w 0xc1a58d41100e 0xd0c2d08a9f0516 0x152c00e4029818a 0x7c0148094803b) (w 0x10ac20e860307f6 0xfcc6be408b802a 0x21cc695810d0712 0x1f7458481330fce)) (q (w 0x1fec1a98a0f13ea 0x60458e85d71752 0x168454f808b0972 0x7426780c50686) (w 0xfec00f80290446 0x54215841d0c06 0x213c22e8c8a8117 0x22c2a186eb0cd6))))) (q (q (q (q (w 0x88c00e8569099e 0xfec2d0801f0052 0x54215841d018a 0x1ea44da401f8c06) (w 0x7c442380490f22 0x18ac0ac86230972 0xa634185b1018a 0x12e406e81670349)) (q (w 0xa45d481750302 0x88c001834b0f3a 0x5420e80c5003a 0x1794360859c803b) (w 0x36bc58680f10386 0x392c0b786210e4a 0x25c0858223112a 0x18ac0ac80a30972))) (q (q (w 0x1a0c2d880c5153e 0x128402483128053 0x3141a580051542 0x6b45cf4005883a) (w 0xa0c2f68db10d96 0x63c28540498d06 0x1f74668824f16c2 0x22e2678569141e)) (q (w 0x22c3fd87911b21 0x2a7c077841301a6 0x6045d483530686 0x133c2eb8289018a) (w 0x150c1ee89b88117 0x10e407884a10116 0x12425c808f012e 0x141118e4b1b5e)))) (q (q (q (w 0x1a0c00e85690052 0x1aa400f85c90b62 0x54215841d018a 0x35dc11b401d8c06) (w 0x1340a38d17087e 0x7e2d886511baa 0x7a010c6410041 0x7e25a854b026a)) (q (w 0xb4c170877d0925 0x7c26787e70ea2 0x306c0bd80210942 0x2ea43ff87a91486) (w 0x213c424879d10b6 0x31ec001834b02fa 0x2a7c11185490516 0x16c07c86030856))) (q (q (w 0x7424e86390686 0x31420e81e30002 0x5b40094021802a 0x12d42a58285026a) (w 0x290c1fc40298b62 0x1b2024ca0f0fba 0x64a026ccd116c2 0x217c3ff879f104e)) (q (w 0x48c3b6804d10ba 0xa240b185430a8a 0x2a7c0e58ac90942 0x18e41a185b100b6) (w 0x14f2036c0c5093a 0x12e40c08ba9068a 0x31424e863900da 0x92c1c380ba8117)))))) (q (q (q (q (q (w 0x1e7c5b782c305ba 0x217406987ff0f2a 0x15c02684130f8a 0x16942a1812301de) (w 0x67c2eb81630b4e 0xd4c04584a10512 0x1b425c81811752 0xd0c0108029099e)) (q (w 0x127407c86390b62 0x10740628a9f003a 0x54000842b03c6 0x2dfc0548438803b) (w 0x8625283fb0202 0x1d4425c850702ed 0x2ea442788490302 0x314145834b1a82))) (q (q (w 0xe345914029883a 0x125c290804a809b 0x175c5b084d109a6 0x19dc0f8804d0942) (w 0x117c30686130cf2 0x20444288adf0c16 0x2ea43fd8801068a 0x22425c818116fa)) (q (w 0x152c01080290446 0x1dcc13c83430b7a 0x12942a7885b100e 0x5420e8a9f018a) (w 0x6ac1b640218d52 0xd4c146828f0f1e 0x2df45d48af50ff6 0x88c04484b90302)))) (q (q (q (w 0x93c2fd8677000a 0x15a426787e719a2 0x9e41a185bd0042 0x314252854f10b6) (w 0x1600a841d153e 0x23643fd88110579 0x2fd40ea878504e2 0x1ab425a854b0ae2)) (q (w 0x5cc43e8aff1486 0x208c42d8005093a 0x9e425283430a9e 0x2a7c000842b003a) (w 0x540f1841d018a 0x322405681188003 0xa140db81b30026 0xc247104005854a))) (q (q (w 0xb200ec38d09ba 0xde45e940218b6e 0x10ac2cf854b0516 0x137c15d822316da) (w 0x2b2418380730ca2 0xbcc03787508053 0x1e420e85bd0646 0x612016c0150002)) (q (w 0x314141802d109e 0x54000807904f2 0x88c1d3842a805b 0x2d2457a834b099e) (w 0xc8c17980c50302 0x12c01684b88097 0x1e413c85bd083a 0x41ce80150002))))) (q (q (q (q (w 0x146c032402d802a 0x10046ea846e8097 0x8c4262406d87fa 0x2da039c01100df) (w 0xb400882f50066 0x167467a86c88067 0x1e846ea84c1047e 0xa0c016801109da)) (q (w 0x22601684c500f3 0x942a08bf70669 0x4428d892719b6 0x24dc06080331252) (w 0x165a045c089005a 0x22c2b385690a96 0xcc0448929126e 0x159c2fd870a8113))) (q (q (w 0x3b45c1802506f2 0x10c0648b9e8117 0xe8c080877501f6 0x216c0458439012e) (w 0x741118003100e 0x314016801105ea 0x22421581e3083a 0x4200ec0790066)) (q (w 0x7600e802d17f6 0x15942ce8cf50779 0x4c03484c10502 0x3ec3ba80c9144e) (w 0x2ebc04784dd012e 0x4400e80dd05ea 0x8ac446401d805a 0xce0088014805b)))) (q (q (q (w 0x21a03cc4c50029 0x15c4602408789b6 0x4d434880688113 0x7241f58143116a) (w 0x12d40e5898b049a 0x31e42e2408b8a96 0xb143cb88010b86 0x1f0c045800902f6)) (q (w 0x349c695808903ae 0xa2c001880710b6 0x1684498814b022e 0x744cf89671316) (w 0x264c09a87168013 0x7444789310a9e 0x198432c80128117 0x96438181350042))) (q (q (w 0x862a584b51832 0x10d4010808b10b5 0x259c2a5813f096a 0x24c403989750a36) (w 0x54008838d003a 0x1fdc450802c8117 0xe3404585671702 0x11c17c82f50012)) (q (w 0x1cbc05c873d086a 0x1cc4ba851b12ce 0x267c49880150022 0x3cc0174009803a) (w 0x19ec169884f1a82 0xa2c1b08bd30ea2 0xb626785690b42 0x2c1df80191545))))))))) (q (q (q (q (q (q (q (w 0x296c51883cb1c76 0x6c4464019803a 0x9641f580af116a 0x33c3ef885b0a16) (w 0x62017c4cf0ad2 0xbc3df82b50566 0x133c0168e29071a 0x1684447899f0012)) (q (w 0x10d459e80471316 0x146c4b3873d0e5e 0x44498807312ea 0x1c2004c01d002a) (w 0x28f426780f5009e 0x1cc4ba800905e6 0x7449880150022 0x2600e893100f2))) (q (q (w 0x4a00cc8090479 0x2a02016c285026a 0x347c2c440718726 0x442ba827300da) (w 0x5840e4406d898a 0x290c28085d50b9e 0x216c38183810112 0x304c0988003100e)) (q (w 0xb5400e806d0cd2 0x5417e80090022 0x15d45ff406d85e6 0x4bc538408b89b6) (w 0x13fc26884d302f6 0x1ffc3a881b1148a 0x18e46a0884f10a2 0x201c045897b0b42)))) (q (q (q (w 0x257460a889b0006 0x2400882d500da 0x1b6179801505fa 0xb202dc05b0011) (w 0x152c25a802d9ada 0x22c00280848117 0xe3417a84b50a96 0x54008806d098a)) (q (w 0x13140938130800b 0x18e4584861480db 0xbac4ae8c150b42 0x1400e806d099e) (w 0x54008805b00de 0xae457a406d8012 0x37c42786ed0566 0x25ec26785a10c72))) (q (q (w 0x1b402d8789009e 0x2400a8011000a 0x1404c8112800b 0x1c040244005803a) (w 0xf6c05589b5000e 0x1994029832b11d2 0x9c435986ad008a 0x2e4162818302f6)) (q (w 0x1f5c3c087cb019e 0x76459e872f0f0a 0xbbc0ea807b03ae 0x2243ff87950f52) (w 0x212428d8a431836 0x31ec411885b109e 0x254c096828b0006 0x1314118897105fa))))) (q (q (q (q (w 0x18e400a892d0022 0xe22003c009000a 0x844198bf50ae2 0x208c42d86ad1486) (w 0x221c4c48e170a9e 0xa1418e863912e2 0x152c01684b50a96 0xa9411882d5096a)) (q (w 0x6c0614021871a 0x26241a284a3105e 0xbc518854f0dda 0x11c397873d086a) (w 0x24b4443801d167a 0xbec1c6823112e2 0x7431c80070042 0x8c44b882f50012))) (q (q (w 0x54008892d098a 0x4e401e4007800a 0x367413e88091bc2 0xe6456d804f030e) (w 0x13140038991147a 0xbd40088005125a 0xca002c01d002a 0x13f451540078462)) (q (w 0x29da004c08d09fe 0x27f45ec8501100e 0x27c09e80810012 0x1684060828b003a) (w 0x9f400c401b811a 0x4400d8adb1b3a 0x1c0208317002a 0x1e0028039000a)))) (q (q (q (w 0x22c00583f30c9d 0xad42e180f50c76 0x4400e8a5b0f7e 0x1c0a005c4150b42) (w 0x201c42d81150a02 0xc5c04680db0016 0x13c09e80810012 0x1cc02080070022)) (q (w 0x7404f80c1002a 0x1cc020804b000a 0x1e400280c1002a 0x2492002c0050182) (w 0x131449b87890282 0x7400a80110462 0x2616b8974800f 0x25cc70886651721))) (q (q (w 0x661c188768017 0x5a41ed85a70925 0x6e3be87ff0696 0x36bc1628d8b0b8d) (w 0xc32010c2150306 0x6c081832b02f6 0x641b7877d0042 0x1ea40058603003e)) (q (w 0x212460d87ff0f2a 0x31ec411885b109e 0x257c001834b0c72 0xb5443f812b06c6) (w 0x740028ac90012 0x2c2427e8afe8017 0xa2c42485a310b6 0x253434789650006)))))) (q (q (q (q (q (w 0x6628d801d01ea 0x10fc330811b06cd 0x216c1bc87031a2e 0xc1a58aa10fbe) (w 0x146c564894d0c72 0x6400f84cf0ad2 0x131456480090016 0x1c00e80050376)) (q (w 0x12004c0150022 0x2e4948c85017a 0x4fc07585771d29 0x215c35940198a96) (w 0x2dbc16481cf0fce 0x1f643e28483008a 0x4fc091805701d6 0x1fc2a085450a86))) (q (q (w 0x7452d8a3118b2 0x4400c84150c72 0x1a4a00dc00505ea 0x7403f86ed0a86) (w 0x32d4006852c803f 0x48c2a18c6f01ae 0x8602a8152801b 0x84006854518e1)) (q (w 0x213c42487ff0f1e 0x1f9c1b787c1003e 0x208c42d8a430112 0x105431c82690036) (w 0x4400c8569099e 0x1b8a006c00505ea 0x47455183e7088a 0x53c29e81bf0fee)))) (q (q (q (w 0x344928a3f010a 0x21c4002801105ea 0x321412f801d1262 0x1c00489290016) (w 0x6ec7324009802a 0x54004893712f6 0x3da003c005000e 0x440dd84c50462)) (q (w 0x1400380c1002a 0x1292002c00500be 0x15fc10d88f90f6a 0xb042a08d72800f) (w 0x213c1eb87990de6 0x133c3a886090daa 0xd2c40380070856 0x1684179828b0006))) (q (q (w 0x2003c0c50c72 0x1e0c40240098866 0x198c0bf88d5048a 0x2425285af01c6) (w 0x18244038183102e 0x133c3df8af50e9a 0x1c4250842b0512 0x18e40038223009e)) (q (w 0x127420e80c50b42 0xfec00082f3003a 0x6000805f000a 0x18e4415826716e5) (w 0x28f425286630732 0x88c1a5849d07f6 0x4400e80f9009e 0x14062841d0002))))) (q (q (q (q (w 0x144442d8cca800f 0x88c20582f10006 0x1b6415281110382 0x12b46ea82ed0026) (w 0x107406284d90a46 0x4008800705ea 0x752004c00503c6 0x92c42d8c1b0112)) (q (w 0x88c21c87a50006 0x72c564802905fe 0x400882d5083a 0x2421581e3000e) (w 0x31400e849d0c72 0x16cc2044003800a 0x2a8c1f28445023a 0x21451f87f7037e))) (q (q (w 0xc2a4853d029e 0x4400382f5000a 0x1c02f801d0002 0x1d02001c2b10003) (w 0x1b745a6845319c6 0x16000830f00ee 0x15d425680b10a75 0x21c2298528800f)) (q (w 0x42a585750b12 0x2e22c83308013 0x152c27883d70012 0x1b8441d8a5b09b2) (w 0x432a814a8013 0x13643f48940801b 0x8c400680090212 0x20ec52d8a8d1072)))) (q (q (q (w 0x195400040098dc2 0x18e42a081208023 0x444cf40138e36 0x296c00489910026) (w 0x2626c86e11076 0x19043df81a7050d 0x31c14888bd1a9a 0x1e6c1c0802b0462)) (q (w 0x210441c89d9141e 0x36c27d86e11076 0x23404085a10072 0x1c76040098012) (w 0x1e26c84fb0a96 0x1a2402180630745 0x20c4aa8015973e 0x3340a58953121e))) (q (q (w 0x283c42089d909b2 0x42200cc0011072 0x1b8441d8a5b151a 0x32b400a89888037) (w 0x641e7801b1316 0x296c54680cd0602 0xa7400486e11076 0x400384d9095a)) (q (w 0x32b400a8998800f 0x12b414e80cd0602 0x4c4cf800109b2 0x296c26c80071322) (w 0x1e00486e11076 0x62c10285b9038d 0x2d403a85530162 0x16240438c970a76))))))) (q (q (q (q (q (q (w 0x3b0427883d70016 0x136427d854b0aea 0x2e000883b14b6 0x42448b87771281) (w 0x2a3427d800b001a 0x24370883b14b6 0x5e4114400b800e 0xf1c053849703ae)) (q (w 0x2c5c3df837d092a 0x316c4ea802305be 0x4c14885a10346 0x252c4ae89211172) (w 0x2a34003800b1322 0x296c51b89d90f36 0x1b8441d88411072 0x1772003c00909b2))) (q (q (w 0x19c154847504c2 0x13640668c6d1bc6 0x2e00087a30602 0x11d42ac818b1505) (w 0xe542be8abd080e 0x334256800b1baa 0x1c0a005c00109b2 0x23409e8a7514fe)) (q (w 0x283c42089d90102 0x2e370800b1072 0x31c07282911391 0xe4040803b0016) (w 0x1e0048007011a 0x2625a854b1a0d 0x20ec52d8a8d0212 0x2e00680010dc2)))) (q (q (q (w 0x112c0a8861f059d 0x378c00084b50a9a 0xc0414e8bc3173e 0x12d42a581351baa) (w 0x73437640138002 0x444cf8639148a 0x1b8441d8a5b1462 0x3a2200ac0010016)) (q (w 0xd1430589ff08ce 0x262c38d86390dda 0x32b462c89890026 0x1b8441d8a5b1462) (w 0x44438301053a 0x262401289628027 0xf3c656851b1316 0xc0414e86e11076))) (q (q (w 0x4c0008971110e 0x1c00680151322 0x260048000801b 0x1c005807d05dd) (w 0xcaa005c001001a 0x3bc1a286ef024a 0x18ac22c8643000a 0x1dfc6ca89f31a22)) (q (w 0x69c29882290ece 0x134c26784d1002e 0x1e6c490811f099a 0x296c51887ab0f7e) (w 0x1b8441d883910b2 0x25744a585a10522 0x2c4c8889b12f6 0x16001800d000e))))) (q (q (q (q (w 0x1efc09e803101ad 0x133c2b487e719a2 0x1ebc507800901ee 0xe4370883b1072) (w 0x168400380410102 0x1bca002c005011a 0x32bc09b4007869e 0x150423d85e91a1a)) (q (w 0x32c69c8c530136 0xb943fc400b8002 0x3a2a006c0010196 0x28f42ab83b5068a) (w 0x1f400083010732 0x4e0008011000a 0xd407d818d012d 0x4c00080cb0622))) (q (q (w 0x1740004013800a 0x166c6d98db8802b 0x4c00a80f70afe 0x23c002c0050022) (w 0x36bc08380688027 0x113c74540158002 0x178c1a283691a4a 0x100c5668eb50122)) (q (w 0x4188829d01d6 0x4009800500fa 0x5e2c580008027 0x66000830304b9) (w 0x200dc291017d 0x6c4a2401d9a76 0x142e4899f12ae 0x6c395801c8037)))) (q (q (q (w 0x283c00280d10c06 0x4437088390f36 0x1b8441d8a310016 0x418780130022) (w 0x7634b8cdc8017 0x4c1f782a111e1 0x4002800b0022 0xbb400e80e88017)) (q (w 0x1a7401382e9144a 0x7600085b10602 0x111c3128cc50bc5 0x774153813b0d2e) (w 0x7e000803f053a 0x6c38d8189066d 0x20e43cd8a0f0c06 0x1400f80110dc2))) (q (q (w 0x7e002849f0002 0xc0434e80cb0ff1 0x7c1f78005053a 0x8600080110026) (w 0xd14595854100b1 0x162011c6390dda 0x8c00d4025868a 0x20ec51886030042)) (q (w 0x1b8441c879b141e 0x13c200dc0010022 0x4dc27580e108fe 0x1a5408285e10742) (w 0x2c00285b10036 0x44009801f07de 0x4e37880008017 0x2cac2a080251d15)))))) (q (q (q (q (q (w 0x4008800b08b2 0x1e2a280068017 0x289200dc05f0009 0x345c006cc6d001a) (w 0x41bc80e5028a 0x3c25a8016803f 0x20441c8a0f14b6 0x27c370883b1026)) (q (w 0x5e0058011000a 0x66413b85030081 0x27146a68beb0cc2 0x3c00b80c7117a) (w 0x296c0408039000a 0x1e6c507883b1026 0x4404f86e11072 0xde4006400f8016))) (q (q (w 0x98c00c80410fce 0x283c040806b01aa 0x4404f86e11072 0x4002800f0016) (w 0x66413b8040801b 0x35343f380d50cc2 0x31c0728c0f138a 0x283c3cd800f001a)) (q (w 0xe400286e11072 0x2c008809f0102 0x7406883ee801b 0x1f9a007c001053a) (w 0x140078041003e 0x20e45078017021e 0x27c00680650dc2 0x3e00580810022)))) (q (q (q (w 0x7ec10c805118bd 0x5e148809302be 0x14ac1a0815f0659 0x1dc43c080170416) (w 0x5c403d81d70ebe 0x2fac3208a470cc2 0x303c45e89c51a9a 0x3c06380e50522)) (q (w 0x1eac507879b1836 0x14370883b1072 0x34040803901b6 0x6c0058011013e) (w 0x2e01b8000800b 0x36000829d05b1 0x52007c8850001 0x4048836b06d2))) (q (q (w 0x6659b8000802f 0x1417a8017012e 0x148c0064005801e 0x47498004801b) (w 0x3e1878000800b 0x200bc3590001 0xa74000401b853e 0x7e0658000803b)) (q (w 0x2010c3010001 0x341c00040239786 0x9e7498000804b 0x2001c0030a6d) (w 0x178c0004029969a 0xb615080008057 0x2017c1890001 0x634000403193fe))))) (q (q (q (q (w 0xd616880008067 0x201bc0610001 0x1640004039862a 0x1340c880308003) (w 0x140624031802e 0xf60028a9e8077 0xa427a83a50071 0xbc0198025185e)) (q (w 0x1424e401f803e 0x1407c40258022 0xbe21980298022 0x2ca019c8890051) (w 0x23f40038299052e 0x16bc4038a311026 0x13c01a82230332 0x129433185a903ea))) (q (q (w 0x10ac26783fb005e 0x1401482f30066 0xd601280110076 0x1c46a843b0005) (w 0x212440a81f703e6 0x17343a8817f15ea 0x16a40fa8223014a 0xfec01784a50cc6)) (q (w 0xbcc019842b099e 0xec01280350052 0x11c2001c011000a 0xc00d801703fe) (w 0xe01481cb001e 0xe4c01b88131c25 0x28a458b80a5100e 0x1425086630b52)))) (q (q (q (w 0xc25c4007804a 0x10ac2678035000e 0x7d401482f30066 0x441fd802f094a) (w 0xea001c03b000a 0x52003c0250c72 0x8c0158013046a 0x1b72007c01d0042)) (q (w 0xc2d884d90016 0x10943bd8c648017 0x169c1a680ef0f56 0x15142a1885b0b4a) (w 0x58c3f38bd31542 0x9a4005842b0ad2 0x3c25080a506fe 0x7c25c85b10c06))) (w 0x2411181e30c72 0x44002803b007a 0x5c003004a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1802428),(1,230),(2,121),(3,109),(4,90),(5,139653748957370),(6,127008022921399),(8,241),(12,1507464),(15,1925289),(16,1515703),(18,112),(19,187),(22,1044962121572835496),(24,12550856872),(29,124),(30,5),(43,1842014031989407748),(47,2089191),(75,13423149193),(82,102266796179507),(177,326710122900616150295621674408792226717746),(185,1080992561953177711),(241,17046683768),(273,12483231802),(400,948299853193923863182257569851),(503,131957033337000),(533,14362280022),(591,17114685671),(592,12214796342),(594,15704457322),(734,15704457315),(1013,4686036005156035461182),(1086,14093884491596361850967),(1144,129208120172722),(1304,3416445),(1360,4686036004055584063548),(1372,572019282264277054),(1380,127006143865001),(1455,38387564232380472663433271),(1543,14093884491596361588791),(1580,208915598368813),(1821,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474094 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xc00f802d11e1 0x4400f800b07de 0x4e0108018801f 0x2a842a083450001) (w 0x1284052837f02c6 0x3c21585690026 0x88c0f186390b62 0x2400f800b012e)) (q (w 0x94008803b000a 0xc24f80270006 0x400284a48003 0xc010800c8017) (w 0x21f42678320801b 0x16f40f181730856 0x1401d800b004a 0x2400680110002))) (q (q (w 0xc2004c0050446 0x2600480031592 0x1f54220848516bd 0x38ec62c834f00ae) (w 0x2ae451883c908be 0xdfc42d83210fd6 0x12840f18173181e 0x2c00885bd0012)) (q (w 0xf40038025000a 0x88a006c0010076 0x14006800f804e 0x1fac2938ab8801b) (w 0x5cc607837f0642 0x3400484a103c6 0xec00580250b7a 0x440028001000e)))) (w 0xa000c005001e 0x100be 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474094 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1034,Z1777,(R Z2699 u114 114)⟩,⟨⟨(R u71 Z308 71),Z3920,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1204 96),Z1952,Z2832⟩,⟨⟨Z587,Z4010,Z587,Z587⟩,(R u96 Z1402 96),(R u44 Z2175 44),Z3231⟩,⟨⟨(R u50 Z860 50),Z4136,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1549,(R u112 Z2415 112),Z3524⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,(R u6 Z1074 6),Z1812,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3942,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2850⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u48 48),Z3321⟩,⟨⟨Z905,Z4165,Z905,Z905⟩,Z1572,(R u57 (R u50 Z2490 50) 57),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R Z1874 u5 5),Z2768⟩,⟨⟨(R u76 Z450 76),Z3968,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1292 u58 58),(R u112 Z2045 112),Z2904⟩,⟨⟨(R u7 Z700 7),Z4071,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),Z2329,Z3378⟩,⟨Z942,(R u1 Z1644 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3886,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2806⟩,⟨⟨(R u76 Z506 76),Z3986,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1347 u59 59),(R u121 Z2102 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4104,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,(R u112 Z2371 112),Z3465⟩,⟨Z990,Z1720,(R Z2642 u123 123),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,Z1784,Z2706⟩,⟨⟨(R u71 Z312 71),Z3928,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u7 Z1967 7),Z2836⟩,⟨⟨(R Z601 u5 5),Z4014,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 (R u76 Z1407 76) 96),Z2185,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4153,Z873,Z873⟩,(R Z1555 u32 32),Z2421,Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),Z1837,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3948,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1258 121),(R u71 Z2003 71),Z2859⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),Z2283,Z3328⟩,⟨Z916,Z1578,(R u57 Z2499 57),Z3589⟩⟩,⟨⟨⟨Z190,Z3873,Z190,Z190⟩,(R u7 Z1126 7),Z1884,Z2781⟩,⟨⟨(R u106 (R u76 Z460 76) 106),Z3972,(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,Z1301,(R u112 Z2054 112),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z706 7),Z4075,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,(R (R Z2355 u42 42) u48 48),Z3385⟩,⟨Z950,(R u1 Z1658 1),Z2594,Z3644⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,(R u6 Z1924 6),Z2811⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,Z1365,(R u121 Z2109 121),Z3178⟩,⟨⟨(R u65 Z824 65),Z4110,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1518 96),Z2394,Z3489⟩,⟨Z999,(R Z1742 u114 114),Z2678,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),Z1795,(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3932,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2840⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,(R u96 (R u76 Z1413 76) 96),(R (R Z2217 u108 108) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z894 u114 114),Z4157,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1563 96),(R u112 Z2463 112),Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R Z1849 u108 108),Z2756⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2017,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4059,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,(R Z2300 u61 61),Z3339⟩,⟨Z925,(R u96 Z1624 96),(R u121 Z2525 121),Z3598⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3877,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),Z1892,Z2788⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,(R Z1320 u122 122),(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z727 71),Z4081,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R u112 Z2359 112),Z3407⟩,⟨Z963,(R u65 Z1676 65),(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3907,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1189 u32 32),(R u70 Z1940 70),Z2815⟩,⟨⟨(R (R u76 Z574 76) u80 80),Z3998,(R (R u76 Z574 76) u80 80),(R (R u76 Z574 76) u80 80)⟩,(R Z1373 u123 123),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4126,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1523 96),Z2401,Z3505⟩,⟨Z1004,Z1754,Z2683,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R u44 Z1801 44),Z2730⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3936,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2845⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,(R u96 Z1419 96),(R Z2222 u123 123),Z3317⟩,⟨⟨Z898,Z4161,Z898,Z898⟩,(R u96 Z1567 96),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z1854,(R u50 Z2764 50)⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,Z1280,(R u112 Z2039 112),Z2891⟩,⟨⟨(R u70 Z679 70),Z4063,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,(R Z2323 u125 125),Z3372⟩,⟨Z931,(R (R u96 (R Z1637 u80 80) 96) u128 128),(R u121 Z2532 121),Z3606⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R Z1903 u69 69),(R Z2801 u114 114)⟩,⟨⟨(R Z499 u12 12),Z3982,(R Z499 u12 12),(R Z499 u12 12)⟩,Z1328,(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R Z735 u80 80),Z4087,(R Z735 u80 80),(R Z735 u80 80)⟩,(R u96 Z1508 96),(R u112 (R u106 Z2366 106) 112),Z3425⟩,⟨(R Z976 u52 52),(R u50 Z1696 50),Z2626,Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3912,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1196,(R u70 Z1947 70),Z2821⟩,⟨⟨(R (R (R u76 Z578 76) u80 80) u108 108),Z4006,(R (R (R u76 Z578 76) u80 80) u108 108),(R (R (R u76 Z578 76) u80 80) u108 108)⟩,Z1379,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u50 Z849 50),Z4130,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1534,(R u112 Z2411 112),Z3515⟩,⟨(R Z1025 u5 5),Z1769,Z2693,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1035,Z1778,Z2700⟩,⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1207 96),Z1958,Z2833⟩,⟨⟨Z590,Z4011,Z590,Z590⟩,Z1403,(R u44 Z2177 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z863 50),Z4137,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1550,(R u112 Z2416 112),Z3525⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3827,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R Z1822 u52 52),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3945,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2855⟩,⟨⟨(R u6 Z641 6),Z4048,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1439,Z2276,Z3323⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,Z1573,(R u57 (R u50 Z2493 50) 57),Z3579⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,(R u7 Z1120 7),(R Z1875 u5 5),(R u50 Z2770 50)⟩,⟨⟨(R u106 (R u76 Z451 76) 106),Z3969,(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,(R Z1293 u58 58),(R u112 Z2048 112),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z701 7),Z4072,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2337,Z3380⟩,⟨Z945,(R u1 Z1647 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3897,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2807⟩,⟨⟨(R u76 Z507 76),Z3987,(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1348 u59 59),(R u121 Z2104 121),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z809 1),Z4107,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,(R u106 Z2372 106),Z3477⟩,⟨Z992,(R u106 Z1721 106),(R Z2644 u123 123),Z3727⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,Z1786,Z2713⟩,⟨⟨(R u71 Z313 71),Z3929,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u7 Z1968 7),Z2837⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1408 96),(R Z2196 u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z876,Z4154,Z876,Z876⟩,(R Z1558 u32 32),Z2425,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1841,Z2753⟩,⟨⟨(R u1 Z386 1),Z3949,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4054,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2289,Z3331⟩,⟨Z919,Z1579,(R u57 Z2502 57),Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3874,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),Z1886,Z2782⟩,⟨⟨(R u106 (R u76 Z463 76) 106),Z3973,(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,(R Z1317 u122 122),Z2060,(R Z2910 u128 128)⟩,⟨⟨Z709,Z4076,Z709,Z709⟩,Z1488,(R u112 (R u106 Z2356 106) 112),Z3386⟩,⟨Z951,(R u1 Z1659 1),Z2607,Z3645⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u6 Z1925 6),Z2812⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,(R Z1370 u123 123),(R u106 Z2150 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4111,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1519 96),Z2396,Z3491⟩,⟨Z1001,Z1746,Z2679,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),Z1798,(R Z2725 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3933,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2841⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,(R u96 Z1414 96),(R (R Z2219 u108 108) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z895 u114 114),Z4158,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1564 96),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R Z1850 u108 108),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z405 65),Z3955,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1270,Z2023,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4060,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,(R Z2301 u61 61),Z3341⟩,⟨Z926,(R u96 (R Z1634 u80 80) 96),(R u121 Z2528 121),Z3599⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3878,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),Z1895,Z2793⟩,⟨⟨Z490,Z3977,Z490,Z490⟩,(R Z1321 u122 122),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z729 71),Z4084,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u106 Z2360 106),Z3408⟩,⟨(R Z973 u52 52),(R u65 Z1679 65),(R (R Z2618 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3908,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1191 96),(R u70 Z1941 70),Z2817⟩,⟨⟨(R (R (R u76 Z575 76) u80 80) u108 108),Z4003,(R (R (R u76 Z575 76) u80 80) u108 108),(R (R (R u76 Z575 76) u80 80) u108 108)⟩,(R Z1374 u123 123),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z840,Z4127,Z840,Z840⟩,Z1525,(R Z2404 u48 48),Z3509⟩,⟨Z1013,Z1760,Z2690,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1803,Z2736⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3937,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1237,(R u71 Z1991 71),Z2846⟩,⟨⟨(R Z627 u69 69),Z4044,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 (R u76 Z1420 76) 96),(R u44 Z2231 44),Z3318⟩,⟨⟨Z900,Z4162,Z900,Z900⟩,(R u96 Z1569 96),(R (R u112 (R (R Z2486 u80 80) u108 108) 112) u128 128),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z1860,(R u50 Z2765 50)⟩,⟨⟨Z427,Z3961,Z427,Z427⟩,Z1281,Z2040,Z2892⟩,⟨⟨(R Z682 u80 80),Z4065,(R Z682 u80 80),(R Z682 u80 80)⟩,(R Z1476 u125 125),(R Z2325 u125 125),Z3373⟩,⟨Z933,(R (R u96 (R Z1638 u80 80) 96) u128 128),(R Z2537 u114 114),Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3882,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z1905,(R Z2802 u114 114)⟩,⟨⟨(R u76 Z501 76),Z3983,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1344 u59 59),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1509 96),(R u112 (R u106 Z2367 106) 112),Z3441⟩,⟨(R Z977 u52 52),(R u50 Z1699 50),Z2627,Z3696⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1198 96),(R u70 Z1949 70),Z2823⟩,⟨⟨(R (R (R u76 Z579 76) u80 80) u108 108),Z4007,(R (R (R u76 Z579 76) u80 80) u108 108),(R (R (R u76 Z579 76) u80 80) u108 108)⟩,Z1384,Z2170,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u50 Z854 50),Z4131,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1545,(R u112 Z2412 112),Z3517⟩,⟨(R Z1027 u5 5),Z1773,(R Z2694 u114 114),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,Z1780,Z2703⟩,⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,(R u7 Z1962 7),Z2834⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R u76 Z1404 76),Z2181,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z4138,Z866,Z866⟩,Z1552,(R u112 Z2418 112),Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3828,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),Z1828,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1255 121),(R u71 Z2000 71),Z2857⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,Z2280,Z3325⟩,⟨⟨Z911,Z4167,Z911,Z911⟩,Z1575,(R u57 (R u50 Z2496 50) 57),Z3581⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1122 7),Z1879,(R u50 Z2771 50)⟩,⟨⟨(R u106 Z457 106),Z3970,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1294 u58 58),Z2049,(R Z2907 u128 128)⟩,⟨⟨(R u7 Z703 7),Z4073,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2339,Z3382⟩,⟨Z947,(R u1 Z1653 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3898,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u6 Z1920 6),Z2808⟩,⟨⟨(R u76 Z510 76),Z3988,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1356,(R u121 Z2106 121),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z814,Z4108,Z814,Z814⟩,Z1516,(R u106 Z2374 106),Z3486⟩,⟨Z993,(R u106 Z1724 106),(R Z2645 u123 123),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,Z1789,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3930,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1225 57),(R u7 Z1971 7),Z2838⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,(R u76 Z1409 76),Z2211,Z3257⟩,⟨⟨Z882,Z4155,Z882,Z882⟩,(R u96 Z1561 96),Z2427,Z3551⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R Z1846 u108 108),(R u50 Z2754 50)⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,(R u121 Z1261 121),Z2005,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R Z2297 u61 61),Z3333⟩,⟨Z921,Z1586,(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3875,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),Z1889,Z2783⟩,⟨⟨(R u106 Z466 106),Z3974,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1318 u122 122),Z2064,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z723 71),Z4078,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u112 Z2357 112),Z3388⟩,⟨Z952,(R u65 Z1670 65),Z2613,Z3656⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3905,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1184 u32 32),(R u70 Z1935 70),Z2813⟩,⟨⟨Z526,Z3996,Z526,Z526⟩,(R Z1371 u123 123),(R u106 Z2152 106),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4112,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1520 96),Z2398,Z3500⟩,⟨Z1002,Z1749,Z2680,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z1799,(R Z2726 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3934,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2843⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,(R u76 Z1415 76),(R (R Z2220 u108 108) u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z896 u114 114),Z4159,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1565 96),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R Z1851 u108 108),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z409 65),Z3956,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1271,(R Z2033 u48 48),Z2888⟩,⟨⟨(R u70 Z676 70),Z4061,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R Z2302 u61 61),Z3352⟩,⟨Z928,(R (R u96 Z1635 96) u128 128),(R u121 Z2529 121),Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3879,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2794⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,Z1322,(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z4085,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),(R u106 Z2361 106),Z3415⟩,⟨(R Z974 u52 52),Z1687,(R (R Z2619 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3909,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1193,(R u70 Z1944 70),Z2819⟩,⟨⟨(R (R (R u76 Z576 76) u80 80) u108 108),Z4004,(R (R (R u76 Z576 76) u80 80) u108 108),(R (R (R u76 Z576 76) u80 80) u108 108)⟩,Z1375,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z845,Z4128,Z845,Z845⟩,Z1526,(R u112 Z2409 112),Z3510⟩,⟨Z1019,Z1763,Z2691,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u44 Z1804 44),Z2739⟩,⟨⟨Z368,Z3938,Z368,Z368⟩,(R u121 Z1246 121),(R u71 Z1993 71),Z2847⟩,⟨⟨(R Z628 u69 69),Z4045,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R (R u44 (R (R Z2245 u12 12) u42 42) 44) u48 48),Z3319⟩,⟨⟨Z902,Z4163,Z902,Z902⟩,(R u96 Z1570 96),(R (R u112 (R (R Z2487 u80 80) u108 108) 112) u128 128),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,Z1866,(R u50 Z2766 50)⟩,⟨⟨(R (R Z443 u12 12) u42 42),Z3962,(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,Z1283,(R u112 Z2042 112),Z2895⟩,⟨⟨Z686,Z4067,Z686,Z686⟩,(R Z1477 u125 125),(R Z2327 u125 125),Z3375⟩,⟨Z937,(R (R u96 (R Z1639 u80 80) 96) u128 128),(R u50 Z2548 50),Z3613⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3883,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R Z2804 u114 114)⟩,⟨⟨(R u76 Z503 76),Z3984,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1345 u59 59),(R u121 (R u106 Z2098 106) 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1510 96),(R u112 (R u106 Z2368 106) 112),Z3443⟩,⟨Z978,(R u50 Z1705 50),Z2639,Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1200 96),(R u70 Z1950 70),Z2824⟩,⟨⟨Z580,Z4008,Z580,Z580⟩,Z1390,(R u44 Z2171 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z4134,Z856,Z856⟩,Z1546,(R u112 Z2413 112),Z3519⟩,⟨(R Z1028 u5 5),Z1774,(R Z2695 u114 114),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,Z1783,Z2704⟩,⟨⟨(R u71 Z311 71),Z3927,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1216,(R u7 Z1965 7),Z2835⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,(R u96 Z1406 96),Z2183,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z872,Z4139,Z872,Z872⟩,Z1553,Z2419,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3829,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),Z1831,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3947,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1257 121),(R u71 Z2002 71),Z2858⟩,⟨⟨(R u6 Z648 6),Z4051,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),Z2281,Z3327⟩,⟨Z913,Z1576,(R u57 (R u50 Z2497 50) 57),Z3585⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3868,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1124 7),Z1881,Z2777⟩,⟨⟨(R u76 Z459 76),Z3971,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1295 u58 58),(R u112 Z2051 112),Z2908⟩,⟨⟨(R u7 Z704 7),Z4074,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,(R (R Z2351 u42 42) u48 48),Z3384⟩,⟨Z949,(R u1 Z1655 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3642⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3899,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u6 Z1923 6),Z2809⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,Z1360,(R u121 Z2107 121),Z3158⟩,⟨⟨(R u65 Z821 65),Z4109,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2382,Z3488⟩,⟨Z998,(R u106 Z1730 106),(R Z2646 u123 123),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,Z1794,(R Z2722 u61 61)⟩,⟨⟨Z315,Z3931,Z315,Z315⟩,(R u57 Z1226 57),(R u7 Z1973 7),Z2839⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,(R u96 Z1412 96),Z2214,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z892,Z4156,Z892,Z892⟩,(R u96 Z1562 96),Z2434,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R Z1847 u108 108),Z2755⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,Z2011,(R Z2882 u52 52)⟩,⟨⟨(R u70 Z664 70),Z4058,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2299 u61 61),Z3335⟩,⟨Z924,(R u96 Z1615 96),(R u57 Z2505 57),Z3596⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3876,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),Z1890,Z2787⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,(R Z1319 u122 122),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z726 71),Z4080,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R u112 Z2358 112),Z3390⟩,⟨Z962,(R u65 Z1673 65),(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1187 u32 32),(R u70 Z1938 70),Z2814⟩,⟨⟨(R u76 Z556 76),Z3997,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1372 u123 123),(R u106 Z2161 106),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4123,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1522 96),Z2399,Z3501⟩,⟨Z1003,Z1752,Z2681,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),Z1800,Z2729⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3935,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2844⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,(R u96 (R u76 Z1418 76) 96),(R (R Z2221 u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z897 u114 114),Z4160,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1566 96),(R (R u112 (R (R Z2484 u80 80) u108 108) 112) u128 128),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z1852,(R u50 Z2760 50)⟩,⟨⟨Z417,Z3959,Z417,Z417⟩,Z1274,Z2038,Z2889⟩,⟨⟨(R u70 Z677 70),Z4062,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2317,Z3353⟩,⟨Z929,(R (R u96 (R Z1636 u80 80) 96) u128 128),(R u121 Z2531 121),Z3603⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R Z1901 u69 69),(R Z2800 u114 114)⟩,⟨⟨(R Z496 u12 12),Z3981,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1327,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z732 71),Z4086,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),(R u106 Z2362 106),Z3417⟩,⟨(R Z975 u52 52),Z1693,Z2623,Z3689⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3910,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1194 96),(R u70 Z1946 70),Z2820⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4005,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1377,(R (R u106 Z2168 106) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z847,Z4129,Z847,Z847⟩,Z1532,(R u112 Z2410 112),Z3512⟩,⟨Z1022,Z1768,Z2692,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u44 Z1810 44),Z2745⟩,⟨⟨(R u1 Z370 1),Z3939,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2849⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1430,(R (R u44 (R (R Z2246 u12 12) u42 42) 44) u48 48),Z3320⟩,⟨⟨Z903,Z4164,Z903,Z903⟩,Z1571,Z2488,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z1869,Z2767⟩,⟨⟨(R (R Z447 u12 12) u42 42),Z3967,(R (R Z447 u12 12) u42 42),(R (R Z447 u12 12) u42 42)⟩,(R Z1291 u58 58),Z2043,Z2901⟩,⟨⟨(R u7 Z697 7),Z4068,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R Z2328 u125 125),Z3376⟩,⟨Z939,Z1640,(R u50 Z2560 50),Z3620⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3884,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R Z2805 u114 114)⟩,⟨⟨(R u76 Z504 76),Z3985,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1346 u59 59),(R u121 (R u106 Z2100 106) 121),Z3052⟩,⟨⟨(R u1 Z804 1),Z4103,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1511 96),(R u112 Z2369 112),Z3446⟩,⟨Z984,(R Z1715 u42 42),(R Z2641 u123 123),Z3718⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1202,(R u70 Z1951 70),Z2829⟩,⟨⟨Z583,Z4009,Z583,Z583⟩,(R (R Z1400 u12 12) u32 32),(R u44 Z2172 44),Z3211⟩,⟨⟨(R u50 Z858 50),Z4135,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1547,(R u112 Z2414 112),Z3521⟩,⟨Z1032,Z1775,(R Z2697 u114 114),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
