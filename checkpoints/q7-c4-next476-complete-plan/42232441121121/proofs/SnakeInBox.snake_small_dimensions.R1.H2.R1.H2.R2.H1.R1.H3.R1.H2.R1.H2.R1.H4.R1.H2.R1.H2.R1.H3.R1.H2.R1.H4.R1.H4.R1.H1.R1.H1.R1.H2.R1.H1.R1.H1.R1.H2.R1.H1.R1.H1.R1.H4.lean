import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1523770) (lf 286739) (lf 286739)) (lf 4228243499) (lf 5302214727) (lf 140754200363192)) (node (lf 47832446984211) (lf 66524279119913) (lf 136903762043081) (lf 3178773)) (node (lf 14832378013) (lf 8523341871) (lf 140202699579599) (lf 3424597)) (node (lf 10846928735012546469922) (lf 127008023044291) (lf 7584194637) (lf 3383707))) (node (node (node (lf 1679517) (lf 139651399532616) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 114912791199944) (lf 139104060407996)) (node (lf 10330428900450345598984) (lf 1116994424628641944) (lf 52232909840411) (lf 3375401)) (node (lf 10805829783) (lf 4228358193) (lf 6644342821) (lf 3318163)) (node (lf 10920724719606218129416) (lf 128107668906183) (lf 16175161575) (lf 128653061865496))) (node (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476628) (lf 51132995510293) (lf 141304291885296)) (node (lf 1269787) (lf 4094124085) (lf 51133398294557) (lf 3522869)) (node (lf 1335331) (lf 4899512387) (lf 132506789404873) (lf 3391851)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 1144046262452797646) (lf 136350717116456))) (node (node (node (lf 117108257235091) (lf 139653412798566) (lf 117108257235091) (lf 117108257235091)) (lf 12819292311) (lf 1540282755446358086) (lf 3547567)) (node (lf 1286173) (lf 139100906021037) (lf 1135028616763637916) (lf 3178821)) (node (lf 10773132750418941878306) (lf 56629748359235) (lf 1630362445917470794) (lf 3375481)) (node (lf 7315234853) (lf 7315529805) (lf 17248952497) (lf 102266795671606)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 1712335) (lf 2072701)) (node (lf 118208171548823) (lf 8120639513) (lf 119311307448473) (lf 3408153)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 1144036915530088606) (lf 3359063)) (node (lf 100617059377319) (lf 1035945575865450695) (lf 8389500973) (lf 3506559))) (node (node (node (lf 148439304618014) (lf 126458065109076) (lf 148439304618014) (lf 148439304618014)) (lf 1499317) (lf 5704933443) (lf 210015244501054)) (node (lf 101715094462601) (lf 1414164371881811994) (lf 122610379350219) (lf 3162411)) (node (lf 12819095707) (lf 1441184869865881632) (lf 195719646969892) (lf 3391845)) (node (lf 101716705222793) (lf 128106595131529) (lf 17114734823) (lf 139648178307096))) (node (node (node (lf 1237139) (lf 136354072559706) (lf 1237139) (lf 1237139)) (lf 12685090997) (lf 12544200348022960848916) (lf 3187075)) (node (lf 10404224882845128286226) (lf 33539064504349) (lf 12839352759550854397980) (lf 3473719)) (node (lf 6644097059) (lf 5704884293) (lf 128108608430249) (lf 3375473)) (node (lf 129205167038635) (lf 120410416439491) (lf 1144046262184165550) (lf 102266661453876))) (node (node (node (lf 117110136316053) (lf 139653681234026) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 12617996332616565440534) (lf 3178765)) (node (lf 2214830101) (lf 851282596235411612) (lf 69825364451415) (lf 3408201)) (node (lf 94569275629730) (lf 56630687883331) (lf 15906726091) (lf 3473785)) (node (lf 12684992683) (lf 14027432139) (lf 2039929) (lf 119858981978166)))) (node (node (node (node (lf 145140367032329) (lf 117661166649416) (lf 145140367032329) (lf 145140367032329)) (lf 1564847) (lf 14966972615) (lf 1711436585126035516)) (node (lf 118209782210711) (lf 136901614297241) (lf 1117012018962432152) (lf 3522847)) (node (lf 4228128799) (lf 140200551866527) (lf 876643) (lf 3490135)) (node (lf 819750800968704162) (lf 40136939708425) (lf 139104127639757) (lf 100065759117336))) (node (node (node (lf 13825851550) (lf 138552693194836) (lf 13825851550) (lf 13825851550)) (lf 1532087) (lf 5839151123) (lf 17249067199)) (node (lf 119307280490633) (lf 12685107371) (lf 122060556427466) (lf 3309867)) (node (lf 14966841503) (lf 5570601027) (lf 196819494387782) (lf 3539301)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 17114734767) (lf 109962437656616))) (node (node (node (lf 46730922074131) (lf 1966192) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163456660) (lf 121510330671253) (lf 3260675)) (node (lf 120409073885339) (lf 4094074925) (lf 121510733455517) (lf 3391803)) (node (lf 1368227) (lf 117111747322053) (lf 136904835670185) (lf 3482023)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 202317723697200) (lf 119858847760436))) (node (node (node (lf 954862087250813074) (lf 138555109113976) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655833) (lf 122060287959238) (lf 3293453)) (node (lf 6241361941) (lf 1564735) (lf 69825364418639) (lf 3162443)) (node (lf 30239321546787) (lf 113812943986883) (lf 1941613) (lf 3219847)) (node (lf 12684992677) (lf 14027432133) (lf 25233924152) (lf 131953610063926)))) (node (node (node (node (lf 13423149193) (lf 128656283091016) (lf 13423149193) (lf 13423149193)) (lf 7583703085) (lf 62127843418185) (lf 141304224522429)) (node (lf 963870386419851410) (lf 136901614182553) (lf 52233044189259) (lf 3309861)) (node (lf 6375596055) (lf 1144019321196298414) (lf 6913024067) (lf 3490139)) (node (lf 26940786663461) (lf 1477224663142137864) (lf 1135039063399416012) (lf 117657945423896))) (node (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 1532051) (lf 1744981) (lf 141304359002361)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 122060489179290) (lf 3391797)) (node (lf 1297054836638056472) (lf 13624713411) (lf 15638257831) (lf 3457383)) (node (lf 58827831877675) (lf 1663051) (lf 17114685647) (lf 1376296))) (node (node (node (lf 46732801155093) (lf 128658296356966) (lf 46732801155093) (lf 46732801155093)) (lf 1396146674501730326) (lf 120960574849172) (lf 3416479)) (node (lf 837756402579759250) (lf 8389107741) (lf 139103053717661) (lf 3408193)) (node (lf 29140078370853) (lf 116561924366530) (lf 1117020816129196200) (lf 3473779)) (node (lf 7315234859) (lf 5167996997) (lf 17248952557) (lf 131953475846196))) (node (node (lf 47830433718291) (lf 3825639465) (lf 122060220711062) (lf 3244303)) (node (lf 12684861595) (lf 8523341883) (lf 140202699612375) (lf 3227987)) (node (lf 56628540153895) (lf 127007486189767) (lf 8389501035) (lf 3441021)) (node (lf 3288719403) (lf 15906611405) (lf 141303956185273) (lf 109963645616186))))) (node (node (node (node (node (lf 141841429446674) (lf 126456320278586) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 6375989319) (lf 140754200232120)) (node (lf 47832447049751) (lf 66524279119897) (lf 119311441666201) (lf 3227925)) (node (lf 12684861589) (lf 8523341855) (lf 140202699579551) (lf 3473749)) (node (lf 10847144907794660253730) (lf 127008023109831) (lf 7584194605) (lf 3408255))) (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 97318457409704) (lf 131955422773452) (lf 2089087)) (node (lf 10330428900450345582600) (lf 1531963) (lf 12765570287955625001034) (lf 3408169)) (node (lf 12819112095) (lf 1441185969646010416) (lf 7315431461) (lf 3342687)) (node (lf 101716168335497) (lf 119310502125705) (lf 17114734827) (lf 131951596797976))) (node (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 1387139475112755220) (lf 1531274456545771588) (lf 141304291852528)) (node (lf 50031738724379) (lf 4094124077) (lf 68725718605853) (lf 3359031)) (node (lf 2617548835) (lf 5704818755) (lf 132506789404841) (lf 3441003)) (node (lf 102816082665643) (lf 120410282221763) (lf 1144046262452797614) (lf 138549740404776))) (node (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 1540282755446358038) (lf 3383707)) (node (lf 1946378261) (lf 139100906021021) (lf 1135028616360984732) (lf 3162439)) (node (lf 95119098552483) (lf 47834058006599) (lf 1630362445917470762) (lf 3408249)) (node (lf 7315365933) (lf 6241755205) (lf 9445818463007429755056) (lf 109963377180726)))) (node (node (node (node (lf 13020446866) (lf 138550948364346) (lf 13020446866) (lf 13020446866)) (lf 1450159) (lf 13893198023) (lf 208915598770268)) (node (lf 118209782161559) (lf 136901614297269) (lf 136903762026649) (lf 3244315)) (node (lf 1302559) (lf 69823216672799) (lf 1144036915530023070) (lf 3408215)) (node (lf 127005338443943) (lf 1035945575865442498) (lf 139104396091627) (lf 3539327))) (node (node (node (lf 1433759) (lf 128657088397396) (lf 1433759) (lf 1433759)) (lf 1532085) (lf 5704933395) (lf 210015244501054)) (node (lf 119307280507017) (lf 1414163272302936090) (lf 122610379350171) (lf 3195179)) (node (lf 14966579355) (lf 1597507) (lf 1603340847549022244) (lf 3424613)) (node (lf 6789194545579406164104) (lf 119311039013001) (lf 16175128783) (lf 98967321215016))) (node (node (node (lf 1269907) (lf 139652607492186) (lf 1269907) (lf 1269907)) (lf 12416622741) (lf 1531274456545656852) (lf 3195139)) (node (lf 10404368998033204142098) (lf 68723570860085) (lf 12839492372788972978204) (lf 3506487)) (node (lf 6644129827) (lf 11953868503918762827842) (lf 136905372803273) (lf 3408241)) (node (lf 129204361715875) (lf 129206509461699) (lf 1144042963649282222) (lf 109963242962996))) (node (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 122610110881991) (lf 3195149)) (node (lf 4093911069) (lf 1135011022429913260) (lf 52232909938719) (lf 3424585)) (node (lf 98967322140834) (lf 56630687948871) (lf 15906726059) (lf 3506553)) (node (lf 11879686309) (lf 13758980293) (lf 3080313) (lf 1490998)))) (node (node (node (node (lf 110512261243017) (lf 119860189937736) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 1695943) (lf 1711436585126035516)) (node (lf 819742003801809042) (lf 101716973658265) (lf 1117012018828214424) (lf 3277089)) (node (lf 6375612447) (lf 140200551833775) (lf 811075) (lf 3539287)) (node (lf 1035923583082487970) (lf 1477224663142154308) (lf 139104127639725) (lf 102264782405656))) (node (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 1499299) (lf 6107586627) (lf 141304358756543)) (node (lf 119309428007061) (lf 12685107355) (lf 122060556427418) (lf 3440943)) (node (lf 8191210140627843104918) (lf 5570617411) (lf 196819494387750) (lf 3359079)) (node (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 17114685671) (lf 116559507521576))) (node (node (node (lf 46732801122323) (lf 2031736) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 120960776315076) (lf 3293443)) (node (lf 120407194820755) (lf 4094074909) (lf 139103053766861) (lf 3522875)) (node (lf 1400995) (lf 954875284611965122) (lf 1117024664621465800) (lf 3359091)) (node (lf 1053944579064422562) (lf 1053955576194228418) (lf 202317723467824) (lf 1474612))) (node (node (node (lf 954862087519248530) (lf 139654620758136) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639543) (lf 122060287959190) (lf 3326221)) (node (lf 6241624093) (lf 4228341815) (lf 12913148743045081579550) (lf 3178833)) (node (lf 56627600613411) (lf 118210990497987) (lf 7584194667) (lf 3375485)) (node (lf 15906218149) (lf 14832771277) (lf 25233924152) (lf 136351656640566)))) (node (node (node (node (lf 630813) (lf 131954818023496) (lf 630813) (lf 630813)) (lf 7583703081) (lf 1513254010252525640) (lf 140754468831452)) (node (lf 1253401) (lf 833265998702641304) (lf 52233044189211) (lf 3162407)) (node (lf 6375858207) (lf 1144019321196298398) (lf 7181459523) (lf 3277149)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 1135039063399415980) (lf 119856968712216))) (node (node (node (lf 1812127763) (lf 128657222615126) (lf 1812127763) (lf 1812127763)) (lf 837769598329962642) (lf 51132995625029) (lf 141304359002353)) (node (lf 7969822186296669536392) (lf 12550758555) (lf 1810525) (lf 3424565)) (node (lf 10805821596) (lf 13624729795) (lf 15503777959) (lf 3506535)) (node (lf 58827831894059) (lf 58829979623499) (lf 17114685615) (lf 126455112319016))) (node (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 1761367) (lf 3449251)) (node (lf 981871590655615122) (lf 68723570810925) (lf 1135028616763703500) (lf 3440961)) (node (lf 3020234789) (lf 116561924391109) (lf 1117024664621220008) (lf 3506547)) (node (lf 3288703013) (lf 6241755211) (lf 16175177905) (lf 136351522422836))) (node (node (lf 30238650343447) (lf 3825639449) (lf 119311441764553) (lf 3293455)) (node (lf 14832345243) (lf 4228309039) (lf 122610245099679) (lf 3342675)) (node (lf 56628003266595) (lf 127008023060679) (lf 7315742797) (lf 3473789)) (node (lf 3288719399) (lf 1695823) (lf 141303956054201) (lf 116560715481146))))) (node (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 11142112670088899674150) (lf 14027448523) (lf 136904768684216)) (node (lf 118207768879251) (lf 3825541145) (lf 136903762043033) (lf 3277077)) (node (lf 14832345237) (lf 34638576148527) (lf 1144036915530088654) (lf 3490133)) (node (lf 10847144912193109418018) (lf 963883583378350274) (lf 68727060930605) (lf 3441023))) (node (node (node (lf 13691617436) (lf 119860995244116) (lf 13691617436) (lf 13691617436)) (lf 131953275027628) (lf 5839167571) (lf 25636626526)) (node (lf 84122774184073) (lf 34638576050203) (lf 12765570287955625000986) (lf 3457321)) (node (lf 14966595743) (lf 1441185969646010400) (lf 195720318304324) (lf 3514795)) (node (lf 128104447402121) (lf 128107668906181) (lf 16175161551) (lf 136349643374616))) (node (node (node (lf 1220755) (lf 1785946) (lf 1220755) (lf 1220755)) (lf 1387141674136010772) (lf 1531274456545771540) (lf 141304157634800)) (node (lf 50031738740763) (lf 4094124061) (lf 68725718556749) (lf 3408183)) (node (lf 2885984291) (lf 5167980613) (lf 136904835915977) (lf 3457387)) (node (lf 129204361732267) (lf 129206375243971) (lf 1080992568866095278) (lf 139649252048936))) (node (node (node (lf 117110136283283) (lf 136355146301546) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 1540278906820018198) (lf 3211529)) (node (lf 4093878299) (lf 139100905971885) (lf 1826911) (lf 3211591)) (node (lf 99517145063587) (lf 56630151028807) (lf 13355929156955920744490) (lf 3424633)) (node (lf 11879686315) (lf 7315497029) (lf 811091) (lf 116560447045686)))) (node (node (node (node (lf 40134926082057) (lf 139650460008506) (lf 40134926082057) (lf 40134926082057)) (lf 1433771) (lf 14966972619) (lf 208915598770236)) (node (lf 118208171532435) (lf 101717107875993) (lf 136903761928345) (lf 3277083)) (node (lf 2214846491) (lf 140200551866551) (lf 1144036915261587614) (lf 3424599)) (node (lf 127005875314855) (lf 1646665) (lf 132507057873101) (lf 92369177608216))) (node (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 1482915) (lf 6107619411) (lf 210015244501054)) (node (lf 119309428007063) (lf 1414164371814563866) (lf 121510733373595) (lf 3244331)) (node (lf 12819095703) (lf 4765294659) (lf 195720318058532) (lf 3457381)) (node (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 16175128751) (lf 100066832859176))) (node (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 121510599237829) (lf 3219847)) (node (lf 102815008792731) (lf 68723570860077) (lf 121510733455565) (lf 3522871)) (node (lf 11476967587) (lf 117111478853827) (lf 136905372803241) (lf 3441009)) (node (lf 129205167055019) (lf 129207314800843) (lf 1974385) (lf 116560312827956))) (node (node (node (lf 810733705035423890) (lf 138554572243056) (lf 810733705035423890) (lf 810733705035423890)) (lf 66524279136309) (lf 122610110881943) (lf 3244301)) (node (lf 6241394717) (lf 1135011022429913244) (lf 69825364451407) (lf 3457353)) (node (lf 98967590576290) (lf 12027664488512367419458) (lf 15772246187) (lf 3539321)) (node (lf 12685025453) (lf 14832738507) (lf 25233924152) (lf 126456051843126)))) (node (node (node (node (lf 11275534473) (lf 1638472) (lf 11275534473) (lf 11275534473)) (lf 3288719401) (lf 1827023) (lf 1711436585126035516)) (node (lf 963857191877664914) (lf 136901614280873) (lf 1794139) (lf 3178789)) (node (lf 2080595991) (lf 140200551833759) (lf 811043) (lf 3359067)) (node (lf 1035927981531652258) (lf 1477220814650114056) (lf 139104396091597) (lf 109961363914776))) (node (node (node (lf 1543675923) (lf 119861129461846) (lf 1543675923) (lf 1543675923)) (lf 1499283) (lf 6107586579) (lf 17114587327)) (node (lf 6789122479188201341064) (lf 12819325099) (lf 999920078253801626) (lf 3309873)) (node (lf 2214846489) (lf 6644392003) (lf 1612345298024710182) (lf 3408231)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 15772475599) (lf 117659019165736))) (node (node (node (lf 29139004497941) (lf 2064508) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103861798) (lf 120960776315028) (lf 3326211)) (node (lf 120409073901723) (lf 8389107765) (lf 139103053766813) (lf 3350935)) (node (lf 1351717) (lf 112163609419970) (lf 1117024664621465768) (lf 3391859)) (node (lf 1417261) (lf 1053962173398221003) (lf 1657386792527724592) (lf 126455917625396))) (node (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 118761685827734) (lf 3162383)) (node (lf 10805813403) (lf 4228341807) (lf 12913288357382577569822) (lf 3293521)) (node (lf 30239724216359) (lf 127007083520195) (lf 68727060930667) (lf 3391869)) (node (lf 15906349229) (lf 14832738501) (lf 25233924152) (lf 138550679928886)))) (node (node (node (node (lf 147339658756124) (lf 136352864600136) (lf 147339658756124) (lf 147339658756124)) (lf 11216124826914795126824) (lf 1513271052884099148) (lf 140754468831420)) (node (lf 18143619768341) (lf 1116994424628740264) (lf 51133398278171) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 1144019321196232862) (lf 7315677253) (lf 3342685)) (node (lf 10920724715757726105608) (lf 110514274869385) (lf 1080994218401956012) (lf 1245208))) (node (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 51132995624981) (lf 141304358969585)) (node (lf 7969822190145161576584) (lf 855787295844155546) (lf 51133398294605) (lf 3473717)) (node (lf 10805821592) (lf 111063963566275) (lf 127558852591782) (lf 3539303)) (node (lf 58827831861283) (lf 58829979607107) (lf 17114652879) (lf 128654135607336))) (node (node (node (lf 10182836931263069331474) (lf 136354877866086) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12416639143) (lf 52232641470535) (lf 3482023)) (node (lf 981886983818403986) (lf 68723570810909) (lf 995415378645057692) (lf 3522881)) (node (lf 3557105701) (lf 1630279) (lf 1925227) (lf 3539315)) (node (lf 4094042157) (lf 5436448837) (lf 17248952553) (lf 138550545711156))) (node (node (lf 47830836387863) (lf 8120639541) (lf 136903762043093) (lf 3326223)) (node (lf 10805813397) (lf 4228309023) (lf 140202699612367) (lf 3375445)) (node (lf 56628540137507) (lf 118211393151171) (lf 7315742765) (lf 3539325)) (node (lf 4228259887) (lf 5436465227) (lf 136904835801273) (lf 117660227125306))))) (node (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 14966989007) (lf 1153058409375531192)) (node (lf 100615985504407) (lf 8120639529) (lf 136903762026697) (lf 3375385)) (node (lf 14832607389) (lf 34638576148511) (lf 1004422578034032798) (lf 3539285)) (node (lf 127004935774371) (lf 1035941177416278210) (lf 8389501005) (lf 3473791))) (node (node (node (lf 385055) (lf 1736788) (lf 385055) (lf 385055)) (lf 131953275027624) (lf 6107603027) (lf 25636626494)) (node (lf 101715094462613) (lf 1414164371881812010) (lf 12765570287955624935450) (lf 3522857)) (node (lf 10671579287) (lf 1441185969377509408) (lf 195720318304292) (lf 3375461)) (node (lf 101716705222821) (lf 119310502109321) (lf 16175161519) (lf 138548666662936))) (node (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608667668) (lf 1531270608053633044) (lf 3162371)) (node (lf 50031738707987) (lf 8389107771) (lf 68725718556701) (lf 3424567)) (node (lf 2886000675) (lf 5704851525) (lf 136904835915945) (lf 3285391)) (node (lf 129204227498147) (lf 129207314784459) (lf 1144046262452601006) (lf 100067638165556))) (node (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 1540282755446259734) (lf 3227913)) (node (lf 6241361947) (lf 139100905971869) (lf 52232909938767) (lf 3227975)) (node (lf 99517413531813) (lf 56630687899719) (lf 13355929156955920744490) (lf 3449251)) (node (lf 11611234469) (lf 7315628109) (lf 24831082578) (lf 117659958689846)))) (node (node (node (node (lf 145140366901257) (lf 116561655005256) (lf 145140366901257) (lf 145140366901257)) (lf 1433767) (lf 1695947) (lf 208915598639164)) (node (lf 118209782145171) (lf 136901614297257) (lf 977398781112287384) (lf 3408159)) (node (lf 2214846487) (lf 140200551866543) (lf 843875) (lf 3473751)) (node (lf 127005875298467) (lf 44535120453701) (lf 132507057873069) (lf 98966247473176))) (node (node (node (lf 1695919) (lf 136353669906516) (lf 1695919) (lf 1695919)) (lf 1482899) (lf 5839151171) (lf 17249067231)) (node (lf 101715094446217) (lf 12819341499) (lf 122610245001371) (lf 3260715)) (node (lf 14966579351) (lf 5033730115) (lf 1892455) (lf 3506533)) (node (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 17114734799) (lf 102265856147496))) (node (node (node (lf 29138736029715) (lf 1917034) (lf 29138736029715) (lf 29138736029715)) (lf 12148056213) (lf 121510599237781) (lf 3227907)) (node (lf 120407194837147) (lf 68723570860061) (lf 139103053766869) (lf 3359035)) (node (lf 1351843) (lf 117111747289283) (lf 132506789159081) (lf 3457393)) (node (lf 837765199746654370) (lf 129207314768067) (lf 202317723697232) (lf 117659824472116))) (node (node (node (lf 954848893111279762) (lf 139654083887216) (lf 954848893111279762) (lf 954848893111279762)) (lf 3825655849) (lf 122609976533143) (lf 3260685)) (node (lf 4093878293) (lf 1135011022027194524) (lf 69825364451359) (lf 3490121)) (node (lf 1368103) (lf 12027736550504854511682) (lf 129758144315562) (lf 3187075)) (node (lf 15906250925) (lf 15906480331) (lf 25233924152) (lf 128655075131446)))) (node (node (node (node (lf 13423018121) (lf 126457259802696) (lf 13423018121) (lf 13423018121)) (lf 7583703087) (lf 62127843434569) (lf 141304224653533)) (node (lf 963870386017198226) (lf 136901614280857) (lf 52233044189267) (lf 3227941)) (node (lf 4228112411) (lf 860289795624386718) (lf 7181492323) (lf 3391835)) (node (lf 1384489) (lf 1477224663142154248) (lf 139104396091565) (lf 116558433779736))) (node (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (lf 1532067) (lf 102157552558725185994768402) (lf 140754602934462)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 120960977551514) (lf 3375413)) (node (lf 2214830105) (lf 13356277955) (lf 15638257863) (lf 3424615)) (node (lf 1400875) (lf 8560262142083443753096) (lf 15772475567) (lf 119858042454056))) (node (node (node (lf 46731190542357) (lf 2080894) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973103861782) (lf 118761551593620) (lf 3350935)) (node (lf 120409073868947) (lf 8389107757) (lf 139103053717709) (lf 3375425)) (node (lf 3557072931) (lf 116561655931074) (lf 1080992019110232232) (lf 3424627)) (node (lf 3020251173) (lf 1679437) (lf 16175177961) (lf 128654940913716))) (node (node (lf 30238247673875) (lf 66524279136297) (lf 999917878962077846) (lf 3211535)) (node (lf 10537361557) (lf 4228341791) (lf 122610245099727) (lf 3342673)) (node (lf 56628003282983) (lf 118211393167559) (lf 62129722712109) (lf 3416479)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 141303956185305) (lf 139650191573046)))) (node (node (node (node (lf 1417373) (lf 138551887888456) (lf 1417373) (lf 1417373)) (lf 97318524526761) (lf 132505178595529) (lf 140754468700348)) (node (lf 18143619751945) (lf 1116994424628740248) (lf 52232909905995) (lf 3309863)) (node (lf 10805829787) (lf 1144019320927797406) (lf 7315677221) (lf 3162463)) (node (lf 10920724719606218145800) (lf 119311039013063) (lf 1135039063399170220) (lf 126454038577176))) (node (node (node (lf 10109185061857406386195) (lf 136353804124246) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1387141674337476644) (lf 46734814781461) (lf 141304224751857)) (node (lf 7969822190145161560200) (lf 1548349) (lf 68725718605909) (lf 3506485)) (node (lf 10805805208) (lf 1613893) (lf 136905372803303) (lf 3359083)) (node (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 17114652847) (lf 131952670539816))) (node (node (node (lf 10182981046451145187346) (lf 138553901154406) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12416639127) (lf 47834326425623) (lf 3514795)) (node (lf 981886983952621714) (lf 139100906021045) (lf 1135028616763703452) (lf 3547567)) (node (lf 3557138469) (lf 47833655337027) (lf 59930565173291) (lf 3252619)) (node (lf 4094009381) (lf 6241787981) (lf 17248952529) (lf 139650057355316))) (node (node (lf 47832447000599) (lf 31339638497305) (lf 119311441764505) (lf 3490067)) (node (lf 12684894365) (lf 8523341879) (lf 140202699612319) (lf 3391829)) (node (lf 56628540203047) (lf 127007486173379) (lf 8389533805) (lf 3359103)) (node (lf 3154468903) (lf 5436465223) (lf 140754200363224) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21de139827d0f8d 0x115a2f9c2730be5 0x63429e487980d2 0x21f6045847490f7) (w 0x1d8243fc1870a79 0x179c2f687530f02 0x220e32d87789103 0x19dc01448858c16)) (q (w 0x192c3b88676910f 0x5fc444c0030052 0xf2419e488b82fa 0x20521b8c371111b) (w 0xdec238488f868e 0x224e16a860c9123 0xc2431348958afe 0x226627e84b0912f))) (q (q (w 0x1644012489b879a 0x1dbc379489d8b26 0x17aa450c6f1113f 0x19d2451c6630ec2) (w 0x1e04361489f913e 0x954453c761114b 0x1dbc33448a98be2 0xc455c01d0c8e)) (q (w 0x15ba457c05b115b 0x191c00148b1879e 0x22ce32480530c8f 0x19ae00e864d0cd5) (w 0x18e431b46778cee 0x22de171889c916b 0x22aa45cc4d30049 0x1bf2455c00302be)))) (q (q (q (w 0x1bfc22248bb8cc6 0x1ae412048bd8cb2 0x13f401848bf8cb2 0x209a461c4ff1183) (w 0x22ec384488f911e 0x231e0bc8254918b 0x1cb2464c07f04ad 0x233629288cb8cba)) (q (w 0x1ce2467c0d70965 0x234e36488d18ea2 0x23563ce80590fa5 0x235e04180811115) (w 0x1ca446cc7770ec5 0x15962b9856491b7 0x2376188830f0061 0x12ca46fc1c30579))) (q (q (w 0xfbc30d48e18566 0x23963c086a091c7 0xc2473c19b0e66 0x1e0439f48e98422) (w 0x1584476c77311d7 0x23be28885791126 0x23c628885790ac1 0x23ce0c385470a79)) (q (w 0x23d628885730ac5 0x23de2df84130061 0x1b8247cc41311d1 0x11ca47dc6f10ede) (w 0x144c00148fd88fa 0x238a326c64d0c96 0x109c2f348e387da 0xfb41fc856e91ff))))) (q (q (q (q (w 0x149a480c10709c2 0xd1c29449038a1e 0x241e1fa8024920b 0x1adc484c7810e65) (w 0x9a40bc82430a6a 0x2436165823e9217 0x1abe34687470d5d 0x243e1bd848108e9)) (q (w 0x17c446cc8d90d71 0x244e23d84749223 0x10b4273836b08c1 0x1b9e3af86e6922b) (w 0x1c3448bc7670f09 0x246e230862d1233 0x244a48ec36b0a61 0x1d842fa491f86f6))) (q (q (w 0x198c36749218cc6 0x248e28785288d9f 0x17c43b186590e52 0x249e1b28530924b) (w 0x1d32494c4f908f1 0x17c2495c7650ece 0x24243b0492d91b6 0x1e043bf492f8a62)) (q (w 0x189c499c7611263 0x1af249bc5f5126b 0x24ee29489399196 0x1bfa49ec2950c09) (w 0x2506374893f8eee 0x1c144a1c7250d7d 0x1cb43a88702928b 0x1c124a4c447128f)))) (q (q (q (w 0x24cc2f7465f8cbe 0x25362d880309297 0x1984360494f8a06 0x25461e784b88d83) (w 0x254e331877f0c4d 0x11e24aac911047d 0x1394239495789f6 0x256e32c873492b3)) (q (w 0x17fa4aec8a50d6d 0x23943bf495f8902 0x258e23e860292c3 0x1dd24b2c47d0c09) (w 0x25a63b189678eee 0x1d4a4b5c5f50c1e 0x25b62f386b70f02 0x183a352c65d0d49))) (q (q (w 0x1094223496f858e 0x198c3a485d092e3 0x1dfc31449738efe 0x24cc31449758cc6) (w 0xf3c25b49778bde 0x25d64ba86b692f3 0x24f24bdc57f1205 0x1d942f6497d8aa2)) (q (w 0x196c3b2497f8cb6 0x1b0c3c086d69303 0x260e2a585fe8daf 0x1a8248bc9170c4d) (w 0x165c01246a1914a 0x261e3bb8728930b 0x252c31249898dd2 0x1ae63bb86b89317)))))) (q (q (q (q (q (w 0xa2c301498d8db2 0x264629f85fe931f 0x18da45dc8bb0efd 0x228c3bf494f929e) (w 0x265628785329327 0x14c24cbc50f0a69 0x220c38049998a1e 0x267644186ba9337)) (q (w 0x1c9a4c2c5951309 0x1984353499f9262 0x268614586048d4f 0xe1a4d1c57f0c15) (w 0xb2c15449a5866e 0xa432b867c934f 0x1c7a33ec7230caf 0x1654012471f8ede))) (q (q (w 0x26ae2bf860c9353 0xd9c29849ad858e 0x26a24d8c517135f 0x1c9a4d4c2e705ca) (w 0x86c0d049b39212 0x26de3c08708936b 0x1182386c7670e19 0xbfc31449199232)) (q (w 0x26ee3c087269373 0x22524dec939048d 0x24c43b949bf8ef2 0x14a24e1c60b1383) (w 0x1976381865d0e5a 0x180a396c2970c01 0xbfc31349c5852e 0x272649f8762938f)))) (q (q (q (w 0x17aa376c7510dd9 0x273632c89cb8ec6 0x17aa37fc4470dfe 0x9f42f749cf91b6) (w 0x274e23f847493a3 0x1d4c2b0849f0bcd 0x184c3b986630e7e 0x1cfe26a88b8893f)) (q (w 0x11e402384d501b1 0x20ca45cc4b90962 0xd624eac84308fa 0x120441b49d787ea) (w 0x16b40c849d9902a 0xfd41a949db8a7a 0x27760c681b286a7 0x26124efc0490125))) (q (q (w 0x278630f861d09b2 0xbae176801f05d5 0xbb619c83eb06b1 0x149a378c76f0de1) (w 0x251c22149e39272 0x1dd24a3c3470a4a 0x279630589cd939a 0x14944f3c8850e55)) (q (w 0x27ae02c824093d3 0x11124f6c2d50c1d 0x182a3b5c76b0cbe 0xd9c23049ef8af2) (w 0x191e324864693e3 0x1d8c32c87751125 0xd1c29246498be2 0x27d602c844493e7))))) (q (q (q (q (w 0x22143b249f7884a 0x27e614185ee8ecb 0x8fa334c6690039 0xc924fdc27d0582) (w 0x228c39949fd8582 0x25c602c89709147 0x11924ffc5791125 0x76c1914a0180fe)) (q (w 0x19de33b802883b7 0x1a74325c7710c95 0x15cc2924a038006 0x1b1a503c511140b) (w 0x282e12a8a09922e 0x18fc30d4a0d85fe 0x28462bc860c941f 0x284e29f863f0c01))) (q (q (w 0x14442bd83490a49 0x229e45382568af7 0x2856214842b1159 0x95a29ac1790a69) (w 0x286603f8a1785e6 0x191a50dc4e50961 0xd142924a1d885e 0x220e441872a943f)) (q (w 0x2842510c1990ba1 0x198436e4a239106 0x27cc1a389488cc3 0x289631d861a8dbb) (w 0x12e2513c63b0c39 0x14442934a2987a6 0x196439485269457 0x220232cc5ef0ec6)))) (q (q (q (w 0x273c2934729884a 0x28b62128444939f 0x1ada517c2950c01 0x10942214a31936e) (w 0x28d625d861a9467 0x110a51bc2bf047d 0x86c2e84a39868e 0x28c651882409477)) (q (w 0x1fc331870908c5 0x1fc23147098dfa 0x28fe4db8760947b 0x67a520c297017d) (w 0x2314221419f8436 0x10941b3834708c2 0x1c2c3bb87549487 0x198c3a985e6948b))) (q (q (w 0x1c4439286ca948f 0x292e16082a89493 0x2936287817d0a65 0x1643b5c76b0be1) (w 0x8fc49c8904949f 0x1d9c39b4a5182ba 0x1b1a52ac78514a7 0x9543c286c78ece)) (q (w 0x1d5252bc2ff1372 0x179c299895b92b6 0x5e42994a5982f2 0x297602c824294b7) (w 0x1bf252fc4810c09 0x15c42924a619212 0x29963c2862494c7 0x189232dc7370cb6))))))) (q (q (q (q (q (q (w 0x12144e24a679326 0x1b0e4dd86c294d3 0x115a4ddc15d1205 0x1a41504a6b867e) (w 0x22c4e942a1853a 0x29ae0268a6a93a7 0x1872536c35d0a61 0x14c2537c2bf0ae2)) (q (w 0x57411f4a718a2e 0x29d614880bc94e7 0x17b24bfc97f0ef1 0x27043124a778eca) (w 0x183a53dc60b14f3 0x1dcc4d14a7d9382 0x1d22331c77f0cc6 0x1dfe3bf8a7f8f02))) (q (q (w 0x1b0411f4a818b9e 0x183c0ae8a838efa 0x2a1e4848772950b 0x17b43b2c57f0ec9) (w 0x67447287529513 0xb2c30747538bce 0x2a2e158856e91cb 0x12e2546c57f0c29)) (q (w 0x2a3e1e788b10576 0x2a4600380d71451 0x14c2549c5750c15 0x1c3c54ac7510e72) (w 0x1ce44cc4a9788c2 0x24bc2f547398ea2 0x1d963b285ea925f 0x95233cc6790051)))) (q (q (q (w 0x187254cc25711ae 0x229437e4a9b857e 0x292412b4a9d84ae 0x1fc1388a3d05fe) (w 0x2a8648c8624953f 0x15cc5154aa386ce 0x2a9e1b38998954b 0x902554c2f90c4d)) (q (w 0x110a4a1c7051286 0x1d3a4e4c5eb1392 0x12ec3b2474f8ea2 0x2ab652a86289557) (w 0x2411d4aaf9332 0xe1c559c0071563 0x24864908732956b 0x1da255bc8d10e1d))) (q (q (w 0xd1c22547398e72 0x143c2bf89f29573 0xe04049847893e7 0x12c06c4abb800e) (w 0x1c0238a28957b 0x2b0639c85ea957f 0x95a366c6df0d99 0x2b163bc8ac38d8e)) (q (w 0x1baa563c47b1121 0x99c56246eb8ece 0x2a543c34ac993da 0x1c943c48624952b) (w 0x1d9c3954acb8e22 0x110c44287008e57 0x1d9c3804885868e 0x22162bf88848e03))))) (q (q (q (q (w 0x952566c1551205 0x19742214acf91a6 0x179c52284608cbb 0x2b4e081898495a3) (w 0x26ce29889b30a49 0x212642484871025 0x8fa56ac33907a5 0x23343ac4ad79272)) (q (w 0x19d256cc5e7119b 0x256c29846758ede 0x28f256dc3670bce 0x12da522c5e7148a) (w 0x144442c4add81f2 0x2ad423c4adf8a1e 0x57456b89ba956b 0x2b86281863695af))) (q (q (w 0x2b82571c031062a 0x2b5a570c03111ba 0x233447f4ae584ce 0x11f422a48cd868e) (w 0x1edc46687b295cf 0xc2574cadf0f62 0xc5431b4aeb8626 0x2bbe1a3865c95db)) (q (w 0xcec1e94af182ba 0x260e240898295e7 0x2bba51cc4271471 0x14040184aef884e) (w 0x1c943ad4af58a06 0x109c221870511fe 0x11e42698af28e0b 0x4a409684b30972)))) (q (q (q (w 0x18dc2d185b10062 0x2bce2d7863d09f2 0x2b3e0bc8acf0a61 0x3429289890729) (w 0x1f8c3c88989868e 0x26243cf4af78fca 0x2bdc5678829102e 0x99414a8adf15d2)) (q (w 0x26262b885d70c02 0x110c4a0c9410729 0x1eec2138347001a 0x20a442388170f3e) (w 0x1c9439d853095d3 0x9bc56746ef8dde 0x1bbc1ca473b8f22 0x2b3a377c347001a))) (q (q (w 0x2be63f18af7850a 0x2be43778af70fc9 0x256c47f46ef8e76 0x1bbc3db87b30a62) (w 0x186c25d8adf15d2 0x289c12486010a9a 0x11e4242835d1312 0x16a44c18ab508e6)) (q (w 0x16bc46e82f115e6 0x4b447e85a3062a 0x16bc018863d0a06 0x1bbe3aa85e68493) (w 0x18f44a785b10491 0x153451742498b5e 0x1d5617982548e77 0x143c4a348ff84de)))))) (q (q (q (q (q (w 0x253e1638804928f 0xc724adc63d0bfd 0x8c17449898262 0x135c0124ab58042) (w 0x245c39b4ae989b2 0x245e54088968e6f 0xc6618d802b0631 0xc6e096813111f9)) (q (w 0x7d407c88e30049 0x187c540c4b30962 0x7c2ce4af3899e 0xc241544af78042) (w 0x1b8e3b786e295f3 0x16662cc80230b35 0x166e30689670e95 0x17942324afb8ba2))) (q (q (w 0x2bfe216882495fb 0x1cca580c3cb0679 0x15fc57d473394fe 0x2bf657e853094ff) (w 0x2c0e109816f0355 0xaf2582c37308e1 0x227c0144b078392 0x1ddc3ba860c913f)) (q (w 0x2c264e0860c8eeb 0x2c2e009848d0179 0x1ca0a6c14d02d9 0x181a586c04301ee) (w 0x952587c551091a 0xa588c1fd03f6 0x166c2e7464b8c96 0x2c4e4b3870a8b37)))) (q (q (q (w 0x9ac12c8a4908cd 0x15d43064b1580fe 0x2c662f28524962f 0x2c6e274842d08c1) (w 0x19c600e87210ce1 0x2bf258ec0f10481 0x19d40144afd86ce 0x16342c780248ceb)) (q (w 0x2c7e3ba87628b1b 0x1aea3a0c7770e81 0x2c8611f86bb8ece 0x17ba591c013017d) (w 0x1d443a24b1f963e 0x1d4613588c88e8b 0x178a592c38f0b9d 0x1dfc3134b278812))) (q (q (w 0x138c01182ee8eff 0x7941124b29820e 0x2b561f58ad49657 0x2c2a0a6c1e70299) (w 0xa645874b0b8532 0x293e1418a4e961f 0x23324d9c50f1365 0x193c0014b2d8a22)) (q (w 0x194632880028c9f 0xa329c6530005 0x19bc00e40038caa 0x19b6336801c8cab) (w 0xa200ec6730039 0x19fc01f40298cf6 0x19be347811c807f 0x81208ec6910239))))) (q (q (q (q (w 0x1be421b42058d66 0x10de37d84368ce7 0x179a33dc7590bcd 0x1d6c2f3467f8eae) (w 0x179e3ae85e68d1f 0x1c62348c7250e21 0x1c9401f46b38e4a 0x1b4e36f86d2807f)) (q (w 0x1c5208ec6df0239 0x1ddc36846df8f02 0x1be63bb87168da3 0x19fa377c7770ddd) (w 0x1dbc34d467f8ece 0x1aa63b786a88d37 0x199a355c7710d55 0x1d7c34146678ebe))) (q (q (w 0x1a5e3af86968d07 0x19ca327c75f0c9d 0x1d1c32846738ebe 0x19563a386548ca3) (w 0x194a37ac7210de9 0x1c8401446538e42 0xe36a80028053 0x2caa00ec6d50039)) (q (w 0x1b5c1914207840e 0x9bc0bc82550dab 0xf3c19e46d785e6 0xbcc13783228df7) (w 0x1c5613c8a728e23 0x121c38bc5450c09 0x1c860ae890c8e33 0x36222fc45f04b1)))) (q (q (q (w 0x267430647258042 0xb2c2bf87210e8f 0x1d5e03480b88e43 0x1d6622b810508a5) (w 0x1d6e142826f0f21 0x1d6c3d682710f19 0x94411681688eb7 0x1d7e09780988ebb)) (q (w 0x14123b3c12f0129 0x1432282c509005a 0x10542e485098056 0x172429b84748edf) (w 0x1054285802b025e 0xc2431447718a0a 0x15fc2bc88628eef 0x2cae28885248f03))) (q (q (w 0x1492597c9b90fc1 0x2cce56f8b318af2 0x36259acb2b10d1 0x15e44344b378256) (w 0x18a259acb351673 0x2cbe5978b3b85f2 0xe2a59ec5170a65 0x15e43f74b3f8822)) (q (w 0x2d0e03f84669683 0x2d1640282f30551 0x101e20384110769 0x11d2281c5030061) (w 0x20da5a3c457066e 0x2d2642b884509d2 0x1eb238ac2c10e29 0x1f1a5a5c7ab04da)))))))) (q (q (q (q (q (q (q (w 0x2d2e5a582770502 0x9f43d54b4d8bda 0x25d438a4b4f850e 0x143c377497585f2) (w 0x2d4e1a4844296a3 0x1c5251ac5711469 0x186a5aac5e70d82 0x238c19e83f707ea)) (q (w 0x2d66377878296af 0x1e0c59d4b5b8eee 0x2d7e148860096bb 0x20aa5b0c64f0d15) (w 0x143c28888290b66 0x1b5e10d86d696c7 0x2d96523876113a1 0x2d9e148848d0c05))) (q (q (w 0x17fa5b4c53f1099 0xbcc3fb4b6b8a8a 0x2dbe06388ac96db 0x122c5b8c2910c05) (w 0x2dd629f860096e7 0x194602f86510d09 0x95a5bbc4130709 0x1a0c3454b798612)) (q (w 0xc8a5bdc0cb00be 0x1e2a5bec21b04f2 0x41c26e4b7f8cc2 0x2e0e0bc8b3c9703) (w 0xc8a0acc159047d 0x10cc3774b858436 0x11ca28dc51b170f 0x2e2e23f8b898116)))) (q (q (q (w 0x1ae42948a6b0485 0x11f42ff4b8d930e 0x17b44998776971f 0x2e465a785ec9267) (w 0x25de17c828712ed 0x23f25c9c4350c9d 0x1ada5cac4e500ea 0x2e5e17c871512a6)) (q (w 0x2e663e987b910ae 0x2e6e214842b0c8d 0x14a25cec95d0e29 0x2e7e12185e5087e) (w 0x2d4a5d0c6d30f15 0xce456e4ba3897a 0x121c1fb8355004a 0x7d4267845508b2))) (q (q (w 0x12dc0218b36974b 0x2e94081802511c6 0x187c30d81f515e6 0x103456a4af3899e) (w 0x2e9e44e861c974b 0x2a0630f8a810c35 0x9025d4c15d0a59 0x109433f4bab80b6)) (q (w 0x2ebe2128462975b 0x2daa5d8c481076d 0x144441d4bb3891a 0x32c35781c0976b) (w 0x2dae2408b6a8d5f 0x1daa5dbc3470a59 0x12ca5dcc42b00a6 0x13dc0184bbb8182))))) (q (q (q (q (w 0x8cc11a800a977b 0x2dc62428b70977f 0x6725e0c4251085 0x3e3338173001e) (w 0x95c314807512b1 0x192a0b9c6c50f06 0x1ee2333c4290856 0x14543264959972e)) (q (w 0x28e02b80a28c9b 0x2a825cbc5110fad 0x143c5284aa189e2 0x2f0e468867a94a3) (w 0x2f1621580530889 0x7025e3c4851711 0x10c4231455f8abe 0x122c3014bc9806a))) (q (q (w 0x132432a871a9797 0x1c6e4a987728993 0x1832454c1791151 0x7641534bcd8b12) (w 0x2c725e7c2cd0c1a 0x3dc22c42c98592 0x3dc021806c963b 0x2f4e09584b697a3)) (q (w 0xc25eacbd1096d 0x2f662da8bd78b6e 0x7025edc8970fd5 0x2f4c2584bdd8d52) (w 0x2b9c5e884b297a7 0xcdc1cd835497bf 0x2f8e59b84b697c3 0x2df25f2c50f0cfd)))) (q (q (q (w 0x2f9e17c8b7d8582 0x29d2448c4811121 0x1c5a53ac08b090a 0x10b43774717891a) (w 0x2f407e813a97d3 0xb2c4d54beb8176 0x2fb64b381729357 0x2a561b28a950c49)) (q (w 0x23925f7c99d0481 0x259c362499d933a 0x2fce35d824097e3 0x11520a5c14b0abd) (w 0x11ec229455f899e 0x6dc06082aa97eb 0x2fe65e8845897ef 0xfac1aa4bfb8966))) (q (q (w 0x16042ea4bfd8672 0x15fc51089028bab 0x16143064a21932a 0x14fc30242cd859a) (w 0x14c42f284608b0b 0xb045c24bff86ce 0xd242c08ba8970b 0x22ce45986689803)) (q (w 0x300e20d801d0ded 0x281a602c5170ddd 0x1d3c2e74c07868e 0x302e465867a9813) (w 0x281c606c99f0c49 0x25164a28446981f 0x2ffa552c15d1549 0x13ca5ffca530e1a)))))) (q (q (q (q (q (w 0x232c55244f38cfa 0x7d4174467d8d7a 0x27ae13d89ea9823 0x1a3a609c2170645) (w 0x1b4c3be4c158cbe 0x306613c8720982f 0x70260dcc090ef5 0x17a0ebc14503ae)) (q (w 0x23641204c1d84f6 0x1b246cc05913f2 0x109c2524c1f8082 0x11d420889a49843) (w 0x2fd61a88bf49847 0x6c2612c04f0481 0x1192613c18d051e 0x9621afc42f06be))) (q (q (w 0x221a614c2570406 0x24a615c4030236 0x1ccc2e84c2d824e 0x15fc10181fd132a) (w 0x3cc0ee866a985f 0x182c3068c2f1856 0x232c498877b0c4e 0x10641c785250e4e)) (q (w 0x143c2bf85cf0ba2 0x30ce3358c2a9863 0x77c1a280f3185e 0x1494305860d0c4e) (w 0x1cac4b389311206 0x15fc3a6874b0e92 0x1492618cc310a1e 0x1e1c395874f164a)))) (q (q (q (w 0x15fc61886250f0a 0x224c0b04b258a1e 0xf8c07986710d32 0x182c30681df0286) (w 0x240c29289951442 0x1cac52989670e9e 0x15fc3c287830f0e 0xf7420d4a218a1e)) (q (w 0xf7c20d4c318806 0x1494465877b0c16 0x173c33a86f31862 0x30bc08d850f0afe) (w 0x18942018b250c4e 0x77c61943df9442 0x182c30683e301e6 0x1cac4b389030a4a))) (q (q (w 0x15fc1ef874d0e96 0x189c61786250a1e 0xc842e843df9442 0x294c4b3874d0c1a) (w 0x189c1ef85310e6a 0xf7e2bf850f1442 0x2f32510c5150ddd 0x55c45542db85b6)) (q (w 0x2c961ec834a9157 0x2f362888c0b1549 0x30be51d89870e95 0x2c82618c5110a4a) (w 0xb5413c8c3382ba 0x7fc0a381be986b 0x173c49585ec986f 0x30e616386d69257))))) (q (q (q (q (w 0x1b1261dc2d515ad 0x1fc3d448bf917e 0x30fe37786c4987b 0x31063bc872b0a49) (w 0x111a621c3370715 0x311621280591286 0x92623c0d1096d 0xb841718c4987ee)) (q (w 0x2bcc267861f0c36 0x941fb861a9897 0x313617082e315d2 0x186c17282e7120d) (w 0xb9c01249078c3a 0xdac4444c4f85ca 0x57c5154c5186d2 0x314e092813a9457))) (q (q (w 0x12ca62ac40d096d 0x315e09d811f18a6 0x231651e88c513e9 0x22b24faca470ee5) (w 0x16c62cc3490686 0x316e5e2815f02ae 0x4ea62ec5510c09 0x317e05f80bb0242)) (q (w 0x311613d82c11889 0x318659086db0645 0x28f2631c15d0436 0x28c621280591462) (w 0x1b4425980c115f1 0x1a3c3488a0095f3 0x86c3884a0186ce 0x1d1e3a382408e23)))) (q (q (q (w 0x22b2632c2d50481 0x180a633c5130a2a 0x31ae2428c698532 0x241412185e51289) (w 0x191a4a2c15d068e 0x4ea636c5130a2a 0x31be05f80bb0112 0x95436488d10a65)) (q (w 0x582638c50f02f2 0xaf2639cb9b0d2a 0x196263ac1310256 0x1966140815d0a22) (w 0x24fc377851d0885 0x95228ec9670c16 0xb4411f4c7785fe 0xb2c58f4c7982be))) (q (q (w 0x31ee163860c963f 0x11ca63ec2170ba1 0x3ac1914c7f8906 0x109c22240eb864e) (w 0x236614188d89903 0x1d82641c51714b1 0x13fc2584c85948e 0x32264528258990f)) (q (w 0x962440c5111101 0xcbc1df4c8b8d9a 0x323e2878ad0991b 0x133c22c4c9186ce) (w 0x28fe51f84649927 0xc2e185807b04ad 0x2c5264ac3e30c15 0x1c2258ac17906ce))))))) (q (q (q (q (q (q (w 0x1c2621389f709d2 0x250e02c894313ed 0x90435d877913d9 0x325e28b868e93ef) (w 0x1812615c64b1855 0x48404c4c998a8e 0x99c17989fc9937 0x13c41b1846093fb)) (q (w 0x13c61698baa86c7 0x99c17e808304ad 0x327616a83229757 0x1b1264fc4e914ad) (w 0x66464e4ca196a2 0x198411f82550333 0x1e143c586bb0d8e 0x328e16a82ff04ce))) (q (q (w 0x14c2652c211063d 0x314c2394ca78806 0x168c3224ca9816e 0xb440ed823e9957) (w 0x566168815883b7 0x32b621384bf0889 0x183a657c63f1321 0x18f44c84cb1897e)) (q (w 0x32ce03f8bae9323 0xe641ca83ff0839 0x10ae21586ee996b 0x8fa65bc1fb0645) (w 0x80c65b4cb98286 0x32ee25d860a996f 0xc8c30689670db1 0x86c16a8afa997b)))) (q (q (q (w 0x33062ee8636997f 0x330e08881130c51 0x309a662c4150961 0x18ec31b4c278a8e) (w 0x33262748628998f 0x14a2665c4e908c5 0x332a666c3410a26 0xb0456b4ccb885a)) (q (w 0x31417b811c999f 0xd1c4a48944823b 0x33463bc88929293 0xb5e2c482d70c19) (w 0x25224cec99d1219 0x33562128cd380b2 0x14ca66bc1570485 0x100c2314cd982ee))) (q (q (w 0xd0c4554cdb88ca 0xb5430a4cdd8692 0x3386181862a99bf 0x255254fc425153d) (w 0x144432e495584da 0x339607c80d899c7 0x17aa673c489016d 0x12240364ce9990a)) (q (w 0x33b62888ce899d7 0xd52604cc090ed1 0x228c4d84cef87ee 0x316e62d8a2c99e3) (w 0xaf2679c2691875 0x19da67ac10701f6 0x231c41c4cf78432 0x1f6436b87c899f3))))) (q (q (q (q (w 0x33ee3d587d50f8e 0x95c0bc807f0f3d 0x1b267eccf904aa 0x99c12a4cff8206) (w 0x315662a84b29a03 0x340e2f688db140d 0x1fd2682c51f047d 0x24a683c80b0eaa)) (q (w 0x3426563891f025e 0x287a685cb750fd9 0xb9c30f4d0d8b0e 0xb8c4c24d0f913a) (w 0x2e4a688c61f0c36 0x41c0124b938866 0x11f42294d1387f2 0x13ec06984b29a2b))) (q (q (w 0x1ace35987889a2f 0x1e2614a82970029 0x2a68cc5471279 0x347611b8d1b8472) (w 0x4141a9800700dd 0x347e330832286a7 0x1802690c5730ac1 0x34962a68d23851e)) (q (w 0x278e0ae89e30e29 0x8ac11482c70fc1 0xed462183b69a4f 0x34ae03484549a53) (w 0x2fc05e80410131 0x34be0a881909a5b 0x34c62168b591991 0x34ce37786c51191)))) (q (q (q (w 0x12da69ac9b713e1 0x1dec44a4d3781ae 0x294c2984d399196 0x15e44f38b329a77) (w 0x34f62bf89e893cf 0x149a341c68300b9 0x236c2944d3f8af2 0x15cc4e74d418bd6)) (q (w 0x35161e784b09a87 0x26d26a3c2ff1191 0x91a4dac00d050a 0x1c8c27a4d4980b2) (w 0x30d43bc47238cae 0x27226a6c8931a97 0x85c67b4d4f884a 0x3546148860499ef))) (q (q (w 0x183a6a9cca31371 0x2ffc3c244c7898e 0x355e07683249aab 0x186a6acc47f08e5) (w 0xcec1c34d5b8b16 0x1dfe3bf8a3a9abb 0x143c0bc87370a65 0x160c3344d5f85fe)) (q (w 0xa1e14385ec9ac3 0x16120eec1dd0439 0x1a740c24d638916 0x2c6658c8442830b) (w 0x14926b2c00700d9 0x359e3b1850f130e 0x35a631382031329 0x1c2a6a1c5111a85)))))) (q (q (q (q (q (w 0x280c0c04d6b8dde 0x14540a185269407 0xca40fe821c9adb 0x15fc67941fd864a) (w 0x12240348b22843b 0x261c58c43298526 0x122422a4b19927e 0x35be645873c9647)) (q (w 0x340222fc45f1479 0xb2c3064d7185fe 0x21fe1c2887e9ae7 0x9026bac2c70e21) (w 0x1d1a6bbc05904d6 0x17f405b4d798596 0x3414281a09af7 0x35f649f8a328343))) (q (q (w 0xb546bfc267047d 0x30b60238c2c9b03 0x52a6c1c40b1ab9 0xcbc592414b83b2) (w 0x56613c815883b3 0x3482592c279199d 0x9ac5184ccf8a22 0x34863118b989463)) (q (w 0x136e26d802109bd 0x137e2e0802f0b85 0x28aa2e0c0f70049 0x1574599457d8afa) (w 0x28ae1388d468b87 0x3482599c5731861 0x168c41e4c31832e 0x34862bc857f1076)))) (q (q (q (w 0x2b5a6a3c20f0061 0x1ed416a857f04f2 0x29845194d85907a 0x22fe45f88c894c3) (w 0x1f0c40f8b0f0f4d 0x362610885c49b0f 0x2e1638a898d1709 0x1c2c5d788d71329)) (q (w 0x1bbc1b5836911a2 0x10942878c8f0cf6 0xbbe08182ee991f 0x4f407e80130175) (w 0x2f0c5384d8b8276 0x363e04484729b1b 0x12c407d83f509c5 0x108a6c8c2ed0972))) (q (q (w 0x138a1f4c40507d2 0x12e425880fb07e6 0x55c457440587d2 0x84c0d64d938852) (w 0x209c25f88449b2b 0x36662878d3c9b2f 0x1f526cdc50f0a49 0x11c06c4d9d9332)) (q (w 0x368602c8d789b3f 0x138a6d1c57f100d 0x3ec06c4da5803e 0xc5a6d3c4b90962) (w 0xb1c67d4da9825a 0x9e43d64dab8f92 0x5743d74dad84ce 0x200c10e87e09b5f))))) (q (q (q (q (w 0x182a10ec8070f5e 0x99c50b4db193ea 0x36d61f683d29b67 0x2cc26dbc3671365) (w 0x270459d4b318a22 0x23c26ddcc7b1b73 0x29e44f74dbd8772 0x1bbc3c1862c9b7f)) (q (w 0x370e0c381b09b83 0x371655489c118f5 0x1f624a0c00d1281 0x2e643e44dc787be) (w 0x34f42f288849b93 0x6a400a4dcb868e 0x32162128c848353 0x2f726e6c1b703ed))) (q (q (w 0x15d43348cb7028e 0xaa415383e701ce 0x25bc63d82cd04aa 0x1d8c3688967058e) (w 0x1db43308761114a 0x584329869897bb 0x10641a283928d33 0x373e4b389ac8727)) (q (w 0x12ca575c31515d5 0xddc2384dd18252 0x375616387c89ba7 0x367a6e8c1311ba1) (w 0x8dc0054d9f824e 0x102c19d83d09baf 0x26c455b846687a3 0x343c30d446786ce)))) (q (q (q (w 0x13546278ba6956f 0x9cc54c4d0f89a6 0x8340e74dd985e6 0x133425b41cf8ade) (w 0x377655689949bb7 0x64629e820f0321 0x9540cd8321047d 0x1cc445286a70d82)) (q (w 0x143c0ae85290e4e 0x24a0cdc26902f2 0x1a9e23983218082 0x12c46efc0fb1b3d) (w 0x103c6f0c4b91252 0x11e424180929bc7 0x123400a4de588e2 0x379e2a283b1075a))) (q (q (w 0x37a60fa81f304a1 0x37ae53888d304ad 0x2f761398bdd0bd9 0x37b63f581791099) (w 0xc26f7c2ff10dd 0x7c40b64df189fe 0x34fe2888d3e9be7 0x1a46fac10108a9)) (q (w 0x37e623f84569bef 0x37ee26884cd0049 0x26042f98b3b0fed 0x17ce3b989310ef2) (w 0x14a407783e50cd9 0xc2077c23f0486 0x37f62d283e58b4e 0x31da6ffc4150061))))))))) (q (q (q (q (q (q (q (q (w 0xc2700c26f02e2 0x18ec6884e038256 0x27841708ae89c0b 0x1f9a702c63b1c0a) (w 0xb840124e0785fe 0x2742171c2e31c13 0x27ea705c7851302 0xc2706c27d1222)) (q (w 0xbcc5ee41cb8396 0x2dde5bb853c97bb 0x383e30f89a90c35 0x313a32dc65b1679) (w 0x384630e861b09ae 0x384e243854b12b5 0x38564f089a91c21 0x385e14482730f21))) (q (q (w 0x121c70cc28f0c09 0x11f42384e1b8aa2 0xa4414780149c3b 0x271424685569c3f) (w 0x146454c4e218e5a 0x189a711c6c70cfe 0xf1c0124e258f0a 0x389e25984b101a2)) (q (w 0x2b9c68a81031891 0x38a62d780309893 0x28fe2128a3f0bd5 0x8bc715c22d0015) (w 0x5440a781ae9c5b 0x38c657a84789c5f 0x16f4719c5bf0061 0x6c40f582249c6b)))) (q (q (q (w 0x16c47144e378366 0x38ee082806e9c73 0x25bc15484bb1775 0x38f632286369777) (w 0x19b271fc21b15f5 0x16b401846978d2e 0x28a721c5ab1c83 0x4c447440a3826e)) (q (w 0xee42514e45882a 0x39266a3853c9c8f 0x2a725c0911c69 0x1643a34e4d8702) (w 0x394604382629c9f 0x39561468e53862a 0x395e2a4837510f5 0x396657a818904c5))) (q (q (w 0x396e22b875900d9 0x374a72ec3150061 0xb2c58b4dd388f6 0x398606a80309cbf) (w 0xaa2731c2330015 0xb2c6b98e65982e 0x39a62b98c2e9ccf 0x15d465f4e6b954a)) (q (w 0x39be49f84429cdb 0x2dba738c63b1c29 0x1a46fc4b6f8186 0xe0c04480309ce7) (w 0x94273ac47108e6 0x2ba46278e7782ce 0x39cc034845507ea 0x11fc6954e7988fe))))) (q (q (q (q (w 0x9f44bf88949cf7 0x5960b28dc292ff 0x28cc22184271069 0x244648882409b87) (w 0x12da73ec459009a 0x117a73fcc5515aa 0x187222fc70b0d8a 0x110a740c2e50b2e)) (q (w 0x24145e2844b1b26 0xd1c4c3893f0af6 0x363628b8d8c8897 0x221a6c9c7410e69) (w 0x2652182c305060e 0x9e40ce43079242 0x144456c419d82ba 0x134457349218ae6))) (q (q (w 0x49c02380989d07 0x3a1e1158bd09d0b 0x1f643eb82731a05 0x20fa744c7db0f8e) (w 0x17ac3f987a50ea2 0x20ea745c6c50ec6 0x219a746c83d140e 0x3a3e4368875181e)) (q (w 0x214a748c5111a81 0xf7c4264e938bd6 0x3a5e321861a9d2b 0x18a474cc99f0a49) (w 0x21ac32c87d89d37 0x216274ec8630f7e 0xd9c40d4e9f9666 0x196c4314ea190b6)))) (q (q (q (w 0x1f72751c86f10b6 0x217c3e187f50336 0x20f475089b29d4b 0x3a4a4d9c78110b6) (w 0x18a4753c7851302 0x17ac46d8b349d53 0x170a46dc87310ea 0x21944388627133e)) (q (w 0x1f5c0ae87bc9d57 0x3ab656f85290b86 0x1e143144eaf8e56 0x13f425a4eb19d5e) (w 0xbb401080d9063a 0xb4004800506b2 0x11c2759c237005e 0x1fea75ac3a50736))) (q (q (w 0x1ee275bc7fd084a 0x109441e4ded9bda 0x3f40394eb9905a 0x1f5275dc0bb017a) (w 0x3af63dd880316fa 0x1f3c3eb89b10f95 0x241aa4ebf8faa 0x3b0e50388669d83)) (q (w 0x1492762c9871d59 0x3b0c4364ec78f02 0x261c763cec71d87 0x3b2e1d284549d93) (w 0xf0406c80f71d82 0x1427e84b118aa 0xf067598237005a 0x362759cb991015)))))) (q (q (q (q (q (w 0xf7c4034ec181ee 0x3acc5cc880d1006 0x3b3e017831c9d9b 0xf0611b83c1005a) (w 0x3b4609881290969 0x1e4a769ceab10e5 0x236640487fb11b2 0x3b565cc8b4d1011)) (q (w 0x1f944148d5f0f65 0x1c9c4848b3c9daf 0x21a43fb8b3502f2 0x3b663e2887510c2) (w 0x3a7e3dd8e9f10b5 0x17b276dca551705 0x15cc4364edd9c2e 0x3b1a76fc78110ce))) (q (q (w 0x3b6431487850e56 0xc2763c4e515be 0x3b2c1aa4ee18622 0x3b961368d029dc7) (w 0x119a773c6410c05 0x2c5441e446780fe 0x1efc40d87f10f46 0x15d457d4b1590b6)) (q (w 0x1e9c23387f495f7 0x207c433885f1082 0xf046e888e89dd3 0x218459c8cf28783) (w 0x3ac43ef87f70f8a 0x34e459a4cf39d4a 0x1e0474d87df10de 0x18a42b98e989a73)))) (q (q (q (w 0x34e443a886710da 0x33ce56f8cf30a9a 0x34e61cd833706ad 0xd5c1ad80070e49) (w 0x2cd659a88748e4b 0x31ea74cc3df10d5 0x1e043064e9b9106 0x219c502886c9d63)) (q (w 0x3bae74a8850940b 0x11c04a8ec1017d 0x17ac7648762812b 0x2b7c776c8531d93) (w 0x3bc63bd8c7a9ddf 0x149456c88cb1d6e 0x320e2128c829de7 0x3b0277ac26108e9))) (q (q (w 0x10945e64ec18086 0x21a4503886e9def 0x3bee67286209df3 0x1394754cea911b5) (w 0xbb444c80309dfb 0x8441768ed1063a 0x9f413387f29133 0xbb415b84b69da3)) (q (w 0x5ac0fb48999132 0xfac19c8ee29dff 0x39fc0948ec10962 0x340c40348999132) (w 0x1fe2771c8051012 0x253c3fe88031362 0x24243bd8eb118f6 0x2b7c29287271196))))) (q (q (q (q (w 0x18d444c49098f02 0x1f242bc86589133 0x201440588090f5e 0xcdc1c246599732) (w 0x1f6468187d69e03 0x2a3c0c781163e 0x84418e4b1f80ca 0x226644c8dd11e07)) (q (w 0x36da782c6cf134d 0x207441f885d0af2 0x3c2643288711e0f 0x21c44358e5f0fb5) (w 0x1f2272fc80910ca 0xce40054daf9b5e 0x3aa619f8ea89e17 0x226644c82b71cfd))) (q (q (w 0xc5a754c4e51d51 0x15d44034f0d805e 0xaa44044f0f900a 0x1fac5c187b89e23) (w 0x1ed2789c84d109e 0x1f0267cc7e719f2 0x30c640488731862 0x11e423884851859)) (q (w 0x217c5c187c29e2b 0x12c278bc8670fea 0x217278cc8cf1e16 0x3a6643988711d32) (w 0x12cc5fe8ec11d95 0x226c0184ecb8962 0xc7444c8dd10422 0x2a44dc2111ba2)))) (q (q (q (w 0x226c6e8c8cf1a8a 0x2a1e0c3c11132 0x39141e04899869a 0x3ec09480d88783) (w 0x259c3058a049137 0x109456c4a05930e 0x226c31a84b89c8b 0x3b7c4f44f1b800e)) (q (w 0x21046a788709e3b 0x2b7c4f44f1f9062 0x226c25c49e99dbe 0x275c791c0071e43) (w 0x3c9e1e08f2585da 0x15144f4c9e910a9 0x3c6c7938efd0a96 0xbb425d82f1067e))) (q (q (w 0xf041fa835b13ae 0x20bc519883e9dfb 0x197c3b48f1b8bd6 0x8ea793c72f1196) (w 0x2bac30e8f29989e 0x24003863309fa 0x143477a83189e57 0x4c418e8131005e)) (q (w 0x98418c4ef59e56 0x3b3e767850c84c3 0x226c77e8ef50971 0x275c1ad8007074a) (w 0xf041fa82ed1a72 0x21c469e886a9137 0x2b5455e84b89a73 0x226c268802f0056))))))) (q (q (q (q (q (q (w 0x2b5425c4ef58782 0x215277ec02d0252 0x17ac3b189670c1e 0x3cb65df83169e57) (w 0x272c502cedf1409 0x3bd47964f2f9a72 0xce47904ef59dfa 0x3bd61e08ef5000e)) (q (w 0x1f0a796c0b70535 0x1fd442f886d0dae 0x18d477a4f319016 0x11dc6cf84b89e67) (w 0x2ff4791835488ef 0x20144f3880a9e47 0x3ccc13049e79732 0x2f8444d844d08ea))) (q (q (w 0x4c476783c107ea 0x11da130cf331dea 0xd6c5fe84d1089a 0xe94238489b87ea) (w 0xf041fa8be11136 0x4c427b88e89137 0x3c8a44dc89b1d9f 0x22a43e14ef587ea)) (q (w 0x3c8e3fa885f10e2 0xc4c799c5b90061 0x3a2c3ed4f35862a 0xb1c3078f2b12ce) (w 0x2dc71688551002 0x84418b8da90246 0x3a2e26784bb05e2 0x2a795c2c11e61)))) (q (q (q (w 0x38b414d4f31845e 0x36a43018123016e 0x15441088631062e 0xe9444d8f351d16) (w 0x3c941a684510752 0x9861e082611dea 0xc6244dcb991001 0x3c941a68261177e)) (q (w 0xc5a130c3c11dea 0xc7409884fd15d6 0x98613082110262 0xf063fd8eb71391) (w 0x217a745cc311732 0x219c40f88411362 0x28cc28b8c149deb 0x219441f885d084a))) (q (q (w 0x2a4c3eb4f25905e 0x3ce64728f378fb2 0x3c3e79c8f0f0c15 0x3c8279ccb991019) (w 0x1ba79dc007079e 0x1f6a79ec251045e 0x1f7279fc80911ca 0xabc0fb4dab9b56)) (q (w 0x13e42384f41856a 0x3b1676287629e87 0x3d0618782271e81 0x5aa797cadf1e5d) (w 0x23e47a14f45846e 0x3d2654389b09e8f 0x982762cec51699 0x4c477e4f4b9a3a))))) (q (q (q (q (w 0x3d362a783549dfb 0x3d3e18783111c51 0x12e27a8c1c90add 0xc3c4604f53856e) (w 0x21b44f788629183 0x261c3bd874b0ba2 0x34e27aac5251196 0x21aa69cc8650a22)) (q (w 0x3a346a78865140e 0x281c4154e8d9e4e 0x3a367938e8d105a 0xae425c81311bfd) (w 0x3d5e19c856f0422 0x259c7acc60b10a9 0x34e47adc5eb0ec6 0x152c1aa4f5d9dbe))) (q (q (w 0x3d161158f449ebf 0x3d4a5decbbd1c39 0xce41088031082a 0x9847a58f571dfa) (w 0x3afc5438f3684c3 0x183c4f7894e9e97 0x321e643894c9ea7 0x1da477885eb1011)) (q (w 0x15e42e18ef19196 0x16c44614f57909e 0x9847b1ccc11ec3 0x3d9e0168ad49ecb) (w 0x3c8a7b4c4b11d96 0x1f0c3fa827705e6 0x275a791c80b10e2 0x5743ee4f6b899e)))) (q (q (q (w 0x3dbe17c88049edb 0x3b4e40482f91da5 0x12c27b8c2f91015 0x3dce5fe835507ea) (w 0x3dcc2a78e2d0cb1 0x144429446599eca 0xbb27bac8051b5e 0x2caa7bbc4b11ed2)) (q (w 0x20125a0c7ef1682 0x225c3fa4f799662 0x220c4f74f7b9016 0x2cd64348875166a) (w 0x2fc1178c9b0175 0x2d041848f789937 0x3df62e1884e9ef3 0x24c47bd8f790c51))) (q (q (w 0x3de63b18761130e 0x3dfe1398ed10f8d 0x3b4a7c0c9310c49 0x12c59b4f8394ce) (w 0x3e1e0108ddb1f0b 0xd5e5fe835506ae 0x236c7bc8e2d1da9 0xcfc1ab854f177e)) (q (w 0xd5e32c84e51eca 0x262c1328251169d 0x12dc0108f848cb3 0x3ddc5fe83551dab) (w 0x12da7bcc3571ed6 0x4ac7604f859f0a 0x3e2e73f855f1f13 0x3e2c1ac82ed1da9)))))) (q (q (q (q (q (w 0x3dac7bb8f79074a 0xc243f2435786ae 0x3dde2d183569dab 0x847bccf850961) (w 0x15627c2c35905da 0x3e2425b4f8b8b42 0x2d3c4924f8d8962 0x2e644048daf1006)) (q (w 0x3e3e5a7898a924b 0x3e465cc8809101a 0x1b27c9cdfd06ad 0x367c08f80bd1c5a) (w 0x3e5625980f70086 0x3e542728e2d1f21 0x2f4c17684550542 0xea41d28bbf1f26))) (q (q (w 0xa867bb83571f16 0x3d341f58bd31bf9 0x15ba150c3570542 0x38b44924357838e) (w 0xfd41aa8f4d0a82 0xa867bb833f0542 0x11d4492c0410015 0x3dde16582aa9e9b)) (q (w 0x3de27c8c2ff0fc1 0x16fc46143eb87d6 0xbb47cac4b11f27 0x3b027cbc55513ae) (w 0x3da473f845509fe 0x21b468188669f33 0x8b45a58ee30f02 0x2b5425c804b0016)))) (q (q (q (w 0x2efc2df85bd1186 0x3e5c7cc84bb1a72 0x156c1d28555067e 0x275c7c247818542) (w 0x3b8e2078ad49a73 0x3da473f8f8908a9 0x201c2888d3c9f13 0x38b45cc8eb3100a)) (q (w 0x1e0469c8f890976 0xa8419f855b074a 0xd542a48f2e8ab7 0x2af23c0c4bb07ea) (w 0x4ac1d283550042 0x3e147b48e7f1f12 0xa8419f855b0f02 0x1e06595884e8ab7))) (q (q (w 0x214c2f58763130e 0x12c2797cedf067e 0x35cc3eb4f699dc6 0xbe44004f85900a) (w 0x3e664418d729f2f 0x72c0e74f9b8a4a 0xbb4011856f17a6 0x72e2da89d706b2)) (q (w 0x368c29682811259 0x30c43d78daf0f92 0x16cc7168eb31732 0x156c150833f0aaa) (w 0x376c2db8e028503 0x72c5fe83551ee6 0x38f20e5c5490b6a 0x1f52496c2a104c2))))) (q (q (q (q (w 0x26ae401885b1356 0x1f62618c0d30015 0x1d94701c80711ca 0x3e762f5876312ce) (w 0x3b2c7cfc02b0b91 0x21d27d0c4b1079a 0x21527d1c80b1552 0x38b474c8f9d9f3a)) (q (w 0x24b46c88fa10976 0xa842ad82810396 0x3a662dd88c2925b 0x1dba7d0c92d0ab6) (w 0x8425b8d9f08ea 0x3e964eb835905da 0x2c119832108e9 0x18e012806700c6))) (q (q (w 0x6aa7d3c0651c55 0x3d3403680a702c6 0x87c107804508ea 0xc4031801f1f4e) (w 0x7142b7406389ee 0x18c22a8dfb0952 0xe6c7d283510752 0x72c27b8031074a)) (q (w 0x72c2a9892d1f42 0x1dbc150855b0502 0xa040e5892d1f42 0x3e7a031c2a10ab6) (w 0x3e8403181c5805a 0x156c15082810396 0x72e106856e80c7 0xbb40108abd096d)))) (q (q (q (w 0x190a140cf6b06b2 0xa0430d8ecb0c5e 0xa060318f6b0542 0x36cc0bf808118a1) (w 0x234445285330a62 0x143c12086bd0d6e 0x202442e883f0fe6 0x504132828d1222)) (q (w 0x2f4400587d3017a 0x155408f812701a6 0x13fc2d98f430966 0x313c5f0810b0542) (w 0xf1c31082bf0752 0x157c026802d15aa 0x2f4c1768bfd074a 0x190c0318f6b0502))) (q (q (w 0x18c7b582a10c36 0xa0617987e480c7 0x160c150c69702c1 0x21321cdcd410a4a) (w 0x203a2adc84f167a 0x1a5e414882313e2 0x1fb2496c07f0f39 0x33e26a0c7e313e2)) (q (w 0x3d363fe87e705e6 0x927d0c3670a69 0x8040e04fa5819e 0x1e72100c2ab0552) (w 0x209c41b87d312e2 0x20e451e879e92e3 0x3eae36b87f29f53 0x6aa7d6c7c110ba)))))))) (q (q (q (q (q (q (q (w 0x20527d7c017053e 0x2b527d8c84d135e 0x3ece25984b709fa 0x1f0442e8fab10d5) (w 0x2f743fb4fab9012 0x3ede13e87de9f6b 0x1152662c3cd1989 0x3d455e4fb980ce)) (q (w 0x3eee554880081eb 0x11e25e0cbc11065 0x2db44064fbd824e 0x3efe023800a96db) (w 0x3f0640289590fad 0x3f0e40389590fb1 0x20344378fb510e9 0x10441c34fb590e6))) (q (q (w 0x3c5c52a8f7a9f8b 0x2dfe5bf8aa894ab 0x253c2ba896f100d 0x210278bc60f0c16) (w 0x1bf27bdc8311a9e 0x3c5c77a4c899912 0x3d0c20983869f8f 0xb1c4f687c89f93)) (q (w 0x5e447f4fcb8c1e 0x25bc4e08aa891ff 0x36e66dc896e9f9b 0x35f647f8d7d0d89) (w 0xb1c7e7c21b14fd 0x3f4642888550f72 0x143c0ae893b0e29 0x3f4e3e187dd1277)))) (q (q (q (w 0x1f347eac57f1649 0x109432e4fd78f66 0x1fb27edc15d1fb3 0x119c4024fdd85e6) (w 0x119e3fe87930fc2 0x200a7efc5bb0061 0x3de2233c7f908ce 0xd547f0c02107ea)) (q (w 0x13f44a64fe397fa 0x3f960228e62929b 0x36ac287857f1f35 0x24ec3ec4f9b9fca) (w 0x1f527cdcf9b0f7e 0x3e6c42d87bb1832 0xb5413c89bc9833 0x200c40387c912f6))) (q (q (w 0x13460c87af1b5e 0x3d8c716833f08aa 0x1f524dec551074a 0x1f6260cc7bb0e2a) (w 0x30646cc87bf0e2a 0x36667e587790d76 0x1f244bd888319bd 0x36bc40188071b46)) (q (w 0xcfc4de84bb1b32 0x98469c8f631c5a 0x217a4dec0630aa2 0x15444de880b1fa6) (w 0x26f60318e2d067e 0x2ff41aa8f871ee5 0x3d8e10e87c89b33 0x26f669c89bd1b31))))) (q (q (q (q (w 0x18e457989d70c35 0x15147f14d3980c6 0x18c69c89bd1b33 0x1f1461c87f6937b) (w 0x34e6406886110de 0x1fbc42c86d70f79 0x2b540168ec09f0f 0x1f1a7cdcf8d1cfe)) (q (w 0x1eb27e9c7ab14b6 0x2caa7f2c7f116fa 0x34e443a4fe78e56 0x1e143958f7c9a73) (w 0x3bac69c4a5594aa 0x1f0c6af87f49dd7 0x34e47758fe990be 0x15441d28641131e))) (q (q (w 0x26f476689bd00c6 0x115269cc0630aa2 0x3a544d94ecd9f1a 0x3f8a4d9c85710aa) (w 0x29547dd4d399a72 0x1426017850894ab 0x152c7af8bfd1fc1 0x1f2269cc0631a72)) (q (w 0x3f047e187af1cd6 0x366469c4e959732 0xfac6274d3980c6 0x34e47b5862105ce) (w 0x200c0cd87e085cf 0x33ec5cc83eb8f5e 0xd542a88545177e 0x18fc15f82e7156a)))) (q (q (q (w 0x34e47b5861b0c42 0x18e19f8063137a 0x1fca173c1cb0b91 0x1f9a69cceab05fe) (w 0x366641c87b51abe 0x170a33bcd690ced 0x144442745c39446 0x21b2755ceed1447)) (q (w 0x3ac4775c7c31476 0x232c4c3877b0e96 0x3dae56f8edf0a4a 0x21044338cf1103d) (w 0x1f9a7e0c87110be 0xb5458b4fc39a82 0x1fb27f1c85b1fc3 0x37bc3f84feb85fe))) (q (q (w 0x3db67b687c29bdf 0x1f143ef819b0fed 0x3fbe49f89709fdb 0x375a4b9c9730c49) (w 0x5744aa4ff181ae 0x21943eb87bd0fde 0x2cac2bc8f6c9fe7 0x346c0314e919d22)) (q (w 0x3fde17086209feb 0x3e2e2a085431f15 0x3fd603182371fe9 0x21c27fcc2ff0fdd) (w 0x21d27fdc8650b86 0x213a7fec8690b86 0x261c7be4fff8af2 0x21927bec5eb0ec6)))))) (q (q (q (q (q (w 0x3c1e7e08f7d1e0e 0x196a7bec2bb0add 0x400642788571bda 0xc2801c2371e31) (w 0x33165e98cc50396 0x34e4802cf7f1315 0x3ff48028ffa9a73 0x13941188d389ff7)) (q (w 0xce4662833f11b6 0x37fa69cc22b1fea 0xce45e98dff8b5a 0x1f5a69ccd391fea) (w 0x27c2802c7dd0b86 0x30345955007884a 0x34e47974c0d90ca 0x34e67fa8339198a))) (q (q (w 0xce469c8bd31299 0xce46628f2f1fea 0xd3c7044d399fea 0x15cc6064e098c42) (w 0x1eca606c86510d6 0x1882804c7cd02ba 0xce425b8d390566 0x8340e84d399fea)) (q (w 0x21d41638ffca017 0xcfc7c18ffd901a 0x2f4c6628dff09ca 0x37fe7fa8d390672) (w 0x3aaa32cc6591da5 0xce4662833f1bfe 0xce46434dff9fea 0x3cbc6ff84fd1fea)))) (q (q (q (w 0x321e7fa8339198a 0x14442bc8ef10a49 0x236c7548f711ede 0x13ec7204dff867e) (w 0x2f4c77d4ea989ee 0x1c69c8c87096e 0x213a643cff50672 0x21543b189871662)) (q (w 0x219a598c8530bd6 0x321c2584d398a22 0x12da643cff50672 0x2ab44d847258e4a) (w 0x207c42f88411ee2 0x3abc5324aad90ce 0x3faa755cea514cb 0x8c41158cf32002))) (q (q (w 0x1534272833f10ae 0x2f4c4a68cc50a7e 0x283c6438ff50672 0x845f1494d990e) (w 0x29945564be386b6 0x25347c44a659ffa 0x2ab67fa8339198a 0x3ff452a822914c9)) (q (w 0x2ab423e8f6114cb 0x15342a584e5067e 0x321c662894d0a7e 0x3dd2556cff50672) (w 0x18945cc87850e56 0x1c5568be299e7 0xce44a68c870a96 0x25366438a0f1fea))))) (q (q (q (q (w 0x1f5c4158cd50f41 0x283e40c87bd1076 0x2ab65958ba90f79 0x3b1c7f483df1bdd) (w 0x1f5a5f1ced91d3e 0x2ab63958aad1656 0x1de266acedf0f0a 0x151c4d94aad955a)) (q (w 0x3b4e66a86249d8f 0x1f4c42a8aad1125 0x3b6619f8edf0456 0x2b7c76f8c411125) (w 0x8ac3e94ef190aa 0x3b642a38ef11df7 0x25346628c87067e 0x3a5276ccff50672))) (q (q (w 0x7c76388570eba 0x2cdc6728e830bfa 0x12dc5e98f8d1f12 0x10542e34e83867e) (w 0x3bc627d8bbc9d8f 0xce4003834d1d05 0x13dc27d80309d07 0x3dbe114889a9e5f)) (q (w 0x3352392c02b0e49 0x2f8c7fe86250452 0x1c942a8854509ca 0x3a0c7638339067e) (w 0x3fd419c8cc5190e 0x2152392ced9129a 0x13e419f85bf1212 0x15447e888009213)))) (q (q (q (w 0x13f427f80311212 0x33146438ed90e4a 0x1c964a68ff50672 0x12dc5e982b319c9) (w 0x1c9425849098c42 0x3fd400383391212 0x17ac31288728e4b 0x1de43b989811262)) (q (w 0x9f44c5494d9f96 0x253443887dd10ea 0x21745ff883e929b 0x2cbc4c58785103a) (w 0x20342f9896e903b 0x21d22f9c81d10e6 0x17ca40ec8711316 0x944132881d0452))) (q (q (w 0x139425d85a1129a 0x724797834d08a2 0x22c46fd81e703d2 0x105401884ff099e) (w 0x3fd439284a90396 0x9944c588528be7 0x253411482511f6a 0x7240f481e70be6)) (q (w 0x12ec2288dfb099e 0xc427f88b109ca 0x1c9425481cb082a 0x260478d45f39fea) (w 0x215c31287850e02 0x207627f84e50976 0xcfc7458643120d 0x17cc40e494d8976))))))) (q (q (q (q (q (q (w 0x10540e58f2f0062 0x17ce39284a9067e 0x21c440ecdbf10c9 0x236c78385431f1e) (w 0x17cc27284bb067e 0x1c9411584cf069a 0x3fea5f1cf611fea 0x70c15e82bf1d52)) (q (w 0xcfc5f18f431e5e 0x3fd42f9833709ca 0x8c411584cf089a 0x98439284ab1bf6) (w 0x3a3c4f28c0c97c7 0x3e4c46dcedf11b6 0x2f8c5ffc55309ca 0xd342f984bb067e))) (q (q (w 0x2f8e39284cf1fea 0x1d8c4b38fcb10a9 0x3d4c42a4c878bd6 0x3a0e3b18cd592ce) (w 0x133c5f18f611bfd 0x133c5ff85f30e4a 0x1c9425d833f069a 0x3ab25f1c5f31fea)) (q (w 0x3c7c7938f570456 0xcfc1ad85410a9e 0xfd45f185f30976 0x3b1440e4bff8e4a) (w 0x12ec11582311d4a 0x15042a781690cb2 0x2ffc27c835b166a 0x2427284bb067e)))) (q (q (q (w 0x41400f85f31fea 0xfd45f184e3020e 0x2a4c42741698e4a 0x21442f5876312ce) (w 0x236a32cc8531ef6 0xcfc0b4865909f2 0x17cc39284e50976 0x353c419416997c6)) (q (w 0x1d8449886251086 0xd6c2a08f250bd6 0xfd425d84e5067e 0x3d843928be30be6) (w 0x207617088de8cb3 0x8a43d689770fc1 0x1e144c085ed04e6 0x139442b8f8f0c4a))) (q (q (w 0x357c11487f291b7 0x21cc42e87c119e6 0xd6c2a0854f11b6 0x2f8c27283f5067e) (w 0x1cfc32c8f2f103a 0x98439284ab02d2 0x3a320b4c5f31ec2 0x5a42f984bb067e)) (q (w 0x3be232cc72517c6 0x1d844c389310c4a 0x303443948db8ec6 0xcfc27288db0bd6) (w 0x17cc32c84f902d2 0x1ff46aa880282d3 0x3ce45cc8fbb0ff2 0x21546dc88008be7))))) (q (q (q (q (w 0x205c47f87e28cb3 0x1fda46dc7f90f62 0x21843e28b6d18e2 0x8a412882650cb2) (w 0x7240f481e70be6 0x14fc27284bb1162 0x37ec228854d1ebe 0xfd42a5835b099e)) (q (w 0x2cd22f9c72502d2 0x12ec118822b1d56 0xcfc2f98a6509ca 0x133c2a6853f09ca) (w 0x5a41fa854b06b6 0x9a461945f38e4a 0x40143bc87bd0fde 0xaf415f860f0b86))) (q (q (w 0x8c40e1822b1d4a 0x29966798b3491bf 0x8a40498c531481 0x2d1c0e588df14ca) (w 0x3d842f984fb177a 0x13442288dfb099e 0xd6c00c8007089a 0x153429f8f5f17c2)) (q (w 0x12ec130833f0a96 0x12ac25484e507ea 0x1e0a2f9c1690e4a 0x215a46fc625140a) (w 0x12ec45881c90cb2 0x1c946fd8ff509ca 0x196628485f31d8e 0x1dbe1ad85450edd)))) (q (q (q (w 0x5a439283f50cb2 0x3a5479c46598be6 0x3b5c7ec8d989483 0x35f43fb4a6595be) (w 0x210c41987c5101a 0x8a40aa884d14ca 0x89c5208c4f03ee 0x133c3b74a6583a6)) (q (w 0x5a439283f50cb2 0x310430a46598be6 0x1dbe76f8adf1dd2 0x314c3b782990171) (w 0xc40e182bd057e 0x1d7c272833f0aae 0x34720e1c2390462 0x3d440e1875f869a))) (q (q (w 0x1cd46208fc68387 0x16ec76f8adf140a 0x70c4de834d0062 0x12ac25484bb067e) (w 0x5a427f84fd04c2 0x37ec22884d1089a 0x38cc2f986590e4a 0x70e32c84fd09fe)) (q (w 0x3dac75282d51e6d 0x232c3bd822b0462 0x1dbe76f8adf0a4a 0x3c5c4188a331081) (w 0x232c32f877b0ede 0x2b7c76f85250e5e 0x15442a280310396 0x12ec19f81c306b6)))))) (q (q (q (q (q (w 0x17cc39284a907ea 0x196427f84fd02d2 0x20b47ed87d88387 0x39ac3e64a058f7e) (w 0x30525dec7b31056 0x28145de8a33084a 0x15cc56b4a0595be 0x20f43da88390f9e)) (q (w 0x180c1328a051076 0x3e4c1ad83a50aa2 0xb840f489bd1162 0x18e4483861d057e) (w 0x19640e1873f099e 0x1c941fa84bb067e 0x237a0e1c5f302d2 0x196642b8adf09ca))) (q (q (w 0x24c14b8ed31669 0x267246fc60304be 0x1f643d1815d04fe 0x28163df886d100e) (w 0x19642a3864111bd 0x3bc423a80070396 0x12ec19f8be106aa 0x17cc25484e507ea)) (q (w 0x5a40e184fb09f2 0x196639284cf089a 0x196632c834d1fe9 0x216c3f881791d45) (w 0x234c47f48df8f7e 0x21a43fb880d1706 0xd6a56bc8610f8a 0x19643928b3587ea)))) (q (q (q (w 0x1dbe25d876e8cb3 0x1dbe3b7881d0e7d 0x15cc3de81790fdd 0x1cac5298525132a) (w 0x2b7c74f86250f0a 0x29041148ad711be 0x151401882e70ede 0x13dc27d86590aa2)) (q (w 0xcfc2f981c309f2 0x12ac25484e504c2 0xd6a0b4c1690e4a 0x15141ad41c38a96) (w 0x8dc11c8f0a8be7 0x3f2c7d146598972 0x1d8c3b089671262 0x20323b7c8530bd6))) (q (q (w 0x3eec30788df858e 0x1d844b389311f46 0xa4c4298edd0ec6 0x79c3b7822904a2) (w 0xce44588f5103d2 0x2ffe7ff860a97c7 0x3c242f5876312ce 0xd342ac8be31f82)) (q (w 0x114425d833f1fea 0x2f8e39284cf1bf6 0xfd45f18be108e1 0x2f8e392844d02d2) (w 0x2f8a606c4cf1c79 0x9845f18c0d1eca 0x3eea5f1c72502d2 0x3ce47e58c0d9382))))) (q (q (q (q (w 0xaac4064c339d66 0x1dcc49886cf1f76 0x3eec46f4cf38c1e 0x21847f58cfc91bf) (w 0x3d3446d8aa70f76 0x237c3c286c714a6 0x21546198cf31a4e 0x30cc4c7825104ca)) (q (w 0xc46cf811f016e 0x16940db81e903ce 0x22c40e58f510bba 0x1144268844d0976) (w 0x647af84cf1bf6 0xfd45f08e1d0a9a 0x5a425c80c10e4a 0x30ce5f1854b17fa))) (q (q (w 0x3a94757877917fd 0x279a67ec2310456 0x33f47fe8a550452 0x133c25d833f1866) (w 0x279e5f187250a9a 0x295668e81c91161 0xd347f84c339bf6 0xcfc61989b30cb2)) (q (w 0x2f8470e89e7099e 0x2f8c0b4872507ea 0xb417389e89367 0x1c19c84b901b2) (w 0x12ec19f89b300c6 0x1c944f384cf09a2 0x2b7c7aa49b382d2 0x1aec6c049e79dbe)))) (q (q (q (w 0x3b7c30587790fd6 0x36dc42f49e99e96 0x5544f48841103e 0x3b7c4f3821303ee) (w 0x3df411882b30576 0x1d7c19f8bfd0972 0x133c6fd84bb0456 0x38744d982611982)) (q (w 0x5a439283f517c2 0x305c7bb49e797c6 0x305e4b38fca93d3 0x2a32619c9950e6a) (w 0x1f5440182d513d2 0x5bc42a8c3310b6 0x7940f382510356 0x22c400b81b703d2))) (q (q (w 0xac08f85c50172 0x3046cf80d9005a 0xce41a684b90aae 0x17e44f389bd000e) (w 0x2f8c4d986371982 0x13442288dfb099e 0x1c9425d8261089a 0x27b43eb41e982d2)) (q (w 0x1ecc0bc87e49367 0x213c64187ea937b 0x27224f3c8270f72 0x27a6435882d1d72) (w 0x20e441d8b830fcd 0x271c3f04a8d8f6a 0x2db25f1c80d138f 0x5a46c84c3385f2)))))))))) (q (q (q (q (q (q (w 0x187267ec1e91907 0x33f439f82e10bba 0x1cfc7a884df0e4a 0x7a4176872519fa) (w 0x17744838e8a9a4f 0x11dc25d833f0a9e 0x349c5f0835b074a 0xfd40b48cfd09aa)) (q (w 0x241e0f482ed0e4a 0xb448382e71d19 0xcfc693847701b2 0xd6c1d28be10976) (w 0x33f425c84d5000e 0x1c941fa835902d2 0x3a3223bc1e905da 0x20e2483cf511982))) (q (q (w 0x1d8a6a7c8291a9e 0x20226aac5eb1fde 0x1f6c41f87a5188a 0x1cc05b8d55105e) (w 0xe6c16282aa988b 0x1b4429485810286 0x1d8c2878d9b060e 0x3c9c1e08edd1a9e)) (q (w 0x1fc54e42ab93d2 0x1e9440482f31466 0xaac41787f3107e 0x6540d582650526) (w 0x65c622823d0452 0x22c40db81e503ce 0x47c66085551d1a 0x241c6cf80d90056)))) (q (q (q (w 0x98419f84771e86 0xea41d28be10976 0x1354004800706b6 0x33f425c80c10e7e) (w 0x1c941fa835902d2 0x29920f2c1e905da 0x364016802b05ce 0x1c25d833f1a4e)) (q (w 0x12e426a873f0012 0x3ad42a881c305da 0x1c941fa835b06b2 0x33f40f2816903d2) (w 0x98467e81e5116a 0x26cc43341c382d2 0x1d8c4c389671d22 0x3e2c2a188530bd6))) (q (q (w 0x1c9411584bb067e 0x3d447ae41e58386 0x37ec25d833f03ca 0x19620f2cc830e4a) (w 0x1c940b481e5095a 0x79e19f8b3083cb 0x8a47da8ea71f75 0x7940f38f8b0ede)) (q (w 0x7960e187250976 0xe942a084711d19 0x2f84176835b1ea2 0x5a41fa84bb067e) (w 0x794267873f0386 0x255c4a641e78e4a 0x12e46cf800701b2 0xcdc26a81690672))))) (q (q (q (q (w 0x15242a081e700c6 0x79426783f506b6 0x12e2031c1c30e4a 0x19120f2c03101aa) (w 0x5a403186371982 0x3ad474641e784c2 0x33040f384cf06b6 0x98419f80630b66)) (q (w 0x5a439283f50976 0x14447aa40638386 0x2ab4305886703cf 0xaec76f81f70426) (w 0x3df41158f450566 0x151c29f84bb067e 0x5a425c84cf1bf6 0xfd42f9854517fa))) (q (q (w 0x7a60e180630e4a 0x237a155c53f0b8d 0x214442a8cf30cc6 0x12ec15588b1036e) (w 0xb406084cf0a7e 0xd5400380d90056 0x2ff40b484b903d2 0x1c941fa85f309a2)) (q (w 0xaae0e180630a8a 0x7dc15f85111689 0x1b3c5a0852d02aa 0x3c743bc87730e56) (w 0x79a159cedf1e2e 0x219c3e1886d0436 0x98c1138edf0566 0x18dc0e985f90a72)))) (q (q (q (w 0x36401582ab0b66 0x12e406081e91b3e 0x14fc25d8261067e 0x37ec268854717fa) (w 0x1c0b485f3099e 0x18c2a283550012 0x18e39283f50386 0x21c43fa82771151)) (q (w 0x36920b4c85f0f86 0xf2401841e78046 0x1164034849083d3 0x360c23c426188a6) (w 0xaae1b8800a84ef 0xace22c8ceb08a5 0x12c406883c30049 0xdcc19e43598966))) (q (q (w 0xe6e6fd845886e3 0x31da1d2c9c30c4d 0xea60bc8b8311a6 0xf0615b83c90971) (w 0x107223bcdfb0965 0xe5e1ca839707ba 0xa9a050c1130141 0x46405041138596)) (q (w 0x195c37b83968143 0x1076035839a872f 0x14b623b8dfb17f1 0xe8623c83a108e5) (w 0x14c2001c003086d 0x122443c44378a32 0x195e1638e3e8a87 0x2f8a331c7450f0d)))))) (q (q (q (w 0xec44546f79552 0x1c965258db3022a 0x2a3b7c06508b1 0x12c2417c08f06e6) (w 0x22a64f784bb1b7a 0x22a245ac9ff0fa9 0x13ca454c74112ce 0x1322279c4030236)) (q (w 0x12245e848df81e6 0xdb2483c45308b2 0x2536201845d0666 0x46c33c86e70dde) (w 0x29c431384030602 0x1da43b088d11262 0x14924e1c5ed0ec6 0x70a4f4c3490b0e))) (w 0x131a0e1c33f14c6 0x1cfc71344c785ba 0x161c64a8d9a93ff 0x531c967130e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27204004159657837334904850),(7,8052849504285466541877236003528728),(14,224855228514332),(20,222656339492894),(31,15827675724707367387155),(49,129758010237125),(74,4381530368947414688892457042763912),(80,10330604554030355259400),(81,10330559518033947336712),(117,1441185969377509405),(119,8032715709445342620556908185354276),(122,102265387204763),(137,11585118262331840045098),(142,130869688371029469389119510),(165,1342132618984276011),(166,12080996517),(172,169328347815977),(178,70126220762172394527023240),(180,76171477256710179072737342),(185,125736255201705019729969207),(194,14462706750640181534754),(200,8560329690579020873890),(204,792319406362154828956076138533),(205,463908148705927209),(206,1333094629511577608),(207,10920981429183024775176),(208,10920801280799883427865),(212,101716705083529),(225,13135131245652913725538),(226,139654084739231),(229,129758144315567),(231,8707921659766498492578),(235,1342130966160039973),(236,1459212463790161989),(237,11807303349947962138669),(238,11216124833512066236456),(242,8191340770308690239662),(243,138553297895597),(244,986399931912011934),(254,792373507637275007030577659936),(256,777516413555760094552778883098),(258,15495544271484353855526),(259,16107577515),(270,594280738954618916048625680437),(292,1148557009912471767),(304,74961518347386872703516853),(315,8486502191234794717334),(320,954863182198333499),(323,25233924137),(336,22971509232241996432949276),(341,8080606259921722556562),(345,66498779297111294199693458),(356,11363613216609780801565),(358,1711436585461309485),(363,25502392365),(365,208915598319661),(369,139101912670395),(371,76775645045663053291045066),(373,138551150198964),(374,14228742341),(375,1135011022027194517),(386,1765453939111059511),(387,66527366152230),(389,11437553313642614874137),(396,139650796044470),(397,1121514519010992287),(400,819742003801809045),(404,7859218298442515480729),(425,8154415753665008828565),(427,1062978718233108643),(428,8191345281054673428652),(431,1540278906216013846),(433,12618144951404268740681),(440,968384984049549507),(457,1477242805352472646),(459,812122518572179546708199587848),(461,986405429537243284),(464,1049460773398061206),(466,572025879401300030),(468,4685954936510962130985),(480,8191340770857976324283),(488,119860459299015),(495,69827377897575),(498,132506923417758),(500,16107839691),(501,69520097636384093220847669),(514,9298239999120672194769),(515,8560293671679284551816),(526,8080633278769701159069),(533,229254751756307),(539,196819494158403),(549,1032474335145658056943226757164),(559,1029994525652250587690699112473),(563,4746653364357473038911851515854906),(571,999919528095088794),(591,309517654766519300482801557564),(611,1711436583582212125),(612,3431499767861028945948),(621,138553297944788),(623,139654084772070),(632,1387155418232823837),(633,3505286745255043391534),(641,1148540514956066990),(642,139652943790294),(644,139652943757487),(653,229255355785283),(654,1878069770264944722),(662,67103463621890688830242968),(666,13208332681418425950249),(673,959377234703327385),(685,196828286730278),(687,1139531116745236628),(690,13355951674954057596970),(701,195720251088973),(702,195720250826797),(706,1121528813870317752),(710,132507057873052),(716,138554573168874),(717,563012083076694076),(736,112161730027669),(737,1035896640953155644),(746,1657386790648651824),(755,28991832146),(761,9187528014428355788997),(803,213859441066002),(804,563016481123008565),(805,216058464321554),(806,26374594578),(807,218257487577106),(808,25389877335262724433813522),(809,222655534088210),(810,220457182003228),(811,563012083076522025),(812,999919527021469850),(813,572015983461122086),(814,3615976216347537866788),(815,3514709),(816,3547457),(817,3137899),(819,216059739791394),(820,213310356422684),(821,216059135492124),(822,217708402933788),(823,125731753507048062728749078),(824,222656205258780),(825,119989208398040966321684498),(826,213860246470686),(827,7748766872050261587590893558546460),(828,217708537167902),(829,28454961234),(830,1391674414445535273),(831,28253634642),(833,14646948997100780822546),(839,28723396690),(840,3514711),(843,846820508001989285834708910162),(844,19949194683205423496183826),(845,3186983),(848,2548009),(850,3481897),(851,67103352950425747769720981),(852,3186987),(853,3219755),(855,17614096474918247351157474233877225490),(857,3137883),(860,3416373),(861,3449141),(864,3547445),(865,2924855),(867,3449143),(870,3547447),(871,3383611),(872,3416379),(873,3547451),(874,1400653572999675952),(875,4169428064409286533161),(878,3984938119419493163028),(879,3383643),(881,3187015),(883,3252551),(885,3449161),(886,3481929),(887,27985199186),(888,3187019),(890,3318097),(891,1720514708115996799),(892,3416411),(893,1058466322244468931),(895,544982289659494420),(896,3449173),(898,441403347124789316),(900,314464578630037007611051024409),(902,3449175),(904,11806425146921314607145),(906,169328750534697),(907,1121523314298650777),(908,1121523315104096440),(909,25569517630),(911,3187039),(912,4612194957624632320041),(913,4649007398022665322526),(914,52178486636574304610826146007870775335),(916,544989436820758584),(917,3449189),(918,1153058409375244441),(921,3023207),(923,24093122622),(924,25300885574),(925,1153058409979224233),(927,139103053766828),(928,3416427),(930,3481963),(931,4612172440176251281428),(935,3481969),(936,11437373172956055117849),(937,29621708098810624818315272),(938,1396148323836420134),(939,65289853400927223680278678),(940,118761551593629),(941,100066833662009),(942,6936804533563573993620),(943,117111478853819),(946,68727597834332),(947,1004420374849577106),(949,4464526443738177142804),(951,990909029164687507),(952,9372026981463092838616),(954,229256563884092),(955,1720444882952609847),(959,572019282331287593),(960,195728774103108),(964,136901614280841),(1038,9334908288042316177562),(1047,7933005284633897877655),(1060,8043757814362546061384),(1083,100067638714425),(1084,972894630655205529),(1085,1044962120432017577),(1086,972895730301067417),(1087,574474001590633507423142617251),(1088,66527634800696),(1089,3121509),(1090,4612194975768520573001),(1091,215509513912350),(1092,2877989338365145890834),(1093,31132717844420014532444178),(1094,986402131136774339),(1095,14228717637),(1096,1121523315708190921),(1097,208915598770229),(1098,208915598811189),(1099,210015244214327),(1100,959377234770280594),(1101,139650460450984),(1102,139104127639708),(1103,185272944148510),(1104,2761035),(1105,2941049),(1106,3383607),(1107,1697891148137685014),(1108,1878123105102045291),(1109,2804202365918799691794),(1110,2804202360970796040210),(1111,210472778704296257388619669522),(1112,1062978719374139562),(1113,210472778704296257388619726869),(1114,14020561422897990426726),(1115,1139541013624758459),(1116,626464763342033320286784798878),(1117,3137877),(1118,1878051627853299732),(1119,215420307399721715249061240852),(1120,9408843900718117511326),(1121,140202699612334),(1122,232760535889618948029510230041),(1123,11437445230550160171049),(1124,11437373172956122243097),(1125,3481957),(1126,486442641933377609),(1127,999920078253678739),(1128,3481959),(1129,2941239),(1130,98966247743509),(1131,31133049939862585220587543),(1132,74961223073347359283298357),(1133,93700237423229859704143944),(1134,140201558532283),(1135,3431499767861029085228),(1136,999920078253695163),(1137,140754468577483),(1138,1711436584052023349),(1139,13245014472893621649444),(1140,13825990814),(1141,3383659),(1142,3121515),(1143,68726657990709),(1144,199019994112074),(1145,1121523314097201315),(1146,199019188805674),(1147,140203236319390),(1148,13356228766),(1149,2711877),(1150,1121518367436087446),(1151,1396172513293557801),(1152,9298217480572712231082),(1153,195720318345252),(1154,1603335349118509092),(1155,8117526769666906030235),(1156,9335115471770070106258),(1157,255045269358160792482652389396),(1158,11363757331797856657444),(1159,1121523315238314134),(1160,544968544019193876),(1161,968391031363518614),(1162,1540287703517159503),(1163,4685981960859116068919),(1164,1724930340168548422),(1165,4685896380921458245694),(1166,1612345298024849487),(1167,1040449725718405270),(1168,62129588289604),(1169,195719982514212),(1170,106663500767381),(1171,1612345298024783945),(1172,1148538315932745878),(1173,544997684567212088),(1174,83568722632727),(1175,66527366496326),(1176,3383679),(1177,4686017981958144327735),(1178,25301082174),(1179,69827109044280),(1180,2924853),(1181,463908148974362665),(1182,1121523865061073065),(1183,3416405),(1184,12581008259530182959129),(1185,27808503967444253914079257),(1186,107597534220988089853354004),(1187,3984960641266122113097),(1188,25692699261632521009700884),(1189,25703686200),(1190,1468225710895726663),(1191,1053944575775555645),(1192,1058467972921188506),(1193,27717001278),(1194,544968543952085028),(1195,986406529182982294),(1196,92367500042293),(1197,1148554810352271576),(1198,2548021),(1199,1153058409375523017),(1200,3137833),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1204,3121529),(1205,563016480049299512),(1206,20737441874),(1207,208915598639163),(1208,12544749857003065770052),(1209,572019282331549744),(1210,572008833682415657),(1211,572023679438250025),(1212,1058466873409560730),(1213,1603350194404778020),(1214,1121515067961417897),(1215,68727597834293),(1216,3449209),(1217,1153058409979502793),(1218,139104396091548),(1219,3416421),(1220,1144036913717919918),(1221,69827109306424),(1222,2629941),(1223,1153058408301519029),(1224,1148554810352263384),(1225,3137657),(1226,24025817126),(1227,196819494158374),(1228,24025817158),(1229,3121493),(1230,4612100382032457539620),(1231,3137893),(1232,1121523865061089461),(1233,208915598811228),(1234,1035941177416278213),(1235,11585118262331840045082),(1236,1139543212782231733),(1237,114856808336475333139079270),(1238,208915598811195),(1239,1612345298024849481),(1240,1612347497383649353),(1241,14020579437296499900508),(1242,10920981438528873594905),(1243,3383639),(1244,210015244501047),(1245,1603340847884443689),(1246,7822239234750920949799),(1247,230905831366709),(1248,3137917),(1249,314473343932597088774821314616),(1250,1153058408301502617),(1251,1720477324451766330),(1252,544986138151632964),(1253,3407993),(1254,3121273),(1255,66527702040612),(1256,25233924149),(1257,968391031162069145),(1258,9372067505057135509588),(1259,121510263562434),(1260,136903760986184),(1261,72846340961471986796920994),(1262,70126220762173494508462216),(1263,100066162573463),(1264,1153060609002741948),(1265,486442639785631785),(1266,68727597793372),(1267,8634031089683905962071),(1268,1603350193397997645),(1269,1387155418501259289),(1270,208915598639157),(1271,208915598762076),(1272,12618036868861838114889),(1273,13134644792563941941321),(1274,25569280082),(1275,4612100382582213353492),(1276,206716306628633),(1277,1387175209643450404),(1278,1441184320042999840),(1279,9335110969269954240684),(1280,31133455808773400778170393),(1281,19949268479188917723349010),(1282,623994322212008072021699067996),(1283,195720653922372),(1284,20871897150),(1285,571991241295061030),(1286,69822746910758),(1287,4746613749671752969906445811007544),(1288,208915598762044),(1289,1139547611097522360),(1290,3136320333084090449948),(1291,1396148323836420118),(1292,11437373171306854801433),(1293,120960977551455),(1294,1751948089373245458),(1295,1603340847549096009),(1296,27985068067),(1297,1917027),(1298,1148557009375559900),(1299,1148557009375559868),(1300,70730351788226115544826010),(1301,1396185709312139289),(1302,1531274456680013844),(1303,1153058409375244457),(1304,28412966877251568434323481),(1305,1531274456680013892),(1306,140754467790941),(1307,1387212592837468196),(1308,1531274456948449353),(1309,202317723697193),(1310,12617996332616565317657),(1311,544983389372465174),(1312,9372026982010365313192),(1313,3800452668132514504777),(1314,3615985224646304129049),(1315,27716763730),(1316,2810167),(1317,1414164371814653978),(1318,196819494035491),(1319,4464526443738177118233),(1320,31132976130364993777868841),(1321,3449191),(1322,1062978719374074029),(1323,572008833481105446),(1324,463924643192299561),(1325,1612345298024587305),(1326,11363577186163292930073),(1327,1121523864994128056),(1328,1616842849600053316),(1329,229256563843149),(1331,8523817054),(1332,1153058408234393753),(1333,118761550553109),(1334,196825936879714),(1335,140754467790909),(1336,196819762864198),(1337,1387141674337476649),(1338,9187446923243293974664),(1339,563016481123303480),(1340,25569517662),(1341,572025879401316444),(1342,210564866080828),(1343,68727060529200),(1344,1153060607727730907),(1345,1715904447135522852),(1346,4612100382582213353513),(1347,3121511),(1348,563016481458847800),(1349,1062978718233239739),(1350,108207494967681381460934742),(1351,8707921670763829551291),(1352,70730351788226115544768659),(1353,1711436585461702748),(1354,4685936919366223913033),(1355,3800470683630535589958),(1356,767553957406875633023147507767),(1357,140754468831293),(1359,4685896380921659449369),(1360,572004986935435334),(1361,4685936917166730920009),(1362,1603343596931948585),(1363,196819494297673),(1364,25636626491),(1365,121504424468593),(1367,572013783833690174),(1368,878304194133917842),(1369,107214867447988),(1370,112712626946228),(1371,1153060608600146101),(1372,1531274456545697812),(1373,69823657405494696363671704),(1374,102265185861787),(1375,70730351788226115544473747),(1376,8121016390),(1377,1896049531741986838),(1378,1715905546647166998),(1379,1040453574143418569),(1380,4612100383681657872406),(1381,23019380830),(1382,195724143591527),(1383,31133455732201210855743529),(1384,441404446367957062),(1385,1139543212782231701),(1386,128656686538949),(1387,76775423657685629755785342),(1388,59380205240388),(1389,463924643528065097),(1390,990912328102289565),(1391,15705358435),(1392,9445881501855595847854),(1393,9445881501855595815086),(1394,3984960623671922565161),(1395,1121517267924459668),(1396,139103053717676),(1397,140201558532279),(1398,1153061707239055519),(1399,3615976219646274117668),(1400,29622077164319030540410921),(1401,9445872513348911407290),(1402,140202699579566),(1403,131957302050973),(1404,1032509096264549511758678024247),(1405,563012083009421360),(1406,13209409044479287566358),(1407,981901272838471763),(1408,1058459725174702275),(1409,6789163017631221293095),(1410,999917878962102467),(1411,8670825501939333439642),(1412,210564866211900),(1413,9187383865151929393302),(1414,116560313409685),(1415,1153058407294771353),(1416,1396146674501820463),(1417,3121495),(1418,39881505357655105891806739929842303029),(1419,1711436585461702716),(1420,1878060424416108612),(1421,1540300897656692806),(1422,990909029164490907),(1423,959373385405841557),(1424,1896048432230342692),(1425,990909029500002452),(1426,486445388564701225),(1427,9445818463007429746864),(1428,1135028616360861876),(1429,195720318378052),(1430,486447589735702601),(1431,1720477324451766366),(1433,62129588174889),(1434,121510263587013),(1435,1004404981955256466),(1436,1144042956669296749),(1437,210015244501051),(1438,196819762864166),(1439,1035950524204638402),(1441,12617996332615760011289),(1443,7969961830873486770324),(1444,139652608213087),(1445,819754099503210553),(1446,1693453527530406009),(1447,98967321780281),(1448,27985240146),(1449,1531274456545771597),(1450,441397847418904617),(1451,1153060606586699971),(1452,25703497810),(1453,4685914399168258334775),(1454,228706942173243),(1455,1153058409375260825),(1456,155585324793874),(1457,140201960431700),(1458,66527030820917),(1459,1153058407294886041),(1460,136905372803174),(1461,1153058409308414153),(1462,1144016572148334655),(1463,27505866598602031528951835),(1464,1153058408234410137),(1465,1153058408100192409),(1466,1153058409979633848),(1467,8560329699376322068646),(1468,11437553315291949621270),(1469,222854595620511116751668420626),(1470,11806425148020826218537),(1471,21542985787),(1472,995415378645057725),(1473,1612347497383387177),(1474,4169243416274607185961),(1475,229254751805507),(1476,999917878961954969),(1477,999917329071923353),(1478,126038486647585534447624228),(1479,1153058409375523029),(1480,206720266993785),(1481,218259165700130),(1482,1121514519010205719),(1483,128654940856372),(1484,139650057699387),(1485,213860716535842),(1486,170978017976361),(1487,107605761522903003450220580),(1488,3137851),(1489,1531273906789957709),(1490,128657827389637),(1491,1153060608599883932),(1492,1603340845535633449),(1493,1396163716932083743),(1494,231453775028309),(1495,1540282755446382614),(1496,75264192528649149941842056),(1497,1153058409308299417),(1498,128657222557782),(1499,1603340846676647972),(1500,4464526443736432287763),(1501,940929338725069483082621878331),(1502,8634031088584394416212),(1503,1589431),(1504,1144031967324389459),(1505,24092885074),(1506,1531274456545533971),(1507,1121518367435841689),(1508,1540282755445858323),(1509,1153058408100200601),(1510,508965587268313129),(1511,14020939695025891532845),(1512,98966449619093),(1513,120960977551519),(1514,8117553791813352095893),(1515,129208120098974),(1516,15772475550),(1517,210018935758907),(1518,563016481458577463),(1519,616561243064661787781352554648),(1520,128106796474565),(1522,28253675602),(1523,11806488226453155913769),(1524,229254751805527),(1525,7969822189045649948808),(1526,115158154280077014451290167),(1527,1715904447135522836),(1528,3121463),(1529,1896048432230342676),(1530,990910129817362633),(1531,1414224301640876091),(1533,67103500542409780936212632),(1534,13624737989),(1535,208922913775708),(1536,13134590733973505613865),(1537,2988723862498156314652),(1538,229255355883602),(1539,1603343596932210761),(1540,207265526022224),(1541,23958667346),(1542,25570001023),(1543,572019282264440900),(1544,1067457028019355804),(1545,11806425148020893351983),(1546,22884925522),(1547,1878103311275499612),(1548,11364230276286700634171),(1549,209464549277776),(1550,83418980863148113956872210),(1551,810733705035440277),(1552,12765570287955625025562),(1553,69521462848593782441025686),(1554,11363464596172608577555),(1555,9187518980837935972488),(1556,1396146674501804054),(1557,28714607950778122765615122),(1558,100065961246871),(1559,196270409744425),(1560,986394981894971547),(1561,1144016572147818555),(1562,231455586689065),(1563,1342104577746755623),(1564,4612194981814089474089),(1565,4612172463815751278633),(1566,9371630605862884007959),(1567,20871659602),(1568,209464213651524),(1569,1035945575865442501),(1571,990912328102273181),(1572,75264377018611734270156972),(1573,9445872513348911407301),(1574,9445872493556225515707),(1575,139101912670389),(1576,31133049908326391303356434),(1577,14966595740),(1578,120960977592474),(1579,120960977215644),(1580,3136257265096450080786),(1581,102762089260012943863881765),(1582,1121515067961442473),(1583,7969822187946138304648),(1584,2287666511907509370916),(1585,4169243416824362999849),(1586,1387177408465379348),(1587,445898147504554002),(1588,1153058408301404313),(1589,1153058408234295449),(1590,26106159122),(1591,65289927187889774153334920),(1592,463904850238169129),(1593,25692736060538478311809058),(1594,1004406083547381919),(1595,1396185707231764518),(1596,169328549208109),(1597,208915598770235),(1598,202317723697199),(1599,999917328266371222),(1600,1531274456948449300),(1602,207264519217237),(1603,1135009372759335004),(1604,1535758262950215702),(1605,1950089428668301334),(1606,12175256455500821782597),(1607,463922444504834103),(1608,463922444504809545),(1609,1139531116543770772),(1611,235302669836370),(1612,1121523315305283753),(1613,534854781291855235190636052616),(1614,11806479191216153337904),(1615,4685882870120831180838),(1616,20871700562),(1617,14130777986337360748585),(1618,139650796011678),(1619,1612345298024915023),(1620,65289927061787335118192776),(1621,1157565308880224491),(1622,1531292598890307604),(1623,1139547611097522392),(1624,1711436583985127484),(1625,12617996332616766644249),(1626,101561870416186148748034056),(1627,1441184869865873447),(1628,11363464596172608692259),(1629,208922041360492),(1630,4612172441276031369264),(1631,563012083076472873),(1632,1148550411768807614),(1633,210015244001311),(1634,1062978719441445066),(1635,1148557009375445182),(1636,1720444882751512638),(1637,1540300897656692758),(1638,195717969240100),(1639,199019188805706),(1640,230905831325749),(1641,25692699261632521009700889),(1642,1878139598783594588),(1643,1387139475112747028),(1644,1612345298024521769),(1645,1540278906820091926),(1646,3136257270044453732370),(1647,1711436585126035509),(1648,210015244501023),(1649,3948017609674309795876),(1650,851282594758877330),(1651,64382716206256697879199880),(1652,8120975442),(1654,8121049170),(1655,130305551278274),(1656,544994385696841801),(1658,995399983804268701),(1659,4169315483214023999516),(1660,767592345487589822659620749368),(1661,594280738954618922648581144628),(1663,851279295821291666),(1664,1396149973036736550),(1665,544997684500004920),(1666,11363685296194319745077),(1667,93701049016916505224740902),(1668,69823399142073763710042258),(1669,77380440019353652018593846),(1670,1603350193397932105),(1671,9445872505652464279733),(1672,1153060609002799291),(1673,130306960498860),(1674,1121517267924459716),(1675,990912328974459027),(1676,1121523315305259177),(1677,13020651682),(1678,1589435),(1679,1950092727538876464),(1680,1148535561113149526),(1681,1153058409375260841),(1682,1153058409979240617),(1684,574473699433001613256558190728),(1685,990910679572979865),(1686,534854781291855223646099546248),(1687,100067236446375),(1688,572011034853433406),(1689,29621892683356498305671193),(1690,15237474527328594444361),(1691,990912328102273171),(1692,138554169589859),(1693,231454110662726),(1694,563012082405703748),(1695,195721459228708),(1696,846820507485345285507434299446),(1697,66528037658660),(1698,1058467972988494019),(1699,13825794206),(1700,93090424327065744601022489),(1701,209465354133545),(1702,68726724927529),(1704,1121523865061089433),(1705,4686035996356385349673),(1707,11806335076028345942045),(1708,999917329071677590),(1709,1153060609002922204),(1710,1035941177617612999),(1711,69825901027369),(1712,1747458785142210588),(1713,9187564043225441697945),(1714,878300893853974677),(1715,207265190436932),(1716,1720571878760570927),(1717,23019143250),(1718,195720317820963),(1719,1616823056242884630),(1720,1396185707164639270),(1721,1711436585125765173),(1722,11806479219253901189161),(1723,11363577188362450542617),(1724,4612172439626495467540),(1725,616564566319127896384810942600),(1727,1387141674270367780),(1729,126457461932231),(1730,72543445140014761958359093),(1731,77380550735813898563551256),(1732,1080992568866095295),(1733,65289410679062857648423062),(1734,58830784970822),(1735,999917878961758361),(1736,1135029166586626245),(1737,2974055),(1738,8560118005452542083121),(1739,119860995530845),(1741,195720318345284),(1742,1612415122516000820),(1743,102265051635863),(1744,37782916742515490650759193),(1745,1080966173539803194),(1747,8191340768108593004690),(1748,860289795624386711),(1749,623994323835348579804364734516),(1750,100066832883765),(1751,837768498012176421),(1752,563009333626634322),(1753,1396148323769294870),(1754,1053963822665654466),(1755,486445390443913284),(1756,572025878461775931),(1757,572025879401316411),(1759,572025879334207580),(1760,572011035054719038),(1761,12544767872495180750916),(1762,69827377856571),(1763,8855247873140889280564),(1764,1144016572014460980),(1765,563012082002993225),(1766,8707709976289488437291),(1767,229256563925051),(1768,8670969634721742938274),(1769,999917329072120009),(1770,837768495126519860),(1771,13020651666),(1772,767559398163400248207123898423),(1773,986405430141468826),(1774,572013783833624614),(1775,121508518387863),(1776,77077212341207866380173498),(1777,77077212341207866715717818),(1778,67103315993896003271114898),(1779,75264155603631956639121576),(1780,1067454278904684692),(1781,32342566019256577125965846),(1782,126456052383783),(1783,1144046258962169919),(1784,1148540515224502446),(1785,103915929772194),(1786,972894628306198676),(1787,7969952806079764340889),(1788,968391031027605652),(1789,121510733455532),(1790,16175161502),(1792,1396185707164540963),(1793,114856808138313647308800092),(1794,1148557009375371451),(1795,963870384338944063),(1796,626468994619286449688080244892),(1797,25703686197),(1798,66524413337636),(1799,1153060609002799285),(1800,1153060608667197621),(1801,1148554810352115913),(1802,1153060609002741941),(1803,100065759666233),(1804,1121523865061089449),(1805,1121513418693992617),(1806,1121518367436087494),(1807,136901614297225),(1808,77380440014875341092094105),(1809,1042376646128248075046332334135),(1810,28186763326),(1811,8670969634721742938284),(1812,140203907203230),(1813,13020602514),(1814,1589429),(1815,1044931881915932808),(1816,1148536115768443030),(1817,140203236376734),(1818,17114652830),(1819,72544109294885952004866184),(1820,17114734750),(1821,995412076083191954),(1822,9408974521053518479550),(1824,132506654982302),(1825,16175128734),(1826,486442641664942148),(1827,12766061181414587195474),(1828,1044962120969011358),(1829,1148544913002389655),(1830,1040449724778561682),(1831,37782916742516040406573081),(1832,7010591510957521100953),(1833,9408668240539762811033),(1834,9408663729243554046105),(1835,1040442027928903849),(1836,631416825582943192566702874774),(1837,7969952814327376576658),(1838,1148531167496429742),(1839,940910601334190783687191593080),(1840,986401580642582683),(1841,13020618898),(1842,1715905546915635226),(1843,4612172441275964235802),(1844,196270409736233),(1845,62129588052009),(1846,563012083009364009),(1847,1878051627853299780),(1848,1148557009375371445),(1849,968391031027835033),(1850,8523395679932774727833),(1851,6936804533563641110676),(1852,76472491149944878255120537),(1853,990910129817165977),(1854,66498779274552056322916405),(1855,1053963273782206618),(1856,1153060609002479789),(1857,1697995613688774748),(1858,117659959255191),(1859,102814740316309),(1860,74962256307204769859534900),(1862,74962256307222364193259588),(1865,3080440),(1867,9372085536505726861532),(1868,140203504951515),(1869,196271215050811),(1870,74962256307203669542961260),(1871,8855491124148501790788),(1872,8855473093253559672903),(1874,76170812957749643903467588),(1878,107603032057855374236033092),(1880,1711499815500619836),(1881,9372080998817211940988),(1882,1049460773398061253),(1883,963886880972759098),(1884,1080981572541087827),(1885,534854176828936405283429826696),(1886,792351145240270752832425869374),(1887,108207494967681382668992564),(1888,102265185853589),(1889,13135216819544397938756),(1892,9298240005711164358724),(1893,576947161807529617883995259038),(1894,8117553799512148492474),(1895,122610245099711),(1896,136351656124469),(1898,7822239212209657339963),(1899,8486457137094229745748),(1901,1724937488067649577),(1902,206720401080441),(1903,138554573144173),(1904,1148531167496462510),(1905,15705137349),(1906,4464621031424040296501),(1907,9372081033455855141048),(1908,5111746645579737239928076581699678),(1909,13577938677308997992556),(1910,9298276037814301507652),(1911,9298276037814302588996),(1913,64685353606608171112874052),(1914,108208159068491231755042940),(1915,4169446093652947804201),(1917,1531956),(1918,1053962722549948575),(1919,584364524697841972512619298978),(1920,963883583378350277),(1921,139650796044446),(1922,15237573588926331265050),(1925,111613651992722),(1926,932350138709885086),(1927,114856808354489731648561244),(1928,94909827262544455701856282),(1929,1612417324895617192),(1930,9187478466035421986971),(1932,8191345281054807646370),(1936,67103537435891880705867922),(1937,76171477256712379035877500),(1940,76472085213489965166772370),(1941,5111761500859175565750755882655797),(1942,4381458567216062779299190237462664),(1943,122610245099694),(1944,13020602530),(1945,140203504550046),(1946,140203504689335),(1947,114856808354486429422420020),(1948,1144016572014461054),(1949,71032583252144118314819770),(1950,64080005244108909296451736),(1951,114857103286218826661691484),(1952,631421964292444311084720259236),(1953,1148538315999994054),(1955,9408825884671951233182),(1956,1715930288813170761),(1958,767592345487607844760214749240),(1959,140203907342523),(1960,1062978718233223341),(1961,1711496513744511068),(1964,208924121595996),(1965,138546586157148),(1968,140203907604699),(1969,594280738954618922648581677114),(1971,128656485163167),(1972,1053964373361123525),(1974,1135006073419169829),(1975,139650460475560),(1977,999919527222878402),(1979,11585118260682169860122),(1980,990912328102264988),(1982,1062978718233223323),(1983,1116992775226597433),(1984,27717001310),(1986,114856586777384762794147946),(1987,579425458335557319527531774011),(1990,990912328102264981),(1991,810740300427239518),(1992,837769594772381754),(1993,140203236516059),(1994,1148544913338228938),(1995,12483289151),(1996,1607853793696243765),(1997,8634067138823836876949),(1998,9298239979326844903516),(1999,1144046262184165535),(2000,108202661326189092441350185),(2002,986400480124199067),(2003,117111008960661),(2004,846820508001719015980996902967),(2005,614090803521065537604366041148),(2006,614087779435547971073467711547),(2007,5030532812734094830307495147503768),(2008,1612415123858407511),(2009,9408893440865653530778),(2011,1144013269855313977),(2012,990910679572783257),(2013,25637109887),(2014,999917328065093787),(2015,106663500800151),(2017,846820508001935232743575797814),(2018,1035950523265114306),(2020,77077507489113596361244866),(2021,1711470125062791260),(2022,69827377725499),(2023,68727060529193),(2025,108205576281092440229429300),(2026,4612194981814089457705),(2027,524940984517552915719240974395),(2030,1035927976698961979),(2031,140203504812190),(2032,1711436585461702709),(2033,114856808336441793135296565),(2034,792354167407191735342417231925),(2035,231454446280772),(2037,1035927978377003071),(2038,76773504971112083230613572),(2041,74962034712087604405026876),(2043,1139540462862295213),(2044,1053942376886517823),(2047,15704498285),(2049,999920078253760699),(2051,12618036868861838139465),(2052,954862088324022309),(2053,128654404575394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c16c8d570c1d 0x29963b686610ec6 0x265254ec3e70a49 0x8a43f54aad82ee) (w 0x2d0611588009663 0x18825a2c2310fc9 0x25345234be3989e 0x14c420186790dce)) (q (w 0x15641c686270236 0x2344556850f0ec2 0x25bc400411b8ed2 0x17aa2acc9670807) (w 0x21343dc89930236 0x8ac4bb88008237 0x46e08d87b91f1e 0x389a1b8c3cf06e1))) (q (q (w 0x46c42949779bf6 0x35144678dd68237 0x58c0e381f69327 0x1d844988fba838f) (w 0x1ce639c8edc97f3 0x19a2536ca6d0679 0x80c2794c4585b6 0x13ce6ac8fae8407)) (q (w 0xc2641c2930f49 0xd9c5a14c958312 0x3b607681fc99d7 0x189c29882031329) (w 0x1d84498845b092a 0x143c2f5876911a2 0x2a9c41b41fd909a 0x1da446888150407)))) (q (q (q (w 0x7f4426854f0bd6 0xb0413e832283fb 0x214c0fe811a8a9f 0x1cfc2548f508237) (w 0x214c08d8a6683fb 0x1ae45cf86ee8237 0x10943f24b9f930e 0x3e473f845899e7)) (q (w 0x356c30d898515a6 0x1cd267ec4cf13c2 0x5741348b83173e 0x46c42b4d278a1e) (w 0x353e5cd8a468237 0x12246954d558cd2 0x356601c805e9aaf 0x35f641e83df1081))) (q (q (w 0x2142582cb051c59 0x46c426885507be 0x9b613682569b03 0x7600e871d0995) (w 0x199427a80110141 0x46334866b0e3e 0x215a050cde91bf5 0x270c31244cb9b02)) (q (w 0x19966878ab689eb 0x218c14489c31315 0x1bda38ec85b0f46 0x8a43b089310456) (w 0x59c79e46f78bd6 0x1bde37b88528e3f 0x2e9a431cbf90bd9 0x190c39f84d503e2))))) (q (q (q (q (w 0x17224c5c11b0996 0x81c10f856f081e 0x99443149c38b26 0x190c26a8ba690c7) (w 0x24d25fcc11b0996 0x201c2f5893585f2 0x5bc45189949a1f 0x228c55488029147)) (q (w 0x17b413e87d49147 0x1e145298981132a 0x4c0d5816f1146 0x2fe417081ed10c6) (w 0x154c2aa873f1316 0x228e37b84cb0236 0x271a4c5c89d0c41 0x143c4e749c79552))) (q (q (w 0x1f54706880297f3 0x187a5fcc15517f2 0x228c265811b0c86 0x186c45b8d0e9b03) (w 0x228c265811b0c86 0x24c45544d0f9b02 0x9f449a85ec9b33 0x132a49ac7d51006)) (q (w 0x46c32188a30c36 0x26544318b029147 0x1da43a788d10ba2 0x1bdc5fc85eb0026) (w 0x24d408d85530aaa 0x343c4518571116e 0x218e37b84cb1b02 0x187a451c61d0995)))) (q (q (q (w 0x190c451889d09aa 0x186a451c11b0996 0x35fa49ac2e309a6 0x1a7c358818103ae) (w 0xf40a381ff0ca6 0x26641998f11054e 0x294c33f86d1132a 0x2aa43c287830d76)) (q (w 0x143c3ed880905f2 0xccc45b89348667 0x217445182bf0c86 0x15540cb855d10c6) (w 0xcce37b84cb0236 0x213a431c573109d 0x9f43b0893109ea 0x122422944f593a2))) (q (q (w 0xe3427a87d29147 0x154c37b833315be 0xcce429884d0236 0x333c31283b91435) (w 0x1d8c3b087411262 0x1cac56681aa89eb 0x25cc3c2816f0426 0x196e2b986250cb6)) (q (w 0x24d626982e30c39 0x187415f8aa911b1 0x133c32189350fa6 0x46c2f587611262) (w 0x3a5c19986f70996 0x253246cc11b0996 0x335c33386250dca 0x199e1418059149e)))))) (q (q (q (q (q (w 0x35b41a181ff1855 0x23d43128627178a 0x199c3d08573140e 0x23444988999132a) (w 0x261c49f86b90e82 0x17ac3b187690ec2 0x7fe42887d3104e 0x1d8c66e86b909e1)) (q (w 0x27e46a18bb91a06 0x1e7c42c88290506 0x7fe0ff885b0faa 0x1f643eb84f50bd5) (w 0x13d61c6871c8507 0x133c39f859303fd 0xffc60141ff8976 0x173c4cc815f07ba))) (q (q (w 0x1d3c46889031b36 0xf763b18769130e 0x46c42846678bd6 0x227407087d30cce) (w 0x132c37b88d90ae2 0x38608d8553071a 0x2a6227ac50f09e9 0x6041b6827305fa)) (q (w 0x1bcc34d86e30cea 0x7ec1ff841b065a 0x173c4cc899502ae 0x6c4818d9b0ba2) (w 0x261c3a788d1114a 0x1d8c3b4876107ba 0x15c40cb84f50bd6 0x23640ff80e10506)))) (q (q (q (w 0x1bdc1998555071a 0x6e08d85530996 0x2132070cbd108a9 0x3374292401b8036) (w 0x22dc30f411b9206 0xa0e44e84d503ff 0x214a08dc50f0235 0x3e3422c401b8036)) (q (w 0xb7c62783f707de 0xcce267861f0c36 0x337209cc10f0271 0x6c42b436d80a6) (w 0x26540fd85d08037 0x2a0fdc8d10e9e 0x16e46f84085810a 0x132e2ac876287bb))) (q (q (w 0x6a20ec01f0839 0xf3c66244f58b46 0x199e76084588ab3 0x9da34dc8930f91) (w 0x31ec34d46e38742 0x20047ff8c7a8d37 0x1d8c4b388550dcb 0x1bde27a85eb0de7)) (q (w 0x12e238ec01b0c76 0x13e409681290dc6 0x33042d880310dc7 0x1b9246cc4f90b5e) (w 0x3d4a4a6c76312ce 0x175c51249cd939a 0x286e55983d293f3 0xc409483150972))))) (q (q (q (q (w 0x16bc66085b109a6 0x293e4fc873f1d02 0x20a44118aa7101d 0x1bdc27a8a4e959b) (w 0x27ea27ac01b0e3a 0x109452346f798b6 0x13d238ec80f1022 0x215227ac01b1ec2)) (q (w 0x3fca527c84f13de 0x224c3e94b0385aa 0x300e00383d297f3 0x13d4615cf4f1981) (w 0x13d600d8f610036 0x3cc264843b0ddd 0x17aa21dc3e303be 0x3216415883b190a))) (q (q (w 0x214a660c8ff0fe5 0xb2c57244f589ea 0x331669d877895cb 0x3b02333c6670965) (w 0x337625984590252 0x1c8a687c3ed0971 0x47c01841198232 0x23fc46985348e47)) (q (w 0x21726c0c3671a77 0x268c7014cc19982 0x36f627a86449b4b 0x253a4e6c4bb1399) (w 0x259c3a0860d0ac2 0x380e76586669bff 0x28a24f2c4bb13c9 0xe847a18d9f06e6)))) (q (q (q (w 0x1334268847b1453 0x389e75c86ee9c1b 0x38fe25981270741 0x182c30782c71b45) (w 0x3a2e3b189671b47 0x1b8c47c8de30061 0x27942584e8f8422 0x27962dc840f1dbe)) (q (w 0x12cc25d8e8b0bd5 0x8444f280310252 0x6c27a8dbd0c6e 0x36f6575863693cb) (w 0x3a2e1b583691bb1 0x2152747ce8f0c6d 0x145c2b049e593ca 0x3a5606082ac9d23))) (q (q (w 0x3a5e116822f0555 0x307a751c3771e85 0x1d6471680310112 0xdc423d83a108ae) (w 0x3a9e18a8e3c983f 0x30c26f1c4131bc5 0x2012754c4b906ae 0x200c3fc87fd19e2)) (q (w 0xb401585c499e3 0x3abe19e800a9d57 0x1dca760c413081e 0x84c6e64ec59e0a) (w 0xb042a78155054e 0x1ca26e6c7d313f6 0x1fec3fe8ec78a1e 0x3b1c3f34ecb9006))))))) (q (q (q (q (q (q (w 0xa041798ed38fda 0x58448142819d96 0x3b1c3e741618faa 0x1f52763c7d50f9a) (w 0xf8c54e4ed98a1e 0x3bc6298884c953b 0x18c5df86fb06ba 0x1da4468873f0b26)) (q (w 0x3b2a77cc9e50bd6 0x1f24005827d06e2 0x3c1e1b8800a9e0b 0xf3c4588bf70971) (w 0x1d8c36882c1177e 0x3c1477c8ed90bd6 0x13d42a98233046a 0x1cfc2c98063099e))) (q (q (w 0x36cc3f54bf793ca 0x3be450b87c69df3 0x1d8445283a100ea 0xa046e64ef98bda) (w 0x1b4433088011df2 0x17b43b1876d0d72 0x154c30c8bf71efe 0x1cfc2c984cf09ea)) (q (w 0x4343574bf793ca 0x38c191832503f2 0x8fc4888145006e 0xa0415482a71d8e) (w 0x19846de8f7f1d96 0x1d8c3b686b90da2 0x3a3c5d385eb057e 0x16e42ae849517ee)))) (q (q (q (w 0x75426a84cf0036 0xc20fcc9e50e7e 0xe8478386af811a 0x12e40db8e9497ef) (w 0xa0471683cf1162 0x81c4588f309b9b 0x99470b80130356 0x17ac3b186d11b9a)) (q (w 0x8b40ca880117ee 0x18c0fc822902ce 0x2794267873f0b26 0x16ec2dc84f50aa6) (w 0xa0415441f98036 0x1d8c36889071d96 0x38fc5df8f7f0bda 0x2f8c02582bf19ca))) (q (q (w 0xf1c2b480630c42 0x12cc6a284b10182 0x13d42a989e503f2 0x81e1ab800a83f3) (w 0x7e627a81f90aa9 0xc1c5dc83431405 0x1da40fd8b1902ae 0x15cc6a1827d0ec6)) (q (w 0x1fec40287c913a2 0x12e24e8c803100e 0xb400383c901b2 0x1ff462d8d428793) (w 0x201c3fd88050f92 0x2ee61b6882a9407 0x32125fbc36b14e1 0x2afc0494c5b95be))))) (q (q (q (q (w 0x28a61d08a290906 0x20a44118c5114e1 0x10fc01c81bd021a 0x2ee452382a70552) (w 0x2b7c4fd891101d2 0x1d8c36886b90ec2 0x1984192876911a2 0x1f3a074c5ed0eda)) (q (w 0x3c32086c7cd0e52 0xb040744abf805a 0x85c58887f081d3 0x3dfc086854f01d2) (w 0x1d844528e8d15be 0x3a62f5876d0cc2 0x20a44118a990fc9 0x153e57b8620821b))) (q (q (w 0x3a67bf828101d1 0x20a44118bf70219 0x350c0be8c72821b 0x1094769883904aa) (w 0xa043778331021a 0x22943b488d10ec6 0x316c71385eb0ec2 0x17ac3b1823d15be)) (q (w 0x316c6678e26821b 0x17ac3b1874115be 0x2a6613987ee8503 0xf4a453c2f3114d) (w 0x11c0108de506e6 0x2142023c3a11b3e 0x7dc0aa884f1a86 0x18642e2820d0416)))) (q (q (q (w 0x1cfc7478de30c2e 0x20ac37b883a9623 0x3ae452346f78fae 0x244421f88269773) (w 0x2b7c523827d0582 0x1a5221fc5eb0ec2 0x15cc0a181611a9e 0x1f543e689951a86)) (q (w 0x274437b8bb9087e 0x24fc4c3876115be 0x1da446887630d72 0x2c4474682290bd6) (w 0x12ec267873f03aa 0x65c0fc89e50036 0x58612984f50aaa 0x1d044278ccf10a1))) (q (q (w 0x10fe1dc85eb0ec6 0x13d40fc81610962 0x1a566f18a2882c3 0x24fc74680e91405) (w 0x6aa074c5eb0ec6 0x3a5c2e28d470416 0x4341328e170026 0x3a3419f80e902ce)) (q (w 0x134c26a81d50d2a 0x6c25d84cf0e7e 0x15540cb855313ca 0x58427a81f91d56) (w 0x11c70182808037 0x12cc25883b9081e 0x3aac2a981610036 0x18da00dc4f503f2)))))) (q (q (q (q (q (w 0x133c33340479b12 0x20144d887fc81d3 0x1e82086c8030ff2 0x1ef20b0c83b1192) (w 0x7e642c87ef11fe 0xa063f888ff0f7d 0x1eba2aac40f07a5 0x29fa34ac8071476)) (q (w 0xbcc73246f7842e 0x214a4e8c2c718f6 0x16c1b6401b8036 0x351461884b286db) (w 0x12c46ef84b893cb 0x28a66f18d889407 0x391253fcbc30a69 0x20e440b8579068e))) (q (q (w 0x3c400e4b119052 0x28a651486369773 0x1eca5e1c4cf1501 0x2fde40787e51b02) (w 0x1b3462dc9af11b5 0x321633d85e711a2 0x32142128bf71d6d 0x2164588885e97ef)) (q (w 0x2b7c5fb4b1195be 0x152c72e88371622 0x18dc2d788d90a9a 0x2c4600d863d0b62) (w 0x1d0436688f103f1 0x1fd20fcc7350e7a 0x202c40f87c31b02 0x1b1c5298c5a97ef)))) (q (q (q (w 0x316c3bc8f5298b7 0x31ea642cadf17ee 0x217c2bc88f111da 0x2a326a7c80310b2) (w 0x32143fe884103f2 0x4a425c83b91a9e 0x337425d8031062a 0x16c42eb80631622)) (q (w 0x18f431b88d90b5e 0x7e600d854d0a96 0x11c4588cd831405 0x2ee65dc8446990b) (w 0x24a6a7ced50ff5 0x2ee45194d81800e 0x9d46384bb9927e 0x37144004c718612))) (q (q (w 0x377e42785791b9b 0x2c4647e8b111c39 0x26be4d788a90e69 0x21540fc8ddf10ad) (w 0x138c083875c83f3 0x12cc49283c703ce 0x11e478a86fb1406 0x11ca3aec22d1b22)) (q (w 0x16340e74c85990a 0x12e425880fb03ce 0x8b4114875d1b06 0x152c64285fd1136) (w 0x6c0fc85a30a9a 0xd9c2128a7e8ebb 0x1ee441b88270fd6 0x143c2a688150452))))) (q (q (q (q (w 0x2e6400d854b0eba 0x7e42d1854d1002 0x2e3439a475d8036 0xa5c2458c9a971b) (w 0x34ec3f54c9b80d2 0x20543dc83670a1e 0x20045cc8229106e 0x1d74588854d0a96)) (q (w 0x7e400d85a30a96 0x30e43f241f9909a 0x23fa3aec82d0f66 0x1efc3f88e270d8a) (w 0x389e2878bac9bbf 0x3d343da826f0fcd 0x31ec3bc86c71c4e 0x8a43ae8ddf0afe))) (q (q (w 0x1d7640081f90a1e 0x15fc40a8e9b13e5 0x1544400882710a2 0x21540fc801b0eba) (w 0x28ec3998a5a8ebb 0x160c2c08bb89bbf 0xd1c5538db70e6a 0xd1c4104bb9884a)) (q (w 0xf7c42b4db79066 0x39160fc8e3f90a2 0x7e42ab84811609 0x16e44744e658036) (w 0x18dc51486e311d3 0x1544371cc850bee 0x399600d81f91cca 0x1d7642a875d1c8a)))) (q (q (q (w 0x39163dc8c390fd5 0x6c64285f71451 0x3a3e79a86369d1b 0x3a564cc8a871b45) (w 0x143c13a82f3159d 0x202c3e187a70fea 0x2c37d835d1d2a 0x114c22b84bb00ca)) (q (w 0x1e9e11684870a86 0x8b43d3834d1e61 0x2b3e7558abc8f4f 0x108c1d7833b0972) (w 0x2afc6c44e958792 0x3a547154e978c6e 0x115c00a84cd00ca 0x18c20e854308a6))) (q (q (w 0x155c24387a70b32 0x8a43ae801b03f2 0x1bec1e4838880cb 0x2c4420e8e2d0f4f) (w 0x37a274ac01b0aa2 0x12c41a7859f08a2 0x3a6e5fe8f7300c6 0xa542a881f91d2a)) (q (w 0x26bc4214e958036 0x26bc6be4eb79042 0x213c42a8eb7102a 0x7e474a8b1115be) (w 0x6c03285510eba 0x8bc3d3800a935f 0x8b47328551083a 0x51434c4e958036)))))))) (q (q (q (q (q (q (q (w 0xbcc4e882a7007a 0x4343f58903058e 0x1dcc39a872b0d9e 0x182c6d88dff0ef2) (w 0x9c46f5410d95be 0x3bd46c98e908d33 0xcf41dc810d10ce 0x2c19583c90712)) (q (w 0x12ec6fd81d5045a 0x10747328197047a 0x3a6c74a8edf045e 0x26bc00d8551052a) (w 0x7e43ae822900ca 0x33742fb8636821b 0x26bc74d810d08a6 0x7e40328551052a))) (q (q (w 0x2a32032c75d0036 0x1ea2086ca5318b6 0x107641988431286 0x3623aec3f90b3d) (w 0x26be25c804b038a 0x316e0fc8e3f10a9 0x3c526f5c2690e41 0x37fe25984b11b06)) (q (w 0x1dcc39589f30e39 0x15fc2878c7b0ef2 0x209c42888010e3b 0x3f5c3fd4e6590aa) (w 0x36143e74e95905a 0x154463d87791c4e 0x21444008d858afe 0x399442a85511d2a)))) (q (q (q (w 0x32142fb8e8e9c4f 0x398a732c01b1d1a 0x1204047847106e6 0x398e00d8e650742) (w 0x3ae43df8b550fb1 0x389a732c50f100e 0x6c03281f91cc6 0xd144554e2798b6)) (q (w 0x35e401b80e30682 0x27443bc8ef31642 0x1f94407889504ce 0x1c74163857f0f9a) (w 0x7e442888010a1e 0xd1642a8e2700ca 0x1f343d98ae50fc9 0x39942bf8d850ff6))) (q (q (w 0x1c7600d85511ec6 0x9a40bc8b9d1a0d 0x202c3e187f50fba 0x6c1a285510e3a) (w 0xd160328e2703f2 0x1eb2371c6e30035 0x1cac36389bb1b66 0x21442bf8c7b0ef2)) (q (w 0x202a38ecdab1ec6 0x36ac38e88ab9e56 0x1b8c2a883a100ea 0x6c62d8e27068a) (w 0x21421a2c06503f2 0x60429943a183f2 0x10bc218864b0d3a 0x25ec3e981570cfe))))) (q (q (q (q (w 0x1dec3958a5303f6 0x143c0cb8c7b0ef2 0x94c4008ae58afe 0x7e42ab8065106e) (w 0xbcc3924d078742 0x1f8c3e5836b0e4b 0x10bc55385310a66 0x1b1c529867f0d9e)) (q (w 0x143c63d87790ee6 0xa217c8010afe 0xcc401e800382ae 0x19fc4e8897b0a4a) (w 0xb2c30687790e56 0x10bc3fe87cf0fce 0x1254287857f1a0e 0xe841a2843900ca))) (q (q (w 0x15c403184528743 0xe8442a442f8976 0x2c94217899c8743 0x1efc3ec815d04f2) (w 0x28ec3d5442f900e 0x26744dd87b8933b 0x1de43bd872b0e9e 0x6c2bf855118f6)) (q (w 0x26fe61a89be9a0f 0x10bc68387af0f92 0xd141d084870aa2 0x215400d81f900ca) (w 0x38342dd8c1e80cb 0x1b8c75a8dd308a6 0xd14032847d18b6 0x3402032c1f90036)))) (q (q (q (w 0x9fc3c841f98daa 0x234c67c434584d2 0x19442643a1951a 0x1be022806e80cb) (w 0x383a217c9a90c3d 0x1b5631f8e810e7e 0x1faa4d4c26f14ad 0x2a3642b87b91abe)) (q (w 0x15cc3bf4c1f8452 0x37a262dc84f0eff 0x301c40a406f80de 0x1214627871e99f3) (w 0x321426984d50e7e 0xa542a880651bfe 0x31cc33f471f8036 0x241429281e10286))) (q (q (w 0x14cc40a872b068e 0x2aa43c28a53159a 0x50e42b88010a1e 0x50a566cc1f1099) (w 0x21340a1c197047a 0x8a456685510e3e 0x2f04578471f8036 0x2b363ef88210f8a)) (q (w 0x2d52578c71f1135 0x30542214b558a1e 0x2bc42a68850982b 0x3bdc4274d078036) (w 0x36163dc87d3106e 0x37a640a8bb9106d 0x182424a8e0d904e 0x1544683884d00ca)))))) (q (q (q (q (q (w 0x2ae2683c01b15e2 0x1e7402c8aa91176 0x209c40088150fa6 0x2a0425d88bb90ae) (w 0x341c5e38c850bee 0x2bc42a8871f00ca 0x121445d4ab98036 0x15446ff8c850976)) (q (w 0x1c7c00d8d0715e2 0x1e147dd471f9572 0x213c28b810d1177 0x19941148e96821b) (w 0x6c38f86390daa 0x155425c4ab980ca 0x2d42474af1800e 0x17f479640b58c06))) (q (q (w 0x4a45788073016a 0x2bac18b8da90246 0x644fc84d309aa 0x152c12485a30b5e) (w 0x1c7c31c86370422 0x27e655c80650036 0x2bc2683c3c913ad 0x15cc3eb4af18096)) (q (w 0x1ed4735883a9b53 0x2bc47904e278f9e 0x362420784b109a6 0x18e44fc86371d1e) (w 0x398e38f80650036 0x216c3ec8b9d0501 0x1ee2140c7bf100e 0x263460c4b9d98c6)))) (q (q (q (w 0x2e74140498d9d7a 0x2e9c15f8c6399f6 0x18dc74b82f109aa 0x99455c89f91cc6) (w 0x19438f86390c06 0x15a425a4e658036 0x399425ac6390c36 0x18dc10883170252)) (q (w 0x27e431c8e631d2e 0x3996032801b0e3e 0x33ec246875b1739 0x13545d382bf1cca) (w 0xc5c0948281096a 0x27e42ab8e631d2e 0x18e431b821105e2 0x2ae4032801b0e3e))) (q (q (w 0x2ae61a38c1493f3 0x3624578840f1e41 0xc542a684d311d2 0x6c03286390c6e) (w 0x6c03286391502 0xd1c5308aa691d3 0x383441e881b105a 0x4a425a84bb109a)) (q (w 0x1b8c4748e97062e 0x12544fc85510a9a 0x18e431b82110c12 0x1b8e032801b0e3e) (w 0x3dc031889d1f35 0x17dc22a84b308a6 0x1943718af3099e 0x349c3f5401b8036))))) (q (q (q (q (w 0x209c3e987b9109e 0x1b8e2878ab880cb 0x121438fc2990c09 0x20047e6885691d3) (w 0x298625d89f990aa 0x37fa5cecec511c9 0x6c30284810452 0x10945ac8b3a9a4f)) (q (w 0x39966a28e2c9cc7 0x109437787831f75 0x3a362878827106e 0x389274ac84d10ae) (w 0x9ec02c8bf397e6 0x38943638db29d37 0x12143f5847300ea 0x1f4c74d879d178e))) (q (q (w 0xb1c17c8e951a4e 0x2154413880110ae 0x19fc7124d2794c2 0x120461684729d2b) (w 0x23fc57c86c49d6f 0xa2c14a87eb0f72 0xa643ce4af990ae 0x2be43e98b991d36)) (q (w 0x200442b82f9058e 0x349c4268855104e 0x12343024a6194c2 0x6c2428c8515f3) (w 0x215471f884c9a4f 0x3af65d687849c7f 0x4a409682770971 0x90213bc4810062)))) (q (q (q (w 0xa644b886130882 0x1ee437e87730d6e 0x15e42128b25148e 0x213c41b87d3058e) (w 0x2b7c4138801109a 0x9dc30082650b46 0x16bc2d8801b12b6 0x1106530863d0c6e)) (q (w 0x1ee42128c3f11fd 0x200442688370fd6 0x11041458295104e 0x9dc30085a315be) (w 0x16bc2d8801b12b6 0x1106530863d0c6e 0x2a9c46488ff1b0d 0x19ec2f388d10d9a))) (q (q (w 0x36f442087f5084a 0x1104405885f1062 0x99417885a315be 0x6c4ad82770c02) (w 0x18f431b85af0b62 0x27d444a444194c2 0x20dc3e9850f084a 0x209c426897190a2)) (q (w 0xcc40014a618882 0x9ec612897b0a4a 0x1e5c39586bb0cfe 0x143c44a8d270ef2) (w 0x1f3441682c70afe 0x116c22084950ff6 0x9ec727400394c2 0x1f4c3ce82c70afe))))))) (q (q (q (q (q (q (w 0x1214001880110a2 0x6c2208a5f190a 0x209a001c84d14c2 0x1d438e497192e2) (w 0x2f1c242829908e6 0x1c762208003109a 0x1f4c3ce857f1b41 0x209c132880110a2)) (q (w 0xc42689710e3a 0x2eb44ec40038882 0x31ec3bc872b13e6 0x2134428850f0afe) (w 0x181422088271002 0x3914428471d8036 0xa2c220880112e3 0x2134001871d052a))) (q (q (w 0xbe474d400390aa 0x1c7613f8cd28883 0x3a6a4ecc2711431 0xa2c3004a19858e) (w 0x1f0c7b6890a94c3 0x27643ce490b8fea 0x349e14c860099a7 0x361e13382710f1d)) (q (w 0x181a50cc2f91431 0x9ac45f46078532 0x10c450e48bf80b2 0x198412b8fe4943b) (w 0x31ec3bc877d0d8e 0x5e410d81f89b43 0x201c3f087af05aa 0x16c413b41f99b42)))) (q (q (q (w 0x9da727c6370b5e 0x28a431b85b90b76 0x247948a2684ef 0x135457883d3130a) (w 0x168c54084b909a6 0x84418b81290b5e 0x2bac00186390c6e 0xc31c86370b5e)) (q (w 0xc31c8e97144f 0x1f4c45f879c9d8b 0x3b1e41b88270fd6 0xafc763829918c5) (w 0x4a425a84d5174e 0x8441788ec5062e 0x9dc30082650c6e 0x6c31c85ff144e))) (q (q (w 0x135468344b58006 0x10241d8840f0962 0x289c13b8d89091e 0x180470f8b5f0bfe) (w 0x12d418a88f90036 0x3a3c00186390c6e 0x9de0018639096a 0x9dc332828b1d2d)) (q (w 0x6c31c8601144e 0x1643cc42778006 0x1aec33f8241084a 0x1f4c20e86270f0a) (w 0x172c10781ad04ca 0x187459382bf03e2 0x135439f89850442 0x2a021d8cadf0976))))) (q (q (q (q (w 0xec4413441d8c7e 0x1b5431f841d1732 0x9dc00d88011866 0x2c9c21043b18006) (w 0x8844c284218bc6 0xa6c26984d50e7e 0xec44c186011502 0xc36a863f0036)) (q (w 0x196032884c8763 0x261430e81ed0841 0x12d626984d50e7e 0x107425a8b0f00c9) (w 0x1b5431f801b0762 0x250c3c943b18006 0x2e643fd87fd0f92 0x13544c2861d057e))) (q (q (w 0x349436a841d0976 0xec4300826516be 0x9dc001863f0036 0x260c25a8a808763) (w 0xc31f801b0762 0x6bc0a881948763 0x18042ff829b0756 0x7b42d385e303e2)) (q (w 0x187439f86d5096a 0xeae31f8d5b0b16 0x12d41d5848d0bfd 0x226a1d5c63f1ab6) (w 0x1b541d883ab1a4a 0x9dc001801b0c7e 0x1ea402c87de8757 0x1e0c37e8627088a)))) (q (q (q (w 0x20dc21286ef148e 0xec640088271866 0x12e41dc8ccf109d 0x21344cc835d1e2a) (w 0x1e143c18a530e82 0x20041d588511552 0x2b7c13b83b110ae 0x3b5c41943b18976)) (q (w 0x172e5ac8aa8883b 0x30cc1d0842515ae 0x20043ad841d15be 0x2c641a388da944f) (w 0x3eec3c287830d8e 0x289c2ff848115ae 0x313c30e8571083a 0x9dc00d83b1145e))) (q (q (w 0x107600184d30976 0x10743968d271481 0x10761d582770036 0x107620e8a810005) (w 0x2984300828f1481 0x9dc1d5801b083a 0x289e2128836883b 0x318e33f8ad7904e)) (q (w 0x200456f8aa90f0a 0x12143024d0790ae 0x290414c8d071d1f 0xeac13b801b0762) (w 0x3af675e88368763 0x112c3ca4ec59552 0x1e0c35d89eb0f42 0x1f4c1608aa90f0a)))))) (q (q (q (q (q (w 0x215c4008adf104e 0xa3c3028d070902 0x1cfc0ea84bb0036 0x290413b80030762) (w 0x20e2225c3ab04ee 0x109455c4e0d9c1a 0x214441388151c1a 0x2f1c1488605091a)) (q (w 0x6c24a8adf0896 0x12ec00183ab0c12 0x20bc23843b18762 0x1faa225c48108e6) (w 0x2aa43c286c719a6 0x10041978888905f 0x1ec03b817f1632 0x333c138817d04ae))) (q (q (w 0x1e644ca89990ae6 0x20bc41c883b0fce 0x1e0c3638a530e82 0x209c6198aa90f0a) (w 0x215c114880110a2 0x59c0d847998976 0x17ec240801711b6 0x26640b7835d08e2)) (q (w 0x1cac4278c07132a 0x2aa43c28a530d8e 0x215c4288827109a 0x6c3cc82291002) (w 0xc39f83ab04ee 0x43220ec3b1083a 0xa5c42b8af90286 0x4345d68838821b)))) (q (q (q (w 0x2b7c5548785104e 0x8a4747880110ae 0x6c1d8841d052e 0xfbc2ce410d84ee) (w 0x188407c82e88763 0x9dc68343b18762 0xb42408d5c883b 0x367c06c847308f2)) (q (w 0x12c402583b1003e 0xc1d5841d0966 0x30fc4ec4799821a 0x20343d48bc10fee) (w 0x27643f248899086 0x1fb255cc8230f2e 0x2eb441b4af99f52 0x1e143638ab91633))) (q (q (w 0x9dc56f88891552 0x2ae63cc82291002 0x12cc1148eb71bfd 0x43608687991572) (w 0x292a3cccadf0ddd 0x2ae617c8aa91742 0x3a3c14c82971481 0x9dc00d810d083a)) (q (w 0x9dc42b410d8756 0x2e86287884c883b 0x2eb620e8e8d1099 0x2a417c82f106d) (w 0x186430b81c70092 0x30b40d484b30e7e 0x2ec470f80a90536 0x280c1b983e905da))))) (q (q (q (q (w 0x11cc23886050bfe 0x13544d740a98902 0x11020d4cd45079e 0x209c3e9879d0582) (w 0x2a46428485083a 0xc086801b175a 0x3cc2054c8010756 0x434054822d0352)) (q (w 0xe00182770756 0x802054c9f51f95 0x2b7c394410d806e 0x16bc5758cc68353) (w 0x9de0bf8b3c838f 0x14ca176ccb70a65 0x19a4443864702f6 0x7d4689417b8cd6))) (q (q (w 0x3d608f80f48757 0x32321a9c45106a5 0x133c22943d987b2 0x11061518c32883b) (w 0x23024d7c1f51891 0x3cec6a248c18262 0x2ec627c8de0975b 0x33625e3c0090321)) (q (w 0x11447cd4c338a2e 0x25609380949893 0x241a1d4c2790751 0xdac5504907899e) (w 0x32166ab87d29543 0x26ba646c8b11d51 0xa4c73c49af8756 0x336616a8e9a99a7)))) (q (q (q (w 0x240a683c00310a5 0x1de20afc58302be 0x1e72481c6e518c6 0x168c4814d1393d6) (w 0x357659d88569207 0x20dc212867f0f0a 0x139448188271bc3 0x1dcc44a49039002)) (q (w 0x209c5138a4710a2 0x2f1408d49039206 0x152c246895a8237 0x18fc2a68d26944f) (w 0x27ac38a878c978b 0x3d846834d278582 0x222475e8b2e9c1b 0x21545cc863f1a4a))) (q (q (w 0x398c43a4889847a 0x2e644448bc51082 0x240c272823d1c1a 0x22264008d07104e) (w 0x180a706c5511a45 0x398e1478e0d091e 0x35fc12081570ca1 0x28c43f5465184ce)) (q (w 0x1e4273cc79d0582 0x25b4693479184f6 0x18e473c8e63084a 0x209c2728855106e) (w 0x37a2693cd071206 0x16ec7c34e63961e 0xc43d68b250ae6 0x21447318c8f0582))))))))) (q (q (q (q (q (q (q (q (w 0x2eba647c8550c72 0x98c03a86ef0e16 0x109401883130312 0x18e45b38b5f0aae) (w 0x1254647829110aa 0x323e21e82408627 0x13fc6938313106d 0x209c48184e509fa)) (q (w 0x215a189cd071112 0x49458548899d8a 0x1544203850d025e 0x2222481c48d0026) (w 0x23fa189c8270626 0x2002444c71512ba 0xc4e5d0884d0626 0x1e0c8038b3b1041))) (q (q (w 0x109434786ef0d22 0x181e2a686069a0f 0xefa189c31310a5 0x21021dfcccf0af6) (w 0x3d840014bf797ee 0x349c2728de09a4f 0x29143ce4d278006 0x25f424687eb084a)) (q (w 0x1ed2522c8370fa6 0x29144b84c399872 0x2b441b38814948b 0x21545228837084a) (w 0x176340805c948b 0x29146f0c2290fa5 0x291600184e51a4e 0x28f651e8a4913b1)))) (q (q (q (w 0x292614a85510c01 0x19945dc89e7102a 0x182424a87d310a2 0x291431c8de1106e) (w 0x240c68349e79a4e 0x279c2728857105e 0x29161898003104e 0x1fac3dc8ded1351)) (q (w 0xc2728a4510ae 0x26a6189882713ce 0x1ed441789030285 0x18943c286c711fe) (w 0x26a43e788430fce 0x209c4f3800309ca 0x20041898de10626 0x214c426850f109a))) (q (q (w 0xc4e2178a248287 0x10be31d8e810e7e 0x6d40d882090329 0x16c477086368413) (w 0x16c42d78df10c7a 0x1e0a417c5e90286 0x152c30248a99152 0xdb411f4903891a)) (q (w 0x26a617f8e9486db 0x26a44f3c2310fd5 0x2134512c4250a1e 0x20bc42b85e90286) (w 0x1942417c837104e 0x261430e46518d76 0x344426984d505c6 0x31442984a458c7e))))) (q (q (q (q (w 0x1b1c5d5867f0862 0x79c3ae443194a6 0x55c2188b4498a3 0x1bdc3bc872b12f6) (w 0xb542878823112a 0x17a40a18829105a 0x341e1e781e4968b 0x123438fc5510e3d)) (q (w 0x2c662878b189a4f 0xac27f8d071a35 0x15fc58c8cd09cc7 0x20bc5a2884d10a2) (w 0x2d1611b8e629633 0x2c663e98b1910a9 0x2eba49ac9350c35 0xdac0af84f10022))) (q (q (w 0x1adc343870b0692 0x1bbc56c8d8d0e4e 0x1e74132807f148e 0x383458786010fd6) (w 0x20dc21281970aa2 0x445e687b88023 0x213c2128bb91bd2 0x1824426883710a2)) (q (w 0x209c56f86390c46 0xa0c2b8882f092a 0x17a40a18639126a 0x26ea008c7d31632) (w 0x289442b4687985e 0x209c00885e90286 0x31da008c837109a 0x1ecc13c87e5137a)))) (q (q (q (w 0x13fc1888636905f 0x10da56cc031144b 0x12d4688443786d2 0x16e45a280309633) (w 0xaf25dcc5bb175f 0x1ccc51d4c2f895a 0x25ce10d89728e67 0x17a40a1822b0021)) (q (w 0x3346546884c8023 0x37a6427877f0f71 0x377c3dc4e6390a2 0x3a0631e873a9cf3) (w 0x2a3a617cc2f1ea1 0x311a0fec55903fa 0xf3c0fe889d0c2e 0x7f611b82390016))) (q (q (w 0x7f4141c2831269 0xfdc1ad49359c7e 0x3a6e10581b29d1b 0x3aa62388d830961) (w 0xcec75bcc2d0971 0xb8a75ec47108e6 0x242648486210786 0x1f62762c26704ad)) (q (w 0x3b143e94da99b52 0x1b1c763c7eb05fe 0x3b4e31287851d97 0x1eb226fc93509bd) (w 0x1f1c3f787f11cd6 0x99c13787aa926b 0x21646af87bc9dab 0x3be639b8a709de7)))))) (q (q (q (q (q (w 0x3be2416cbbd1059 0x21345dec84f05fe 0x33e44284f058fd6 0x1f0a67cc84f104e) (w 0x219c3ee886d1cd6 0x12e46da84b29e0f 0xaf2784cc2d1b6b 0x3f843e94f0d83a2)) (q (w 0x3c464288855109e 0x217c3e183a90fe9 0x2efa78bc8670fba 0x70c298835d0df6) (w 0x18943c2872b14a6 0x181442b884d0a1e 0xa3c26f800309ca 0x325478182629e37))) (q (q (w 0xa3c78d846d88da 0x137c00184fb09ee 0x325626f8f6f0022 0x213a781c28f18b9) (w 0x215c42688510cb6 0x11d4045865b802e 0x1e14529853106ba 0x2b7c42b884d0c4a)) (q (w 0x3254008800309ca 0x196a78dc28f09be 0xc2728f1b090a 0xa3c64a801109be) (w 0x196c2408f028cb7 0x8d475d465b8022 0x196c26f8f6e992b 0x1b1c36887248cb7)))) (q (q (q (w 0x1e143c18a9506c2 0xbe42878ddd155e 0x1fac40a87d31676 0x1c9642b8801109a) (w 0x14a4292858318e5 0x1e145ad817d0e56 0xbe42878ddd068e 0x21443f588151676)) (q (w 0x215c400884d104e 0x13940cb8725047a 0x1c9626f80030cb6 0x27aa54ac55111d1) (w 0x209c3ce87d30582 0x1e1435d8c739002 0x2a5442b86251bbb 0x44392848112fa))) (q (q (w 0x137e26f800309ca 0x1f82392c2971d1d 0x108a54ac7af1abe 0xece1da83b307e2) (w 0xfc632d84df19a1 0x1e743e982ff19b1 0x137e41388550fd6 0x11c42398d831d6d)) (q (w 0x3af41bb8f088cb7 0x6ba66cc47108e6 0x18fc6924ebd82aa 0x182c2bc89b29e13) (w 0x2c6631f8b189e37 0x2c6400888e909bd 0x323c3074b198a9a 0x5cc4b386b90dde))))) (q (q (q (q (w 0x323e16a82ff04ce 0x2c661188b1907e1 0x1e1439589051029 0x3c5425c4f1d9372) (w 0x215c1158b189e3f 0x3c0c31f84de9633 0x120449e88e91306 0x441f8854d1632)) (q (w 0x18fc1414b1990ae 0x207c1a38ea49e07 0x2246fe48319062 0x3a96008848508e6) (w 0x1fac3dc8d530fa5 0x8c44188ea509ca 0x20c61f88f031632 0x3c0c6a9c23109bd))) (q (q (w 0x323a418c3f11062 0x1fac3e9884f0a2e 0x8c478b8485109a 0xfc452288310022) (w 0xea43e64ea59632 0x20a441587b30fca 0x20c458c82311d4a 0x215c1f88a451aa6)) (q (w 0x82c11143a98456 0xdc404242238bc6 0x3cba042cd9108e6 0x291411b80850b4e) (w 0x18141188b190536 0xea424083f10a96 0x8c458c80650022 0x11b430240658456)))) (q (q (q (w 0x13ec27b854d051e 0x214032889a810b 0x44032800307e2 0xdc653c8856810b) (w 0x13ec27b83e507e1 0xea600880650006 0x23a21f2c4df10ad 0x328c597446d8a9a)) (q (w 0x2e646e487af0fc2 0xf942368eb31e72 0x3e450d84b687cb 0x187c30d8ab5130a) (w 0x2e6454a880289bf 0x137c25a854d1e72 0xf9431f83a91306 0x13dc27283f1010a))) (q (q (w 0x21600880650006 0x143c78e43a98452 0x8240aa884d0fd6 0x215c4138017045a) (w 0x24f423682950902 0x19400184e50a9a 0xea41f880850022 0x1fac47f87b8810b)) (q (w 0x1e1436383e59002 0x2144268857165e 0x19400184e50752 0x2162408c5c80cb) (w 0x1f721d4c26b14b9 0xfc63ea87df1b8e 0x362447c840f1e3d 0xa0c31b8a25061a))))))) (q (q (q (q (q (q (w 0xa141c4f90c72 0x4403284f90462 0xb45a28eaa896b 0x8ac4b38f1089bf) (w 0x3c7c1ae85310e6a 0x213467a84e307da 0xc3c2dd8adf041a 0x137c25a8dff0062)) (q (w 0x19427c80030506 0x104c49442838022 0xdf47e4430f8126 0x121418744f79e86) (w 0x12d411c84df09ee 0x19427c80030506 0x393c2ff42838022 0x13e4141863d11b2))) (q (q (w 0x3472141c01100ca 0x12047a1830f86e6 0x19427c80030506 0xb468340038022) (w 0xa0e68e80118056 0x3afa25ac26713ed 0x20e227bcef51126 0x364c2b044fb9afa)) (q (w 0x27de67987e69063 0x17fa54ac6b71afd 0x23bc4204b198aae 0x5b2679c83b0f9e) (w 0x2c243144d0783e6 0x1f547f188589613 0x1f7434387c29aa7 0x282a343c85f10da)))) (q (q (q (w 0x1dfc4334d7d82f2 0x364e43a886d0f86 0xeb26e3c5170ac5 0x361c3c84dc98816) (w 0x28ec54987bc8f23 0x14f26ffc74d0ef2 0x8c46974e4f8826 0xe14479800a9d4b)) (q (w 0xcec06a8e489e07 0x3c0c25884b31e2f 0x2a3a781c547119e 0x218c4284f1d913a) (w 0x10941a38ce290c7 0x209c41b8815109e 0x87c0d6815519c7 0xc2a381e50316))) (q (q (w 0x12b440e85c69e3f 0x338a790c73f095b 0x87c14c80171d7a 0x3c840f28f1f0316) (w 0x8dc11c800b1e3a 0x3c0c25d84d50e7e 0x1882671c0030a8e 0x23864ff88e10b26)) (q (w 0x12c42598f171a39 0x3c0e00185471d7b 0x135444e81c9185d 0x30be26982e30e7e) (w 0x3c8429e818b03c9 0x3c0c6178d1d06ea 0x338e67180030a8e 0x20dc3e98ef70f71))))) (q (q (q (q (w 0x20b43ad8a0f10a2 0x17e403980bb141f 0x8ac2fb80d11d0a 0x8c454084b31d7a) (w 0x338c00c88cf0006 0x151475e407391c2 0x2b32039c00300e6 0x361442840bb8a22)) (q (w 0x30bc671822b105a 0x12b419e407380e6 0x2f1a256c73f185e 0x62c29e482d86ea) (w 0x35ec05a418b8a8e 0x62c00c8bc7141e 0x3547428b0d0062 0x12cc00f822b18ae))) (q (q (w 0xc68e83590462 0x2d603989930c82 0x2d41c2833b0961 0x14f410785c6816b) (w 0x62c1ba8d1c8317 0x264c05a854506b3 0x372c41340b58006 0x12ec42a8851102a)) (q (w 0x2f5a039c073016a 0x15141ac80b58506 0x12c2039c00300e6 0x3474017802d03d2) (w 0x8e4760428380e6 0xd66269835b046e 0x34740f48d910679 0xd6e1ac802f005a)))) (q (q (q (w 0x8e41ad837f1bad 0xd6e03980030506 0x23863f58d871419 0x28cc6c3807f1911) (w 0x20cc42187f70f52 0x2c2c155833f11c2 0x12e474282390456 0x3a9409d823111e6)) (q (w 0x5bc207837909aa 0xb41ad85451c9e 0x12ec0018073005e 0x364415548e18506) (w 0x23cc4eb8de68557 0x238411c82ab0012 0xd6c1bc84090506 0x3c52039c0730006))) (q (q (w 0xa0e11882371c9a 0x12b2155c8cf0966 0x34741418e4d0cb2 0x134c6178a91046e) (w 0x11c424083588507 0x1cc15582830706 0x402c67a42838006 0x393419e83ed09c6)) (q (w 0xd6611b81e70016 0x8e46c882ab016a 0xd6e00180730506 0x36441ad85b506b1) (w 0x1cc15582830472 0xdfc44640738006 0x8ac59482bc8507 0x16b46a381d101aa)))))) (q (q (q (q (q (w 0x79c001853f0a7a 0xcec00542ab948a 0x12c425980d51c92 0xcec2d681e486b3) (w 0x2d400583590556 0x2d611c80030a7e 0xd6e04b813f0265 0xc2d582370169)) (q (w 0x3c74005407380e6 0xdfe10885c6816b 0xadc25984d5016a 0x198c31340b58472) (w 0x8dc05a44098ac2 0xf3c68d40b580e6 0x23e472444ad8972 0x135606a84ac89a7))) (q (q (w 0x2c6a28c511161 0x1cc25680d70572 0x8dc039837f016a 0xae66878a90816b) (w 0x2d411c83c10015 0x398c42b437f80e6 0x63c72785470b6a 0x1cc1788003063e)) (q (w 0xdfc05a802f005a 0x63e2b987be816b 0x169400184d509a5 0x34e218fc0030a7e) (w 0x1e0c212867f0a3a 0x215c3138cf30f0a 0x2c19d8957104e 0x12cc11c83b90976)))) (q (q (q (w 0xc7c178822b0972 0x14fc269812d01aa 0x2d452280730006 0x1ce00180b50b56) (w 0x2d63f58d010fa5 0x1ca18fcb290965 0xae44674073846e 0xbfc6c942b981ae)) (q (w 0x21a21bfc8750fea 0x20f205dc8330176 0x1d443d443c19c4e 0x12b642187df0fee) (w 0x2082269c41500e5 0x21bc43484d5980e 0x1cac49886251066 0x2f4a28ec7790ee6))) (q (q (w 0x3b7c19d88551976 0x18943c189671a3a 0x1cc272803110ae 0x8e472645a589a6) (w 0x62c2d285090cb3 0x142626980730006 0x268a2d2c62510ad 0x12ec428885506e2)) (q (w 0x2c27283cf17a6 0x142628480730472 0x142428686591c91 0x142626980730006) (w 0x19662868e4d1c91 0xdfc28e8edf1125 0x1eac17f877e86ff 0x1f643ef87d70f8e))))) (q (q (q (q (w 0x8ac272823106fe 0xc28485450a8e 0x14dc37d437f80e6 0xf3c5e98c5100c6) (w 0x16dc01882390016 0xc269850906fe 0xf0c25b437f846e 0x14761fb85f28a13)) (q (w 0x12ac2578909067a 0xb8a331c0030472 0x207415e873f0a12 0x3934767820d0cc6) (w 0x196400580310a1a 0x142600180730472 0x2c2e38c2f12f1 0x142401580d50262))) (q (q (w 0xdfc11c84d300e6 0x1c32c437f846e 0x134e68d853f082a 0x213a284cd710fb9) (w 0x1fac28487d311de 0x215c31287850d8e 0xaac0b784b70772 0x8ac20a84e50a7a)) (q (w 0x4c41188a450a7e 0x1cc1bf84d301aa 0x74463a41318006 0xcec5e981e71652) (w 0xac11c800b0262 0x8ac522807309a6 0x1faa039c00306fe 0xbfc3fa41319372)))) (q (q (q (w 0xdfc2d080728557 0x1892039c2370006 0x28c43ce437f94fa 0x14264718d3689a7) (w 0x2052331c6c71d89 0x16f40014885910a 0x1cc2df803100e6 0x220c788488d8006)) (q (w 0x1c5e14b87169107 0x12cc18f81e71e19 0xc4427f802b0456 0x18e411b81e781aa) (w 0x1cc4468a250b66 0x3ec1e4431f8006 0x369a1e4c4b90962 0x1474031488d879e))) (q (q (w 0xcec724451d8006 0x39b43e448e1881e 0x201c3d788051016 0x1fc6b78534900b) (w 0x238e1b3817904ea 0x1f4c39a89871375 0x1ee442687eb14b6 0x18a477cadf1dbe)) (q (w 0x25c442648f38b32 0x155a484c4671dd2 0xa6c3018601090e 0x25e67d9845892e3) (w 0xbcc564809d0f39 0x19843f589fd096a 0xb1c3e98fcb0efa 0x17fa4c9c4671dd2)))))))) (q (q (q (q (q (q (w 0x264c4ebc4870aa2 0x12c4b889790976 0x2bcc1178235008a 0x18dc27c84e50472) (w 0x312c67f845892e3 0x283e26783330c3e 0x35e4060804d12f1 0x12ec3f5826713a2)) (q (w 0x119c77487d31326 0xaf2233c4e509f2 0x8ac477497999fe 0xe6a477c4e51212) (w 0x6ac0318167049e 0x16642338295145e 0x93e50780171dbe 0x1b041cdc2d5047d))) (q (q (w 0x116419f852b0e62 0x7c15e806d0956 0x9940aa816d1be6 0x2b7c00b8601035e) (w 0xaf2233ca0f1dbe 0x17f425781ab1be6 0x119c0318e5b067a 0x8dc3e9800b0b32)) (q (w 0x3ba4477824f0456 0x283c31b84f909ca 0xcfc22c424f802e 0x37ec395804d1d5a) (w 0x1f4c0fb87791af2 0x1664343816b18f6 0x99414788051dbe 0x8cc114826305d6)))) (q (q (q (w 0x1d9c1c4824f0462 0x25c4507863709f2 0x8446a3820b041a 0x92c22b424f8056) (w 0x180c2cc80631cb6 0x283c12784870bfe 0x115a127c21112e2 0x119e2ff855f11e6)) (q (w 0x1aec52982411b39 0xaf415f86150ef2 0xd7459f80090476 0x13342558423075e) (w 0x1a1c03184530976 0x31a42ab8edf0b32 0x9945b989c50bfe 0x18430180af009a))) (q (q (w 0x10721d7c48b08ce 0x122c1d784679896 0x83431b84f9049e 0x92c14d424f8422) (w 0x17f660c8802875f 0x2132477cbf710bd 0x294c7d843e587ca 0x16c412749098ef2)) (q (w 0xe844848f52849f 0x180466e82650976 0x18dc00d82f11dfa 0x2b7c477803109fe) (w 0x23be1278cfd1c26 0x18d40948ab31b69 0x37c431b4909862e 0x23bc740890912e3))))) (q (q (q (q (w 0x23be1278ad9049e 0x93c4778e5d12e1 0x23bc46c8b8e91df 0x1f4a127c24f0b8a) (w 0xa3c4028855173a 0x3a5c00d8a610c02 0x30425d863705e2 0x16bc20784b10972)) (q (w 0x201612784fd1786 0x201246cc48b18d1 0x18dc20784b9056e 0x1f22127c24f09fa) (w 0x265a402cc7b19be 0x168c12748ef91a2 0x18d45d68e2c92e3 0x3a6431b4993849e))) (q (q (w 0x264e12789931463 0x291614d85570c01 0x2916522848b1631 0x2dea53ec48b0535) (w 0x7e40718037022a 0x26c2bf8e671af2 0xa04132829b131a 0x29142438603043a)) (q (w 0x22ac21c849505e2 0x264c4b88af31b56 0x23720fcc24f1462 0x2ee40fc421d8b72) (w 0xf7431b41f9849e 0x93c0fc85bb1e6a 0xf7663287d283f3 0x215440287790d76)))) (q (q (q (w 0x28c62bf8850900b 0x1f4a522ce99049d 0x305c36c4a91993a 0xe6c3e94a919522) (w 0x5546d287790d76 0xbac548821303ee 0x21542b4856d0976 0x4a425c84b308ee)) (q (w 0x16ec300831704ca 0x291431b801b05e2 0x25c41278af31326 0xc5e5dc824e8427) (w 0xa3c30088c30035 0x7e418b82130b76 0x121c4be41f9849e 0x93e5f889d88427))) (q (q (w 0x1fac400879d1e22 0x1dd43624317906e 0x20043ce89d9058e 0x10c21cdc8370fd6) (w 0x2d0a3bacb2102ae 0x1de44b3870d08be 0x25c6518839a88bf 0x13e431e863910aa)) (q (w 0x18c302499383f2 0x284245829710f2 0x122c6958069052e 0x1de407186508143) (w 0xb1c6b9874713a2 0x18422b465184ce 0x1cac0e18456948b 0x22546bc8779009a)))))) (q (q (q (q (q (w 0xa64302850f0afe 0x20043e98e4504ce 0x122c42688510fd6 0x3f543d641c38142) (w 0xcc42924a918fda 0xec395867f0ca2 0x22544e88da10ef2 0xbcc4c6850f0afe)) (q (w 0x36b41408f631522 0x264c0e188548663 0x70e0fc863d0c72 0x3a6a218c1fb0861) (w 0x382328c0311a8e 0x25c2070c4771bf6 0x18e442a81f90c7a 0x2b146d1497183f2))) (q (q (w 0x1d43f5880105e6 0x11f4302826511fa 0x30b425984bb10aa 0x18f431c897111fa) (w 0x25c60e1801b03f2 0x22ac04d84390661 0x18f431c80a11b56 0x122c302829903f2)) (q (w 0x70e4b881c30036 0x354a198c50f11c5 0x3c42455c7bb1a96 0x20dc40a884f1e92) (w 0x1de437b877492e3 0x22546c3850f05aa 0x213441b87eb0fa6 0x7e431e822b10a2)))) (q (q (q (w 0x29ac3a346f78386 0x337a3bac2670b86 0x2844b8498d97de 0x21643ba87ec92e3) (w 0x3b7c3e982d512e2 0x2e323bac0a10916 0x25c6287853502ba 0x264e09d80fd1be9)) (q (w 0x1dd2535c5bb1e65 0x70c37b863d1772 0x366a37bc1f90c72 0x3b7c72d833f1106) (w 0x8e4243822b109a 0x1f6461d87be8eeb 0x2b7c49a8e791daa 0x220c45587d49107))) (q (q (w 0x3b7c3ba80a10e3e 0x18f431c8bb9090e 0x1bde37b81c303f2 0x2fba38fc3371ee5) (w 0x1f4c16a8cdf04ce 0xb5425a47758fd6 0x13476f8774896b 0x220e70e871f1bf2)) (q (w 0x22ae3f884b50fb1 0x3aa405084bb1105 0x137c535847d0cb6 0x13e40fc86390c7a) (w 0x387418781c30dee 0x21540e186f709f2 0x8a40e1c1f90c72 0x1de461a87b88def))))) (q (q (q (q (w 0x1d9a441cedf1126 0xc40c48263046a 0x62627e84ff0c66 0x12c425c84d1159d) (w 0x213a3b3c1f90c7a 0x224c3bd87451d22 0x3b7c3b383b9109a 0x1f4c441828f0312)) (q (w 0x70c31c863d0dee 0x1d9e0e1823103f2 0x12a41c482331d5d 0x8c400d488389fa) (w 0x115c03088831523 0xa44302806308a6 0x18e42cc87670916 0x1d9e0fc863d0386))) (q (q (w 0xa44302862f0035 0x7e40e18bb90916 0x155c0c4801a9107 0x7c3d38bbe8313) (w 0x70c5dc88830a5a 0x3dcc2268d448f4f 0x2b1411487a6958b 0x2ee444181890c0a)) (q (w 0x7e431e81c30ece 0x396a0c4c1f90c5e 0x2b160e187a7846a 0x6dc64685711b35) (w 0x8fc6d78c191eee 0x1dcc39586bb0d9e 0x2b2616a860f0ef2 0x28145648ed91a79)))) (q (w 0x12e444684bb0182 0x3dcc5fe80071a8a 0x2ee40708ac5067e 0x18f42fd82651106) (w 0x18e40e1828b051e 0xe183f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136904634491092),(7,8052849504285466541877236003528728),(8,8670969634170376511647),(13,1049465171914481850),(14,4575211414528438140956),(20,222656339492894),(31,15827675724707367387155),(35,77380661375806427918745806),(46,14314907603774008893458),(49,129758010237125),(50,1144051209986597076),(55,71636677060415880300822680),(57,1144051209248342203),(66,1121514518205628585),(74,534854781365651207139991150728),(80,1121516718034165913),(81,10330559518033947336712),(84,6862999512078934048850),(90,1396215952123084838),(93,5152311459951263515340061109370972),(112,42374193267536842604841757448986894461),(116,76472749431399451878441118),(117,1441185969377509405),(118,6491123774565774360724352868352029),(119,8032715709445342620556908185354276),(122,12483567771),(134,6369414459848786694576364610297875),(137,11585118262331840045098),(140,4649007398022665322519),(141,881516070650818640474148347932),(142,130869688371029469389119510),(152,210018935758942),(156,1297054836503805975),(161,8486488679886760657016),(165,1342132618984276011),(166,12080996517),(172,169328347815977),(175,1603343596663513133),(176,767593554413274295213503217719),(178,70126220762172394527023240),(180,76171477256710179072737342),(185,125736255201705019729969207),(189,59485042142223985992118412634090602514),(194,14462706750640181534754),(196,5172631012592055343116342839935101),(197,76775645036654204835971270),(199,1080956276861394984),(200,8560329690579020873890),(204,792319406362154828956076138533),(205,463908148705927209),(206,1333094629511577608),(207,10920981429183024775176),(208,10920801280799883427865),(212,8634112120936658018360),(225,9408961000357622358198),(226,139654084739231),(227,1148557009375445175),(229,129758144315567),(231,8707921659766498492578),(235,1342130966160039973),(236,1459212463790161989),(237,11807303349947962138669),(238,11216124833512066236456),(242,8191340770308690239662),(243,631425590996242293211807367327),(244,986399931912011934),(252,9445881520548904394965),(253,1914091971288031279),(254,1157564208227508411),(255,9445872506752915439803),(256,777516413555760094552778883098),(257,196826943512649),(258,15495544271484353855526),(259,8707921659767035371666),(260,574473698252265855907775398024),(265,1121513418693976233),(270,140203504689339),(273,77380144848956864553386152),(292,1148557009912471767),(295,1715919290743840793),(304,74961518347386872703516853),(310,11437526295343385714710),(315,1612347497383387183),(320,72544035516921255206125680),(321,1040451924338966723),(323,25233924137),(336,22971509232241996432949276),(341,1135007170179334207),(345,66498779297111294199693458),(348,8634076146023695605907),(356,11363613216609780801565),(358,1711436585461309485),(363,25502392365),(365,208915598319661),(369,139101912670395),(371,76775645045663053291045066),(373,138551150198964),(374,108210667235641126965149743),(375,1135011022027194517),(386,1765453939111059511),(387,66527366152230),(389,11437553313642614874137),(391,118210990497979),(393,9445881522748665856181),(395,623994323983048635382765093016),(396,139650796044470),(397,1121514519010992287),(399,136903896236219),(400,819742003801809045),(404,7859218298442515480729),(408,3800421132487614603289),(409,1153060607526346933),(418,819738698890780713),(425,995405482033348757),(427,1062978718233108643),(428,4706091023448837926448697735135378),(429,4503224827778176739569775680880786),(431,1540278906216013846),(433,12618144951404268740681),(438,93090424367600340472078357),(440,25570558046),(447,572025878461775932),(457,1477242805352472646),(459,812122518572179546708199587848),(461,7896044233144138702956),(464,579425459516212020874953867320),(466,572025879401300030),(468,11363577185613537116185),(469,15906611389),(471,833265997897203861),(472,5132043911673007528971836096610459),(473,72544109439018734414512264),(479,7343113789570425448526842270695490),(480,8855491115353214615638),(484,8191340770858446119098),(488,119860459299015),(492,1486237360290619461),(494,1387207649665679380),(495,69827377897575),(498,1396242340805787816),(500,16107839691),(501,69520097636384093220847669),(504,9372081028507381432372),(513,208919692550236),(514,9298239999120672194769),(515,8560293671679284551816),(516,4685959442312431484990),(526,1139531116745236676),(528,77380144848956864285180080),(533,229254751756307),(535,1148557009375420597),(536,70623776450323886777359448765201031202),(539,196819494297667),(541,126034132675547786534952997),(543,131957100470393),(544,139650191056955),(549,9187478466035623321762),(559,115153652698023243884576793),(563,9445872513348911431893),(566,1121528812796190873),(571,999919528095088794),(591,309517654766519300482801557564),(598,767599599042507517036168462398),(602,563000534647611412),(611,1711436583582212125),(612,3431499767861028945948),(613,207270425108572),(617,45942649525101666886934581),(618,107603769792480643291897941),(621,138553297944788),(623,9408920467960975810719),(632,1387155418232823837),(633,2765594611086946098102204913115080323300098198),(634,1117025214377279707),(635,7708202090626723841270492800909420),(637,9298240003518382465110),(641,1148540514956066990),(642,139652943790294),(644,77380587498749892517912723),(653,229255355785283),(654,1121524415018467525),(662,67103463621890688830242968),(666,13208332681418425950249),(673,959377234703327385),(679,9335133493865227976861),(682,128656552321218),(684,1062978719441445059),(685,196828286730278),(687,1139531116745236628),(690,13355951674954057596970),(701,195720251088973),(702,195720250826797),(706,1121528813870317752),(710,132507057873052),(716,138554573168874),(717,563012083076694076),(722,25637666910),(736,112161730027669),(737,1035896640953155644),(741,69825565704251),(746,1657386790648651824),(755,28991832146),(761,9187528014428355788997),(766,11364230279586041364582),(771,9445854494552153727129),(803,213859441066002),(804,563016481123008565),(805,216058464321554),(806,26374594578),(807,218257487577106),(808,8560217092890882719880),(809,222655534088210),(810,220457182003228),(811,563012083076522025),(812,628943666177911006172175122578),(813,569519521534910338388012220568),(814,3615976216347537866788),(815,3514709),(816,3547457),(817,1896049531674861590),(818,1153060608600137909),(819,67103500542409780936261790),(820,213310356422684),(821,216059135492124),(822,217708402933788),(823,125731753507048062728749078),(824,222656205258780),(825,119989208398040966321684498),(826,213860246470686),(827,7748766872050261587590893558546460),(828,217708537167902),(829,28454961234),(830,1391674414445535273),(831,28253634642),(833,14646948997100780822546),(835,76171182108803900208283756),(839,28723396690),(840,3514711),(842,13577884604426655465530),(843,846820508001989285834708910162),(844,32342566019256577058611222),(845,1711470125062791276),(848,2548009),(850,3481897),(851,67103352950425747769720981),(852,3186987),(853,3219755),(855,968387181260497043),(857,3137883),(860,3416373),(861,3449141),(864,3547445),(865,2924855),(867,3449143),(870,3547447),(871,3383611),(872,3416379),(873,3547451),(874,1139547611097424053),(875,4169428064409286533161),(878,3984938119419493163028),(879,3383643),(881,463921344858964041),(882,208922914275453),(883,3252551),(885,3449161),(886,3481929),(887,27985199186),(888,3187019),(889,207274855186618),(890,3318097),(891,9408961000357622358197),(892,3416411),(893,1058466322244468931),(895,544982289659494420),(896,3449173),(898,441403347124789316),(900,314464578630037007611051024409),(902,3449175),(904,11806425146921314607145),(906,169328750534697),(907,1121523314298626201),(908,1121523315104096440),(909,25569517630),(910,3136315827835799674905),(911,999919527222894789),(912,4612194957624632320041),(913,113261375922331),(914,1121523864993964185),(916,544989436820758584),(917,3449189),(918,1153058409375244441),(921,197369921372201),(923,24093122622),(924,819738703186157638),(925,1153058409979224233),(927,139103053766828),(928,3416427),(930,3481963),(931,4612172440176251281428),(935,3481969),(936,11437373172956055117849),(937,29621708098810624818315272),(938,1396148323836420134),(939,65289853400927223680278678),(940,118761551593629),(941,100066833662009),(942,1135039063399309484),(943,117111478853819),(946,68727597834332),(947,5172631013801387013619142389989501),(949,4464526443738177142804),(951,990909029164687507),(952,9372026981463092838616),(954,6715425559489928724500),(955,1720444882952609847),(959,572019282264178729),(960,195728774103108),(964,136901614280841),(968,819754098428944437),(972,229263879749714),(979,7969952814327578132632),(1026,76169189635224370688753684),(1038,9334908288042316177562),(1046,8560329692229160845480),(1047,767586904140746863177292742709),(1048,1616851647035359306),(1060,8043757814362546061384),(1073,16108044397),(1083,100067638714425),(1084,972894630655205529),(1085,1044962120432017577),(1086,972895730301067417),(1087,574474001590633507423142617251),(1088,66527634800696),(1090,7379260641565823639634),(1091,215509513912350),(1092,463903200903602217),(1093,31132717844420014532444178),(1094,71032583243123724316295314),(1095,14228717637),(1096,1121523315708190921),(1097,208915598770229),(1098,208915598811189),(1099,210015244214327),(1100,959377234770280594),(1101,139650460450984),(1102,139104127639708),(1103,185272944148510),(1104,2761035),(1105,990909029500354713),(1106,3383607),(1107,1697889498870243350),(1108,1725000717771448427),(1109,72542264602437240679530516),(1110,2804202360970796040210),(1111,210472778704296257388619669522),(1112,1062978719374139562),(1113,210472778704296257388619726869),(1114,14020561422897990426726),(1115,1139541013624758459),(1116,626464763342033320286784798878),(1117,28187246719),(1118,1878051627853299732),(1119,26297272802366881110859801),(1120,1148540515224379579),(1121,140202699612334),(1122,232760535889618948029510230041),(1123,11437445230550160171049),(1124,11437373172956122243097),(1125,3481957),(1126,486442641933377609),(1127,999920078253678739),(1128,3481959),(1129,2941239),(1130,98966247743509),(1131,31133049939862585220587543),(1132,1153058408100077721),(1133,93700237423229859704143944),(1134,140201558532283),(1135,3431499767861029085228),(1136,1044962120767660190),(1137,31133455808768451767771161),(1138,1711436584052023349),(1139,13245014472893621649444),(1140,1121523864993865881),(1141,3383659),(1142,3121515),(1143,233653133688870),(1144,199019994112074),(1145,9298240005718681542853),(1146,199019188805674),(1147,140203236319390),(1148,13356228766),(1149,2711877),(1150,1121518367436087446),(1151,1396172513293557801),(1152,9298217480572712231082),(1153,1121528811856789657),(1154,1603335349118509092),(1155,76472638723906814787092635),(1156,5172593871065851058824313142935726),(1157,41874373711481908202904249109943066644),(1158,11363757331797856657444),(1159,1121523315238314134),(1160,544968544019193876),(1161,968391031363518614),(1162,1540287703517159503),(1163,4685981960859116068919),(1164,1724930340168548422),(1165,4685896380921458245694),(1166,1612345298024849487),(1167,1040449725718405270),(1168,62129588289604),(1169,195719982514212),(1170,106663500767381),(1171,1612345298024783945),(1172,1148538315932745878),(1173,544997684567212088),(1174,83568722632727),(1175,66527366496326),(1176,3383679),(1177,4686017981958144327735),(1178,8855491097761028571190),(1179,69827109044280),(1180,2924853),(1181,463908148974362665),(1182,1121523865061073065),(1183,3416405),(1184,12581008259530182959129),(1185,27808503967444253914079257),(1186,107597534220988089853354004),(1187,3984960641266122113097),(1188,25692699261632521009700884),(1189,25703686200),(1190,207273646833789),(1191,1053944575775555645),(1192,1058467972921188506),(1193,27717001278),(1194,544968543952085028),(1195,986406529182982294),(1196,92367500042293),(1197,1148554810352271576),(1198,2548021),(1199,1153058409375523017),(1200,3137833),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1204,3121529),(1205,563016480049299512),(1206,20737441874),(1207,208915598639163),(1208,534854476071523319708075335721),(1209,572019282331549737),(1210,572008833682415657),(1211,8670969634171584471212),(1212,470473738852105051520273391762),(1213,1603350194404778020),(1214,1121515067961417897),(1215,68727597834293),(1216,3449209),(1217,1153058409979502793),(1218,139104396091548),(1219,3416421),(1220,1144036913717919918),(1221,1139539913106489500),(1222,37782916774041237798166548),(1223,1153058408301519029),(1224,1148554810352263384),(1225,118761551306910),(1226,24025817126),(1227,196819494158374),(1228,24025817158),(1229,3121493),(1230,13577614378549717598260),(1231,3137893),(1232,1121523865061089461),(1233,208915598811228),(1234,1035941177416278213),(1235,11585118262331840045082),(1236,69825565704247),(1237,114856808336475333139079270),(1238,208915598811195),(1239,1121526613773295805),(1240,1612347497383649353),(1241,14020579437296499900508),(1242,10920981438528873594905),(1243,3383639),(1244,210015244501047),(1245,1603340847884443689),(1246,7822239234750920949799),(1247,68727060471849),(1248,3137917),(1249,628950013370559432692788994217),(1250,1153058408301502617),(1251,210019204644991),(1252,544986138151632964),(1253,3407993),(1254,1053963821322838137),(1255,66527702040612),(1256,563009331009085466),(1257,968391031162069145),(1258,9372067505057135509588),(1259,1153058408100339881),(1260,1396163717200535577),(1261,72846340961471986796920994),(1262,70126220762173494508462216),(1263,100066162573463),(1264,1153060609002741948),(1265,486442639785631785),(1266,8670969634721742733471),(1267,1531958),(1268,1603350193397997645),(1269,1387155418501259289),(1270,208915598639157),(1271,208915598762076),(1272,12618036868861838114889),(1273,13134644792563941941321),(1274,25569280082),(1275,963886880704323638),(1276,139654889685084),(1277,1387175209643450404),(1278,1441184320042999840),(1279,9335110969269954240684),(1280,31133455808773400778170393),(1281,999919527357005975),(1282,623994322212008072021699067996),(1283,195720653922372),(1284,20871897150),(1285,571991241295061030),(1286,69822746910758),(1287,77380587629354282248241298),(1288,208915598762044),(1289,1139547611097522360),(1290,3136320333084090449948),(1291,1396148323836420118),(1292,4686035991408851460121),(1293,70729761424860111953117364),(1294,213860850753570),(1295,1603340847549096009),(1296,27985068067),(1297,1917027),(1298,1153061707037761695),(1299,1148554810352017561),(1300,5192928280499046461524916219601082),(1301,1396185709312139289),(1302,1531274456680013844),(1303,1153058409375244457),(1304,16107151469),(1305,1531274456680013892),(1306,140754467790941),(1307,1387212592837468196),(1308,1531274456948449353),(1309,202317723697193),(1310,3468379744108913549337),(1311,544983389372465174),(1312,9372026982010365313192),(1313,3800452668132514504777),(1314,972894630654976147),(1315,27716763730),(1316,1153058407294869673),(1317,1414164371814653978),(1318,196819494035491),(1319,208924122628188),(1320,31132976130364993777868841),(1321,3449191),(1322,1062978719374074029),(1323,572008833481105446),(1324,463924643192299561),(1325,1612345298024587305),(1326,11363577186163292930073),(1327,1121523864994128056),(1328,1153058409375260853),(1329,229256563843149),(1330,1697925783156621341),(1331,8523817054),(1332,1153058408234393753),(1333,17114685598),(1334,13208778591665994391650),(1335,140754467790909),(1336,196819762864198),(1337,1387141674337476649),(1338,9187446923243293974664),(1339,563016481123303480),(1340,25569517662),(1341,572025879401316444),(1342,75263639117307093741633704),(1343,3800470677032324751401),(1344,1153060607727730907),(1345,1715904447135522852),(1346,4612100382582213353513),(1347,3121511),(1348,563016481458847800),(1349,1062978718233239739),(1350,139650191917159),(1351,8707921670763829551291),(1352,1049465171914481847),(1353,1711436585461702748),(1354,1855516035516899364),(1355,3800470683630535589958),(1356,1053942376483864633),(1357,140754468831293),(1358,195719647174733),(1359,4685896380921659449369),(1360,572013783364026447),(1361,4685936917166730920009),(1362,1603343596931948585),(1363,196819494297673),(1364,25636626491),(1365,121504424468593),(1366,196819493969961),(1367,572013783833690174),(1368,878304194133917842),(1369,107214867447988),(1370,112712626946228),(1371,1153060608600146101),(1372,69822948220954),(1373,69823657405494696363671704),(1374,102265185861787),(1375,113812272791734),(1376,8121016390),(1377,1896049531741986838),(1379,1040453574143418569),(1381,23019380830),(1384,441404446367957062),(1385,1139543212782231701),(1386,128656686538949),(1387,14363033683),(1388,9445881504054619103406),(1389,463924643528065097),(1390,990912328102289565),(1391,15705358435),(1392,9445881501855595847854),(1393,9445881501855595815086),(1394,445709495870810598862284611638),(1395,1121517267924459668),(1396,139103053717676),(1397,140201558532279),(1398,1153061707239055519),(1399,3615976219646274117668),(1400,1053964373293891731),(1401,9445872513348911407290),(1402,140202699579566),(1403,131957302050973),(1404,846820508001854151458145681490),(1405,563012083009421360),(1406,13209409044479287566358),(1407,981901272838471763),(1408,1058459725174702275),(1409,614088988361421655287255613493),(1410,999917878962102453),(1411,8670825501939333439642),(1412,4686036004055584063548),(1413,9187383865151929393302),(1415,1153058407294771353),(1416,616563660990087993334540337338),(1417,3121495),(1418,39881505357655105891806739929842303029),(1419,1711436585461702716),(1421,1540300897656692806),(1422,990909029164490907),(1423,959373385405841557),(1424,1896048432230342692),(1425,990909029500002452),(1426,486445388564701225),(1427,9445818463007429746864),(1429,195720318378052),(1430,486447589735702601),(1431,1720477324451766366),(1432,1482806),(1433,62129588174889),(1434,121510263587013),(1435,1004404981955256466),(1436,1144042956669296749),(1437,210015244501051),(1438,196819762864166),(1440,1482810),(1442,9408897943914652590239),(1443,7969961830873486770324),(1444,139652608213087),(1445,819754099503210553),(1446,1693453527530406009),(1447,98967321780281),(1448,27985240146),(1449,1531274456545771597),(1450,463915845555757097),(1451,1153060606586699971),(1452,25703497810),(1453,4685914399168258334775),(1454,228706942173243),(1455,1153058409375260825),(1456,155585324793874),(1457,140201960431700),(1458,66527030820917),(1459,1153058407294886041),(1460,136905372803174),(1461,1153058409308414153),(1462,1144016572148334655),(1463,27505866598602031528951835),(1464,1153058408234410137),(1465,1153058408100192409),(1466,1153058409979633848),(1467,8560329699376322068646),(1468,11437553315291949621270),(1470,11806425148020826218537),(1471,21542985787),(1472,995415378645057725),(1473,1612347497383387177),(1474,4169243416274607185961),(1475,229254751805507),(1476,999917878961954969),(1477,999917329071923353),(1479,1153058409375523029),(1480,206720266993785),(1481,218259165700130),(1482,1121514519010205719),(1483,128654940856372),(1484,139650057699387),(1485,213860716535842),(1487,15385025956970251067428),(1488,1884259),(1489,1531273906789957709),(1490,128657827389637),(1491,1153060608599883932),(1492,1603340845535633449),(1493,1396163716932083743),(1494,8670969634170376544442),(1495,1148547112294113454),(1496,9408825884121323061434),(1497,1153058409308299417),(1498,128657222557782),(1499,1603340846676647972),(1500,140203504918715),(1501,940929338725069483082621878331),(1502,1053912138705846327),(1503,1589431),(1504,1144031967324389459),(1506,1139547611097014425),(1507,8560329690579893403816),(1508,1540282755445858323),(1509,1153058408100200601),(1510,508965587268313129),(1511,14020939695025891532845),(1512,98966449619093),(1513,120960977551519),(1514,8117553791813352095893),(1516,15772475550),(1517,210018935758907),(1518,563016481458577463),(1519,616561243064661787781352554648),(1520,128106796474565),(1521,1139540462862434485),(1522,28253675602),(1523,11806488226453155913769),(1524,229254751805527),(1525,7969822189045649948808),(1526,115158154280077014451290167),(1528,3121463),(1529,4685752250888230445076),(1530,990910129817362633),(1532,208919289897068),(1533,67103500542409780936212632),(1534,13624737989),(1535,208922913775708),(1536,13134590733973505613865),(1537,1053955576194228371),(1538,229255355883602),(1539,1603343596932210761),(1540,207265526022224),(1541,23958667346),(1542,25570001023),(1543,572019282264440900),(1544,1067457028019355804),(1545,11806425148020893351983),(1546,441403346722111556),(1548,11364230276286700634171),(1549,209464549277776),(1550,83418980863148113956872210),(1551,139650124808295),(1552,12765570287955625025562),(1553,69521462848593782441025686),(1554,11363464596172608577555),(1555,9187518980837935972488),(1556,1396146674501804054),(1557,1148550411768807611),(1558,100065961246871),(1560,986394981894971547),(1561,1612347497383321641),(1563,1342104577746755623),(1564,529889116310761553898064273463),(1566,9371630605862884007959),(1567,20871659602),(1568,209464213651524),(1569,1035945575865442501),(1570,14316384837781590286364),(1571,990912328102273181),(1572,8634062631925674623125),(1573,9445872513348911407301),(1574,9445872493556225515707),(1575,139101912670389),(1577,14966595740),(1578,120960977592474),(1580,3136257265096450080786),(1581,1053912139376869417),(1582,1121515067961442473),(1583,7969822187946138304648),(1584,2287666511907509370916),(1585,231461560680546),(1586,1387177408465379348),(1587,445898147504554002),(1588,1153058408301404313),(1589,1153058408234295449),(1590,26106159122),(1591,65289927187889774153334920),(1592,4685936897923129614361),(1593,1387225245946380440),(1594,1004406083547381919),(1595,1396185707231764518),(1596,169328549208109),(1597,208915598770235),(1598,202317723697199),(1599,999917328266371222),(1600,1531274456948449300),(1601,9150418326008145838104),(1602,990909029500002356),(1603,1135009372759335004),(1605,1950089428668301334),(1607,534855081420124563631984009269),(1608,463922444504809545),(1609,1139531116543770772),(1610,534854176828949930925920272520),(1611,235302669836370),(1612,1121523315305283753),(1613,75263528436841002149552264),(1615,4685882870120831180838),(1616,20871700562),(1617,14130777986337360748585),(1618,139650796011678),(1619,1612345298024915023),(1620,65289927061787335118192776),(1621,1157565308880224491),(1622,1531292598890307604),(1623,1139547611097522392),(1624,1711436583985127484),(1625,12617996332616766644249),(1626,101561870416186148748034056),(1627,1441184869865873447),(1628,11363464596172608692259),(1630,4612172441276031369264),(1631,563012083076472873),(1632,93700901641122298884218921),(1633,210015244001311),(1634,209463878107206),(1635,1148557009375445182),(1636,1720444882751512638),(1637,1540300897656692758),(1638,195717969240100),(1639,199019188805706),(1640,139653413257384),(1641,9335020892327054221465),(1642,1878139598783594588),(1643,1387139475112747028),(1644,579423041849193380587272323224),(1645,1540278906820091926),(1646,67103500542409780936302778),(1647,1711436585126035509),(1648,210015244501023),(1650,851282594758877330),(1651,64382716206256697879199880),(1652,8120975442),(1653,103366958029716177233043481),(1654,8121049170),(1655,130305551278274),(1656,70730646913609997017358394),(1658,995399983804268701),(1659,4169315483214023999516),(1660,1603413424444440776),(1661,594280738954618922648581144628),(1662,1153060609002791125),(1663,851279295821291666),(1664,1396149973036736550),(1665,544997684500004920),(1666,11363685296194319745077),(1667,130304208838818),(1668,69823399142073763710042258),(1669,77380440019353652018593846),(1670,1603350193397932105),(1672,1153060609002799291),(1673,1387192253818568757),(1674,1121517267924459716),(1675,990912328974459027),(1676,1121523315305259177),(1678,1589435),(1679,1950092727538876464),(1680,1148535561113149526),(1681,1153058409375260841),(1682,1153058409979240617),(1683,136902687924377),(1684,574473699433001613256558190728),(1686,534854781291855223646099546248),(1687,100067236446375),(1688,572011034853433406),(1689,29621892683356498305671193),(1690,15237474527328594444361),(1693,3800470670434516787241),(1694,563012082405703748),(1695,195721459228708),(1696,846820507485345285507434299446),(1697,66528037658660),(1698,1058467972988494019),(1700,93090424327065744601022489),(1701,209465354133545),(1702,68726724927529),(1703,7822257256847622438975),(1704,1121523865061089433),(1706,124825206819896662081945628),(1707,990909029500231833),(1708,10182981076687983411221),(1709,1153060609002922204),(1710,210023767326779),(1711,69825901027369),(1712,1747458785142210588),(1713,9187564043225441697945),(1714,878300893853974677),(1715,207265190436932),(1716,1720571878760570927),(1717,23019143250),(1718,195720317820963),(1720,1396185707164639270),(1721,1711436585125765173),(1722,11806479219253901189161),(1723,11363577188362450542617),(1724,4612172439626495467540),(1726,4685936899572464279593),(1727,1387141674270367780),(1728,878301993499820183),(1729,126457461932231),(1731,98966247514167),(1732,1080992568866095295),(1733,65289410679062857648423062),(1734,58830784970822),(1735,999917878961758361),(1736,1135029166586626245),(1738,8560118005452542083121),(1739,119860995530845),(1740,27717001275),(1741,195720318345284),(1743,102265051635863),(1745,1711499812279394396),(1746,14020606462196490149980),(1747,8191340768108593004690),(1748,1080992565509857332),(1750,100066832883765),(1751,837768498012176421),(1752,563009333626634322),(1753,1396148323769294870),(1754,8634076146023695663258),(1755,1144030867007455301),(1756,572025878461775931),(1757,572025879401316411),(1758,1153061707239243959),(1759,572025879334207580),(1760,572011035054719038),(1761,12544767872495180750916),(1762,69827377856571),(1763,1630362445917511722),(1764,70125667467950870230540484),(1766,102263105233004),(1767,229256563925051),(1768,8670969634721742938274),(1769,999917329072120009),(1770,837768495126519860),(1771,13020651666),(1772,767559398163400248207123898423),(1773,986405430141468826),(1774,1724995217999167640),(1775,4169450606049540628521),(1776,1499188),(1777,9408839397120100917434),(1778,67103315993896003271114898),(1779,75264155603631956639121576),(1780,1053934680305180734),(1781,4612194957624565211177),(1782,126456052383783),(1783,1144046258962169919),(1784,1148540515224502446),(1787,7969952806079764340889),(1789,121510733455532),(1790,16175161502),(1791,126945844892436023873470556),(1792,1396185707164540963),(1793,70428120337833205308014750),(1794,1148557009375371451),(1795,963870384338944063),(1796,626468994619286449688080244892),(1797,25703686197),(1798,1153058407294886057),(1799,1153060609002799285),(1800,1153060608667197621),(1801,1148554810352115913),(1802,1153060609002741941),(1803,100065759666233),(1804,1121523865061089449),(1805,1121513418693992617),(1806,1121518367436087494),(1807,136901614297225),(1808,77380440014875341092094105),(1809,1042376646128248075046332334135),(1810,28186763326),(1812,140203907203230),(1813,13020602514),(1814,1589429),(1815,1044931881915932808),(1816,1148536115768443030),(1817,140203236376734),(1818,17114652830),(1819,72544109294885952004866184),(1820,17114734750),(1821,995412076083191954),(1822,9408974521053518479550),(1823,139654890127590),(1824,132506654982302),(1825,16175128734),(1827,12766061181414587195474),(1828,1044962120969011358),(1829,1148544913002389655),(1830,1040449724778561682),(1831,127558852665510),(1832,7010591510957521100953),(1833,9408668240539762811033),(1834,9408663729243554046105),(1835,1040442027928903849),(1836,631416825582943192566702874774),(1837,7969952814327376576658),(1839,940910601334190783687191593080),(1840,986401580642582683),(1842,1058467972988494005),(1844,196270409736233),(1845,62129588052009),(1846,563012083009364009),(1847,1878051627853299780),(1848,1148557009375371445),(1849,968391031027835033),(1850,8523395679932774727833),(1851,6936804533563641110676),(1853,990910129817165977),(1854,66498779274552056322916405),(1855,1053963273782206618),(1856,1148554810351853737),(1857,1697995613688774748),(1859,102814740316309),(1860,74962256307204769859534900),(1861,93696215596118193891401783),(1862,130306356609221),(1863,1121523864993988761),(1864,1630362445917511754),(1865,3080440),(1866,69825565704254),(1868,140203504951515),(1870,74962256307203669542961260),(1871,8855491124148501790788),(1872,8855473093253559672903),(1873,9408825884671951364297),(1875,77078319276470423384416415),(1877,131957100691615),(1880,1711499815500619836),(1881,9372080998817211940988),(1882,1049460773398061253),(1883,8191340768108324520087),(1884,1080981572541087827),(1885,534854176828936405283429826696),(1887,108207494967681382668992564),(1888,113812608139410),(1889,13135216819544397938756),(1890,1396149973036736534),(1891,1396215952123617302),(1892,9298240005711164358724),(1893,1896115510761742358),(1894,8117553799512148492474),(1896,136351656124469),(1897,819754096751525910),(1898,98967321255991),(1899,8486457137094229745748),(1900,126455917600820),(1901,1724937488067649577),(1902,206720401080441),(1903,138554573144173),(1904,1148531167496462510),(1905,15705137349),(1906,4464621031424040296501),(1907,9372081033455855141048),(1909,13577938677308997992556),(1910,9298276037814301507652),(1911,9298276037814302588996),(1912,196828017213510),(1913,8634112146777865797687),(1914,108208159068491231755042940),(1916,572015983460925502),(1917,1531956),(1918,1053962722549948575),(1919,584364524697841972512619298978),(1920,963883583378350277),(1922,1053968768856744006),(1923,9298240005715124355196),(1924,1139547611097129129),(1925,111613651992722),(1927,114856808354489731648561244),(1929,1612417324895617192),(1930,9187478466035421986971),(1932,8191345281054807646370),(1933,1711496513341857884),(1937,76171477256712379035877500),(1943,122610245099694),(1945,140203504550046),(1946,140203504689335),(1947,114856808354486429422420020),(1951,114857103286218826661691484),(1952,631421964292444311084720259236),(1955,9408825884671951233182),(1958,767592345487607844760214749240),(1960,1062978718233223341),(1961,1711496513744511068),(1964,208924121595996),(1965,138546586157148),(1968,140203907604699),(1971,128656485163167),(1972,1053964373361123525),(1974,1135006073419169829),(1977,999919527222878402),(1980,990912328102264988),(1982,1062978718233223323),(1984,27717001310),(1986,114856586777384762794147946),(1990,990912328102264981),(1992,837769594772381754),(1993,140203236516059),(1994,1148544913338228938),(1995,12483289151),(1996,1607853793696243765),(1998,9298239979326844903516),(1999,1144046262184165535),(2000,108202661326189092441350185),(2002,986400480124199067),(2003,117111008960661),(2005,614090803521065537604366041148),(2006,614087779435547971073467711547),(2007,5030532812734094830307495147503768),(2008,1612415123858407511),(2011,1144013269855313977),(2012,990910679572783257),(2013,25637109887),(2014,999917328065093787),(2015,106663500800151),(2017,846820508001935232743575797814),(2018,1035950523265114306),(2021,1711470125062791260),(2022,69827377725499),(2023,68727060529193),(2025,108205576281092440229429300),(2030,1035927976698961979),(2031,140203504812190),(2032,1711436585461702709),(2035,231454446280772),(2037,1035927978377003071),(2038,76773504971112083230613572),(2043,1139540462862295213),(2044,1053942376886517823),(2047,15704498285),(2049,999920078253760699),(2051,12618036868861838139465),(2052,954862088324022309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e466f8d4b0f5d 0x62431780e09107 0x18e442a876703f2 0x29b400540e183f2) (w 0x2b7c05080611832 0x294c35d823308ae 0x1dec3a786950ef2 0x18c22984bb1ea6)) (q (w 0x121c3028e1b0b32 0x1bdc72d41899dbe 0x1a5611a80e1090e 0x62434346f78386) (w 0x12a411886f70142 0x181403184531522 0x70c0708e1b090e 0x18f431c85991dbe))) (q (q (w 0x2b7c69e418983f2 0x202c59287dc8d0f 0x2814343885f0f86 0x8c462484550976) (w 0xa4414586f7067e 0x18f431c8edf0312 0x38470d848703f2 0x18bc54841898386)) (q (w 0x70c07084870c0a 0xa4434a468783f2 0xeca34ac1c30d0e 0x1a542dc86f79886) (w 0x62434385f91c3e 0x7e431e80e1090e 0x8c458840e18386 0x62607084f90386)))) (q (q (q (w 0x13e40c482330895 0xc2070c1c301c2 0x16fc2de85391ca6 0x1f4c13c88828313) (w 0x14444f141c38f72 0x219c40587dd03f3 0x13411881c30f86 0x18c22984570976)) (q (w 0x181431c8edf0b32 0x2dcc05085851932 0x396a0e1c0e10916 0x36f2225c2350452) (w 0x3842fb85398b7a 0x1a560c68e368d0f 0x26743b3caa50f71 0x74c77f480b909e))) (q (q (w 0x8a4175852d03a7 0x18f42cc8695044e 0x16fc34386010c72 0x112c7c980e10466) (w 0x3840e18231002e 0x18142af88f28387 0x3c04724444b8b0a 0x112c2268f948d0f)) (q (w 0x8c40e18bfd1892 0x14e407041c381c2 0x17ec2de85bf1be2 0xa2c14880e10f4e) (w 0x9742fc853c8897 0x3dcc1e48aeb0c6e 0x8c47c98bfd0e3e 0x16cc0e180e10896))))) (q (q (q (q (w 0x337c79b41c381c2 0x1cac405874b12ce 0x3c1c45583c99bfe 0x3b7c25d804d0897) (w 0x326420e845308ae 0x38424580a10b0a 0xb544c645398386 0xd6a441c7d30f4f)) (q (w 0x22ae188835b81aa 0x13441ac498d9c6a 0x61c11c898d0b7a 0x151c300863d1c6e) (w 0x2b624c6c0e10b7e 0x3842df899d8b7a 0x16f41ad803093c7 0x7c0b58f410b7e))) (q (q (w 0x278c11c86390b32 0x38411b81c30a5a 0x14e400b898d0456 0x5ae07085a90386) (w 0x5ac1adcf9301c1 0xe6e1cd885482d7 0x26360e1852d9dbe 0x213a4f1c63d16e9)) (q (w 0x3d4c3bd874511e2 0x14e4267852c94db 0x5ac07089e30386 0x2b1631c852c9523) (w 0x70c5488cdd0c6e 0x278c1ad853902d6 0x18e4479416b81c2 0x3c6229cc6030c0a)))) (q (q (q (w 0x14e4226823706b6 0x2a460b580e113c6 0x23ca562c9e31589 0x2a44562860115e6) (w 0x278c0e185390916 0x26720b5c16b01c2 0x3842df816b0bf6 0x23ce115829a8a73)) (q (w 0x23cc14a888310a9 0x3b7c0b582650386 0x115c02684bb083a 0x112a479c53908a6) (w 0x13447980a10532 0x114c22b8edf0976 0x5ac0e18539083a 0x14b2225c0e10b52))) (q (q (w 0x70c24585fb15e6 0x2632296c44b02d6 0x23ce296841d0896 0x89c017802b1c65) (w 0x8ec0a9814f03ee 0x28414c806105d6 0x115c2cc8dfb11e6 0x384296841d08a6)) (q (w 0x16a4225816b0386 0x312c2cc414f81c2 0x1a1a031c5f900c6 0x18c07084fd09fe) (w 0x7920a9c16b029e 0x3840a985bf0b7a 0x14e44c8814f17fa 0xa5411d41f781c2)))))) (q (q (q (q (q (w 0x3dcc0038009178e 0x38403181530e3e 0x7dc0a7816b0386 0x3842d980e10b52) (w 0x2ee415c800a80c7 0x38741c08383046e 0x367a0a7c0e109f2 0x280c1e98db50042)) (q (w 0xe040a785b302a7 0x13e447e8e1d0706 0x114a031c0e100c6 0xdd41d6414f9cfe) (w 0x114c266800b0846 0x16f415c816b9132 0x384c11b8bb906b6 0x18c24380e10a8a))) (q (q (w 0xedc3c488048387 0x12ec266804d0846 0x994243845308ae 0x112e33e871483ef) (w 0x14f41ce80b7062d 0x8cc0a8811f045a 0x54c56a816b1b4e 0x7dc624834d1b6a)) (q (w 0x121c2a287191dbe 0x7dc1a68db50096 0x384c76f81c30e32 0x121c2a285ff0c72) (w 0x16f41ad806301c2 0x2de07085b301c2 0x18c05b84f9158d 0x15e4438406381c2)))) (q (q (q (w 0x191456c40b790ca 0x38603185bd0b7e 0x35408fc40f0061 0x133c0b5c4b30962) (w 0x3867c985bf01c2 0x3820e1c9ef1605 0x27bc3eb40e18b52 0x30242f541c38386)) (q (w 0x3d6c42941f78ae6 0x133c1adcedf062f 0x23dc724452d8976 0x19f63aa87ea8a73) (w 0x20243f98deb0fb5 0x33f2343c8710f82 0x3a0c74947198c76 0x380a3c4c4bb0e3f))) (q (q (w 0x2ac41e947d78056 0xec401680230312 0x380c24880430166 0x12cc070841d1926) (w 0x3e4c2588bfd04c2 0x4a4018418980c6 0x1582402c5bd0c6e 0x1d8c3a0884f0a22)) (q (w 0x23ce76f8e931133 0x1f5c0c486451009 0x3e4c259806301c2 0x21b466788668313) (w 0x3ac4478894e8faf 0x20164b387410fae 0x16a4031852d0311 0x261c3a7880a8313))))) (q (q (q (q (w 0x1f6a405c7630ed2 0x2e4443287c11cd6 0x2442405ce9d1016 0x15cc435494f969e) (w 0x188415f894f10ca 0x21ec40585711b52 0xf4c004833b0476 0x134021802d0046)) (q (w 0x16a464980e90762 0x12c45fe84b300c6 0x21fe43f800a87a7 0x9841e985a911e5) (w 0x38425883b917fa 0x38603181891f26 0x3c3a0c4c06306b5 0x16a40c4435b92d2))) (q (q (w 0x38607084cf0976 0x62631b85a90c89 0x375a070c5b301c1 0x16fc46780d503d2) (w 0x7a627c84b30962 0x7a429b8fbd1c05 0x7a607084f90966 0xc5e76f84bb062d)) (q (w 0x7a6031852d03d1 0x14e21acc23706b1 0x191451245378b7a 0xae41ac84cf0a6e) (w 0x7a427c80630b7a 0x8b41e9435981c2 0x255c1c0800b03d2 0x2ff433381271a2e)))) (q (q (q (w 0x13e425983590962 0x12c41dc88f301c2 0x38607084f900c6 0x3842678063062d) (w 0x7a60698db481c3 0x3862d985a901c1 0x12bc1e1881d0049 0x375c03388c3067a)) (q (w 0x324c20e82390922 0x13e427e838900c6 0x234427b431781c2 0x17ac3b1876912ce) (w 0x98418b8edf10a6 0x18c07088c109f2 0x3bb4626861e862f 0x2b7c3178317067e))) (q (q (w 0x18c296806301c2 0xb0413e8e7c862f 0x33c43b488d11d7e 0xd6613088530bd6) (w 0xc5c27c80e100c6 0x33942a78b3687a7 0x2bdc60844af8096 0x39fc2578eee89ef)) (q (w 0x38403183d3067e 0x18c296831709fe 0xf4e5ee885e862f 0x20ec40c8fa10f79) (w 0x3d8418b452d90b2 0x14de45a8858862f 0x3a8229ccd670bd5 0x202c1e0852d0ae6))))))) (q (q (q (q (q (q (w 0x19442988231126a 0x17ac3b488d1109a 0xac0178adf0aa6 0x1b423f80b30162) (w 0x199c07b80430456 0x3840318c93083a 0x12c456a802b0966 0x11a059c02f062e)) (q (w 0x38403180b30c8a 0x11e2d8802f062e 0xd62059c31702d6 0x12c407080b317fa) (w 0x47a059c063062e 0x12cc0598479024e 0x38418b84b11b06 0x2a9c40f4047808e))) (q (q (w 0x2a9c40c40b39082 0x3bd429b89ef1076 0x1da4468876312ce 0x1d8c4b38f1a823f) (w 0x17ba0b5c8770bde 0x8c41158877023e 0x11c26784bb01c2 0x11c2678854823f)) (q (w 0x14b625d8f5286b3 0x14de11081670369 0xd6602389cd06b1 0x11fc75b411f823e) (w 0x23e47a3840f08f2 0x137c31b830d1b12 0x6b226fc0630c8a 0x11e42388faf015a)))) (q (q (q (w 0x296c1ae816f0f86 0x18dc2f08531167a 0x38442f851700c6 0x1d427946518fea) (w 0x3404136822102de 0x13d432882f102d2 0x1fd407087dd00c6 0x1bbc01c867282d3)) (q (w 0x90c66689cf01de 0x10e424a816902aa 0x261c28b845b03aa 0x1da446887630d72) (w 0x217c2f88761114a 0x1f7413e881f01c2 0x47c26f823110ce 0x11c6fd80e1099e))) (q (q (w 0x12ec118816b062e 0x133c25d8c87008e 0x28a2023c22b008e 0x11c1ac40ef8c8a) (w 0x11c0318852808f 0x276464187c0808f 0x222a08fc7f31982 0x1fc57e416985fa)) (q (w 0x15d441889b082d7 0x3a6402341d58a2e 0xd6626585ea862f 0x133c0748d451ee5) (w 0x132e2dd804681d3 0x3fda26fc60b10bd 0x11a279c4cf0b26 0x6bc67d45f19772))))) (q (q (q (q (w 0x21dc03680b11cfa 0x8cc22c845302a2 0xafc0f681f117fa 0x34c012889d0c42) (w 0x3a41e380cf13ca 0x11c26784b30962 0x2c607083170036 0x216c40183d30fd9)) (q (w 0x11a1e3c03115da 0x194626583d39e66 0x19ce2f880b110a9 0x200463d8aa71a41) (w 0x23443b189670ce6 0x16e41e385eb0ed2 0x17c40588645008e 0x18c07083170996))) (q (q (w 0xe1c4ab43c7902a 0xf1c31b8bad025a 0x18c32285b90ca2 0x2c418b804701c2) (w 0x287437740b18be2 0x2ce46880b2878f 0x12cc1c381271251 0x3dcc13046519a8a)) (q (w 0x1f0e26786739a8a 0x217c2f580b30ed1 0xc5c05880e10f86 0x19ca059c063008e) (w 0x2cc42d87650976 0x38402383170162 0xb3c264467380c6 0x15fc3b283930c1a)))) (q (q (q (w 0xb36166883706ce 0xb3e19f8aab04c1 0x259c21c82cd1001 0x17ac3b486ed0ec6) (w 0x366a166c49510a2 0xb3440d857f059e 0x17ac3b189870ce6 0x2c403185f10166)) (q (w 0x133c4f280e88167 0x11c18b822d10aa 0x194425d835881d3 0x2cc07483d3005a) (w 0x38426580b10be2 0x11c2d18317008e 0x12da023c06310a6 0x2c61a883ef120e))) (q (q (w 0x1882059cadf1d91 0xdd419e40e1956a 0xb364d5885e81d3 0x12ec167cedf1eb5) (w 0x182c7614317899e 0xd6676f898712ce 0x187c05881f50b39 0x2c626783330c36)) (q (w 0x11642448bd112f1 0x834023863508a6 0x15847c287d68667 0xe4e3a089671dbe) (w 0x1bc41c9840107b1 0x14c4196834b0dc2 0xf8c4b388d1059a 0x17ac76487630ed2)))))) (q (q (q (q (q (w 0xccc167cadf059e 0x2c41c68439092a 0xcb62df80470c5e 0xd340058237059d) (w 0xe3421c8495065a 0x16fc023862f0162 0xcb411c82ce865b 0x2c41c68439092a)) (q (w 0xcb62df80470c5e 0x234430a853110bd 0x1d8c3b4835d12ce 0x2c15f85ed067a) (w 0x8c411b82bd10ee 0x12a425584bb0472 0xe3421c8495059e 0xcce56f80b11dbe))) (q (q (w 0xccc1a68d1d059d 0xe3421c8495065a 0x11c31780b10c6a 0x2012106c5bf041a) (w 0x11641158f8d0772 0x18bc05885eb0ec6 0x3d62167c20d008e 0x1d8c4b382cf0976)) (q (w 0x18bc0588edf0bd6 0x12c71542cf808e 0x12ec1ac89ca865b 0xd345d2832d096e) (w 0x2c410682cf067e 0xf62058c0470c5e 0xc20ecc1d911f6 0x214c27f84fd0162)))) (q (q (q (w 0x2bdc55e40b180c6 0x400c159420d97c6 0x11c46784b301a2 0x23b475842b38162) (w 0xc5c15942cf8ac2 0x1f7477287f48567 0x23c218bc86710da 0x34f43bd874503b2)) (q (w 0x214a0ecc5111526 0xc2159c0630566 0x8ac159432d8b7a 0xcce4518bfa8567) (w 0xcca1a5c3c30015 0x1f5a1acc0470162 0x3b7c4b387410c16 0xd6c42a43939396))) (q (q (w 0x133c25d82b30bd6 0xcec6da435b86b2 0x274440443d38816 0xa943a887a487b3) (w 0xfa41d685670912 0x30425c83d30772 0x21c476f87f307b2 0x1d1436385111012)) (q (w 0x2a943e085490ef6 0xacc72f87790e56 0x21944358359099e 0x2c4563883f0fb6) (w 0xa96031835b008e 0xa942de8ea70061 0xd6426780b10b7e 0xff40ec42a580c6))))) (q (q (q (q (w 0xa9442e8e910b36 0x397c165877b0e8a 0x21ac3ed88711012 0x133c76f835b10ca) (w 0x10e424a83590976 0xacc023838d00c6 0xb400f8abc83b3 0x12cc2588ad50762)) (q (w 0x76415980b1099e 0x12c477181d8854b 0x3bf471e43598162 0x16fc0ec85bd0062) (w 0xd6e0588063054a 0x3b7c18b8c411e1d 0x3aac7718da6862f 0xd6c56f8317046a))) (q (q (w 0x2c415283590976 0x214c0ec833f0566 0x22642f741d980c6 0x93470b86210ae2) (w 0x324c02385430452 0x2c426784b10772 0xee425c42a583b2 0x18dc3b18129100a)) (q (w 0x11c2a186451dba 0xacc0ec85bd0062 0x18c15280b10b7e 0x2c47558666862f) (w 0xee41c943598566 0x2c47558af11b4e 0x133425d82a50566 0x764114831706b2)))) (q (q (q (w 0x12c47b3820c854b 0x38aa106c4cf0966 0xc5e25c832d01a6 0xd3418b85bd15a9) (w 0x2ca18bc0470b7e 0xc5c1a8820d067e 0xa9405882b303b2 0x2c60318853008e)) (q (w 0x13fc27e80b39fbe 0x8362dd80b083b3 0xa9676888770fb5 0x764159c333008d) (w 0xc5c3b78e2a862f 0xc5e0ec80b11a8a 0x29444684730715 0x115c1d683b700c2))) (q (q (w 0xcb600d80470912 0xb32199cbaf0161 0x1da44b388d11332 0xd6e2f583598ec6) (w 0xd6c1c9c68710d5 0x245d6819304c6 0x4c057835d0716 0x108c69483ad014a)) (q (w 0xf346d340af8036 0x363c1964193805a 0xccc0c98423015e 0x11c031848908ae) (w 0x2c42d984cf099a 0x2be0ec8317041a 0x9620c9cbb90161 0x143c662432d8d8e)))))))) (q (q (q (q (q (q (q (w 0x17ac438885d1e7e 0x369442a433386b2 0x1de4218877a86b3 0x3cfc3f9850f0afe) (w 0x1f6c438885d107e 0x5041198f9d10d6 0xccc1ae86fb0016 0x18c2d984cf0976)) (q (w 0x396c023847b0326 0x2be18b80b1015e 0xcb20a0c4891489 0x1de4135807f1116) (w 0x3cfc3f9836906d6 0x21c442e883f0f4a 0x42c11a8f9d0fb6 0x12ec2dc83330062))) (q (q (w 0x133c1068baf0066 0x16cc02380af0282 0xce03180b1062e 0x374c23d86af08e5) (w 0x83402380af0066 0x266442f403383b2 0x216c2bf84de815f 0x38aa057c0af1332)) (q (w 0x2344057410b8df6 0x17ac3b1876912ce 0x143c662860a815f 0x21c442e81418afe) (w 0x42c1ae80af10d6 0x16cc26784bb00c6 0x8bc01980b1062e 0x3e646cd40338066)))) (q (q (q (w 0x1f6c404887110ba 0x42e2d980b0815f 0x36601284f301b1 0x36407c85690c41) (w 0xcc02383510162 0x76426784b10966 0x24440098faa81b3 0x11cc0268ed10dee)) (q (w 0x133c2448b23190a 0x27643c641938036 0x8fc7a6815d0f5a 0x1d8c3b086b9114a) (w 0x33ec1f58fad0bd6 0x6b423d875b0502 0x64c5e8829f08aa 0xafc0f681f102a2))) (q (q (w 0x9444e82330c42 0x33c00581270036 0x133c25980d901aa 0xd441a6833f0162) (w 0x11c01981d90216 0xb2c7b640d980c6 0x3f4c29489111b5e 0x1d8c4c38b4b0a1e)) (q (w 0x64e5a6876911a2 0x5747b689a30f7d 0x12ec2878fd30a52 0xb340c9804d1646) (w 0x1da44c3896711a2 0x4c1c98b4d0ec6 0x6c19f84890dee 0x6b67d284768327))))) (q (q (q (q (w 0x58e0b1829f0361 0x12ec0b183a708a9 0x26540b783591bda 0x1da44b388d1059a) (w 0x6b400d85eb0ec6 0x15fc057416386a2 0x64a057c86b10e2 0x42c03184891b1e)) (q (w 0x8cc06c8b4503b2 0xcc1a680b30016 0x58a0c9c0b1008e 0x7c057819300da) (w 0x2d140058233035a 0xcfc05880d90166 0x7640858351069a 0x16e403180470066))) (q (q (w 0x12c25940b38162 0x3660ec80b3099e 0x34c25984bb1f39 0x2ee405785b90062) (w 0xcfc06c80b10166 0x18c01981d90216 0xd3471580af841a 0x2bc11780470066)) (q (w 0x3b72057c5b10067 0x2bc46140b19d06 0x214c3798edc8167 0x1c6411580d98452) (w 0x11c2a180630066 0x1e941278f528217 0x2024438883f0fe6 0x150427a40b18162)))) (q (q (q (w 0x64e05982b282c7 0x21c405b8ed10f4d 0x11ec66c40b78fb6 0x107c6e441ad808e) (w 0x12cc06a803103b3 0x242c42f41f18962 0x1d8c4b381c30fba 0x2b7c05b88770bde)) (q (w 0x13404c80b8816f 0xde405b8dd3053a 0xedc1d6801306ba 0x122409d8031083e) (w 0x8c426884bb0e32 0x58c057848903e2 0x2cc019804700c6 0x35c0ec84b8816f))) (q (q (w 0x177c1d640b98572 0xc4425c863707a6 0x122405c80b701aa 0x18c023803302c6) (w 0x22ac01840b78166 0x8c40d682390b5e 0xcc05b819309a2 0x12e2057c0af0166)) (q (w 0x2e609480b787a6 0x18c01987190e3d 0x2be05781930976 0x7920b1c1e90061) (w 0xcc77185b10b5e 0x2ba0c9c0af0166 0x1c643c480b31ed2 0x2be0c980630066)))))) (q (q (q (q (q (w 0x16c42d78e6101b1 0x12cc03180330e32 0x2bc0238d570166 0x2c60d680b081b3) (w 0x2022085c10b015d 0x26047a685ed023e 0x2ec429687790d8e 0xca4132839d1e46)) (q (w 0x280c391875719ce 0x3b8c2d885af0972 0xcc38c844d0b52 0x42c228822b00c6) (w 0x2cc05780d9008e 0xcc38c84bb0162 0x2bc06c822b00c6 0x11e05782290166))) (q (q (w 0x11a031c00702c5 0x2042019c0330b46 0x261c67c4047980e 0x20da057c5eb0ec6) (w 0x21344138815200e 0x187c27b861a8163 0x213c3b387d28167 0x42e2888a4681b3)) (q (w 0xefc0fb88a10835 0xd0c2bd884d123a 0x1da44688741140e 0x20dc2f58763130e) (w 0x21444278adf104e 0x58e0198826823f 0x10943b185110ddd 0x19f440041938bd6)))) (q (q (q (w 0x20dc0c98162835b 0x64e429884f09f2 0xcc0e1c5bf0005 0x28f43d641938326) (w 0x144439441d98f1a 0x64e2dd819283cb 0x7c64268e8b0fd5 0x13f427f81930061)) (q (w 0x7de161866a8327 0x234445284371bb1 0x9cc2fa87690ec2 0x2bc1c6811e841b) (w 0xcc24a80af88b6 0x47e42985bb0b7e 0x118451f891d0231 0x213440081f10a1e))) (q (q (w 0x26dc452876911a2 0x46621285eb0ec2 0x213208fc5b1023d 0xd940b441f18b7e) (w 0x379403a881504ae 0x156c298835d1252 0x10ac46888a50852 0x1d8c3b487610dde)) (q (w 0x213c2f685170572 0xac01788370fd6 0x21dc0c985bf0b76 0x7c40b1822b023e) (w 0x47c41b402f8462 0x7c617987ea82d3 0xee4667424f9002 0x2134538835d1172))))) (q (q (q (q (w 0x1d8c3a081930056 0x5a42df876911a2 0x214442785eb005e 0x3ba0b4c5b10b76) (w 0x47c0b488370b7e 0x2742017c193005e 0x21543f5884f0af2 0x47e1638bba81df)) (q (w 0x47a017c5b1005d 0xba0b4c9670da2 0x2002017c8530b76 0xa0606080ef81de) (w 0x70c017429d9b6a 0x14442b2402f8066 0x1f2c1a38e888387 0x20dc212810a853f))) (q (q (w 0x33b2085c5ef0ec2 0xcc085827313ee 0x214c0198827109e 0x191c0408cda8217) (w 0x79442742b38cea 0x7960198827106e 0x2d3c3c7818d1ca9 0x9f42de80310452)) (q (w 0x42c01781e50512 0x5fc4ca410b90a6 0x12542e680ae83cb 0x1ca2057c10b0066) (w 0x1742144c84d0a2e 0x20da15cc2190aee 0x9cc14440af815e 0x289471442898fd6)))) (q (q (q (w 0xa240b142cd8c76 0x15ec50a42898216 0x1d5452381db02fa 0x13c416687fd05e6) (w 0x261c35c88a50cc2 0x17bc3b187610eda 0x10bc13985170f9e 0x208c3f3883d1072)) (q (w 0x42c01780330512 0x6a44154289815e 0xa2441d8a990066 0x17120d4c8530216) (w 0x71e0c9802f038e 0x2bc0e385af10a1 0x2be429810b0352 0x34fc288843b1655))) (q (q (w 0x21542bc89ef1422 0x1d8c24a8967130e 0x214c057884f0bd6 0xacc0408c28815f) (w 0x42e33686690c9e 0x2ba0d4c02f0061 0x5fc12a41c79772 0x2134127811904e6)) (q (w 0x4662f58761114a 0x2d8c298836b0419 0x16cc3fd87e51052 0xcc2f5876911a2) (w 0x12ec19f89c8841b 0x1faa144cd450df6 0x83431184950232 0x46605785b3038e))))))) (q (q (q (q (q (q (w 0x2efa0e3c5b31099 0x143c298835d0512 0x23440b181c7084a 0x64c08c85eb0ed2) (w 0x18da057c837015e 0xdb422141199956 0x214a106c93f0d72 0x70c42840af815e)) (q (w 0x3b743b18741109e 0xf4c4ab80890772 0x12e430c82bd036e 0xc406a86370966) (w 0x64c01780af198e 0x12e41e989570122 0xbc0c9803101aa 0x246da41c3815e))) (q (q (w 0x70c01880d503ce 0xbc0c980331dc2 0x27fc2c98a548387 0x1fac127825683cf) (w 0x1fbc66787f08513 0x1d044528801142e 0x385c76e87630ec2 0x255c1dc80750112)) (q (w 0x70c01883811762 0x2bc0c98cc70b8a 0x7c452542b3805e 0x1d8c3688801053e) (w 0x393411688770bde 0x24a406080d306f6 0x58c15981531b6a 0x331c2e281c30062)))) (q (q (q (w 0x54e01780af0326 0x58e11982351c99 0x54c0f8ce4b1252 0xbc0578cc70b8a) (w 0x2dc49441538326 0x62214fc12d0252 0xbc018829f02a6 0x24ba0c4c193015e)) (q (w 0x6241ae884d15be 0x1d8c25d8cd48313 0x2240938edd0966 0x70c0a9818912ae) (w 0x64c0178031053e 0x6244944153815e 0xbc01881530122 0x6262d98153815e))) (q (q (w 0x31fa0e1cac11099 0xd740e142b38112 0xa22166c1890387 0x385c76e8761114a) (w 0xb344ab80750112 0x2bc01781e70062 0x24a20f3c1530326 0xc40f380910386)) (q (w 0x70e01780af0312 0xe1c15987391099 0x2eb4096892906ba 0xc40e18b450232) (w 0x54c0c9802f015e 0xc5408c412d8312 0xc40a981c3025a 0x16f408cc02f0326))))) (q (q (q (q (w 0x54e0c787bc825b 0x261c01985af19f1 0x62608c85eb0ec6 0x2bc0c484831d45) (w 0x124c32d41898232 0x8e46f2418f8066 0x64c0c4818f06ee 0x4b408c802d015e)) (q (w 0x46405781931bc6 0x369a096c231015f 0x2bc096843f046a 0x4640c985af005a) (w 0x2be42981190b72 0x30fa08cc6d11495 0x213c3ce89d90a22 0x23da096c8370fd6))) (q (q (w 0x18dc00185b30172 0xcc05781930c72 0xc2de81a88313 0x30520c7c033015e) (w 0x213c44784250a22 0x379a0d4c827106e 0x12ec1f481a91492 0x2a0477e89090972)) (q (w 0x16f42d4831f005e 0x62401980030b66 0x18dc0c78129062a 0xa7c0c980af0c72) (w 0x18e431b85b3031e 0xcc05780030326 0x70e11381d28313 0x6a20e9ca6d1dd5)))) (q (q (q (w 0xa0425941e78066 0xc7c0c981e70976 0x89e0c480af0066 0x2814140c3c910a9) (w 0x49c1318291051e 0x64c29d80b70452 0x62418f8edf0006 0xace057818f0066)) (q (w 0x70c166c54710f5 0x2c19e834b004a 0x33c114823305d6 0x74a067c59901a6) (w 0xa02069cedf0a8e 0x34c29e89a1031a 0x2144402874b1dbe 0x4040998087091e))) (q (q (w 0x12cc1dc83c309c6 0xacc0678db50972 0xb418f8003005e 0x64c6c880af031e) (w 0xe12043c0330312 0x12cc5e980cf0676 0x364411380870976 0xc7c001802f0326)) (q (w 0x63c01681890066 0xbe31880af0c7a 0xe6a043ca3b0f71 0x3b7c1ba83ad091a) (w 0xc14e85450c7a 0xbc0c7802d063e 0xcc0c484051b22 0x33e057863d0326)))))) (q (q (q (q (q (w 0x2efc72b83751bcd 0x64c6c88405019e 0x2bc31e80330006 0x28ba017c02f0312) (w 0x12ec25940cf8a8e 0xbc31b812903ce 0xe6a069c18f0326 0x16a476f80d31766)) (q (w 0x64c0178637062a 0x624019831f0006 0x96a017c0af031e 0x201429e86c502de) (w 0x11c41dc80750bee 0x30405b84b91252 0xc7c40080ef05e6 0x6243f5829f0c6e))) (q (q (w 0x64c0c7802f0b52 0x7c401980af0006 0xcc0578003005e 0x2bc01980030b66) (w 0xce1868636805f 0x215a057c8a70bd9 0x139453380d3805e 0x43c12b40ef90a6)) (q (w 0x18c4099410f8222 0x12fc4a141118c5e 0x31da094c27b05aa 0x1b1c330823f0332) (w 0x27b4712877d0d76 0x3f2a0c4c2d505fe 0x319a0c7cb2f1382 0x19744a4805300b6)))) (q (q (q (w 0x109c425405b82ba 0x5e44738a5a8327 0x37dc05f419984de 0x70e03582970916) (w 0x1bbc3368b930991 0x27bc5088a9d05ba 0x55c2be89670a22 0x2620e9c9871a7e)) (q (w 0x13ec4214099800e 0x109c212883483cf 0x89e1fc84dc83e3 0x96e283802f0a19) (w 0x151c3004281825e 0xa7e1d58e10853b 0x3962159c2d517e5 0x365c42a42eb8c66))) (q (q (w 0x122c61e89d4861b 0x1c340b543178872 0x16046b0416b94a6 0xcb62458a448653) (w 0x157c199c4150a15 0x247c5638041011a 0x3f1423a408d9a12 0x396c020800711fa)) (q (w 0x18fc5c7434b88ae 0x135c1aa43598a9a 0xc840498455000e 0x4bc4d28e1c86b7) (w 0x11f41ad8365805a 0xdb661188fc86d3 0xa3c1bcc34b06d2 0x180c46c8547052a))))) (q (q (q (q (w 0xe1623e89d7171e 0x2f521b6c47d06d9 0x1dc21c6c55f099e 0xe341c2863906b2) (w 0xe4e23e855117fa 0x8426b806d15cd 0x23c1c98e1d17c2 0x15442a3836d06d2)) (q (w 0x15441b683690452 0x1a643fb408f8a8e 0xda6430886916da 0x2aa43c28a531de1) (w 0x3be21b4c3691002 0x1e7c3c987a10882 0x270c56f83690f52 0x65470e81ab06ba))) (q (q (w 0x1d44ef802b025e 0x8b4115863906b2 0x17e40b38229002e 0x11f42a8834b070a) (w 0x23c68a8ae90a8e 0x6ac3b888fc8357 0xd6423e808f083a 0x81a047c3850c72)) (q (w 0x3b143f641ab9566 0x294c2988feb0faa 0x81e7dd87850d8e 0x104447e807515be) (w 0x6ac11d8009070e 0x360c1ae863910ae 0x8c5f08d150c2e 0x189c17f87ea8357)))) (q (q (q (w 0x3d44782885686d3 0xcb468a86170356 0x18e41ae8d8317c2 0x12ec68a41ab8046) (w 0x13947698856865b 0x11d423880750727 0x6ae31c847d0356 0xd3c005823701c1)) (q (w 0x19c030802507ee 0x6ac5748d1515ce 0xc6c0d282628357 0x1074629850b14ea) (w 0x274c1b684110eb2 0x334c0d5808b1716 0x15442fc8547011e 0x23e1c2863908fa))) (q (q (w 0xe4a0d2c47d06f1 0x215a1bcc0750c72 0xd5c11b8adf040e 0x2c03684550c2e) (w 0x12403a863908fa 0xf441ae834d004a 0x6941a883791c3a 0xac1128e2e840f)) (q (w 0x136457389250642 0x38741ce8207003e 0xd341c2835906f2 0x24f4302828f034a) (w 0x81e04788e908fa 0x133c5ef812f0641 0x24f447482070abe 0x11f40478605051e))))))))) (q (q (q (q (q (q (q (q (w 0xd464cc8802840f 0xd442208aaf1099 0x215c312878514a6 0x11f41c68ba503fa) (w 0x142a0fec4e50c72 0xd740fe83519f3e 0x244c1bb863911fa 0xe141ac8207034a)) (q (w 0x11f449e8605051e 0x396a0fec08f11d2 0x7f4103c457008a 0x11f4047893d11d2) (w 0xd5e1b2832083fb 0x11d4238812f06b5 0x84022806c86b3 0x2b9c1ac833706aa))) (q (q (w 0x7f4046893d1a2a 0x18e423e8605051e 0x11604788e9070a 0xe0402483551cb5) (w 0xd6e23e8e1d11fa 0x11d41c08355040d 0xd6c20a850b025e 0x11426b84cf08fa)) (q (w 0x24f414781fd011a 0x18e4047860511d2 0x2152022c47d070a 0x1e1435d808d87ba) (w 0x134046408f965e 0x11423e860504ca 0x24c40988856811b 0xd52046c08d0d6e)))) (q (q (q (w 0x396c03683370042 0x139470e88fd0082 0x11c2020c47d011a 0xcdc5a38093025e) (w 0x115c1fa8355000e 0x10623e804108aa 0x13422a84bb031d 0x1de2046c47d011e)) (q (w 0x25741ee408f9d96 0x12ec573804d1d8e 0x23f403a808f1f96 0x1e12046c08d09ca) (w 0x23e4dc82ff0cc6 0x3f9a049c54d1279 0x189c42787850af2 0x2b0c71241318b42))) (q (q (w 0x20dc03f885705fe 0x1b1c464418f8f3a 0xbfc13286270f0a 0x1e7441b895b10ae) (w 0x26843f58605052e 0x81e163861083fb 0x1fa21adc1f115fd 0x28f4406437785fe)) (q (w 0x2ce443a43798f52 0x2db42208f90870b 0xd6c0f88822871b 0x586288816083e3) (w 0x7c21adcbf11421 0x19e21c9cbc1005e 0xd40ba864f0106 0x38045bc83630a26))))) (q (q (q (q (w 0x1c3433f8447035a 0x200413787010d8e 0x209c44788bb0fd6 0x215c41b87b9102a) (w 0x1fac3ad818e86c7 0x63e56b83630e2e 0x20dc3f58a3d1001 0x8ac0c743638f3a)) (q (w 0xec62d0884e831f 0x223c22143b793de 0xeda1e4c827077f 0xbfc42a830d0e36) (w 0xffc44f43b78fd6 0x341ca8399196a 0x1d44878815111e 0x6b4144830b02ea))) (q (q (w 0x1e7413886c70dd6 0x3f342628e250fd6 0xbfc1db831f1002 0x1ee43f5882710aa) (w 0x63c39285cd10ae 0x14441d8430b8a7e 0x21144478427182a 0x32bc24086d5104e)) (q (w 0xc320c7c18f0616 0x12ec017863d0626 0xe5631f8e0e8627 0xc2e25d83130616) (w 0xec21ccc33713b5 0x2154115839b0af2 0xc2c1ca848b08fa 0xcfc098439b8976)))) (q (q (q (w 0x21540fe82ff1a2a 0x14fc1ca87eb10ae 0x16a425d830b0736 0x282451588568263) (w 0x1e7441b885705fe 0x7f60988e810fd6 0x15c42bc8559109d 0x3514511867e8617)) (q (w 0x36ec30684e50ef2 0xb1c18684bb0616 0x215c56b8e2d1002 0x284c186831f1d02) (w 0x24f40fe848b052a 0x284c42a853f0262 0x21520fec131052a 0xc2e09882951426))) (q (q (w 0x12cc78a822f1c99 0xe5618684bb09ca 0x1dcc498877710ad 0xe6c2d086e48737) (w 0x594400830b072a 0xc343f58017063e 0x7f4474847d0902 0xa54740893d1426)) (q (w 0x4c6114853f0262 0x1fac3ce89d91001 0x1b1c0fec83702cb 0xe5660684028617) (w 0xa9a0fbc2c503ed 0x8ac4fc439b8376 0xec609889e31426 0xede3b98931165d)))))) (q (q (q (q (q (w 0xe5611581310729 0x215a1e6c01f09c1 0xe561ca83d18b52 0x210a1e9c557171d) (w 0x31ba1bcc7f706f2 0x11f414b81c300d2 0x4c4145818e87b3 0x144c45941318762)) (q (w 0xb441698c010486 0x5c439586bb0cfe 0x26e452b878518c2 0x9e410d815d05fe) (w 0x11bc0978e4882e3 0xb46272808e831f 0xf7622b83f515cd 0xf8e302854d0c81))) (q (q (w 0x180a1f4c2950761 0x10b45e643e387c6 0xbfc13382b287d7 0xfd62748aa28567) (w 0x13a456543fd885a 0xfc35f44019996 0x31c03c804f184a 0x464337403f885a)) (q (w 0x4d417b84eb00fa 0x139454b4079818a 0x55c5c986ee818b 0xbde20383b28233) (w 0x1ca202c63910ad 0xfdc2e04407899e 0x114a205c45308aa 0x105431b43f787ee)))) (q (q (q (w 0x1c543db441f957e 0x10a65aa87c68847 0x1962215c42d15b5 0x1e12217c4b117a6) (w 0x2464664443197ca 0x1c72d443789d2 0x10fe0b78a0a8877 0x3a1c25b44418a7a)) (q (w 0x377459744619f1a 0x11be3118b49047a 0x9a452e89391289 0x10da249c05902ba) (w 0x16d40184437885a 0x133672785c68997 0x39220c5cec10315 0x63c23844df882a))) (q (q (w 0xd341d6418f88ea 0x48408443ad86ea 0x138e28c8b868243 0x2032275c99b1959) (w 0x21843fb87c511fe 0x1f3a27acb2f09e7 0x257a27bc7cb200e 0xbfc4a944f98aa2)) (q (w 0x1fac1df86fd09f7 0x12ec42284270462 0x215c18f8b4909f2 0x213464b884e89fb) (w 0x211227fc3bf0cbe 0x13e427f8507884e 0x1e74587881489ff 0x1b3446887511362))))) (q (q (q (q (w 0x20dc28b85e70cf6 0x1f4c3f5884d109e 0x16f42dc84ff03e2 0x84417883110062) (w 0x12ec27e80330c6e 0x209c272831f0456 0x18dc2df850289fb 0x16f446e84ff8b7a)) (q (w 0x1e1438083be8a07 0xbfc28383bf8c52 0x12ec27c850310ae 0x143618f882709fa) (w 0x1f4c41b87090f39 0x146618f8857108a 0x1f4c41b88c50f39 0xb8c57b861c8a53))) (q (q (w 0x34741ba8b5709ba 0x123c28c85b309b6 0xa742ff82990a1a 0xc7c11584bb0a8e) (w 0x24fc08d4375904e 0x2a6c106411b930e 0x7c4294420d8ae2 0x13f418f822b0976)) (q (w 0x109c37144dd904e 0x2114426850d902a 0xc7c25d84dd09f2 0x205226ec375104e) (w 0x146642688371486 0x24fc08d820d1459 0x2c3c63585188237 0x13f425d837509ba)))) (q (q (q (w 0x290c426420d904e 0x279a1bac815053a 0xbfc1df420d841a 0x21143f58857084e) (w 0x209c12484f91e12 0xa645878374877f 0x209c3f588370a52 0x83478483bf03e2)) (q (w 0x136c11584bb09fa 0xcd45b0420d863e 0x1be461084a30192 0x52435b878309e2) (w 0x34c44dc80830102 0x99c64f84fb05fe 0x1fac41b8857011e 0x12ec1518b49108a))) (q (q (w 0x136c106863903e2 0x1f4c1188827063e 0x14841d440838456 0x1bf435b867f0892) (w 0x1fac4dc84fb0f0a 0x12ec3ce80590462 0x136c106863910ae 0x209c18f8845084e)) (q (w 0x143c5ac85a486eb 0xa642428c99109a 0x83431c808306ea 0xc7c422842709b6) (w 0x2e243f54375904e 0x19fc3c2862705fe 0x121464c884d0a1e 0x279a1d4c8570532))))))) (q (q (q (q (q (q (w 0x111437e83bf89f6 0xea43ce805910ae 0x2114213837509ca 0x136c10686390106) (w 0x1f4c41384bb063e 0xf7c40b40838456 0x2132106c81b103e 0xea641383758dc6)) (q (w 0x362c016838b0765 0x154475d8b0b000e 0x3442009c48d0026 0xe2e171863f09ae) (w 0x26e21d9c2d51a91 0x18b425643df96b2 0x1de43b986c71262 0x12b661f82548893))) (q (q (w 0x5c1d183a70679 0x231a1d1c299035e 0x31621d3c9bb0d86 0x1902007c66d001e) (w 0x136e30286030a96 0x394226ec00916ed 0x151c474428d851a 0x146620a825a89fb)) (q (w 0x14b631c86371d56 0x150630d8b810c39 0x3c4a2a1c6b30945 0x11c22adc3e511a6) (w 0x16ec57142f785ee 0x89c30e45618b72 0x65c06c42278c3e 0x28ec3a6872b0aba)))) (q (q (q (w 0x10540c745658ae6 0x12042a2837b1122 0x1f1c2748a3c831f 0x1e3c3e887c90f9e) (w 0x1cec17445678fbe 0x135c1f982230106 0x88e31f81070046 0x1e1436382550fd5)) (q (w 0xe3427288570c5a 0x5bc017823500c6 0x9740a8823a80c7 0x16842d6853d00c6) (w 0xe7c2a0802f00ca 0x178c5938421090e 0x9462782e303da 0x18042ff822304ca))) (q (q (w 0x18fc30d861d020e 0x1f1c53987ac80c7 0x20e4274884680cb 0x1e1436684f4820f) (w 0x2d240f8867f0bce 0x1a3c32f83c882a3 0x64c41941ed95be 0x64c2838ed68327)) (q (w 0x2b7c0a8848103da 0xf920a8c4bb0262 0x7b656f85e70d9a 0x2c0f6839901d1) (w 0x123c1ea822d045e 0x188c124841f0726 0x8ac39d872d02a2 0x1cfc2c585950516))))) (q (q (q (q (w 0x1804031859715d2 0x34ba074c63f0bfe 0x5465598b77041e 0x2ec6e0891b1769) (w 0x2d24282813305e2 0x6441ae85a91c86 0x2b40f88151046e 0x17fc30084851766)) (q (w 0x205459688268177 0xa6a0a8c84f108a 0x1cfc2c584bb0176 0x40407d859715d2) (w 0x18fc3008063130a 0x7e440040bb81d2 0x15c442787d30f72 0x8c407481ed8b16))) (q (q (w 0x26ea05dc0630176 0x7c442687b91816 0x15c40a884810fa6 0x17fc2cb8ae90e7e) (w 0x162c56f80e90c7e 0x31ca05dc0bb00c6 0x2b7c0fcc5e70d82 0x188c12483930b52)) (q (w 0x20c0748bc5041f 0x162c2cb8ae90176 0x11bc1bc422380c6 0x8ee0f88b490ace) (w 0x209c44785110e09 0x120412ec845109e 0x20c14782230476 0x17fc07480bb178a)))) (q (q (q (w 0x162c25d863f0c02 0x18c2cb8ae90e7e 0x11645598cee8177 0x162c1078e1301d3) (w 0x3494031861f15a6 0x2f1405d8e0f1a22 0x2b4c074420f8c7e 0x187c6888d251c1e)) (q (w 0x88e031863f0176 0x14443d089eb1055 0x11ac29e42e9972e 0x95403a816f0266) (w 0xba435b88a504ae 0x2b7c2d585ad0062 0x88c24787eb03f2 0x383c07f80f9057e))) (q (q (w 0x17fc3008265178a 0x83c1c683190b16 0x2ec30f8d111a4a 0x3fe03189850c7e) (w 0x5864528161148d 0x1fac0b086b718e5 0x383c07f8481090e 0x18041328bc50bfe)) (q (w 0x3494107838d0b16 0x18c31f80bb1a22 0x12cc2068a1a81ff 0x18a40c94161896e) (w 0x165407c81611bba 0x83c1c680ff0b16 0x261430f8d25178a 0x2ec6888e0f00c6)))))) (q (q (q (q (q (w 0x125c42241f98c7e 0x8ec4c181f904ba 0x383c07c859502c2 0x3494107858b178a) (w 0x18fc05d861f1a22 0x3e607f8063130a 0x344407c89d701d1 0x2ec30f8ad31c1e)) (q (w 0x3a631f8d2500c6 0x2ec7078d1103d9 0x18e31f80e900c6 0x2ee3e884270f99) (w 0x1f443cd84931049 0x211a074c8130f6e 0x1e6c3ff87e918e2 0x12b207cc84b0f6e))) (q (q (w 0x109c56f838d1bda 0x3fe09880f90fd6 0x1f1c3d689750fed 0x18fc1c589e082c3) (w 0x28f45aa879e83db 0xe8421681d90fa6 0x766400875b05e6 0x342c3f3842b0fc5)) (q (w 0x76656f829b03b2 0x1e6c3f48331108d 0x76442488350f6e 0x17a40f6889b0b46) (w 0x152c29f854d0c7e 0x3a43f441d980c6 0x152c0ec848e81d3 0xa6c31f860300c6)))) (q (q (q (w 0xa0ecc0630a9a 0x18c29f863f19fa 0x20a45aa87cc83f3 0x205a107c7fb0f66) (w 0x1f2c3fc87b116aa 0x1ed45aa88388447 0x213211dc7fd0f9e 0x88c0f8823b1922)) (q (w 0x14fc0fc81f10a96 0x150212ec0630a9a 0x3b542b8805b07ae 0x1f543dd8ba902b2) (w 0x7e429f854d0c7e 0x1ed202dc063068e 0x16c4f884f70336 0x26dc46586c11f86))) (q (q (w 0x370c37e87030e0e 0x7c429f854d068e 0x12ec031854b03f2 0x16e31f825d1a22) (w 0x46c02986a3001d 0x5740ac84f10486 0x66c287896d0692 0x1ec43f1881704d2)) (q (w 0x153402d87cb1022 0x7c40ec809b0a7e 0x12ec031854b03f2 0x3e31f825d1a22) (w 0x5e41b388ef0e1d 0x1ecc41487e50d2e 0x7c40078823101e 0x14fc0fc854b0a9a))))) (q (q (q (q (w 0x143c33d400f80c6 0x108c3ff405b91a2 0x1ae402d842d0fa2 0x10b4648405b8e6a) (w 0xd9c28785350f6e 0x7e400781ed00b6 0x2d5202dc0630a9a 0x1f843f4811b885a)) (q (w 0x153402d87c70f5a 0x3c0f6806303f2 0x15bc25d8e4680b7 0x2b7c0db8d5b0b16) (w 0x1b3c36f8a47054e 0x3f7421682c10d6e 0x1f5440188470bfa 0x7e42a6863f00b6))) (q (q (w 0x3c0f680630a7e 0x1ed4444883880b7 0x16c3fe87cf0fce 0x7b4031853f0a9a) (w 0x10b4650405b801e 0x2044409881711b6 0x153400781ed00b6 0x7e4031854b0a7e)) (q (w 0x1ae451b861c801f 0x31dc1d386c50ae2 0x574134817905fe 0x1ec43f188171042) (w 0xe44491405b8f96 0x5e429a815d033a 0x1a9436289870a1e 0x1ee40acc6c911a2)))) (q (q (q (w 0x26ea0cdc0630a9a 0x66c3d6806514de 0x3c124805b1b5a 0x18c2a6853f0a96) (w 0x1b1435c89870c7e 0x7b43d940658fa6 0x2e641ef87af084e 0x7e4031854d0f6e)) (q (w 0x66e12482ff118e 0x13cc0f68db71fd9 0x3c124854b0336 0x18c2a68dad0a7e) (w 0x12ec577882e8337 0x143c31f8d1103da 0x1eb40ae81f90fd2 0x1f820dbc0630a9a))) (q (q (w 0x66c3fb81b702c2 0x153429f854b00b6 0x1f4c287863f00c6 0x3e007824900ca) (w 0x200a02dcb6900c5 0x3c02d406592ea 0x5866a78832801f 0x1e6c3f488e3108d)) (q (w 0x179421688130f6e 0x56470a87ce8337 0x1ed441c87fd11fe 0x115a0dbc8110fce) (w 0x11d41ac812f0642 0x38540d241d988e2 0x7b40fc819b036e 0x18c2a5853f0a9a)))))))) (q (q (q (q (q (q (w 0x135c5f0419b8c7e 0x11c4053845508ae 0x180c00784e511fa 0x122c031863f14d2) (w 0x1174134897084bb 0x1edc3e887e9108e 0x6dc64d842d001e 0x18fc0cd848b04ba)) (q (w 0x152c2a680190a7e 0x66e0f681f900c6 0x7e441b842d1089 0x180c12f836c85d3) (w 0x2dcc4c7825f8696 0x18fc031853f0a96 0x66e0cd82e908fa 0xba63cb84270f35))) (q (q (w 0xd663db84270f65 0xde64098427101d 0xe2e42384271051 0x29721c8c19b104d) (w 0x5741c889051272 0x15341ac85e504fe 0xba4031854b06f2 0x66c31f81f116e2)) (q (w 0x8a405d42e983f2 0xba60fc819b05d2 0x1534074822b01f1 0x66c0f882490a7e) (w 0xba4031854b03f2 0x31da074c391084e 0x29a405d826f02b2 0x109c3f4817901d2)))) (q (q (q (w 0xde41c582e90722 0x7c4124819306b2 0x14fc2a6863f0336 0x2ee0fc80630a96) (w 0x5e40ac8c771fd9 0x15341a387b91daa 0x16c3f587d300c6 0x1f5403287ba80b7)) (q (w 0x153411d84e91922 0x196031853f0176 0xd1c2218f810df9 0x1946888b490976) (w 0x19605d81f90c7e 0x248c3938b491a69 0x211c3e8834702ba 0x215a074c8350f6e))) (q (q (w 0x14fc2a680e900ca 0x19605d81f900c6 0x344432f84bb1471 0x2d5449187930e5e) (w 0x1f4c1a3871d02ba 0x18fc02d806516e2 0x18c2a687b90176 0x1eec38e879e81d3)) (q (w 0x1c743cd40f98faa 0x3e407487b70fa2 0x7e4031853f0a9a 0x16c0328b710176) (w 0xfd441b405b8c7e 0x29a405d8857109a 0x18c29f863f00b6 0x2adc25d83a880cb))))) (q (q (q (q (w 0x2ec2a6875b01fe 0x19431f80630a7e 0x16c11581f90872 0x7e4422805b0452) (w 0x16e031854b102a 0x196031854b1029 0xdd2074c2f30959 0x2ec031853f0626)) (q (w 0x3e6032805b0872 0x8ec35b8adb0bf9 0x15342d18adf148e 0x92405d80630a7e) (w 0x187455a854081ff 0x16c07c80fe82b3 0x139461540f980ca 0x3e41158231001e))) (q (q (w 0x1d4a02dc05b00c6 0x64e0bc80f9801a 0x9a40c98b550f25 0x64e28780bb02ba) (w 0x64c3c788e30f9d 0x152c29f81a50a1e 0x30fc12c419380c6 0x1f2c3ca807f04d2)) (q (w 0x2ec0bc81931022 0x14fc2a581a50a1e 0x28043c6419380c6 0x15340c987b10f6a) (w 0x152c0d2850f0176 0x1f820c9c0630a7e 0x15340c987ad0852 0x3e20c9c0bb00c6)))) (q (q (q (w 0x40244de80f984fe 0x203c3d987970f9a 0x152c2a6850f0326 0x64e02d80bb00c6) (w 0x41c07fc0ff10c1 0x205c41481a5001e 0x18c2a5853f0326 0x3e20c9c05b03f2)) (q (w 0x1f3480489bd0a1e 0x203c3d988290f2e 0x14fc2a6819303da 0x16c05d80630a96) (w 0x208c124816081f3 0x143c13a88e3095a 0x1ecc3f28797137a 0x18c2a5854d101e))) (q (q (w 0x3e4115805b0176 0x64e31f8e1482c3 0x3e431f8e1502c1 0x58470a882882c3) (w 0x18c29f863f01f2 0x41c00740f980b6 0x152c2a680191936 0x14fc41480f903f2)) (q (w 0x3e2007c05b00c6 0x3c07f416184ba 0x153400c81611936 0x7b42a5881701f2) (w 0x16c031853f1052 0x3fe02d8826801f 0x153429f81ed07c9 0x1cf436680ff00c6)))))) (q (w 0x3c31f81b7154e 0x152c0b0853f03da 0x88c07f80630a9a 0x3fc0f681611936) (w 0x153400c853f01f2 0x3e05d80630a96 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136904634491092),(7,139104932995254),(8,8670969634170376511647),(9,338961118958612368342891422933650494398614),(13,1049465171914481850),(14,4575211414528438140956),(20,222656339492894),(23,2089179),(25,1153061707239088311),(31,225331383500390860229234073619),(32,42208039760631554081065966294187450520),(34,1139547609352544425),(35,107602294052947599299362901),(45,139104932995157),(46,14314907603774008893458),(49,139104932995304),(50,139104932995144),(55,71636677060415880300822680),(57,1144051209248342203),(60,3357699267021869670425),(65,1121517817478733993),(66,1121514518205628585),(67,202321414725740),(70,41875732719594758318022031991282573368),(71,572008833413980182),(73,1121528812863398057),(74,534854781365651207139991150728),(76,963877534856102039),(80,1121516718034165913),(81,10330559518033947336712),(84,6862999512078934048850),(87,544967994263396374),(88,12618608891993601409118),(89,77380587588830132409155764),(90,1396215952123084838),(91,1053964373293850778),(92,8634076146023225876639),(93,139104932995155),(98,8227711781517988085830),(103,1153058409308135593),(105,1794174),(108,1603410122285318257),(112,9335115471769130451124),(116,3615931166055868063782),(117,1441185969377509405),(118,6491123774565774360724352868352029),(119,16644825307),(122,12483567771),(131,8486484176281428344927),(133,3813849393540736320832597277624252257821507612),(134,6369414459848786694576364610297875),(135,1396146674501689375),(136,9482774959763290800278),(137,11585118262331840045098),(140,15386372540408009236517),(141,3800439154582974013481),(142,130869688371029469389119510),(143,114859538418587583384109115),(144,66497856770734982150938772),(148,4612095893827939115033),(150,8634040096882086789179),(152,76775977109572177968406696),(156,1297054836503805975),(160,563012082741248070),(161,8486488679886760657016),(165,1342132618984276011),(166,12080996517),(167,8634067138825112166554),(168,1053962173800841324),(169,1080992564704550952),(172,77380587570806937269780660),(175,1603343596663513133),(177,127008023044279),(178,1396218151281295447),(180,15385584476995954655291),(181,15532622428658716827673),(184,314470925601261440007953358889),(185,125736255201705019729969207),(189,59485042142223985992118412634090602514),(194,14462706750640181534754),(196,38388006873144859419910185),(197,5152326321277102047360940086935698),(199,136904701567177),(200,8560329690579020873890),(201,1139547611097374901),(204,3800470662187441266724),(206,1333094629511577608),(207,10920981429183024775176),(208,10920801280799883427865),(212,1053959974777585756),(213,349852315080988379293570289278664310161561),(214,1396218151280508966),(225,9187437914944326279304),(226,139654084739231),(227,17114685542),(229,129758144315567),(231,8707921659766498492578),(233,1878069771271569461),(234,37783101309059610884784201),(235,1342130966160039973),(236,626462949805720937454579925144),(237,11807303349947962138669),(238,11216124833512066236456),(242,196819494035503),(243,9372081028507381710934),(244,70730351788226114873450643),(246,1139547611097374907),(248,119861130461267),(251,216059135631419),(252,139104932995291),(253,1914091971288031279),(254,1396233544712765592),(255,9445872506752915439803),(256,777516413555760094552778883098),(257,196826943512649),(258,15495544271484353855526),(259,1711436585126035515),(260,574473698252265855907775398024),(262,9298240003517442941000),(263,69521056885096928407879762),(265,1121513418693976233),(270,140203504689339),(275,9445872496306011209884),(285,69521130672073223246102610),(295,12483739711),(301,122609909481630),(303,42540346754626325197450833602754805912),(304,74961518347386872703516853),(310,11437526295343385714710),(315,1612347497383387183),(320,122609909481623),(321,1040451924338966723),(323,25233924137),(324,1396218151280508950),(326,7010586999661312336025),(334,1153058409308160169),(335,9445872497955345768629),(336,22971509232241996432949276),(338,136351657132089),(341,1135007170179334207),(345,572025875844210708),(348,202317723689005),(356,11363613216609780801565),(358,1121523314097316009),(359,594281945629602453775893217340),(360,1004372539583406102),(363,25502392365),(365,208915598319661),(369,139101912670395),(371,76775645045663053291045066),(373,636378257441902125869734109334),(374,108210667235641126965149743),(375,1135011022027194517),(379,72544109439023682216837256),(386,1765453939111059511),(387,66527366152230),(389,1896133103350890648),(390,138553096568925),(391,118210990497979),(395,76775977001475885534470167),(396,139650796044470),(397,1121514519010992287),(399,136903896236219),(400,819742003801809045),(404,213312839983132),(406,1121514519011033181),(408,3800421132487614603289),(409,139652943790238),(418,819738698890780713),(421,5050889509017264529007674656194712),(424,9372026979813825396942),(425,995405482033348757),(427,41376886855392946000521438505370574997),(428,981901278274281512),(429,170982447603772),(431,1540278906216013846),(433,7896044233144138448978),(434,616563660731806546457431105687),(436,25637077119),(438,75264118741675603815604374),(440,25570558046),(443,981884782848458815),(447,572025878461775932),(450,1144052859521712237),(453,1035947775290556499),(454,139650460467263),(457,117661972283475),(458,1121528813870030973),(459,812122518572179546708199587848),(461,11585037197538614534191),(465,41376927425160588730478380039221330084),(466,572025879401300030),(469,15906611389),(470,70126220906305177406480579),(471,833265997897203861),(472,1121528813870055605),(473,93091900179181632049414169),(475,1715973724824395870),(479,27717492863),(480,8855491115353214615638),(483,1878214906202480674),(486,1135028616763637933),(488,16175128702),(489,633900564601858812921152864424),(492,9187446939737377677448),(494,9187451444438664585364),(495,572011035054719031),(497,9372081033454244266153),(498,1396242340805787816),(500,1121528813870031017),(501,4169446095852105277481),(504,9372081028507381432372),(507,1067474072463122637),(510,572013783632502857),(512,69825095983126),(513,208919692550236),(514,141304224751742),(515,9372085537054207467707),(516,4685959442312431484990),(517,8744747601617900372123),(526,1139531116745236676),(528,77380144848956864285180080),(529,11364176226488867577909),(533,463924643796541513),(535,5152306513329336340669003711398034),(536,25703538770),(539,572007186294161470),(541,7969952814328383439000),(543,752170960920444983),(544,70126220825193095314735159),(548,943387084621031516071843840062),(549,508965585724809257),(559,115153652698023243884576793),(560,990912328101986453),(563,9445872513348911431893),(566,1121528812796190873),(571,999919528095088794),(591,309517654766519300482801557564),(599,626470204061659947021175603355),(602,563000534647611412),(611,1711436583582212125),(612,3431499767861028945948),(613,129208119836830),(614,76775645036654204835709094),(617,45942649525101666886934581),(618,107603769792480643291897941),(621,9372081033454244405432),(622,8560329699376321839267),(623,1044962122109862046),(625,229255087349827),(629,1715940183612497940),(632,1387155418232823837),(636,1153058408234557609),(637,27717001271),(638,1121523315238051993),(639,1153061707843297470),(641,1153061707843297467),(642,139652943790294),(644,77380587498749892517912723),(646,900776556497690709),(652,14967029918),(653,229255355785283),(654,1121524415018467525),(660,529892744084259003325603266615),(662,631425893781194106770076385470),(667,72846340749793457857699976),(668,66527702081604),(673,14130629349410131820618),(679,9335133493865227976861),(682,128656552321218),(684,1062978719441445059),(685,1053968769125630120),(687,1139531116745236628),(688,1153061708111732919),(690,98963630678057),(706,1121528813870317752),(710,132507057873052),(722,25637666910),(737,1035896640953155644),(741,69825565704251),(746,1657386790648651824),(755,28991832146),(761,9187528014428355788997),(766,11364230279586041364582),(771,9445854494552153727129),(803,213859441066002),(804,563016481123008565),(805,216058464321554),(806,26374594578),(807,218257487577106),(809,222655534088210),(810,220457182003228),(811,563012083076522025),(815,3514709),(816,3547457),(818,1153060608600137909),(819,67103500542409780936261790),(820,213310356422684),(822,217708402933788),(824,222656205258780),(826,213860246470686),(827,7748766872050261587590893558546460),(828,217708537167902),(829,28454961234),(830,1396215944002863142),(831,28253634642),(833,14646948997100780822546),(840,3514711),(842,594281345077744705445953872008),(845,1711470125062791276),(848,2548009),(850,3481897),(851,67103352950425747769720981),(852,3186987),(853,3219755),(857,3137883),(860,3416373),(861,3449141),(864,3547445),(867,3449143),(870,3547447),(871,3383611),(872,3416379),(873,3547451),(875,4169428064409286533161),(878,3984938119419493163028),(881,463921344858964041),(882,208922914275453),(883,3252551),(887,27985199186),(890,3318097),(892,3416411),(895,544982289659494420),(896,3449173),(902,3449175),(904,11806425146921314607145),(906,169328750534697),(907,1121523314298626201),(909,25569517630),(912,4612194957624632320041),(914,1121523864993964185),(917,3449189),(921,197369921372201),(923,24093122622),(925,1153058409979224233),(927,139103053766828),(928,3416427),(930,3481963),(931,4612172440176251281428),(935,3481969),(938,1396148323836420134),(940,118761551593629),(941,100066833662009),(942,1135039063399309484),(943,117111478853819),(949,4464526443738177142804),(951,990909029164687507),(954,6715425559489928724500),(955,1720444882952609847),(959,572019282264178729),(960,195728774103108),(968,819754098428944437),(972,229263879749714),(1046,8560329692229160845480),(1073,16108044397),(1084,972894630655205529),(1085,1044962120432017577),(1086,972895730301067417),(1087,574474001590633507423142617234),(1088,66527634800696),(1089,6641390875868662267924),(1090,7379260641565823639634),(1091,215509513912350),(1095,14228717637),(1096,1121523315708190921),(1097,208915598770229),(1098,208915598811189),(1099,210015244214327),(1101,139650460450984),(1102,139104127639708),(1106,3383607),(1108,1725000717771448427),(1110,2804202360970796040210),(1111,210472778704296257388619669522),(1112,1062978719374139562),(1115,1139541013624758459),(1118,1878051627853299732),(1119,26297272802366881110859801),(1123,11437445230550160171049),(1126,486442641933377609),(1128,3481959),(1129,2941239),(1130,98966247743509),(1131,31133049939862585220587543),(1132,1153058408100077721),(1134,140201558532283),(1135,3431499767861029085228),(1136,1044962120767660190),(1138,1711436584052023349),(1141,3383659),(1146,199019188805674),(1150,1121518367436087446),(1151,1396172513293557801),(1152,9298217480572712231082),(1153,1121528811856789657),(1158,11363757331797856657444),(1159,1121523315238314134),(1160,544968544019193876),(1161,968391031363518614),(1162,1540287703517159503),(1163,4685981960859116068919),(1168,62129588289604),(1171,1612345298024783945),(1173,544997684567212088),(1174,83568722632727),(1176,3383679),(1177,4686017981958144327735),(1178,8855491097761028571190),(1179,69827109044280),(1181,463908148974362665),(1183,3416405),(1184,12581008259530182959129),(1187,3984960641266122113097),(1189,25703686200),(1190,207273646833789),(1192,1058467972921188506),(1194,544968543952085028),(1196,92367500042293),(1197,1148554810352271576),(1200,3137833),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1204,3121529),(1205,563016480049299512),(1206,20737441874),(1207,208915598639163),(1209,572019282331549737),(1211,8670969634171584471212),(1213,1603350194404778020),(1214,1121515067961417897),(1215,68727597834293),(1216,3449209),(1219,3416421),(1220,1144036913717919918),(1221,1139539913106489500),(1223,1153058408301519029),(1225,118761551306910),(1227,196819494158374),(1228,24025817158),(1231,3137893),(1235,11585118262331840045082),(1236,69825565704247),(1238,208915598811195),(1239,1121526613773295805),(1241,14020579437296499900508),(1242,10920981438528873594905),(1243,3383639),(1244,210015244501047),(1246,7822239234750920949799),(1247,68727060471849),(1250,1153058408301502617),(1251,210019204644991),(1252,544986138151632964),(1256,563009331009085466),(1259,1153058408100339881),(1260,1396163717200535577),(1262,70126220762173494508462216),(1263,100066162573463),(1265,1148554810352263352),(1268,1603350193397997645),(1270,208915598639157),(1272,12618036868861838114889),(1273,13134644792563941941321),(1274,25569280082),(1277,1387175209643450404),(1278,1441184320042999840),(1284,20871897150),(1285,571991241295061030),(1286,69822746910758),(1287,77380587629354282248241298),(1288,208915598762044),(1291,1396148323836420118),(1292,4686035991408851460121),(1295,1603340847549096009),(1296,27985068067),(1297,1917027),(1299,1148554810352017561),(1303,1153058409375244457),(1304,16107151469),(1305,1531274456680013892),(1306,140754467790941),(1309,202317723697193),(1312,9372026982010365313192),(1313,3800452668132514504777),(1315,27716763730),(1317,1414164371814653978),(1318,196819494035491),(1319,208924122628188),(1320,31132976130364993777868841),(1321,3449191),(1323,572008833481105446),(1324,463924643192299561),(1327,1121523864994128056),(1328,1153058409375260853),(1329,229256563843149),(1330,1697925783156621341),(1332,1153058408234393753),(1333,17114685598),(1336,196819762864198),(1338,9187446923243293974664),(1339,563016481123303480),(1340,25569517662),(1341,572025879401316444),(1342,75263639117307093741633704),(1343,3800470677032324751401),(1345,1715904447135522852),(1346,4612100382582213353513),(1347,3121511),(1348,563016481458847800),(1349,1062978718233239739),(1350,139650191917159),(1351,8707921670763829551291),(1353,1711436585461702748),(1354,1855516035516899364),(1358,195719647174733),(1359,4685896380921659449369),(1360,572013783364026447),(1363,196819494297673),(1364,25636626491),(1366,196819493969961),(1369,107214867447988),(1370,112712626946228),(1371,1153060608600146101),(1372,69822948220954),(1373,69823657405494696363671704),(1375,113812272791734),(1384,441404446367957062),(1386,128656686538949),(1387,14363033683),(1389,463924643528065097),(1390,990912328102289565),(1391,15705358435),(1392,9445881501855595847854),(1394,445709495870810598862284611638),(1395,1121517267924459668),(1396,139103053717676),(1397,140201558532279),(1401,9445872513348911407290),(1402,140202699579566),(1403,131957302050973),(1404,846820508001854151458145681490),(1405,563012083009421360),(1408,1058459725174702275),(1410,999917878962102453),(1411,8670825501939333439642),(1412,4686036004055584063548),(1413,9187383865151929393302),(1417,3121495),(1418,39881505357655105891806739929842303029),(1419,1711436585461702716),(1421,1540300897656692806),(1422,990909029164490907),(1423,959373385405841557),(1424,1896048432230342692),(1430,486447589735702601),(1431,1720477324451766366),(1432,1482806),(1433,62129588174889),(1434,121510263587013),(1437,210015244501051),(1438,196819762864166),(1440,1482810),(1444,139652608213087),(1448,27985240146),(1449,1531274456545771597),(1450,463915845555757097),(1453,4685914399168258334775),(1454,228706942173243),(1455,1153058409375260825),(1458,66527030820917),(1459,1153058407294886041),(1461,1153058409308414153),(1463,27505866598602031528951835),(1464,1153058408234410137),(1465,1153058408100192409),(1467,8560329699376322068646),(1468,11437553315291949621270),(1470,11806425148020826218537),(1471,21542985787),(1473,1612347497383387177),(1474,4169243416274607185961),(1477,999917329071923353),(1479,1153058409375523029),(1481,218259165700130),(1482,1121514519010205719),(1484,139650057699387),(1485,213860716535842),(1487,15385025956970251067428),(1488,1884259),(1489,1531273906789957709),(1490,128657827389637),(1491,1153060608599883932),(1493,1396163716932083743),(1499,1603340846676647972),(1502,1053912138705846327),(1503,1589431),(1507,8560329690579893403816),(1508,1540282755445858323),(1509,1153058408100200601),(1511,14020939695025891532845),(1512,98966449619093),(1513,120960977551519),(1516,15772475550),(1517,210018935758907),(1521,1139540462862434485),(1523,11806488226453155913769),(1524,229254751805527),(1525,7969822189045649948808),(1526,115158154280077014451290167),(1530,990910129817362633),(1532,208919289897068),(1534,13624737989),(1535,208922913775708),(1537,1053955576194228371),(1538,229255355883602),(1539,1603343596932210761),(1543,572019282264440900),(1545,11806425148020893351983),(1548,11364230276286700634171),(1549,209464549277776),(1550,83418980863148113956872210),(1551,139650124808295),(1555,9187518980837935972488),(1558,100065961246871),(1560,986394981894971547),(1561,1612347497383321641),(1563,1342104577746755623),(1564,529889116310761553898064273463),(1570,14316384837781590286364),(1571,990912328102273181),(1572,8634062631925674623125),(1575,139101912670389),(1578,120960977592474),(1581,1053912139376869417),(1582,1121515067961442473),(1583,7969822187946138304648),(1584,2287666511907509370916),(1585,231461560680546),(1586,1387177408465379348),(1588,1153058408301404313),(1589,1153058408234295449),(1590,26106159122),(1593,1387225245946380440),(1594,1004406083547381919),(1595,1396185707231764518),(1596,169328549208109),(1598,202317723697199),(1600,1531274456948449300),(1605,1950089428668301334),(1607,534855081420124563631984009269),(1609,1139531116543770772),(1610,534854176828949930925920272520),(1612,1121523315305283753),(1613,75263528436841002149552264),(1616,20871700562),(1617,14130777986337360748585),(1618,139650796011678),(1619,1612345298024915023),(1620,65289927061787335118192776),(1624,1711436583985127484),(1625,12617996332616766644249),(1627,1441184869865873447),(1628,11363464596172608692259),(1630,4612172441276031369264),(1631,563012083076472873),(1633,210015244001311),(1635,1148557009375445182),(1636,1720444882751512638),(1638,195717969240100),(1639,199019188805706),(1640,139653413257384),(1641,9335020892327054221465),(1643,1387139475112747028),(1648,210015244501023),(1652,8120975442),(1653,103366958029716177233043481),(1654,8121049170),(1655,130305551278274),(1658,995399983804268701),(1659,4169315483214023999516),(1660,1603413424444440776),(1663,851279295821291666),(1664,1396149973036736550),(1665,544997684500004920),(1666,11363685296194319745077),(1667,130304208838818),(1670,1603350193397932105),(1673,1387192253818568757),(1674,1121517267924459716),(1676,1121523315305259177),(1678,1589435),(1679,1950092727538876464),(1681,1153058409375260841),(1682,1153058409979240617),(1683,136902687924377),(1686,534854781291855223646099546248),(1689,29621892683356498305671193),(1693,3800470670434516787241),(1695,195721459228708),(1696,846820507485345285507434299446),(1697,66528037658660),(1698,1058467972988494019),(1702,68726724927529),(1704,1121523865061089433),(1706,124825206819896662081945628),(1708,10182981076687983411221),(1710,210023767326779),(1711,69825901027369),(1713,9187564043225441697945),(1714,878300893853974677),(1716,1720571878760570927),(1717,23019143250),(1718,195720317820963),(1720,1396185707164639270),(1721,1711436585125765173),(1722,11806479219253901189161),(1723,11363577188362450542617),(1724,4612172439626495467540),(1726,4685936899572464279593),(1727,1387141674270367780),(1728,878301993499820183),(1729,126457461932231),(1731,98966247514167),(1732,1080992568866095295),(1734,58830784970822),(1738,8560118005452542083121),(1739,119860995530845),(1740,27717001275),(1741,195720318345284),(1745,1711499812279394396),(1752,563009333626634322),(1753,1396148323769294870),(1755,1144030867007455301),(1756,572025878461775931),(1757,572025879401316411),(1758,1153061707239243959),(1759,572025879334207580),(1762,69827377856571),(1763,1630362445917511722),(1766,102263105233004),(1767,229256563925051),(1768,8670969634721742938274),(1769,999917329072120009),(1770,837768495126519860),(1773,986405430141468826),(1774,1724995217999167640),(1775,4169450606049540628521),(1776,1499188),(1780,1053934680305180734),(1782,126456052383783),(1783,1144046258962169919),(1789,121510733455532),(1790,16175161502),(1794,1148557009375371451),(1795,963870384338944063),(1796,626468994619286449688080244892),(1797,25703686197),(1798,1153058407294886057),(1801,1148554810352115913),(1804,1121523865061089449),(1805,1121513418693992617),(1806,1121518367436087494),(1808,77380440014875341092094105),(1809,1042376646128248075046332334135),(1810,28186763326),(1813,13020602514),(1814,1589429),(1815,1044931881915932808),(1816,1148536115768443030),(1819,72544109294885952004866184),(1820,17114734750),(1821,995412076083191954),(1823,139654890127590),(1824,132506654982302),(1825,16175128734),(1829,1148544913002389655),(1830,1040449724778561682),(1831,127558852665510),(1835,1040442027928903849),(1837,7969952814327376576658),(1842,1058467972988494005),(1844,196270409736233),(1845,62129588052009),(1846,563012083009364009),(1847,1878051627853299780),(1848,1148557009375371445),(1849,968391031027835033),(1850,8523395679932774727833),(1851,6936804533563641110676),(1853,990910129817165977),(1855,1053963273782206618),(1856,1148554810351853737),(1862,130306356609221),(1863,1121523864993988761),(1864,1630362445917511754),(1866,69825565704254),(1871,8855491124148501790788),(1881,9372080998817211940988),(1882,1049460773398061253),(1884,1080981572541087827),(1885,534854176828936405283429826696),(1891,1396215952123617302),(1894,8117553799512148492474),(1898,98967321255991),(1899,8486457137094229745748),(1900,126455917600820),(1901,1724937488067649577),(1903,138554573144173),(1904,1148531167496462510),(1907,9372081033455855141048),(1913,8634112146777865797687),(1917,1531956),(1920,963883583378350277),(1925,111613651992722),(1929,1612417324895617192),(1932,8191345281054807646370),(1943,122610245099694),(1946,140203504689335),(1960,1062978718233223341),(1977,999919527222878402),(1980,990912328102264988),(1982,1062978718233223323),(1990,990912328102264981),(1995,12483289151),(2003,117111008960661),(2008,1612415123858407511),(2011,1144013269855313977),(2012,990910679572783257),(2013,25637109887),(2015,106663500800151),(2021,1711470125062791260),(2023,68727060529193),(2025,108205576281092440229429300),(2032,1711436585461702709),(2037,1035927978377003071),(2044,1053942376886517823),(2047,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441063 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c2a681931731 0x331c56f80c481f3 0x38e41b383150b46 0x64c11d800f01f2) (w 0x153429f80bb00ca 0x8540c240c580c6 0x6740d085150c9a 0xb0435285e7007e)) (q (w 0x57413f86bd0d82 0x1e7c60c87d5001a 0x153411d80c50f76 0x94c05d80630a7e) (w 0x64c31f800f16e6 0x2d543e8403f80ca 0x64c01f87b7108e 0x7e4031853f0a9a))) (q (q (w 0x200402d88270176 0x1960f68826807f 0x19201fc05b007e 0x2e643d7406580b6) (w 0x83c23e825e818b 0x18c2a5853f0a9a 0xfc5b8805b0176 0x18e032863f001e)) (q (w 0x18c4c7847d104d 0x3c02d863f007e 0x8bc7268190801f 0x18e4281403f8452) (w 0x18e20284f880b7 0x1966c387910f8d 0x28c26088bd0d11 0x37547e787aa8147)))) (q (q (q (w 0x13ac4f640bb8fb2 0x9e40c440f99b2e 0xbfc218862681ff 0x61617f8d7c82c3) (w 0x3b820c4c7ab0fbe 0x64e31b85bd0b7e 0x283a0cdc2990539 0x187c24582e30a12)) (q (w 0xbc203831f08ce 0x62c19d8460833b 0x62e005802f1926 0x6864b9808f0f59) (w 0x1d40d085650f55 0x17e42a38019017a 0xcdc118857109be 0x2c272834d1c12))) (q (q (w 0x35c06982371e32 0x4ec2af822b17a2 0x39fc06880d5033a 0x3ad206bc4cf08a6) (w 0x3a3c0d587ad05a2 0x1f4c1188d2d008a 0x354068813b01ae 0x29c03a819d01a6)) (q (w 0x114c73f8bd1014a 0x39ac2af822b099e 0x189a052c22b0fa6 0x3a7c17f8d9b133e) (w 0x303a0cec573126a 0x6865fe84b109ca 0x294118819d1616 0x3545e8813b01ae))))) (q (q (q (q (w 0x157c19f8e7f01a2 0x133c115800f08a6 0xcfc0d040a581a6 0x29424380d3099e) (w 0x1b467f854e81a3 0x344649823901af 0x133c00780a50916 0x213c00788510456)) (q (w 0x2f4c25784b0814b 0x133c73f800f17fa 0x294624855f090e 0x4ee62a8c0281a3) (w 0x3e345e880d7156a 0x324c007824d099e 0x34420e848b014a 0x8a40c5855a833b))) (q (q (w 0x7bc0da876f045a 0xfbc2ce81f30bf6 0x6743108c931f1a 0x29457985f7099e) (w 0x1074243848b002e 0x35a0c5c00f01a2 0x3c0c58bd10276 0x18841f7841d0916)) (q (w 0x3446498f8d033a 0x2382052c4cf014a 0x103c2e385550056 0xbc0398a4081a3) (w 0x1bc06bc00f014a 0x2bdc0fa861f0bf2 0xfbc06885470b3a 0x3c0528003005e)))) (q (q (q (w 0x2f8c1e18e2a80df 0x294001854701ae 0x38b455a40d780de 0xf0c037862100e6) (w 0x29400180d701a2 0x3de2037c00f005e 0x1bc052802f00e6 0x2bdc56e862081af)) (q (w 0x1be007806f01ae 0x155406bc3ef01c1 0x294039806f000e 0xa3c64c40e1805e) (w 0x38402584b68277 0x1dfc3d8404b80de 0xe346f440e19032 0x12a0c5c85110ae))) (q (q (w 0x2902025c06f045e 0xbc03987171a4e 0x1be00780a50006 0x21bc1c98db71241) (w 0x144474a419d90d2 0x69642781a1871a 0x1bc0178073033a 0x6ae00780a50096)) (q (w 0x20ec023c425008d 0x1e143958827084a 0x6740d58eb90c4e 0x2940178073071a) (w 0x6ae025806f001e 0xe3426a8c0701c1 0x6de313885681c3 0xe3439381ed9262)))))) (q (q (q (q (q (w 0x7cc070882683e7 0x13f4037884f10a2 0x12c0d5800f0006 0x38601780a500e6) (w 0x6ae11480191929 0xc24284fd0116 0x3d404a41f38522 0x25675d82810966)) (q (w 0xa0c04a85f70165 0xa4401780730a3a 0x2c025806f03e6 0x2940018233046a) (w 0x34204ac0e1001e 0x10ba059c00f01ae 0x25405984b1082a 0x8cc0178073046a))) (q (q (w 0x8a407080a50006 0xcec217409581c2 0x63400582cd1c9e 0x25400c82350a8e) (w 0xbc03780e10466 0x12e02580a50006 0x1cac41380470341 0x21441c686270f0a)) (q (w 0x13f40ce802f109e 0xc01780731136 0x11e037800f014a 0x29402381f30351) (w 0x11e025806f0976 0x209c41b84250349 0x3c0378229033a 0x294023802f00e6)))) (q (q (q (w 0x11c4254833c812b 0x2cd404a84851c9a 0x8b4037822f1c5a 0x12c02380a50006) (w 0xbe46ee8626808f 0x11c01780a500e6 0xbc05280731002 0x256114806f81a6)) (q (w 0x25401780730315 0xfa04ac00f014a 0x8bc71d403f845a 0x2540b3829504a2) (w 0x1cfc023806f05ca 0x271a023c0a50096 0x28ba025c7731262 0x2562a3806f8c82))) (q (q (w 0x11c017800307d2 0xb543c88a82814b 0xb40f440b39126 0x144463140d1800e) (w 0x21543728779109e 0x35e023802f00e6 0x309c4ee81eb02d9 0x214119801701c3)) (q (w 0x1b9207ac547051e 0x11c42b88550e36 0x29406b80f5071a 0x29601780730006) (w 0x215c42a804b0dc9 0xbc320829c8097 0x29414c8003008e 0x21ec4c480b881af))))) (q (q (q (q (w 0x151c017818d051a 0x35c2d68e430096 0xc0178073008e 0x2acc43f404b814a) (w 0x3262039c02d01a2 0x10ea052c48b0532 0xbc02040b99e02 0xa3c68c80a50a8e)) (q (w 0x11247e540d79932 0x53c25d8d1d071a 0x215468c84e50256 0xeb4721828f014a) (w 0xbc64c86410bbe 0x151c02585ff008e 0x396c1ce8e2e8317 0x14f40c580d10016))) (q (q (w 0x178472180a51a32 0x19042ef83ad031e 0x12c2ff8047005e 0x14ec1da418b8a8e) (w 0x19042ef818b0346 0x17fc023802f1932 0x354039418b8a8e 0x12e47858e5a80e7)) (q (w 0x1ce0c3807301a2 0x182c4d98dbf0709 0x210c22f87f681a3 0x1dcc49886250f52) (w 0x1f7c1c28892830f 0x34425d814e833b 0x1cc272812b030e 0x2dda039c02f02de)))) (q (q (q (w 0x35c039853d0172 0x19042d58e430316 0x294023802f10aa 0x326414782651a32) (w 0x1ce02585470bfe 0x5b205cc2ff0fbd 0x6cc0d884dd0442 0x96463b831681a3)) (q (w 0x67417f8e2481af 0x35c36286c712ce 0x1943f58047005e 0x5bc0c6804710aa) (w 0x35e039804b014a 0x3862a3828f01c1 0x151c14e80d10c81 0xbc10f84cc81a3))) (q (q (w 0x53c1058224829f 0xe9469f8ff8829f 0x3b7c30587790e56 0x61c69f8868830f) (w 0x12ec30587790e56 0x1c19b806d08b2 0xbc42a8b770a7a 0x5540b6801f1dbe)) (q (w 0x137400b814f035e 0x5b4011842080db 0x2f4a0a7c1a71a0e 0x2ddc29e8e430676) (w 0x5c0d782211bf6 0x17ec036814f00da 0x35c26e80e101a2 0x11f42a38047005e))))))) (q (q (q (q (q (q (w 0x2940398487002e 0xfa4037406d8096 0x11c017854700da 0x1be23e83e280db) (w 0x1b401780471c7d 0x34623e809280e7 0x3ec43e981d30e69 0x121c26d40d7906e)) (q (w 0x12140b1887c81c3 0x15141bd8440829f 0x389416a8b20830f 0x67631c85fe8317) (w 0x2a520d0c2d51509 0x62a0d1c15d148e 0x13645d341a582ba 0x2ba430d41a78c3e))) (q (q (w 0x6a60d382e1116e 0x34020d2c26f0349 0x9bc0d041af9412 0x6c624586048343) (w 0x6ce00c83d91935 0x7a603384d108a9 0x6ae04582910355 0x1ff20f5c4e91c0d)) (q (w 0x1f9c42088391872 0x27c403f879483e7 0x7e657c8d4108c6 0x1ee2024c049012d) (w 0x2bd4238420b997e 0x2e605c87c6841f 0x36a10ac2ab10e9 0x1c04b4005800a)))) (q (q (q (w 0x37e00380de812f 0x37206dc00701b5 0x1c03840dd800e 0x10e021800a800f) (w 0x2efa005c0610015 0x2a3c68e40619cae 0x4c61f4813080e3 0x170a10fc27b0765)) (q (w 0x143c6ef42218a5e 0x8be007852c8447 0x28a0fcc45b03f1 0x157416740a380ae) (w 0x2ce11e80b28467 0xe6a11ac12f17b1 0x193c3258679060a 0x60e34f81828473))) (q (q (w 0x19da11dc5e5173d 0xdec17b424994c6 0x12044be80150a8a 0x160c0ad8bb6849b) (w 0x55c11d8a2082b7 0x61613c81848477 0x11b404980650119 0xf8a046c47d001e)) (q (w 0x1f41cb4093851e 0x1ba43858465122a 0x2ada03ec367085a 0x6aa128c1a7053e) (w 0x30cc03e41ab890a 0x10545e9825a80fb 0x9765df8d45079e 0x3d212fc48b1ac9))))) (q (q (q (q (w 0x16407c40f58452 0x9ee16a8cb080b3 0x131a13fc4ef19c1 0x1892140c5eb12d2) (w 0x49c06d4283994e 0x49c002428d9f7e 0x70c62f4005851a 0x137a093c0690916)) (q (w 0x70e23a84710112 0x2461c180911c81 0x4c418f804b1135 0xec2146c02f0006) (w 0x18f45cc429f8516 0xb364ad8b988557 0xb3e23e8e190119 0x35da168c5bf15e9))) (q (q (w 0x11b402042e992da 0xd2a020c54d01a2 0x34623e82910516 0x18f42d885af15c1) (w 0x1ec46a687ca860b 0x353411880c48627 0x6409387d31ffe 0x1814481863d0a9a)) (q (w 0x1fac245829116e6 0x1f639a807c818b 0x1494305833f0659 0x1f218ac98712ce) (w 0x256405d407d801a 0x2ee3118eb31002 0x1f1a074c17901d1 0xc5e1a2878f04ea)))) (q (q (q (w 0x34ca196c4bf12dd 0x3b540c44345885a 0x224a0c4c7d50f8e 0x1e0a1a3c2ff17da) (w 0xd5422b4315862a 0x622190c3211b02 0x234c46341898c46 0x17c000810c86eb)) (q (w 0x2a4c5438a708003 0xe0428e833c80bf 0xfe716803f079e 0x1fac086c89710ad) (w 0x1fb47f581a486f3 0xe16114834a8707 0x1f4a093c297024d 0x34ca1c8c7b9137e))) (q (q (w 0x1f4a1c9c42d04d6 0x21143dc884f07d6 0xe662138826872f 0x213a1cdc6a1033d) (w 0xe44428439d9fc2 0xe7e14881b08723 0x1e721d0c9bf1bc1 0x1fac42287d30726)) (q (w 0x4bc1904393906e 0xc8623e8e1d08ea 0x38221d3c0a706d9 0x11542298067113a) (w 0x8a44168e2c8753 0xece2948826875b 0xdda1dac64114c1 0x276441e41eb83d6)))))) (q (q (q (q (q (w 0x29ea1bbc7a30fe2 0xc0439b43c98afe 0x7ac3134301955a 0x15141d641eb8c4a) (w 0xedc6d143d98006 0xc3442b88550456 0x38fa1dbc3d91692 0xed61db83b50a8a)) (q (w 0x19041da8b6b1c7d 0xede0058456876b 0xf6655489611369 0x333a0ffc1ff0c35) (w 0xcbe336864f065e 0x32dc17a81bb0409 0x1db43308981042e 0x3c645d284b68377))) (q (q (w 0x28400b8536840b 0x121c62e40a18a9a 0xfae24e86ee87d3 0x225442843f38a1e) (w 0x168400143f592ce 0xb2c21c8cb1108a 0x6c40b2440592ce 0x2cec3c286c70546)) (q (w 0x19a40a283c6880f 0x101c132890d1a0a 0x44c5e786b90596 0x269c073889307ce) (w 0x259c4f686d105f2 0x21345538814878f 0x1e1452983c71c36 0x188c5a488371676)))) (q (q (q (w 0x259c4498fff0b42 0xb3a1e3c3f50a9a 0xfd415183c70a9a 0x108c1f985fc859f) (w 0xb3c35c823d0546 0xfd47ff85a1134e 0x27b444986d105f2 0x125426442cf92ce)) (q (w 0x39c1f38bcf059e 0xfd47ff8405134e 0x27b444986d105f2 0xfac41242cf92ce) (w 0xb3c41480030a1e 0xfd47ff84050b42 0x224c17c89ed134e 0x2392167c6d112ce))) (q (q (w 0x9c065430d861a 0x1eb4135878c878f 0x215a135c23d062e 0xc5e01782cf859e) (w 0xc5c4b386090619 0x3ffc2d18a30861b 0xb3c18bc9671ae6 0x27ec6828118859f)) (q (w 0x19b435c82cb04fa 0xb6c1f388530986 0x259c1658d730c1e 0x75c0894119859e) (w 0x269c1e3814a87d7 0x1bbc06581170226 0x35cc368843d00a6 0x259c26382cb0c1e))))) (q (q (q (q (w 0x1ac40008201097e 0x1954338868d0d0a 0xf9c36882db1442 0xb2c30780f11ae6) (w 0x1ae4165824512ce 0x259c6b98fff0aba 0x13c6368c448003 0x35cc1f386ef0002)) (q (w 0x9144b3860f01e2 0x1952000c6b90596 0x35cc1f3868505b6 0x30744b382cb0c1e) (w 0x8fc000843d0072 0x9144b3860f01e2 0x1322000c6b90596 0x1ae4120843d0232))) (q (q (w 0xf9c28f86ef03c2 0x259c165860f1ae6 0x45c1f540398002 0x80401e80cb004e) (w 0x195434686d11422 0x183c1f386710d62 0x259c6b981e10596 0x147c377849d0002)) (q (w 0x44c4d3814501ce 0x183c00086d105f2 0x64b38d730596 0x8f43078fb70591) (w 0x21cc35c89670596 0x9e18b8001059e 0x8f40138fb70071 0xc5c167800110e6)))) (q (q (q (w 0xf3c5e984ca8003 0xe60988094804f 0x11d201ec33f0441 0x13e1c08471046a) (w 0x29da065c34d08ad 0x4944c941139ffe 0x45e2458b8b14ea 0x2d4a08cc019024d)) (q (w 0x2bd473a414b898a 0x7ac18f89c683c3 0x1ee46f6819e8403 0x120c0e1419f90a2) (w 0x32a0e1c54906f6 0x32e716848900d2 0x11d211ac4bf0791 0xe0c42f4005800a))) (q (q (w 0x1f9a11fc7d50f76 0x1f3c3da884101fe 0x9165298aa681ff 0x1fc20042c98f0a) (w 0xb2e41c88470f3e 0x96467581790f61 0x179c37786cd0e16 0x29fa0bcc07f0a1e)) (q (w 0x1e543c683670a1e 0x1eea0bcc26b02f2 0x7c4083882902e2 0x1f3c21687d0820f) (w 0x4e14c801282e3 0x4c0c4850f020d 0x19fc058885110ae 0x7c441b846300ea)))))))) (q (q (q (q (q (q (q (w 0x2d2431287850e1a 0xb8c177401390ae 0x2f4c22c8c750786 0x240158dfb03a2) (w 0x2b405384568163 0x18a432480b8815b 0x19243ef40b9854a 0x214c152894b0172)) (q (w 0x21d470586288173 0x2e2083c7dd042a 0x2e642981071ffe 0x215425984bb0225) (w 0xa9406a80b909ca 0x2e6118802f10a6 0x7247a881f518e9 0x441e78bd31bf6))) (q (q (w 0x2e605c80119a3a 0x2de79780b71c39 0x180c320858519a1 0x25c24580ad07c6) (w 0x115c0268774815b 0xbc41d241079ffe 0x41c245813f0266 0x8c405688551ffe)) (q (w 0x12e425d84d115aa 0x215c68e802d0966 0x4405c80b7005e 0x3592056c02b01aa) (w 0x2b5422c80b1003e 0x4468e802d0952 0x12ec53c8bfe8163 0x122c42a80b117a6)))) (q (q (q (w 0xbc05c84e510ae 0x1692058c011015a 0x12ec52740b7805e 0x2e410284528173) (w 0x2c405b878312ce 0x2406a80ad09ca 0x12ca056c0111a3a 0x2b4267804701de)) (q (w 0x46115801101aa 0x422056c12f13bd 0x84431b40b180ce 0x3b1a05bc25b0062) (w 0x1e7441b87eb00fe 0x3565b782a88173 0x1e743dc800d0735 0x1d6c42888150cfa))) (q (q (w 0x185c7dc889c81df 0x1b243a78086820f 0xa4c73b408793b2 0x4be01183cc8227) (w 0x36220e8c5011ba5 0x142a102c22f001e 0xdd45c1421598ea 0x7160e2831c84b7)) (q (w 0x712135c36506d9 0x104435341c59e6a 0x1ddc5ca8b788527 0xbbe1ab836c854b) (w 0x347213ac275118d 0x71431b4317867a 0xc7601985a30b76 0x11f468a875909c1))))) (q (q (q (q (w 0x6c614c81b086af 0xbbe68a82ef15cd 0xd962bf821b1979 0x89e30e8af7044d) (w 0xdb65b3855716bd 0x21421bac6710d69 0xdf458043839a06 0x2054101884c86fb)) (q (w 0xf9414c81648407 0x1f4062879c8737 0x34ec1108967111e 0x20543dc8a1106ce) (w 0x168c2a5854d109e 0x211416388370b9a 0x84c7d8407d805e 0x1de432b8a530f72))) (q (q (w 0x14bc1638b170aea 0x2b6c10988148443 0xc743f586d70f72 0xb1c2728221109e) (w 0x20dc0178845085a 0x27d419642218a5e 0x21142168221104e 0x1f44288837005e)) (q (w 0x21447e787b88443 0x93a196c53f0a8e 0x1b4c154839d063a 0x291c2f3849b0ee6) (w 0x1f43e988510152 0xcb44268ba10442 0x13940178845085a 0x1f640082c7106e)))) (q (q (q (w 0x2e641b2826f1661 0x14fc2a388510f72 0x2d2442b801b05f2 0x139440082c700fa) (w 0x1ee44df8efa8037 0x1ccc789407d8a8e 0x17a054c8510f72 0x20541b381d50932)) (q (w 0x213c2ba80a90aa2 0xcc18880b70b72 0x139401788450c6e 0x20dc428807d109a) (w 0x1824428807d1c7e 0x25dc2c7807080bf 0x2a3411480d680e3 0xc7c21c8071109e))) (q (q (w 0x213428784e51692 0xc442d780b680fb 0x153403e80d78c6e 0x6c02f853f0a96) (w 0x306c103401b89ca 0x145c6cb8db080bf 0x12643bc8a9280fb 0x20543ce81d502d6)) (q (w 0x1f42ff84870916 0x20dc428884d085a 0x1fac05b85b9109e 0x64c31b80330622) (w 0xce2728b49108a 0x2984147820b0fa5 0x2de454862680fb 0x139403e87eb05fe)))))) (q (q (q (q (q (w 0xbc42b88510c02 0x8ac05c407d8066 0x182c3bc86c70462 0x213c11b8dd10976) (w 0x215c2ff848b00fa 0x1394019802f063e 0x3732019ca310036 0x1de203ec0331462)) (q (w 0x1f4c34d82671c46 0x1fac36b87b9145e 0x714426842d09ce 0x16cc42282f10b76) (w 0x1f442b802f0c6e 0x6c272883710a2 0xcc40082c71462 0x1284119416b909e))) (q (q (w 0x716163851113a2 0x1faa0c1c6530305 0x16f457581d5838a 0x200451884e50c6e) (w 0xbc422816b0066 0x1f603e88568417 0x8864288e6d0fa5 0x29843f586d710a1)) (q (w 0x2004163801b0442 0x82c426816b0066 0x28c40ea420b80fa 0xbc42280331002) (w 0x1ee4691816b00fa 0x36f2019c01b0416 0xb3c362407d8b5e 0xa6441b87d302ca)))) (q (q (q (w 0x1cec00d82a30c02 0x13940198b4900fa 0x1f406b880080fb 0x1f601984e51692) (w 0x5ae3c286c70171 0x1fac17f81d58c4e 0x1cec18f88d91a4a 0x1f401788570066)) (q (w 0x1cec46c81d48417 0x82c40082f90066 0xa3403e802f10ae 0x349403e80330aba) (w 0x3ffc6a6407d8066 0x157400d8a610fa6 0x1ee200dc07d0f72 0x215c17f807d034a))) (q (q (w 0x69600d87eb005e 0xe544268edb0c4d 0x215c17f81a50fa6 0x1f43dc8033005e) (w 0x23fa0d2c01b0fd6 0x1ee42d4884d06b6 0x6c3f582c700fa 0x6945a480d71002)) (q (w 0x1e0a00dc4e50066 0xa8c17c8fbb02d2 0x13942d18b4910ae 0x1f600d884f0066) (w 0x1f44008071063d 0x6c42785a31692 0x1c200dc4e50066 0x139405b403389ca))))) (q (q (q (q (w 0xc7c019884f00e3 0xbfc00d86090c82 0x8c401788570fd6 0xbc03888568067) (w 0x30455c4071909e 0x2efc11489510fa6 0x2004017885709ca 0xcc40082f900e2)) (q (w 0x2e62038c02f10ae 0x139408f407d8452 0x1b144b386d105f2 0x2e641ca884d11fe) (w 0x6c30486410f72 0x1c43f5802f10ae 0x371205bc0331002 0x35e01788571ffe))) (q (q (w 0x11dc7b98c310ccd 0x37ec06b822d1a8a 0x139414a82130142 0x190400180331002) (w 0x2dc00d8609005e 0xb3c36280b88143 0xc0d880a10fa6 0x1c4019880110ae)) (q (w 0xbc32080b70a9a 0x2f6a050c01b0c12 0xe543e982cf0f06 0xcc40080710142) (w 0x1824017864110ae 0x18c413140338036 0x18434a80170156 0xa3c2df818d0276)))) (q (q (q (w 0x22ba038c5470c7a 0x144424f405380a6 0x213c01988450932 0xe743bd8745199e) (w 0x21443e9857505aa 0x2d242d9884f0c7a 0x2d02050c01b0066 0x21143048edf038a)) (q (w 0x1fac2d9884f0c7a 0x6c0198b4900e2 0x27d430640a18142 0x2d02055c57f0a1e) (w 0x10b442880ab058e 0x6c5a4863d106e 0x2844268033108a 0x20dc216867e8157))) (q (q (w 0x21443e988950ef2 0x2d2431e850f0156 0x213401988450036 0x195c5a040a18142) (w 0x21444df87d30afe 0x1ee400d8b490c7a 0x221a00dc0330142 0x22447e40338d56)) (q (w 0x72c2dc8af50062 0x345401183ed0eba 0x29aa050c02f06ae 0x73a050c0a104d6) (w 0x360c097822d0456 0x9ac70e8d150696 0x16e42dd803115ea 0x11f401785711dbe))))))) (q (q (q (q (q (q (w 0xdec3178e1c8157 0x35e2468d50816f 0x2a7a08fc941088d 0x14408f413b89d2) (w 0x2334289864d06de 0x19d433c83290dce 0x282a08fc427110e 0x147c48b416982ea)) (q (w 0x13b420b8b5b07b2 0x1ec08e878a82eb 0x47c277827f026a 0x28c09d816902ea) (w 0x36213800d04e2 0x12c14e85a10c81 0x1292025c003051e 0x1c04260844501c6))) (q (q (w 0x28e3c186f90f0a 0x4761a484bd1465 0xc7c02583b50175 0x2ee3208b6a8097) (w 0xeec0de81b91159 0x33dc191411f877a 0x12fc21388848277 0x33e44f981c682d3)) (q (w 0x5d62e688150872 0x190471f819b1a25 0x1de439586bb02ea 0xb544df88950f72) (w 0x5d62e686090fa6 0xfc400801b1b75 0x2ccc422884f063e 0x21443dc81690afe)))) (q (q (q (w 0x182442b81310072 0x214201cc439111e 0xbc42281690b52 0x6c52140398072) (w 0x365c2864169906e 0xe4001884d108a 0x365c1bf40398872 0x2d720c6c2d50872)) (q (w 0xc7c40081a5861a 0x1f4c21c801b031a 0x147c1a341c58072 0xbfc1338c8f0316) (w 0x6aa0eac0390fa6 0x12140ea87eb0126 0x10e43048857038a 0xf9418686c4838b))) (q (q (w 0x181c0d583051002 0x6ae31e85a9090a 0x205452885a91099 0x66c3e987b904f2) (w 0xb5440a8169109a 0x6ac0178d970c7a 0x1f4c0ba8851038a 0x21120b4c4390072)) (q (w 0x5d621c802f00b2 0x3e621c80f91089 0x20020d5c88f088d 0x215c07c831f1432) (w 0x5a43ce88d502ea 0xe621c80390fa6 0x4c440081a50fa5 0x6c017831f10ae))))) (q (q (q (q (w 0x6343e940f98872 0x10e400d86230262 0x1f4a07cc3d101f2 0x189414b87b91946) (w 0x35c4818d270fd6 0x2cc206bc01b0a96 0x16420087d300fe 0x1e7421c8845106e)) (q (w 0x10e4001803901ae 0x37b4645405981f2 0x1fc6598e810e26 0x10e456b87eb0a52) (w 0x1f4a06bc79d106e 0x99406b828b0252 0x152c51386010f3a 0x211400d88370072))) (q (q (w 0x10e407c80031b2e 0x16602c88570c7a 0x235469381871bd9 0x99411e82b3035e) (w 0x215c3f582ff14be 0x152c02c848112b6 0x328413a40d78072 0x1e7442b87eb05fe)) (q (w 0xa543dc884d0e4a 0xc422842714be 0x256c06b87d30262 0xe42a580590902) (w 0x57410f40d78872 0x211413d87790d76 0xa2c3e982910f3a 0x35c04987b914be)))) (q (q (q (w 0x12042a5895b0c12 0xa06bc03900b2 0x10e402c80d7031e 0x1c5c3ce40598072) (w 0x1c344b38cb30d36 0x2cbc3f587850f06 0xe441b801b0096 0x10e418f88510afe)) (q (w 0x164304802f10ae 0xe4304802f0176 0x2354441404b80b2 0x28ec3dc81c3052a) (w 0x182c132877b0e9e 0x21442bf803914be 0x14446d840bb80b2 0x21442bf85b3109e))) (q (q (w 0x365c422842700b2 0x215a06bc4390096 0x2ec00d80d7046a 0x10e46cb805910a2) (w 0x36c2025c04b108a 0x164428850f0afe 0x21344228d97084e 0x10e402580598006)) (q (w 0x12c2a280588097 0x32201cc4390072 0x3d201bc03701c6 0x58c23c404b829e) (w 0x18f417b40599c96 0x15145b5848106f6 0x1f3c4df87b48177 0xd601a825681af)))))) (q (q (q (q (q (w 0x38e159804d08a9 0xb3c0498783165d 0x182411e82a31732 0x5ac314409390ae) (w 0x1d84498889681eb 0x1eec0d087d481f3 0x2f2c46c80c5052e 0x2bd2062c0391052)) (q (w 0x43c19241298b76 0x19843b088a505fa 0xbec12a410f8eda 0x15340d8413182fe) (w 0x58e2ac8d1c829f 0x9220b4cd6d04a9 0x1a4a0bac50f0506 0xcfc681417f8caa))) (q (q (w 0x2e1d4800a831b 0xd4209cc17f0271 0x1ec057417f882a 0x148437f40af84e6) (w 0xb4c12041a18bca 0x6be13e8c78834b 0x80a005c00b08a9 0x70e3c281b194a6)) (q (w 0x716229825f08b1 0x11c422842d0f31 0x213c73587b883ab 0x3c105c8510fa6) (w 0x88601c8826843f 0x87a119c22b0415 0x10dc41b421f8456 0xb543e9423586ba)))) (q (q (q (w 0x92621688368483 0x4401782311949 0x95e5358ca484ab 0x6a2131c47d07b9) (w 0x6c07a426b8c72 0x8c442b88550916 0x13a42a18cc881eb 0x211425a87cf02e2)) (q (w 0x115c25d804d0772 0x237442b80f508a6 0x8c43f583390796 0x3474115825505e2) (w 0x259c5fc40f590aa 0xc4442b81eb0f06 0x3d42b782570ae2 0x8ac12a823110aa))) (q (q (w 0x122c09e40f5856a 0x2e20b8c1231326 0x1e14363898b0162 0x9ac42b82310c52) (w 0xee412484a28163 0x2c425d86170ade 0x18a43c186f902e2 0x6a41358b4910ae)) (q (w 0x95442282f101ea 0x2c615a82af0456 0x8c4058831b04ad 0xaec62a40b1856e) (w 0x7240088dfb0062 0x35ac23140f5839a 0x14140994171885a 0x10b40bc884c8493))))) (q (q (q (q (w 0xfda0bcc0d70fa6 0x33d4205425587f2 0x4a47734257803e 0x2f4423a8471014e) (w 0x11f42298ae7066e 0x11c4255812e814f 0xfc213ac47d066e 0x1345e880a1096a)) (q (w 0xc5c22b83730702 0x215405384bb04ea 0x95c012889d0b1a 0x26bc1158d1d057a) (w 0x1fac12a856b0ad2 0x29e23e80b10462 0x3d44458833b0009 0x160e482bd1a3a))) (q (q (w 0x8c68e88b109c1 0x29c00282e10392 0x3d42011c0b108fa 0x114c12acd1d0672) (w 0x8e053847d0046 0x10e02183c51ef9 0x1e145298999047d 0x215c0bf862508da)) (q (w 0x22447e84e50252 0x2ba41ae83810062 0xdf40e58ddb1aca 0xf141158d15062e) (w 0x98c0218231069e 0x8dc0538023004a 0x22419940239a3a 0x11d423881e9041e)))) (q (q (q (w 0xce419b83210396 0x11f43ac8021069a 0x8c405380231a3a 0xa6420080fe8043) (w 0x151c173402390ae 0x181405f85dd0032 0x2fe2011c0230c06 0x6c43bc40438afe)) (q (w 0x168c4288043014f 0xb401180438b66 0x8c403a8099012e 0x8ac42a88450042) (w 0x10e02188548047 0x37f401885b51c7d 0x8c02185050266 0xd3425d8ae90202))) (q (q (w 0x8ac010875908aa 0x15bc07a81cb003e 0x1892011c0b11a3a 0x25e42b8b4902d6) (w 0x122c2b780f50456 0x26601082310046 0x17ec2fb81b502f1 0x49431b8851044a)) (q (w 0xcf40a6844d0212 0x16e442a83890036 0x9ac2d98a6b0b46 0x121c24580170132) (w 0x3d415888450046 0x8c43f5856f0396 0x2c468e822b0042 0x33d422c401f803e))))))))) (q (q (q (q (q (q (q (q (w 0x347400f83390ada 0x16cc124401f8162 0x104c24383890062 0x2c401083170eb2) (w 0x79c164820c8047 0xc42da86250596 0x215c28281331bfa 0x10c42a801b0fd6)) (q (w 0x7342b68023069a 0xaf40b186210092 0x40c082806701fa 0x8ac0108231003e) (w 0x2ba200fc0b11a3a 0xea4011c619160e 0x8441b40438352 0x19e07a88b08093))) (q (q (w 0x15bc480833908a5 0x3944564099857a 0x11a425285150102 0x1c3433f86f903c6) (w 0x1e143c18a7b06fe 0x1fac21688550c4a 0x1f52040c35d10ae 0x16cc42884b50282)) (q (w 0xd7425d80810b46 0xf5c1a7831708a6 0x2640e4856d004a 0x10c42a801b0092) (w 0x1fac0268d650916 0x8ac19580210462 0x34740338845003e 0x2c6c41b40438162)))) (q (q (q (w 0x18943c2870d0093 0x104c1c485b310ae 0x13841e2831706ba 0x2154010801b089a) (w 0x2062438067108a 0x2661a782550049 0x116404080230351 0x7c021809908ae)) (q (w 0x97a00fc0b11a3a 0x8e22c84530206 0x65430083a314f9 0x17642ed85d708aa) (w 0x5b408185a10b4e 0x8c1a780250b3e 0xaf40fa83ab116e 0x8ac00f856b0ad2))) (q (q (w 0x8dc05882311a3a 0x122c5358096803f 0x8c46238257019a 0xaec11580210162) (w 0x1de2011c569003e 0x2fe418987bb048a 0x2f1c58a80d7197e 0x17ec2fb81b50fa6)) (q (w 0xdc2021c01710aa 0x36c0958bf90c6e 0x14646e8408190aa 0x6c02180810022) (w 0x8405882310916 0x8ac42a801f046e 0x4400d80808087 0x155c2da85b70062))))) (q (q (q (q (w 0x8405885ff18d2 0x461158d6510aa 0x19042d980a717f1 0x44115802110aa) (w 0x940f7804308aa 0x341c011889d0b1a 0x8dc1a7834d066e 0x462b8801f0456)) (q (w 0x116422980f704bd 0x46115801f0022 0x6c2708a7b01a5 0x15c401088550976) (w 0x4467a889d07f2 0x46058801f0576 0x2d2425386b30c49 0x12ec270826b10ae))) (q (q (w 0x3040e288450042 0xf141dc80670456 0xaec008856f0672 0x33d458e4021803e) (w 0x442b783390042 0x347400f80b10576 0x11e424289de8023 0x2a8446b401f88e2)) (q (w 0x213441b8c7708c6 0x1943c286c70e1a 0x215c3f580130c4a 0x582010cb4903e2) (w 0x1fac413884d084e 0x82011c84510ae 0x105420985b5003e 0x349c0c84025805a)))) (q (q (q (w 0x10e19e8e8d0be6 0x1c021835d0091 0x33415e81230212 0x16dc3c280310e1a) (w 0x22742c880210402 0x215c30b8237116e 0x942b58569108a 0x8ac31c8d1d0656)) (q (w 0x8c4008831f001e 0x2244746833c800f 0x1c01180318702 0x15a42b58025042a) (w 0x8c445b822b001e 0xcac008831f0c72 0x8c401040079a3a 0x8e18f822b001e))) (q (q (w 0x8c1d982350085 0x8c43f581f11692 0x12ec11b85910456 0xbc42b48d1d0656) (w 0x15ac15e821d10ae 0x1c0ff80fb116e 0x4418f8845113a 0x172410a80308047)) (q (w 0x15a468e8011063e 0x104c00f40258ad6 0x8c012802d082a 0x15ac15e8211043a) (w 0x3ec45b800f0462 0x1e44e800703fe 0x1fac3dc850f0345 0x1e0c312401f83e2)))))) (q (q (q (q (q (w 0x211442b802109c6 0x87431b40218a5e 0x13945a480238c72 0x7a012c011063e) (w 0x8431c861d057e 0x148c737401f801e 0x3f4c11181990e6a 0x1f6476c87ab0436)) (q (w 0x1fac297801f0f9a 0x1c115800f0462 0x94008831f03e2 0xdc0d280c8803f) (w 0x45419a864f0d16 0x1be425284a30076 0x1e143c181490d76 0x26e404783df14ae))) (q (q (w 0xa8c42b802184ce 0x7c442282310fd6 0x3bec0128011063e 0x1f4a00fc01f038e) (w 0x8c43f582a30042 0x215c18f81f1108a 0x7c04181ff0c72 0x7e01280110456)) (q (w 0x55419185471b29 0x99c009829902de 0x1f4c05c80b51afe 0x1e1436386bb05fe) (w 0x1fac4dc878b0cc2 0x86c3dc403190ae 0x19840188ed50646 0xbfc4dc88510f16)))) (q (q (q (w 0x7fc15f863910ae 0x9400f84bb0c42 0x4418f82310fd6 0x7e003822b001e) (w 0x99c0ed81390649 0x1f4c7638d770982 0x1aec3638661104e 0x189c17f87850f16)) (q (w 0x18e41eb885705fe 0x18840ff82bf05c6 0x211411887eb0976 0x1c1158011063e) (w 0x1984278813a804b 0x189c3c2878b0d76 0x209c15f82e307ae 0x13bc276800f10a2))) (q (q (w 0xbfc11587d304ce 0x1fac008831f108a 0x17dc0c840318462 0x347401bc381009e) (w 0x20c3dc8185109a 0x1f4c01886210c3a 0x8ac00882310fd6 0xc611b801f000e)) (q (w 0x1394018802310ad 0x87409486368047 0xd6401040318c72 0x3b54191821b0f56) (w 0x1984428884505fe 0x8c43f582a30f16 0x20c15f8625063e 0x8ac00781ff0c3a))))) (q (q (q (q (w 0xc442b8025000e 0xee0118011003e 0x347417183c51515 0x26f41c54043800e) (w 0x21140108d71084e 0x8c43f582a30312 0xc7c11586c710ae 0x18943c28d1d006e)) (q (w 0xec02186210106 0x9411b80070046 0x7c01888570462 0x4441340078022) (w 0x1e00388550072 0x349c03a890f0171 0x1cac3638cf91d8e 0x8ac17f86270f0a))) (q (q (w 0x8c43f58007001e 0x215c413803910aa 0x4400380d88023 0x3c11588510e56) (w 0x1e14413803910aa 0x1fac42b82ff0c4e 0xe5c41b40118462 0x3c115831f10a2)) (q (w 0xe442a805b000e 0x20da00fc011104e 0x187c15f87d309a6 0x139400f80830336) (w 0x4402d86390326 0x209c01c88550456 0x2d22008c2310fd6 0x5c417884e50c6e)))) (q (q (q (w 0x1e74288807f0726 0x8c43f5884f106e 0x1140528845000e 0x7e00380470022) (w 0x1c023816b03d5 0x86118863910ae 0x440528045003e 0x8e4968836803f)) (q (w 0x1de403286c704b2 0x1fac42a8fff17f2 0x11a2012c0070462 0x10b429e835d0046) (w 0x1c3400d8547106e 0x2fe4012816f0ef2 0x215400388451ffe 0x1fac00880a5003e))) (q (q (w 0x8e003806d0462 0x115c1aa83370641 0x3192012c47d04c6 0x1aec3e98025009a) (w 0x2dc7ff8bf90ef2 0x2941188065000e 0x8c5c7801f10aa 0x1902018c0110a8e)) (q (w 0x151c5c782310082 0x8c018818f0022 0x82c00fc22b003e 0xc600380238456) (w 0x1ee40ae82310165 0x215411587d3003e 0x62a01bc031001e 0x122c4ad885705fe))))))) (q (q (q (q (q (q (w 0x1ee40ae8269006e 0x4411887eb0fa6 0x215429f822b003e 0x8a008c031001e) (w 0x447ff8855001e 0xd1c3e94011800e 0x8c442b847d0fd6 0x2b7c4d48856803f)) (q (w 0xc7c42284270022 0x8e11887eb000e 0x211421382e90f39 0x31ac30f82bf0fa6) (w 0x8c43f580230c72 0xc7c008800715be 0xe442a80830456 0xde3af8031904e))) (q (q (w 0x236419b862f08e1 0x115c01b802506aa 0x7c3a3804d04c6 0x3ffc23e826705aa) (w 0x215411887eb047a 0x3bec0038031008a 0xc60038233003f 0xc1442b801f1dad)) (q (w 0x215401c80110462 0x189a01bc031001e 0x215c56f8feb062a 0x3ffc0088231060a) (w 0x3c42a8037000e 0x514150403b8062 0xb5c2b1852b01e6 0x259c3a0833f0c1a)))) (q (q (q (w 0xf6c68a80e30e56 0x102425d87850f06 0x357c77983a50c4e 0x7c56f87eb05fe) (w 0x44118830510ae 0xdc23e80071ffe 0xec018800f10aa 0x189c0ea8782803f)) (q (w 0x4411887eb05fe 0x444264031800e 0x1c11880a8806f 0x29640a9403b8022) (w 0x8ac42283c1085a 0x1fac01d8edf008e 0x4456f8231003e 0x275a01dc007006e))) (q (q (w 0xc440c88570c72 0x7c2b9883b0856 0x211401b801115be 0x1c76f803b00e6) (w 0xcc0df403190a2 0x371c15c8bab149a 0x1b1439a81fb06d6 0x19ec6c687430e9a)) (q (w 0x213c3e9867f0dde 0x8c43f582a30456 0x2144018801115be 0x1cc422842d006e) (w 0x7c41b80070076 0xdc1188a8c8063 0x1cd46f689968067 0x2114216884f180a))))) (q (q (q (q (w 0x8c41b38033005e 0xce00380370022 0xcc5468e131029 0xce01880370462) (w 0x205458482130481 0x3ffc11887eb05fe 0x3c42a801b000e 0x7e201dc031003e)) (q (w 0x3a042168bf91626 0x215c01788451c26 0x3ffc00882310076 0x3c42a801b000e) (w 0xc4019814f003e 0x21142168ad08067 0x3c42a801b005e 0x2ef442b403b803e))) (q (q (w 0x1fac01983670076 0xdc0088adf0462 0x7c41b80070062 0xe410f88548063) (w 0xce0188827000e 0x106a01dc031104d 0x2cf461b86b10dea 0x1cd447a85cf0572)) (q (w 0x19fc37787430e9a 0x89c17183d7165a 0x8c102863907f6 0x7c40088adf0546) (w 0xc7c4288845003e 0xe442a800f0062 0x213a011c0070076 0x82003c023000e)))) (q (q (q (w 0x15c430d86390026 0x8ac0418037000e 0xec01c8855001e 0x1fac018831f0066) (w 0x1e0088231003e 0x1b144b38fff0c25 0xbbc25d88ff058e 0x1c40082530136)) (q (w 0x1f4c00086c48023 0x6cc00fc3e50027 0x200441b80110f3a 0x460cb8253000e) (w 0x94c427824f04b5 0x3c31c83d28043 0x2afc1024023832e 0x4442a8023045e))) (q (q (w 0x92008c253000e 0x6744b280a1075e 0x8e23e85a30aae 0x7cc15f8639034d) (w 0x168c011883d0dae 0x94c00388010022 0x15343dc4011832e 0x2dba018c47d12b6)) (q (w 0x29c415c82a906c2 0x294c3a786cf149a 0x10643bc877b0ee6 0xb1c179805f040e) (w 0xf468a40338aea 0x213c42880330976 0x1c4008855058e 0xce018802f108a)))))) (q (q (q (q (q (w 0x115468a83a705dd 0x155c0ce403788fa 0xc423e8033008a 0x460088837102a) (w 0x73a018c0450141 0x13841a583ed045a 0x943ae810508a2 0x11401882ef025e)) (q (w 0x1c23e85a30046 0x4441b8023805e 0x1c201401184a6 0xbbc25d800f10aa) (w 0xc240b9896704a6 0xc6003880108fa 0xc4019c1b31731 0x1c400885704a6))) (q (q (w 0xc4019875a8063 0xc612980071002 0xcfc426893b0f71 0xce003880101a2) (w 0x4431e80230189 0xdc15284bb10ae 0x99401987eb0536 0x43c186c508b6)) (q (w 0x1c400800f10aa 0x8c15589628047 0x8e3e980071002 0xa2c3f580110061) (w 0x1faa019c02308b6 0xcc4b1863d0062 0x209c42680230452 0x8e00788550072)))) (q (q (q (w 0x1f4a018c00702b1 0x20dc42687b90236 0x1c400802f108a 0x143c4fa89ac8067) (w 0x10b4003880110aa 0xde41b802f108a 0x18e4007852f06d9 0xf638a87d28077)) (q (w 0x1c40087b91c42 0x10631c800f0a5e 0x223c6cd8a351465 0x10446c8d27104e) (w 0x20dc4c3893f0d72 0x349c10140418c72 0x10c01d83e48087 0x1c02086c50e6a))) (q (q (w 0x7a01dc79d0a5e 0x1c4008b73138a 0x7e01c88270916 0x152c020c9ad10a1) (w 0xa5c09386050032 0x20044b380010fa6 0xe4413848b000e 0x152c1c840438f3a)) (q (w 0x18f401b88508093 0x6408b801b0126 0xe7c11487d30092 0x7c02186c507ca) (w 0x122c29780071002 0x1e7442a8039104e 0x2e2c04582ea803f 0x27441278ae5106e))))) (q (q (q (q (w 0x57c0ab8b6f1496 0x211446c82990fa6 0x25ec3b986cf005e 0x366c1a0850f1a1a) (w 0x20044d687790e56 0x15fc052884d000e 0xe44138d27102a 0x1cac6cd833f10f2)) (q (w 0x21344d6857f0ef2 0x53c05283e310a2 0x122c00388010532 0x1e7442a8039104e) (w 0x12638b8118806f 0x35d4428853f0599 0x209c24580071002 0x2142026c7b90072))) (q (q (w 0x1fac1488d630e42 0x1243e98279009a 0x10c00f86d9109a 0xe441380370f72) (w 0x1e74003880110aa 0x2dcc31c8b98803f 0x200201bc0071002 0x1f4c13c8007170a)) (q (w 0x1ee400f800f10a2 0x7c01b8043849e 0x2f9a01bc0070f3a 0x32c08c404996fe) (w 0x307a01bc79d006e 0x21343ce8e210c72 0x3552026c01f001e 0x28cc0dc81bd0982)))) (q (q (q (w 0x23ac32f83d70ac6 0x1cbc2b98511189e 0x20dc44782270e4e 0x16cc5348cf9109e) (w 0x200401788450c72 0xdc4138851000e 0x3c3ce804d0e2e 0x2f24341405b803e)) (q (w 0x56c08e84470cda 0x28c39587010e1a 0x17e66484e90f0a 0x56c00e84190ba9) (w 0x1e143c3872b0e9e 0x2cec2728e64803b 0x111c25d80f1003a 0x211410d86091466))) (q (q (w 0x746cc86fc803b 0x223c3bf884f00be 0x205417c823d104e 0x1ee4428883715ae) (w 0x1e740268717006e 0x16c42b801f001e 0x11ca00ec0071002 0x1d405e8beb024a)) (q (w 0x9bc71286c70512 0x7424282290fd6 0x6402d885705f2 0x200414b804d0e2e) (w 0x763dc879d000e 0x13600e80071135 0xec42685b302a1 0x15c43ce8b7116ce)))))))) (q (q (q (q (q (w 0x13431c802f0062 0x10c00e8037003e 0x172a00ec007003a 0x215c2878031884e) (w 0xc4138639108a 0x13f40228c6b109a 0x7c3ce80071002 0x70c3134037803a)) (q (w 0x213401d885705f2 0x7469380071002 0xee01b801f0f3a 0x2d6c6b88c6d00b9) (w 0x21ec29e87eb02de 0x2d2421b8bc906ba 0x200417c8547108a 0x2d2021c857000e))) (q (q (w 0x9c7168b7702de 0x12ec078804304ba 0x33e451984470b6e 0x1cac38086c70e1a) (w 0x2b5c4138547001e 0x215c003880105f2 0xdc41b819b0c72 0x349c01d80a5111e)) (q (w 0x9e00f879d003a 0x9c01bc7851551 0xec0cd863910ae 0x20043ce801f003a) (w 0xa3c34a401d800e 0x1b1c01b401f8a8e 0x5c00f802782ca 0x7404d80071002)))) (q (q (q (w 0x16dc007883710ae 0x7c0308026803f 0x1c400801d0136 0x21ea00fc83710ae) (w 0x1b1c0b2843706ba 0x11c31388450f0a 0x151c00e809b003e 0x215c003880105f2)) (q (w 0xa7c04a401f906e 0x1b1c00081650fa6 0x6c59d87850f06 0x200442b801f10aa) (w 0x20dc00e809b000e 0xa3c038829c803f 0x26c0038363004f 0xbc422842d003a))) (q (q (w 0x215400d801f106e 0x20541af8238806f 0xaa44eb81bd018e 0x1b443488827054e) (w 0xb0403c88bf09ce 0xd8c03f86c50d96 0x1fac12781650fa6 0xdc31c8027019e)) (q (w 0x21142d9842d109e 0x1c400801f005e 0x7e41b801d0136 0x213441b850f0689) (w 0x743f58271049e 0x9e003802f108a 0x1b1c3c281b7003e 0x26c003824f02ca))))) (q (q (q (q (w 0x31ca01bc837003a 0xff440a8e1b0452 0x213441b801d0136 0x189c3c286bb006e) (w 0x1c400885705f2 0x386c101403b803e 0x17a401d88450286 0x189c3c28a53006e)) (q (w 0x1c400885705f2 0x373c385403b803e 0x209c70d881513e2 0x1c40080390036) (w 0x143c2154043906e 0x215431c8e0d102a 0xbc422842d0086 0x213442880370076))) (q (q (w 0xaa201bc837003e 0x1e0c26486d101ce 0x36e421b85870b12 0xd9c17c8b091676) (w 0xfa431e881510ae 0x20dc00f884d0c02 0x1c40082c70a9a 0x215401c88270036)) (q (w 0xe6a01dc037001e 0x200414782950026 0x215400f8837000e 0x4e01d8037001e) (w 0x27f46bc809d1b65 0x99400e88510afe 0x1b64362828f0fd6 0x200414a87d30002)))) (q (w 0x23442b401f800e 0x11f400f854d12b6 0x4c0038039104e 0x13ec42b401f851e) (w 0x31cc35b828f0fd6 0x4c00f8855008a 0x7404d8295000e 0x6f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,136904634491092),(2,4787230563570185563709720277393564),(3,2039995),(5,626468692387845065625224626329),(6,1416251144686045689676485320926912689272594457),(7,16980582641),(8,631424684154276601449778167863),(9,16711860393),(13,136903559979103),(14,2039832),(15,136901614182525),(16,8633913952655368445993),(17,9187564042675820232872),(18,75263565330339045240406164),(19,1148554809613926582),(20,222656339492894),(23,2089179),(24,572011034853417019),(25,9408961000357286543528),(26,11437260579666835709971),(27,139654688350377),(28,16711131221),(30,169336870756393),(31,616565172479403904947713384616),(32,208923316428859),(34,1139547609352544425),(35,139104932937947),(36,572019279042879529),(37,1121523315238166697),(39,1058472920522350787),(41,25692477869176789232009237),(44,1148544913472413879),(49,9335174015815238623358),(55,76776087826056621218791593),(62,139650259025979),(66,1121514518205628585),(67,50779053874411676168019993),(72,8892371093252782612631),(85,42374254149430997269522604341696069741),(86,122607761555607),(87,544967994196090905),(93,9408961000907109638280),(101,117111478722713),(106,6368901943605800274481318730235938),(110,981891933634003099),(111,981891933634019483),(112,9372081033454043078840),(116,31133455786242757116747817),(117,1441185969377509405),(118,6491123774565774360724352868352029),(119,72542928694254735662211110),(124,207266465144887),(131,77682819030223540308320409),(133,3813849393540736320832597277624252257821507612),(134,210023767040055),(135,1697890048626057247),(136,9482774959763290800278),(137,6936791018366443921556),(143,32342123319915156093501458),(144,66497856770734982150938772),(150,8634040096882086789179),(152,1396172513092231215),(165,1531292598487629901),(168,1053962173800841324),(178,1396218151281295447),(180,107605835413450544845873187),(186,8458710699116307488826641302667292),(189,59485042142223985992118412634090602514),(193,30830043577578349324943378),(195,616563962963207366777961381943),(198,887275654629646392),(207,89469366124565920641122312),(208,544989986441961492),(212,1153060608600088763),(213,12544740843200365346836),(214,1396218151280508966),(215,169332911284269),(221,113945427944757607512080431),(232,1148536116775346377),(233,1878069771271569461),(235,1342130966160039973),(236,626462949805720937454579925144),(238,11216124833512066236456),(240,9408879927867479539865),(242,196819494035503),(246,27718041662),(251,216059135631419),(254,1396233544712765592),(260,574473698252265855907775398024),(261,131957100282024),(272,16711843965),(275,77380587588830132275151036),(285,1878047777616207907),(294,75264487748615771623170200),(295,12483739711),(296,1153060608600088757),(304,74961518347386872703516853),(310,11437526295343385714710),(315,1612347497383387183),(320,563016479579480093),(321,14094924830806597451855),(323,25233924137),(324,1396218151280508950),(329,534855084371936927982325792917),(334,1153058409308160169),(360,140203236516055),(365,208915598319661),(374,108210667235641126965149743),(384,69825900961833),(387,66527366152230),(389,1896133103350890648),(391,118210990497979),(395,111063963566267),(396,139650796044470),(404,213312839983132),(407,7342512083312353079974132269154322),(408,3800421132487614603289),(425,995405482033348757),(433,7896044233144138448978),(434,4612194959274168221737),(436,25637077119),(442,167680623869980),(443,93700606421159527641382971),(444,210023768047675),(446,1058464123825193155),(449,1080930438203605048),(450,5050889509017264529007674656219288),(454,139650460467263),(458,1121528813870030973),(460,14227824723),(464,100613703475241),(470,1044962120633327784),(472,1121528813870055605),(475,7969952814328316182681),(479,27717492863),(498,1396242340805787816),(500,1121513418694000809),(543,752170960920444983),(549,508965585724809257),(621,9372081033454244405432),(625,229255087349827),(639,1153061707843297470),(653,229255355785283),(668,66527702081604),(688,1153061708111732919),(803,213859441066002),(805,216058464321554),(811,563012083076522025),(815,3514709),(816,3547457),(818,1153060608600137909),(820,213310356422684),(822,217708402933788),(826,213860246470686),(828,217708537167902),(850,3481897),(852,3186987),(860,3416373),(861,3449141),(867,3449143),(872,3416379),(875,4169428064409286533161),(878,3984938119419493163028),(881,463921344858964041),(887,27985199186),(904,11806425146921314607145),(906,169328750534697),(917,3449189),(928,3416427),(935,3481969),(938,1396148323836420134),(949,4464526443738177142804),(959,572019282264178729),(960,195728774103108),(1073,16108044397),(1088,66527634800696),(1091,215509513912350),(1095,14228717637),(1106,3383607),(1128,3481959),(1130,98966247743509),(1134,140201558532283),(1135,3431499767861029085228),(1141,3383659),(1150,1121518367436087446),(1160,544968544019193876),(1161,968391031363518614),(1171,1612345298024783945),(1173,544997684567212088),(1176,3383679),(1177,4686017981958144327735),(1179,69827109044280),(1183,3416405),(1187,3984960641266122113097),(1190,207273646833789),(1194,544968543952085028),(1201,1153058408234655928),(1202,1121523864994226360),(1203,3416445),(1205,563016480049299512),(1213,1603350194404778020),(1215,68727597834293),(1216,3449209),(1219,3416421),(1221,1139539913106489500),(1228,24025817158),(1243,3383639),(1247,68727060471849),(1251,210019204644991),(1252,544986138151632964),(1263,100066162573463),(1265,1148554810352263352),(1268,1603350193397997645),(1277,1387175209643450404),(1278,1441184320042999840),(1285,571991241295061030),(1286,69822746910758),(1291,1396148323836420118),(1295,1603340847549096009),(1296,27985068067),(1297,1917027),(1309,202317723697193),(1315,27716763730),(1317,1414164371814653978),(1321,3449191),(1329,229256563843149),(1330,1697925783156621341),(1333,17114685598),(1336,196819762864198),(1348,563016481458847800),(1358,195719647174733),(1364,25636626491),(1371,1153060608600146101),(1373,69823657405494696363671704),(1387,14363033683),(1391,15705358435),(1396,139103053717676),(1405,563012083009421360),(1410,999917878962102453),(1423,959373385405841557),(1432,1482806),(1448,27985240146),(1450,463915845555757097),(1458,66527030820917),(1463,27505866598602031528951835),(1470,11806425148020826218537),(1481,218259165700130),(1484,139650057699387),(1485,213860716535842),(1489,1531273906789957709),(1524,229254751805527),(1530,990910129817362633),(1532,208919289897068),(1534,13624737989),(1538,229255355883602),(1545,11806425148020893351983),(1558,100065961246871),(1575,139101912670389),(1581,1053912139376869417),(1584,2287666511907509370916),(1590,26106159122),(1593,1387225245946380440),(1598,202317723697199),(1600,1531274456948449300),(1612,1121523315305283753),(1620,65289927061787335118192776),(1628,11363464596172608692259),(1633,210015244001311),(1636,1720444882751512638),(1638,195717969240100),(1641,9335020892327054221465),(1643,1387139475112747028),(1652,8120975442),(1654,8121049170),(1655,130305551278274),(1660,1603413424444440776),(1678,1589435),(1679,1950092727538876464),(1697,66528037658660),(1708,10182981076687983411221),(1710,210023767326779),(1716,1720571878760570927),(1741,195720318345284),(1776,1499188),(1782,126456052383783),(1783,1144046258962169919),(1790,16175161502),(1794,1148557009375371451),(1801,1148554810352115913),(1806,1121518367436087494),(1810,28186763326),(1814,1589429),(1816,1148536115768443030),(1819,72544109294885952004866184),(1823,139654890127590),(1844,196270409736233),(1848,1148557009375371445),(1849,968391031027835033),(1853,990910129817165977),(1864,1630362445917511754),(1894,8117553799512148492474),(1929,1612417324895617192),(1995,12483289151),(2003,117111008960661),(2047,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441063 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x211403184270355 0x197c01b8623005e 0x209c63988d50d7e 0xa5400f8855008a) (w 0x4c00e809b000e 0x186c25d86e2803f 0x11441386390ae2 0xde3118063102a)) (q (w 0x213c2b1811f1d21 0x12ec3938ab711d6 0x366c46a805100ae 0x143c01b86dd128e) (w 0xa7440a888f109a 0x11431c8063104e 0xbc42286230136 0xe1201bc0071002))) (q (q (w 0x1de43958525067e 0x44287860d0fd6 0x32642a6884d0156 0x209c23e896507d2) (w 0x200442a8039058e 0x116c00e809b000e 0xda008c01f0026 0x7400880450732)) (q (w 0xbc422801f0026 0xde022806e8023 0xc28780311089 0x209c0038801109a) (w 0x1bbc3c183788007 0xc02580071002 0x4442b801f006e 0x10fc71b40318026)))) (q (q (q (w 0x1444427803b8b6e 0x151c00b800f05f2 0x1fac13880071002 0x215404280030096) (w 0x7c01b88270072 0x4c04d801110ae 0xec0234043803a 0x10c0188427108a)) (q (w 0x151c02587eb04e2 0x3c04280170006 0xdc413803910aa 0x7c008885705f2) (w 0x26c00388010026 0xeb40774003803a 0x1b1c36d8b7d0fa6 0x200412982f30eaa))) (q (q (w 0x1ee4142809b000e 0x46428801d0006 0x1c40085b300f9 0x26fc42a40138006) (w 0x1e141c0830a803f 0x215c5cc8aa91c5a 0x440b7853d0b66 0x1c40080130fd6)) (q (w 0x46001801d0136 0x18e442b82f90efd 0x4e42780071002 0x4c42a82c715f5) (w 0x20043008011109e 0x1ee4428821b000e 0x18e44b140118006 0x2aa42168857106e))))) (q (q (q (q (w 0x11c498884502a2 0x195c51d88550e92 0x1c400884f0ae6 0x34422401390a2) (w 0x209c44787eb001b 0xbe412882290cca 0x20042d988571732 0x1ee4297801d000e)) (q (w 0x3b32018c8150006 0x10b442284cf079e 0x38b4027883715ae 0xc42fb86391732) (w 0xc42880071002 0x8a412740318a8a 0xb1c4df83650fa6 0x4c018803790aa))) (q (q (w 0x1c40080110a8a 0x1ee4428801d050a 0x278c5cc40118006 0x1c40080110762) (w 0xcc459840118006 0x38440a8023106e 0x7400388011732 0x4442680030f72)) (q (w 0x3c42a8039104e 0x10b44b188368027 0x4c01788450c7a 0x3c42a8039104e) (w 0x1b5c1d087ea8027 0x258c31c8855058e 0x10b42138837104e 0x1c400802f108a)))) (q (q (q (w 0xc3dc801310a2 0x221a018c011109a 0xffc1f081f7026a 0x174c191832702ee) (w 0x198429885331476 0x1e1c3c58a530e9e 0x215c17c8aa90f0a 0x4c428821b0062)) (q (w 0x1ee414280071002 0x21342f2801d0006 0xafc68f40118022 0x33e411382f10e62) (w 0x3c01785b309fe 0x215431c86030902 0x12042ab88270072 0x180c300801d050a))) (q (q (w 0x3c428821b0c72 0x1ee4413803910aa 0x2d546f040138006 0x123c2a2884d004e) (w 0x18e430086030026 0x26c413803910aa 0x4400187b9003a 0x2cc2009c0071002)) (q (w 0x143c5aa87d301d2 0x7400187b9050a 0x213400388010022 0x594114803c8023) (w 0x8a404387ea8063 0x1c400820b0ae6 0x7441b85b3109e 0x444f188510006)))))) (q (q (q (q (q (w 0x18e401b88508023 0x4c00889630c7a 0x1ee414280071002 0x32008c01d0006) (w 0x14bc413888f007e 0xbe43bf884f102a 0x363dc80071002 0x11f4012804f1f4d)) (q (w 0x1fac3bf884f001a 0xec412688510452 0xc3dc801d0136 0x2004008885705f2) (w 0x25941104013800e 0x2144007853f10aa 0xb040ae8c610436 0x1ee414280130fa6))) (q (q (w 0x215c17c801d0006 0x4e00388010022 0x3c011848109b5 0xffc09a8674806f) (w 0x174c19380eb0652 0x1d3c33089991476 0x1e143c3878b14a6 0xdc428821b1552)) (q (w 0xa14009884d0602 0xbe400e80030f72 0x1c400801110ae 0x1aec36380308027) (w 0x7404d87850063 0x1c4008013106e 0xc2009c0030f72 0xc3dc801d0136)))) (q (q (q (w 0xc60038801106e 0x200417c80130c4d 0x460088857000e 0x4e0038d5d1001) (w 0x4c00185a90065 0x215400d80310f0a 0xa2c1b14033801e 0xbc4228033085a)) (q (w 0x6c01887850026 0x7404d8007106e 0x4e00788550022 0x6e70985a90045) (w 0x8e007839510a9 0x139470e809111f9 0xa6c00087830c56 0x7404d80230fa6))) (q (q (w 0x6c42b82f90022 0x215401c88270026 0x1c4008003001e 0x1fac6f68a0a8047) (w 0xbe40118b990516 0x209c009801b10ae 0x200400788550072 0xc3dc8285000e)) (q (w 0x38b2007c011003a 0x1ee462d847d009e 0x93c00788510006 0x4e008828b000e) (w 0x3200dcded1419 0x21443dc8285030e 0x74142801b0026 0x93c00187b9001e))))) (q (q (q (q (w 0x1c008828b0fd6 0x213c7348cf8801b 0x3c42887b90b66 0x5400688570176) (w 0x4e00e809b0006 0x4c145824b0049 0x26c00180150176 0x3442b8011003a)) (q (w 0x209c25d8c808027 0x18e404f82510c3e 0x1b6c42a819f064e 0xafc163893f0d4a) (w 0x1b5c36286c90d8e 0x4c42683e50042 0x3442b802f108a 0x214410d801d050a))) (q (q (w 0x93c00187b9001e 0x2004008828b0fd6 0xb4402c400d800e 0x18e42b0820a8027) (w 0x20043e9804910ae 0x3c42887b9000e 0x7404d800d0536 0x214400f80110006)) (q (w 0x1f4c00187b9001e 0x2d54426400d801a 0x1f4c225884f0b66 0x211421680071002) (w 0x3c42887b9005e 0x2e64001800d106e 0xe00180071002 0x59436387850219)))) (q (q (q (w 0x7404d800d106e 0xa2c3f580071002 0x4b2007c0110006 0x16cc0178845085a) (w 0x7404d8837004e 0xa2c00680071002 0xe00780110006 0x244a003c11114d5)) (q (w 0x38b45828373015a 0x3e0178844801b 0x2fe2008c00310a5 0x75c66640159ffe) (w 0x42a00dc6a90c8e 0x154a00ec5130a2a 0xc248401f8006 0x8e00186428043))) (q (q (w 0x1f4a001c00304c1 0x168c42b402584fa 0xbe26b8bf4804f 0x2112006c0cb0019) (w 0x12541ea4031899e 0xde24a80de8067 0x3201cc49501b9 0x179400e400d88f6)) (q (w 0xee28b8926803b 0xcf201ecb930cd9 0xb4149403f8702 0x2412582088087) (w 0x5c0ec8043070e 0x213a004c16719a6 0x143c49340178706 0x11613987ea8087))))))) (q (q (q (q (q (q (w 0xb9408940478022 0x11e11480468093 0x12e616812113bd 0x262c677806b08b1) (w 0x14e4426404d8c42 0x18842ec8022809f 0x2e4c33c40518c3e 0x9dc01d817d180a)) (q (w 0x21a44308755015e 0x1fdc3d48821101a 0x234449888a5138e 0x17bc3b187690ec2) (w 0x15e19b81d88077 0x20da02cc02108a9 0xddc403405b9992 0x29c41c7892a80bb))) (q (q (w 0x213c40a8851109a 0x5c19f800280bf 0x18e19f801680c3 0x39c4008804700c1) (w 0x16f4019406180a2 0x8b458f803f07de 0x17c00b4065801e 0x234422c806500bf)) (q (w 0x1962b885f50ed2 0x261c032833f0f01 0x11c03085f50ec6 0x18842b88e710022) (w 0xdc084406180a2 0x12c718802b027a 0x8ac02c8459066e 0x3c4c5806b009a)))) (q (q (q (w 0xcfc2d9804e8057 0x18842b8801100a2 0xe73d800300c2 0x14400182290055) (w 0x16c42b400380c2 0x17bc3b08931071a 0xc018822b0057 0xda201bc0470022)) (q (w 0x215c2fa87611262 0xb42068aba8097 0xec016c03f0066 0x44023822b1c5a) (w 0xdc00184d70062 0x113402b83548077 0xc26b80370076 0x3e414340378452))) (q (q (w 0x215c3f587b91002 0x1a411480490456 0xc5748011006e 0x229411581fc806f) (w 0x4402385f50ec2 0xb4716403b8452 0x7c0048f12807f 0x135c5748031007e)) (q (w 0x39c42fa876911a2 0x113c1a98011008e 0x8a401b803b0006 0x115c0c6884e8013) (w 0x1d84452802100ba 0xcfc016401f8bea 0x234400b886300be 0x38b400f85f50ed2))))) (q (q (q (q (w 0xc400880470456 0xc01b8e7109ae 0x2202004c2290012 0x11c4278837085a) (w 0x7e00180310022 0x2400f80631ce5 0x4402380371ce2 0x229403a82888013)) (q (w 0x17d427287610266 0x215c3f588011266 0x38b46fe80390632 0xc400880470456) (w 0x136409f82510046 0x7e11480030012 0x11fc6fe80891951 0x12400c822b0056))) (q (q (w 0x8c00f80690452 0x13640188011008e 0xc574800904a2 0xa2403a80068033) (w 0xc41158e2d0072 0x136409f800904a2 0x642fa8761114a 0x8a402380030022)) (q (w 0x8ac2d983e4800f 0x1242fa8761114a 0x6400380690452 0x11c0018ae90012) (w 0x22940fe40038022 0x34003c5ef0ec2 0xc00880470456 0xe00180cb0452)))) (q (q (q (w 0x26023804b0021 0x352003c02f000d 0x5c431834102d2 0x86440a87eb1002) (w 0x1b444c3832310a2 0x19843b088a50ec6 0xafc12785f50eda 0x1b12006c00f07ae)) (q (w 0x7f441b851117d2 0x11c006802f109e 0xc62782df0022 0x360048e71001e) (w 0x1dc15381470035 0x6b409b8a170cd2 0x86440a879d1002 0x15741918325042e))) (q (q (w 0x22943b186d1130e 0x17d43b686610ec2 0x93c1eb87eb10a2 0x4415f8c4f001a) (w 0xb7c0048e71008e 0x4402380070006 0x1e0018c4f05be 0x215a006c1ed0ec1)) (q (w 0x8a400340199f2e 0x261148008800f 0x7200dcced109d 0x43c67482a90186) (w 0x200442887eb0432 0x26dc45287630da2 0x1db433083230ec2 0x3c1eb842d0bea)))))) (q (q (q (q (q (w 0x313c0048e7105be 0x11c00182bf0022 0x135c0038e7b106e 0xb7c1278003189e) (w 0x15ba001c2290006 0x94025400797fa 0x2600880030462 0x240128019126d)) (q (w 0x2642b80110006 0x10b467685b3109d 0x76004800f106e 0x74426850f148d) (w 0x1d840078837085a 0xc01280090bda 0x7e2c08a1e803b 0x244200ec01d0021))) (q (q (w 0x55c19782d300aa 0x1e743778d43086a 0x6bc3a0884f002e 0x7c2f687630d72) (w 0x21442f68763130e 0x5e40a8a23001e 0x5c23f85bf03c1 0x1f4c0128e05003a)) (q (w 0x242d980030012 0x2e4c02a8cd6802f 0x10d4287867902f6 0xbf403d826c8043) (w 0x138c00f86ef0042 0x21340f2850f0086 0x261c0d787eb0f3a 0x234400788510d72)))) (q (q (q (w 0x1d8c3b088a50ed2 0x5c3e988150bda 0x247028003004a 0x86431805e803f) (w 0xeda00fc231003d 0x1400388dd06fa 0x2ba426c86190392 0x6a411b81070016)) (q (w 0x2344010400588fe 0x7c00285ed0ed2 0x9400e80091c0a 0xc5a002c0170006) (w 0xcc68e834d06e6 0x1e01781d1001e 0x6a4317830f08e1 0x74002847b000e))) (q (q (w 0x6a002c0110012 0x20dc004800f085a 0x6ec65c8182800f 0x6b442887150582) (w 0x1d844528801109e 0x10d421987630d72 0x3c01285ef0036 0x22005c52f0fa6)) (q (w 0x1c009800b0b52 0x1e00180050012 0x1e00385b30011 0x30c340809d1ab1) (w 0x10d4323828913fa 0x146c45286611496 0x1d843b686d10dde 0x25542f681570ec6))))) (q (q (q (q (w 0x1fac12782c11222 0x10e456f8801109e 0x9400487d3001e 0x2e0028003000e) (w 0x5f40eb8b930d59 0x4c428782a716ca 0x93c0d682c113f6 0x229440087eb109a)) (q (w 0x1d8c3b086b90da2 0x3c005855d0bda 0x1c01280090fa6 0xc1a005c0050006) (w 0x10d4325869d0302 0x138c1768b6502ae 0xb0438a89fb0a1e 0x1d8c35c8801109a))) (q (q (w 0x1db4330876911a2 0x243e9800f0bda 0x1c0018025000a 0x304a001c00b04a6) (w 0xc008400585ea 0x1e2138ba28007 0xc92004c2730ea9 0x33b2005c32703ba)) (q (w 0xefc00c4013884e 0x17ac3b089310c4e 0x209a00bc01110ae 0x4e001884f0026) (w 0x1c4415480c70305 0x4c0074005800a 0x31f40e04013802e 0x19a42b882ad0d52)))) (q (q (q (w 0xafc161862116de 0x22943308009000a 0x145428986d10e9e 0x1da43b0876d0a1e) (w 0x9cc2f58ce90ec6 0x21443f58801049e 0x209c21384c1097a 0x157400780030976)) (q (w 0x8ac00b80130b46 0xb1416186688033 0x2401a800518da 0x145436888a50cc2) (w 0x1db41a483430a1e 0x1dac67487630ec2 0x93c13985eb1392 0x109c42887eb1002))) (q (q (w 0x209c00b85a3001e 0x8ac00980030032 0x90a002c0110452 0x144c004c0530342) (w 0x24fc00381af1442 0x1bbc2f787630d72 0x209c01285ef0ec6 0x3c1cc87d3001e)) (q (w 0x4400280170006 0x19a45cd8ce88007 0xb6c4c3828113d2 0x8ec2f5876312ce) (w 0x22002c5f50ec6 0x179428a85130296 0x2152002c2db000a 0x1f4c00280078006)))))))) (q (q (q (q (w 0x1d8c35c8967127e 0x4401288270bde 0x3c40798246800b 0x38941188dee8013) (w 0x168400a400f900e 0x26044b38001001e 0x17b400387d30ec6 0x17b40e987628003)) (q (w 0x21a443a80050872 0x21bc00187d3004e 0x25fc3e940018002 0x52000c0070002) (w 0x1d8c4b388510b46 0x600380010bda 0x1f4c000897f000d 0x18340ef85268003))) (q (q (w 0x3b44b5400f8b12 0x5d401482d90d6a 0x4e28782831ad2 0xc0c53283750015) (w 0x1db433080131986 0x143c4c38967001e 0x23446b4876314c6 0x17b43b089310ed2)) (q (w 0x3cc01e88de8017 0x25ec3068a9d02ae 0x261c2bf8a8916a2 0x17b43b1896705b6) (w 0xc0c71240138a1e 0x1da4468898102ea 0x261c00787611262 0x17b43b189670a1e)))) (q (q (q (w 0x2c0ae8008801f 0x1d8c35c82dd12d6 0x21542e6800f0bda 0x213442b87d30006) (w 0xc0008e3f0002 0x21540e9884e8013 0x1421c85ed0ec6 0xc00485a30fa6)) (q (w 0x10e400988508013 0x215400487d3000a 0x44000884d0006 0x215a000c011004a) (w 0x17b4400800d05f2 0x168c4a685ec8007 0x2001c0070006 0x10440040058452))) (q (w 0xc2f6876312ce 0x8ac0028045000e 0x110002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h105 h112 h114 h119 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u96 := (R u32 Z1587 32)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4082 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1124 7),(R u7 Z1971 7),(R (R Z3100 u122 122) u123 123)⟩,⟨Z490,Z1390,Z2257,Z3412⟩,⟨(R u70 Z674 70),(R u32 Z1543 32),Z2425,Z3710⟩,⟨(R Z919 u3 3),Z1786,(R u50 Z2765 50),Z3881⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4112,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R (R Z2059 u72 72) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z552 u44 44),(R Z1426 u96 96),Z2291,Z3508⟩,⟨(R u71 Z717 71),(R u32 Z1589 32),(R u50 Z2551 50),Z3756⟩,⟨(R Z977 u52 52),Z1833,(R u119 Z2833 119),Z4027⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4130,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1292 u25 25) u58 58),Z2135,(R (R Z3314 u96 96) u112 112)⟩,⟨Z580,(R u32 Z1482 32),Z2336,Z3570⟩,⟨Z792,(R u50 Z1696 50),Z2679,Z3803⟩,⟨(R Z1027 u5 5),Z1880,(R u119 Z2853 119),Z4045⟩⟩,⟨⟨⟨Z451,Z4157,Z451,Z451⟩,(R u89 Z1360 89),(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨Z633,Z1516,(R Z2379 u112 112),Z3632⟩,⟨(R Z866 u2 2),Z1749,(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u6 Z1076 6),(R u6 Z1921 6),(R u119 Z2894 119),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R u119 (R u71 Z1994 71) 119),Z3158⟩,⟨Z507,(R u32 Z1394 32),Z2264,Z3433⟩,⟨Z682,Z1547,(R Z2431 u112 112),Z3716⟩,⟨Z929,(R Z1797 u67 67),(R u50 Z2771 50),Z3885⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4117,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 (R u89 Z1246 89) 121),(R u57 Z2072 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z561,(R (R Z1451 u25 25) u61 61),Z2304,Z3517⟩,⟨(R u71 Z726 71),(R (R u32 Z1613 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3776⟩,⟨Z994,Z1841,(R u119 Z2837 119),Z4031⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4137,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u89 Z1296 89),(R Z2142 u58 58),Z3318⟩,⟨(R Z601 u5 5),Z1487,(R Z2351 u48 48),Z3577⟩,⟨(R u1 Z808 1),(R u50 Z1710 50),Z2683,Z3826⟩,⟨Z1039,Z1889,(R u119 Z2857 119),Z4049⟩⟩,⟨⟨⟨Z463,Z4161,Z463,Z463⟩,Z1377,(R Z2196 u59 59),Z3372⟩,⟨(R u6 Z644 6),(R Z1528 u96 96),Z2394,Z3653⟩,⟨(R (R Z894 u66 66) u114 114),Z1760,(R u119 Z2729 119),Z3862⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),Z3052,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4103,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u119 (R u71 Z1156 71) 119),(R u71 Z2002 71),(R (R Z3182 u61 61) u64 64)⟩,⟨Z519,Z1411,(R Z2274 u112 112),Z3467⟩,⟨(R u7 Z694 7),Z1576,(R u57 (R u50 Z2493 50) 57),Z3722⟩,⟨(R Z945 u67 67),Z1803,Z2787,Z4017⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4121,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 (R u89 Z1255 89) 121),(R u57 Z2080 57),(R u119 Z3246 119)⟩,⟨Z568,(R u89 Z1459 89),(R (R Z2323 u105 105) u125 125),Z3524⟩,⟨(R u71 Z732 71),(R u1 Z1649 1),(R (R (R Z2615 u52 52) u55 55) u59 59),Z3783⟩,⟨Z1001,Z1848,(R u119 Z2841 119),Z4036⟩⟩,⟨⟨⟨Z425,(R (R Z4143 u48 48) u112 112),Z425,Z425⟩,(R Z1321 u122 122),Z2161,Z3323⟩,⟨Z616,(R u32 Z1492 32),Z2362,Z3591⟩,⟨(R u89 (R u65 Z832 65) 89),Z1730,Z2693,Z3830⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),(R (R (R Z2881 u52 52) u55 55) u64 64),Z4054⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4165,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u32 Z1381 32),(R (R Z2217 u105 105) u123 123),Z3378⟩,⟨(R u6 Z651 6),Z1534,Z2399,Z3661⟩,⟨Z900,Z1773,Z2753,Z3868⟩,⟨(R u70 Z1100 70),(R u70 Z1944 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4108,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u32 Z1178 32),Z2023,Z3200⟩,⟨(R Z526 u67 67),Z1421,Z2278,Z3495⟩,⟨(R u7 Z704 7),(R Z1582 u96 96),(R u57 Z2502 57),Z3739⟩,⟨Z952,(R (R Z1825 u44 44) u52 52),(R Z2800 u114 114),Z4022⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4126,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 (R u89 Z1261 89) 121),Z2117,Z3291⟩,⟨Z576,Z1468,(R (R Z2328 u105 105) u125 125),Z3564⟩,⟨(R (R Z761 u8 8) u48 48),(R u65 Z1673 65),(R u119 Z2627 119),Z3789⟩,⟨Z1013,Z1852,(R u119 Z2846 119),(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨⟨Z437,Z4153,Z437,Z437⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2168 u105 105) u122 122),Z3331⟩,⟨(R Z627 u69 69),(R u32 Z1497 32),Z2374,Z3615⟩,⟨Z856,(R (R Z1744 u66 66) u114 114),(R Z2697 u114 114),Z3839⟩,⟨(R u6 Z1067 6),(R u6 Z1912 6),(R u119 Z2887 119),Z4059⟩⟩,⟨⟨Z478,(R u32 Z1386 32),(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨(R u70 Z667 70),(R u32 Z1538 32),Z2420,Z3701⟩,⟨Z907,Z1778,(R u50 Z2758 50),Z3876⟩,⟨(R u7 Z1113 7),(R u70 Z1951 70),Z3096,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4084,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u7 Z1976 7),(R (R Z3101 u122 122) u123 123)⟩,⟨Z493,Z1391,Z2258,Z3415⟩,⟨(R u70 Z676 70),(R u32 Z1544 32),Z2427,Z3712⟩,⟨(R Z921 u3 3),Z1789,(R u50 Z2766 50),Z3882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2061 u72 72) u112 112),Z3211⟩,⟨(R Z553 u44 44),Z1428,(R Z2297 u61 61),Z3509⟩,⟨(R u71 Z720 71),(R (R u32 Z1609 32) u64 64),(R u50 Z2560 50),Z3757⟩,⟨Z985,Z1834,(R u119 Z2834 119),Z4028⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4131,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2138 u44 44) u58 58),(R (R Z3315 u96 96) u112 112)⟩,⟨Z590,(R u32 Z1483 32),Z2339,Z3572⟩,⟨(R u1 Z795 1),(R u50 Z1701 50),Z2680,Z3805⟩,⟨Z1032,Z1883,(R u119 Z2854 119),Z4046⟩⟩,⟨⟨⟨Z454,Z4158,Z454,Z454⟩,(R Z1373 u123 123),(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨(R u6 Z638 6),Z1517,(R Z2381 u112 112),Z3642⟩,⟨Z872,Z1751,(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2911,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4088,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u119 (R u71 Z1146 71) 119),(R u71 Z1997 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z510,Z1405,Z2265,Z3445⟩,⟨Z686,Z1553,(R Z2432 u112 112),Z3718⟩,⟨Z931,(R Z1798 u67 67),Z2781,Z3886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4118,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u89 Z1249 89) 121),(R u57 Z2074 57),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨Z562,(R (R Z1453 u25 25) u61 61),Z2306,Z3519⟩,⟨(R u71 Z727 71),Z1640,(R (R u50 Z2566 50) u58 58),Z3778⟩,⟨Z998,Z1843,(R u119 Z2838 119),Z4032⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4139,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u89 Z1298 89),(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨(R Z602 u5 5),Z1488,(R Z2353 u48 48),Z3578⟩,⟨(R u1 Z811 1),(R Z1715 u2 2),Z2690,Z3827⟩,⟨Z1043,Z1890,(R u119 Z2858 119),Z4051⟩⟩,⟨⟨⟨Z466,Z4162,Z466,Z466⟩,Z1378,Z2201,Z3373⟩,⟨(R u6 Z647 6),(R Z1529 u96 96),Z2395,Z3654⟩,⟨(R (R Z895 u66 66) u114 114),Z1763,(R u119 Z2730 119),Z3863⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4069 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4104,Z187,Z187⟩,Z1163,(R u119 (R u71 Z2003 71) 119),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z521 u67 67),Z1415,(R Z2275 u112 112),Z3472⟩,⟨(R u7 Z695 7),Z1578,(R u57 (R u50 Z2496 50) 57),Z3724⟩,⟨(R Z947 u67 67),(R (R Z1820 u44 44) u52 52),Z2788,Z4018⟩⟩,⟨⟨⟨Z368,Z4122,Z368,Z368⟩,(R u121 (R u89 Z1257 89) 121),(R u57 Z2081 57),Z3247⟩,⟨Z569,(R u89 Z1460 89),(R (R Z2325 u105 105) u125 125),Z3539⟩,⟨Z735,(R u1 Z1655 1),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3784⟩,⟨Z1002,Z1849,(R u119 Z2843 119),Z4037⟩⟩,⟨⟨⟨Z431,(R (R Z4144 u48 48) u112 112),Z431,Z431⟩,Z1322,(R (R Z2164 u105 105) u122 122),Z3325⟩,⟨Z619,(R u32 Z1493 32),Z2363,Z3596⟩,⟨(R u89 (R u65 Z835 65) 89),(R Z1741 u66 66),(R Z2694 u114 114),Z3833⟩,⟨(R Z1056 u69 69),(R Z1901 u69 69),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4166,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 Z1382 32),(R (R Z2219 u105 105) u123 123),Z3380⟩,⟨(R u6 Z653 6),(R u32 Z1535 32),(R Z2404 u48 48),Z3689⟩,⟨Z902,Z1774,(R u50 Z2754 50),Z3873⟩,⟨(R u70 Z1102 70),(R u70 Z1946 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4109,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1181 32),(R (R Z2033 u8 8) u48 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z527,(R Z1422 u96 96),Z2280,Z3498⟩,⟨(R u7 Z706 7),(R Z1583 u96 96),(R u57 Z2505 57),Z3746⟩,⟨(R Z973 u52 52),Z1828,(R Z2801 u114 114),Z4023⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4127,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u89 Z1263 89),Z2122,Z3292⟩,⟨Z577,(R u89 Z1471 89),Z2329,Z3566⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1679 65),(R u119 Z2639 119),Z3791⟩,⟨Z1019,Z1860,(R u119 Z2847 119),Z4042⟩⟩,⟨⟨⟨Z440,Z4154,Z440,Z440⟩,(R (R Z1348 u25 25) u59 59),Z2170,Z3333⟩,⟨(R Z628 u69 69),Z1499,(R Z2376 u112 112),Z3616⟩,⟨(R u50 Z858 50),(R (R Z1745 u66 66) u114 114),(R Z2699 u114 114),Z3840⟩,⟨(R u6 Z1069 6),(R u6 Z1914 6),(R u119 Z2889 119),Z4060⟩⟩,⟨⟨Z480,(R u32 Z1387 32),Z2251,Z3388⟩,⟨(R u70 Z668 70),(R u32 Z1539 32),Z2421,Z3706⟩,⟨Z911,Z1780,(R u50 Z2759 50),Z3877⟩,⟨(R u7 Z1116 7),Z1958,Z3097,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1132 u55 55),(R u71 Z1988 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z504,(R u32 Z1392 32),Z2259,Z3417⟩,⟨(R u70 Z677 70),Z1545,(R Z2429 u112 112),Z3713⟩,⟨(R Z924 u3 3),(R Z1794 u67 67),Z2768,Z3883⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4114,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1213 u72 72) u96 96),(R u57 Z2067 57),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z555,Z1442,(R Z2299 u61 61),Z3512⟩,⟨(R u71 Z721 71),(R (R u32 Z1610 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨Z987,Z1839,(R u119 Z2835 119),Z4029⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),(R (R Z4132 u48 48) u112 112),(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2140 u44 44) u58 58),(R (R Z3316 u96 96) u112 112)⟩,⟨Z596,(R u32 Z1484 32),Z2346,Z3574⟩,⟨(R u1 Z798 1),(R u50 Z1705 50),Z2681,Z3806⟩,⟨Z1034,Z1884,(R u119 Z2855 119),Z4047⟩⟩,⟨⟨⟨Z457,Z4159,Z457,Z457⟩,Z1375,(R (R Z2194 u44 44) u59 59),Z3352⟩,⟨(R u6 Z641 6),Z1525,Z2382,Z3644⟩,⟨Z873,Z1752,(R Z2723 u55 55),Z3860⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),(R u57 Z2926 57),Z4066⟩⟩⟩,⟨⟨⟨⟨Z161,Z4089,Z161,Z161⟩,(R u119 (R u71 Z1152 71) 119),(R u71 Z1999 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z513,Z1409,Z2269,Z3446⟩,⟨(R u7 Z688 7),Z1573,(R Z2433 u112 112),Z3719⟩,⟨Z933,Z1799,Z2782,Z4015⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4119,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1251 89) 121),(R u57 Z2076 57),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨Z563,(R (R Z1454 u25 25) u61 61),Z2311,Z3521⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3780⟩,⟨Z999,Z1846,(R u119 Z2839 119),Z4033⟩⟩,⟨⟨⟨Z421,(R (R Z4141 u48 48) u112 112),Z421,Z421⟩,(R u89 Z1301 89),Z2154,Z3320⟩,⟨Z609,Z1490,Z2360,Z3579⟩,⟨(R u65 Z824 65),Z1721,Z2691,Z3828⟩,⟨Z1045,Z1892,Z2859,Z4052⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4163,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1379,Z2203,Z3375⟩,⟨(R u6 Z648 6),(R Z1530 u96 96),Z2396,Z3656⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1768 u3 3),(R u119 Z2742 119),Z3864⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4105 u48 48) u112 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u32 Z1168 32),(R u119 (R u71 Z2004 71) 119),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z522 u67 67),Z1416,Z2276,Z3488⟩,⟨(R u7 Z697 7),Z1579,(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R Z950 u67 67),(R (R Z1823 u44 44) u52 52),Z2793,Z4020⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4123,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u89 Z1258 89) 121),(R u57 Z2083 57),(R u119 Z3257 119)⟩,⟨Z574,(R u89 Z1465 89),(R Z2326 u125 125),Z3550⟩,⟨(R u32 Z745 32),(R u1 Z1659 1),(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨Z1003,Z1850,(R u119 Z2844 119),Z4038⟩⟩,⟨⟨⟨Z433,(R (R Z4145 u48 48) u112 112),Z433,Z433⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2166 u105 105) u122 122),Z3327⟩,⟨Z622,(R u32 Z1494 32),Z2365,Z3613⟩,⟨Z845,(R (R Z1742 u66 66) u114 114),(R Z2695 u114 114),Z3835⟩,⟨Z1057,(R Z1902 u69 69),(R (R Z2885 u52 52) u64 64),Z4057⟩⟩,⟨⟨⟨Z474,Z4167,Z474,Z474⟩,Z1383,(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨(R u70 Z661 70),(R u32 Z1536 32),(R Z2406 u48 48),Z3694⟩,⟨Z903,Z1775,Z2755,Z3874⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4110,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1186 u8 8),(R (R Z2035 u8 8) u48 48),(R (R Z3206 u122 122) u125 125)⟩,⟨Z528,(R Z1423 u96 96),Z2283,Z3500⟩,⟨Z709,(R Z1584 u96 96),(R u50 Z2547 50),Z3749⟩,⟨(R Z975 u52 52),Z1829,(R Z2802 u114 114),(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4128,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,Z2124,Z3295⟩,⟨Z578,(R Z1478 u125 125),Z2334,Z3568⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨Z1022,Z1869,(R u119 Z2849 119),Z4043⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4155,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u89 Z1350 89),Z2181,Z3335⟩,⟨(R Z631 u69 69),Z1500,(R Z2377 u112 112),Z3619⟩,⟨(R u50 Z860 50),Z1746,Z2700,Z3841⟩,⟨(R u6 Z1071 6),(R u6 Z1918 6),(R u119 Z2890 119),Z4061⟩⟩,⟨⟨Z481,(R u32 Z1388 32),Z2252,Z3390⟩,⟨(R u70 Z670 70),(R u32 Z1540 32),Z2422,Z3707⟩,⟨Z913,Z1783,(R u50 Z2760 50),Z3879⟩,⟨(R u7 Z1118 7),(R u7 Z1962 7),Z3098,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R u71 Z1993 71),(R Z3103 u123 123)⟩,⟨Z506,(R u32 Z1393 32),Z2263,Z3432⟩,⟨(R u70 Z679 70),Z1546,(R Z2430 u112 112),Z3715⟩,⟨Z928,(R Z1795 u67 67),(R u50 Z2770 50),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4115 u48 48) u112 112),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2070 57),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨Z556,(R (R Z1450 u25 25) u61 61),(R Z2300 u61 61),Z3515⟩,⟨(R u71 Z723 71),(R (R u32 Z1612 32) u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3775⟩,⟨Z988,Z1840,(R u119 Z2836 119),Z4030⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4134,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1295 u58 58),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨Z599,(R u32 Z1485 32),Z2348,Z3575⟩,⟨(R u1 Z804 1),(R u50 Z1707 50),Z2682,Z3823⟩,⟨Z1037,Z1886,(R u119 Z2856 119),Z4048⟩⟩,⟨⟨⟨Z460,Z4160,Z460,Z460⟩,(R u32 Z1376 32),(R (R Z2195 u44 44) u59 59),Z3353⟩,⟨(R u6 Z642 6),Z1526,Z2393,Z3645⟩,⟨Z882,Z1754,(R Z2725 u61 61),Z3861⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4102,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z2000 71) 119),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z516,Z1410,(R Z2271 u112 112),Z3462⟩,⟨(R u7 Z691 7),Z1575,(R u57 (R u50 Z2490 50) 57),Z3721⟩,⟨Z939,Z1800,Z2783,Z4016⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4120,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1252 89) 121),(R u57 Z2078 57),(R u119 Z3245 119)⟩,⟨Z567,(R u89 Z1455 89),Z2317,Z3522⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),Z2594,Z3782⟩,⟨Z1000,Z1847,(R u119 Z2840 119),Z4034⟩⟩,⟨⟨⟨Z424,(R (R Z4142 u48 48) u112 112),Z424,Z424⟩,(R u89 Z1303 89),Z2156,Z3321⟩,⟨Z610,Z1491,Z2361,Z3589⟩,⟨(R u89 (R u65 Z826 65) 89),Z1724,Z2692,Z3829⟩,⟨(R Z1051 u69 69),Z1895,(R (R (R Z2880 u52 52) u55 55) u64 64),Z4053⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4164,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1380 32),Z2214,Z3376⟩,⟨(R u6 Z650 6),(R Z1533 u96 96),Z2398,Z3658⟩,⟨Z898,(R Z1772 u3 3),(R (R Z2751 u113 113) u125 125),Z3866⟩,⟨(R u70 Z1099 70),(R u70 Z1941 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4107,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u32 Z1172 32),Z2017,Z3198⟩,⟨(R Z524 u67 67),Z1417,Z2277,Z3491⟩,⟨(R u7 Z700 7),(R Z1581 u96 96),(R u57 Z2499 57),Z3735⟩,⟨Z951,(R (R Z1824 u44 44) u52 52),Z2794,Z4021⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4124 u48 48) u112 112),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u89 Z1260 89) 121),Z2086,(R (R Z3260 u123 123) u125 125)⟩,⟨Z575,(R u89 Z1466 89),(R (R Z2327 u105 105) u125 125),Z3563⟩,⟨(R u32 Z751 32),(R u65 Z1670 65),(R u119 Z2626 119),Z3787⟩,⟨Z1004,Z1851,(R u119 Z2845 119),Z4039⟩⟩,⟨⟨⟨Z434,(R (R Z4146 u48 48) u112 112),Z434,Z434⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨Z625,(R u32 Z1496 32),Z2372,Z3614⟩,⟨(R u50 Z854 50),(R (R Z1743 u66 66) u114 114),(R Z2696 u114 114),Z3837⟩,⟨(R u6 Z1063 6),Z1905,(R u119 Z2886 119),Z4058⟩⟩,⟨⟨Z477,Z1384,(R Z2221 u123 123),Z3384⟩,⟨(R u70 Z664 70),(R u32 Z1537 32),Z2419,Z3696⟩,⟨Z905,Z1777,Z2757,Z3875⟩,⟨Z1105,(R u70 Z1950 70),Z3095,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4111,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1190,Z2043,(R (R Z3207 u122 122) u125 125)⟩,⟨Z538,(R Z1424 u96 96),Z2287,Z3505⟩,⟨(R u71 Z714 71),(R Z1585 u96 96),(R u50 Z2548 50),Z3750⟩,⟨(R Z976 u52 52),Z1830,(R Z2805 u114 114),Z4026⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4129,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R Z1291 u25 25) u58 58),Z2126,Z3301⟩,⟨Z579,Z1481,Z2335,Z3569⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1693,Z2678,Z3801⟩,⟨(R Z1025 u5 5),(R Z1874 u5 5),(R u119 Z2850 119),Z4044⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4156,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u89 Z1351 89),Z2185,Z3337⟩,⟨(R Z632 u69 69),Z1514,(R Z2378 u112 112),Z3620⟩,⟨(R u50 Z863 50),Z1748,Z2707,Z3854⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),(R u119 Z2893 119),Z4062⟩⟩,⟨⟨Z484,Z1389,Z2253,Z3408⟩,⟨(R u70 Z673 70),(R u32 Z1541 32),Z2424,Z3708⟩,⟨Z916,Z1784,(R u50 Z2764 50),Z3880⟩,⟨(R u7 Z1122 7),(R u7 Z1965 7),(R (R Z3099 u122 122) u123 123),Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
